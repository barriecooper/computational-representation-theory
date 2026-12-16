module

public import CRT.Foundations.DAG.Intrinsic
public import CRT.Execution.Observers.EventResources
public import Mathlib.Data.Finset.Max

/-! # Exact once-only schedules and allocate-before-release space -/

@[expose] public section

namespace Incidence.RootedPorts

open Instrumentation

variable {V : Type*} [DecidableEq V] (P : RootedPorts V)

/-- Include all outputs and close the selected work under dependencies.
All vertices and the reachable cone give different dead-code policies. -/
def Closed (s : Finset V) : Prop :=
  (∀ j, P.output j ∈ s) ∧ ∀ v ∈ s, ∀ i, P.operand v i ∈ s

omit [DecidableEq V] in
theorem closed_all [Fintype V] : P.Closed Finset.univ :=
  ⟨fun _ => Finset.mem_univ _, fun _ _ _ => Finset.mem_univ _⟩

/-- A source in the remaining work. Each port is tested separately. -/
def ready (r : Finset V) (v : V) : Bool :=
  decide (∀ i, P.operand v i ∉ r)

/-- Remove exactly one ready vertex at each step, stopping only at exhaustion. -/
inductive Legal : Finset V → List V → Prop where
  | nil : Legal ∅ []
  | cons {r v xs} (mem : v ∈ r) (ok : P.ready r v = true)
      (tail : Legal (r.erase v) xs) : Legal r (v :: xs)

variable {P} {s r : Finset V} {xs : List V}

theorem Legal.cover (l : P.Legal r xs) : xs.toFinset = r ∧ xs.Nodup := by
  induction l with
  | nil => simp
  | cons m _ _ ih =>
    rw [List.toFinset_cons, ih.1, Finset.insert_erase m, List.nodup_cons]
    exact ⟨rfl, fun h => Finset.notMem_erase _ _ (ih.1 ▸ List.mem_toFinset.mpr h), ih.2⟩

/-- No hypothesis on vertices outside the work set is needed. -/
theorem exists_legal (wf : WellFounded (fun u v => u ∈ s ∧ P.toOperandPorts.Depends u v)) :
    ∃ xs, P.Legal s xs := by
  suffices ∀ r : Finset V, r ⊆ s → ∃ xs, P.Legal r xs from this s (Finset.Subset.refl _)
  intro r
  induction r using Finset.strongInductionOn with
  | _ r ih =>
    intro sub
    by_cases h : r = ∅
    · subst r; exact ⟨[],.nil⟩
    obtain ⟨v,m,minimal⟩ := wf.has_min (↑r : Set V) (Finset.nonempty_iff_ne_empty.mpr h)
    obtain ⟨ys,l⟩ := ih _ (Finset.erase_ssubset m) ((Finset.erase_subset _ _).trans sub)
    refine ⟨v :: ys,.cons m ?_ l⟩
    exact decide_eq_true fun i e => minimal _ e ⟨sub e,i,rfl⟩

variable (P)

/-- Exact source deletion search. Empty result detects an unschedulable set.
Only equality and the given finite work set are required for execution. -/
def orders : Nat → Finset V → Finset (List V)
  | 0, r => if r = ∅ then {[]} else ∅
  | n+1, r => (r.filter fun v => P.ready r v = true).biUnion fun v =>
      (orders n (r.erase v)).image (v :: ·)

theorem mem_orders (r : Finset V) (xs : List V) :
    xs ∈ P.orders r.card r ↔ P.Legal r xs := by
  induction xs generalizing r with
  | nil =>
    by_cases h : r = ∅
    · subst r; simp [orders, Legal.nil]
    · have no : ¬ P.Legal r [] := by intro l; cases l; contradiction
      cases e : r.card with
      | zero => exact (h (Finset.card_eq_zero.mp e)).elim
      | succ n => simp [orders,no]
  | cons v xs ih =>
    cases e : r.card with
    | zero =>
      have := Finset.card_eq_zero.mp e
      subst r
      simp only [orders, ite_true, Finset.mem_singleton, List.cons_ne_nil, false_iff]
      intro l
      cases l with | cons m => exact Finset.notMem_empty _ m
    | succ n =>
      simp only [orders, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨u,⟨m,ok⟩,ys,mem,eq⟩
        cases eq
        exact .cons m ok ((ih _).mp (by simpa [Finset.card_erase_of_mem m,e] using mem))
      · intro l
        cases l with
        | cons m ok tail =>
          exact ⟨_,⟨m,ok⟩,_,by simpa [Finset.card_erase_of_mem m,e] using (ih _).mpr tail,rfl⟩

theorem schedulable [Finite V] (h : InterfacePaths.Acyclic P.toOperandPorts.Depends)
    (r : Finset V) : (P.orders r.card r).Nonempty := by
  obtain ⟨xs,l⟩ := exists_legal (s := r) (P := P)
    ((P.toOperandPorts.acyclic_iff_wf.mp h).mono (fun _ _ e => e.2))
  exact ⟨xs,(P.mem_orders _ _).mpr l⟩

/-- The prefix frontier, including retained outputs. Existential membership
counts a value just once even if many future ports require it. -/
def live (s r : Finset V) : Finset V :=
  s.filter fun u => u ∉ r ∧ ((∃ j, P.output j = u) ∨
    ∃ v ∈ r, ∃ i, P.operand v i = u)

theorem live_step (s r : Finset V) (v : V) :
    P.live s (r.erase v) ⊆ insert v (P.live s r) := by
  intro u m
  rcases Finset.mem_filter.mp m with ⟨a,b,c⟩
  by_cases e : u = v
  · exact Finset.mem_insert.mpr (.inl e)
  refine Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨a,
    fun k => b (Finset.mem_erase.mpr ⟨e,k⟩), ?_⟩))
  exact c.imp_right fun ⟨w,h,i⟩ => ⟨w,Finset.mem_of_mem_erase h,i⟩

theorem live_final (h : P.Closed s) :
    P.live s ∅ = Finset.univ.image P.output := by
  ext u
  simp only [live, Finset.mem_filter, Finset.notMem_empty, not_false_eq_true, true_and,
    false_and, exists_false, or_false, Finset.mem_image, Finset.mem_univ]
  exact and_iff_right_of_imp fun ⟨j,e⟩ => e ▸ h.1 j

def events (s : Finset V) : Finset V → List V → List Allocation
  | _, [] => []
  | r, v :: rest =>
    .alloc 1 :: .release ((P.live s r).card + 1 - (P.live s (r.erase v)).card) ::
      events s (r.erase v) rest

/-- Maximum pre-step frontier plus the freshly allocated vertex. -/
def peak (s : Finset V) : Finset V → List V → Nat
  | _, [] => 0
  | r, v :: rest => max ((P.live s r).card + 1) (peak s (r.erase v) rest)

/-- A single event pair cannot release more than the allocated live set. -/
theorem tick_step (s r : Finset V) (v : V) (b : Nat) :
    LiveUsage.tick (LiveUsage.tick (some ⟨(P.live s r).card,b⟩) (.alloc 1))
      (.release ((P.live s r).card + 1 - (P.live s (r.erase v)).card)) =
      some ⟨(P.live s (r.erase v)).card, max b ((P.live s r).card + 1)⟩ := by
  have bound := (Finset.card_le_card (P.live_step s r v)).trans (Finset.card_insert_le _ _)
  simp [LiveUsage.tick,Nat.sub_sub_self bound]
  omega

theorem observe_suffix (l : P.Legal r xs) (s : Finset V) (b : Nat) :
    (P.events s r xs).foldl LiveUsage.tick (some ⟨(P.live s r).card,b⟩) =
      some ⟨(P.live s ∅).card, max b (P.peak s r xs)⟩ := by
  induction l generalizing b with
  | nil => simp [events, peak]
  | @cons r v xs m ok tail ih =>
    rw [events, List.foldl_cons, List.foldl_cons, P.tick_step s r v b, ih, peak, max_assoc]

theorem observe (h : P.Closed s) (l : P.Legal s xs) :
    (P.events s s xs).foldl LiveUsage.tick LiveUsage.observer.initial =
      some ⟨(Finset.univ.image P.output).card, P.peak s s xs⟩ := by
  have start : P.live s s = ∅ := by ext; simp [live]; grind
  simpa [start, P.live_final h, LiveUsage.observer] using P.observe_suffix l s 0

/-- All attained costs, empty exactly when there is no legal order. -/
def costs (s : Finset V) := (P.orders s.card s).image (P.peak s s)

def minimum (s : Finset V) (h : (P.costs s).Nonempty) := (P.costs s).min' h

theorem optimal (s : Finset V) (h : (P.costs s).Nonempty) :
    (∃ xs, P.Legal s xs ∧ P.peak s s xs = P.minimum s h) ∧
    ∀ xs, P.Legal s xs → P.minimum s h ≤ P.peak s s xs := by
  constructor
  · obtain ⟨xs,m,e⟩ := Finset.mem_image.mp (Finset.min'_mem (P.costs s) h)
    exact ⟨xs,(P.mem_orders _ _).mp m,e⟩
  · intro xs l
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨xs,(P.mem_orders _ _).mpr l,rfl⟩)

omit [DecidableEq V] in
/-- A closed work set contains the entire output cone. -/
theorem Closed.contains {P : RootedPorts V} (h : P.Closed s) {v : V} (a : P.Reachable v) :
    v ∈ s := by
  obtain ⟨p⟩ := a
  induction p with
  | root j => exact j.property ▸ h.1 j.val
  | step _ i ih => exact i.property ▸ h.2 _ ih i.val

omit [DecidableEq V] in
theorem closed_cone (e : ∀ v, v ∈ s ↔ P.Reachable v) : P.Closed s := by
  constructor
  · exact fun j => (e _).mpr ⟨.root ⟨j,rfl⟩⟩
  · intro v m i
    obtain ⟨p⟩ := (e v).mp m
    exact (e _).mpr ⟨.step p ⟨i,rfl⟩⟩

/-- At a legal step all operands are still live. Repeated ports count once. -/
theorem inputs_live (h : P.Closed s) (m : v ∈ r) (sub : r ⊆ s) (ok : P.ready r v = true) :
    Finset.univ.image (P.operand v) ⊆ P.live s r := by
  intro u k
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp k
  exact Finset.mem_filter.mpr ⟨h.2 v (sub m) i, of_decide_eq_true ok i, .inr ⟨v,m,i,rfl⟩⟩

theorem fanin_bound (h : P.Closed s) (l : P.Legal r xs) (sub : r ⊆ s)
    {u : V} (mem : u ∈ r) :
    (Finset.univ.image (P.operand u)).card + 1 ≤ P.peak s r xs := by
  induction l with
  | nil => exact (Finset.notMem_empty _ mem).elim
  | @cons r v xs m ok _ ih =>
    rw [peak]
    by_cases e : u = v
    · subst v
      exact le_max_of_le_left (Nat.succ_le_succ (Finset.card_le_card (P.inputs_live h m sub ok)))
    · exact le_max_of_le_right (ih ((Finset.erase_subset _ _).trans sub)
        (Finset.mem_erase.mpr ⟨e,mem⟩))

theorem peak_le (l : P.Legal r xs) (sub : r ⊆ s) : P.peak s r xs ≤ s.card := by
  induction l with
  | nil => exact Nat.zero_le _
  | @cons r v xs m _ _ ih =>
    have lt : P.live s r ⊂ s :=
      (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
        ⟨v, sub m, fun e => (Finset.mem_filter.mp e).2.1 m⟩
    rw [peak]
    exact max_le (Finset.card_lt_card lt) (ih ((Finset.erase_subset _ _).trans sub))

/-- A deterministic topological algorithm. Break ties by the supplied order.
It never enumerates schedules or computes transitive closure. -/
def greedy [LinearOrder V] : Nat → Finset V → List V
  | 0, _ => []
  | n+1, r =>
    let a := r.filter fun v => P.ready r v = true
    if h : a.Nonempty then
      let v := a.min' h
      v :: greedy n (r.erase v)
    else []

theorem greedy_legal [LinearOrder V] (wf : WellFounded P.toOperandPorts.Depends)
    (r : Finset V) : P.Legal r (P.greedy r.card r) := by
  induction r using Finset.strongInductionOn with
  | _ r ih =>
    cases e : r.card with
    | zero =>
      rw [Finset.card_eq_zero.mp e, greedy]
      exact .nil
    | succ n =>
      let a := r.filter fun v => P.ready r v = true
      have ex : a.Nonempty := by
        obtain ⟨v,m,minimal⟩ := wf.has_min (↑r : Set V)
          (Finset.card_pos.mp (by omega : 0 < r.card))
        exact ⟨v,Finset.mem_filter.mpr ⟨m,decide_eq_true fun i k => minimal _ k ⟨i,rfl⟩⟩⟩
      obtain ⟨mem,ok⟩ := Finset.mem_filter.mp (a.min'_mem ex)
      have tail := ih _ (Finset.erase_ssubset mem)
      rw [Finset.card_erase_of_mem mem,e,Nat.add_sub_cancel] at tail
      rw [greedy]
      split
      · exact .cons mem ok tail
      · contradiction

end Incidence.RootedPorts
