module

public import CRT.Execution.Observers.Schedule
public import CRT.Foundations.DAG.Transport

/-! # Budget decision on the lattice of pending sets -/

@[expose] public section

namespace Incidence.RootedPorts

variable {V : Type*} [DecidableEq V] (P : RootedPorts V)

/-- Two prefixes reaching the same remaining set have exactly the same future
choices and live set. Retain each distinct remaining set once per layer. -/
def advance (s : Finset V) (b : Nat) (layer : Finset (Finset V)) : Finset (Finset V) :=
  layer.biUnion fun r =>
    if (P.live s r).card + 1 ≤ b then
      (r.filter fun v => P.ready r v = true).image r.erase
    else ∅

def layers (s : Finset V) (b : Nat) : Nat → Finset (Finset V) → Finset (Finset V)
  | 0, layer => layer
  | n+1, layer => layers s b n (P.advance s b layer)

/-- No choice of a vertex enumeration, ordering, or path witnesses is needed. -/
def fits (s : Finset V) (b : Nat) : Bool :=
  decide (∅ ∈ P.layers s b s.card {s})

theorem mem_advance (s : Finset V) (b : Nat) (layer : Finset (Finset V)) (t : Finset V) :
    t ∈ P.advance s b layer ↔ ∃ r ∈ layer, (P.live s r).card + 1 ≤ b ∧
      ∃ v ∈ r, P.ready r v = true ∧ r.erase v = t := by
  simp only [advance,Finset.mem_biUnion]
  apply exists_congr
  intro r
  split <;> simp_all [and_assoc]

theorem layers_spec (s : Finset V) (b n : Nat) (layer : Finset (Finset V)) :
    ∅ ∈ P.layers s b n layer ↔
      ∃ r ∈ layer, ∃ xs, P.Legal r xs ∧ xs.length = n ∧ P.peak s r xs ≤ b := by
  induction n generalizing layer with
  | zero =>
    rw [layers]
    constructor
    · exact fun h => ⟨_,h,[],.nil,rfl,Nat.zero_le _⟩
    · rintro ⟨r,m,xs,l,e,_⟩
      obtain rfl := List.length_eq_zero_iff.mp e
      cases l
      exact m
  | succ n ih =>
    rw [layers,ih]
    constructor
    · rintro ⟨t,m,xs,l,e,h⟩
      obtain ⟨r,k,bound,v,mem,ok,rfl⟩ := (P.mem_advance _ _ _ _).mp m
      exact ⟨r,k,v :: xs,.cons mem ok l,by simp [e],max_le bound h⟩
    · rintro ⟨r,m,xs,l,e,h⟩
      cases l with
      | nil => simp at e
      | @cons r v xs mem ok tail =>
        rw [peak,max_le_iff] at h
        exact ⟨_,(P.mem_advance _ _ _ _).mpr ⟨_,m,h.1,v,mem,ok,rfl⟩,
          xs,tail,Nat.succ.inj e,h.2⟩

/-- A suffix starts with the live values induced by its complement in s.
Search from this pending set with the original retention policy. -/
def finish (s r : Finset V) (b : Nat) : Bool :=
  decide (∅ ∈ P.layers s b r.card {r})

theorem finish_iff (s r : Finset V) (b : Nat) :
    P.finish s r b = true ↔ ∃ xs, P.Legal r xs ∧ P.peak s r xs ≤ b := by
  simp only [finish,decide_eq_true_eq,layers_spec,Finset.mem_singleton,exists_eq_left]
  exact exists_congr fun xs => ⟨fun h => ⟨h.1,h.2.2⟩, fun ⟨l,h⟩ =>
    ⟨l,by rw [← l.cover.1,List.toFinset_card_of_nodup l.cover.2],h⟩⟩

theorem fits_iff (s : Finset V) (b : Nat) :
    P.fits s b = true ↔ ∃ xs, P.Legal s xs ∧ P.peak s s xs ≤ b := by
  exact P.finish_iff s s b

theorem fits_minimum (s : Finset V) (b : Nat) (h : (P.costs s).Nonempty) :
    P.fits s b = true ↔ P.minimum s h ≤ b := by
  rw [fits_iff]
  obtain ⟨⟨xs,l,e⟩,lower⟩ := P.optimal s h
  exact ⟨fun ⟨_,a,k⟩ => (lower _ a).trans k, fun k => ⟨xs,l,e.trans_le k⟩⟩

/-- Each layer is contained in the powerset. This bounds distinct states,
without charging a constant time per finite-set operation. -/
theorem layer_bound (s : Finset V) (b n : Nat) :
    (P.layers s b n {s}).card ≤ 2 ^ s.card := by
  suffices ∀ layer : Finset (Finset V), (∀ r ∈ layer, r ⊆ s) →
      P.layers s b n layer ⊆ s.powerset by
    rw [← Finset.card_powerset]
    exact Finset.card_le_card (this _ (by simp))
  induction n with
  | zero => exact fun _ h _ m => Finset.mem_powerset.mpr (h _ m)
  | succ n ih =>
    intro layer sub
    apply ih
    intro t m
    obtain ⟨r,k,_,v,_,_,rfl⟩ := (P.mem_advance _ _ _ _).mp m
    exact (Finset.erase_subset _ _).trans (sub r k)

variable {P} {s r : Finset V} {xs : List V}

/-- At every suffix, two still-pending vertices occur in dependency order. -/
theorem Legal.before (l : P.Legal r xs) {u v : V} (a : u ∈ r) (b : v ∈ r)
    (e : P.toOperandPorts.Depends u v) : xs.idxOf u < xs.idxOf v := by
  induction l with
  | nil => exact (Finset.notMem_empty _ a).elim
  | @cons r w xs _ ok _ ih =>
    have ne : w ≠ v := by
      rintro rfl
      obtain ⟨i,rfl⟩ := e
      exact of_decide_eq_true ok i a
    rw [List.idxOf_cons_ne xs ne]
    by_cases hu : w = u
    · subst w; simp
    rw [List.idxOf_cons_ne xs hu]
    exact Nat.succ_lt_succ (ih (Finset.mem_erase.mpr ⟨Ne.symm hu,a⟩)
      (Finset.mem_erase.mpr ⟨ne.symm,b⟩))

/-- No reachability oracle is required to decide finite acyclicity.
Using one slot per vertex makes the budget constraint nonbinding. -/
theorem fits_all_iff [Fintype V] (P : RootedPorts V) :
    P.fits Finset.univ (Fintype.card V) = true ↔
      InterfacePaths.Acyclic P.toOperandPorts.Depends := by
  rw [fits_iff]
  constructor
  · rintro ⟨ys,l,_⟩
    apply P.toOperandPorts.acyclic_iff_wf.mpr
    exact (measure fun v => ys.idxOf v).wf.mono fun _ _ e =>
      l.before (Finset.mem_univ _) (Finset.mem_univ _) e
  · intro h
    obtain ⟨ys,m⟩ := P.schedulable h Finset.univ
    have l := (P.mem_orders _ _).mp m
    exact ⟨ys,l,by simpa using P.peak_le l (Finset.Subset.refl _)⟩

open Instrumentation

/-- After any complete prefix of allocations and releases, the live count
is exactly the frontier against the remaining list. The second coordinate
includes the entry peak as well as all allocations in the prefix. -/
theorem prefix_usage (P : RootedPorts V) (s : Finset V) (ys zs : List V)
    (l : P.Legal r (ys ++ zs)) (b : Nat) :
    (P.events s r ys).foldl LiveUsage.tick (some ⟨(P.live s r).card,b⟩) =
      some ⟨(P.live s zs.toFinset).card,max b (P.peak s r ys)⟩ := by
  induction ys generalizing r b with
  | nil =>
    rw [List.nil_append] at l
    simp [events,peak,l.cover.1]
  | cons v ys ih =>
    rw [List.cons_append] at l
    cases l with
    | cons _ _ tail =>
      rw [events,List.foldl_cons,List.foldl_cons,P.tick_step s r v b,ih tail,peak,max_assoc]

namespace Renaming

variable {W : Type*} [DecidableEq W] {Q : RootedPorts W} (e : Renaming P Q)

def symm : Renaming Q P := ⟨e.backward,e.forward,e.right,e.left⟩

/-- Rename the chosen work set, including the policy on dead code. -/
def work (s : Finset V) : Finset W := s.image e.forward.vertex

omit [DecidableEq V] in
theorem mem_work (s : Finset V) (v : V) : e.forward.vertex v ∈ e.work s ↔ v ∈ s :=
  by
    constructor
    · intro m
      obtain ⟨u,k,h⟩ := Finset.mem_image.mp m
      exact e.left.injective h ▸ k
    · exact fun m => Finset.mem_image_of_mem _ m

theorem erase_work (s : Finset V) (v : V) :
    (e.work s).erase (e.forward.vertex v) = e.work (s.erase v) := by
  ext w
  obtain ⟨u,rfl⟩ := e.vertices.surjective w
  change e.forward.vertex u ∈ _ ↔ e.forward.vertex u ∈ _
  rw [Finset.mem_erase,mem_work,mem_work,Finset.mem_erase]
  exact and_congr (not_congr e.left.injective.eq_iff) Iff.rfl

private theorem position {m n : Nat} (h : m = n) (j : Fin n) :
    ∃ i : Fin m, Fin.cast h i = j := ⟨Fin.cast h.symm j,rfl⟩

omit [DecidableEq V] in
theorem closed {s : Finset V} (h : P.Closed s) : Q.Closed (e.work s) := by
  constructor
  · intro j
    obtain ⟨i,rfl⟩ := position e.forward.count j
    rw [e.forward.output,mem_work]
    exact h.1 i
  · intro w m j
    obtain ⟨v,k,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨i,rfl⟩ := position (e.forward.arity v) j
    rw [e.forward.operand,mem_work]
    exact h.2 v k i

theorem legal {r : Finset V} {xs : List V} (l : P.Legal r xs) :
    Q.Legal (e.work r) (xs.map e.forward.vertex) := by
  induction l with
  | nil => simpa [work] using (Legal.nil (P := Q))
  | @cons r v xs mem ok _ ih =>
    rw [List.map_cons]
    refine .cons ((e.mem_work _ _).mpr mem) ?_ (by rw [e.erase_work]; exact ih)
    apply decide_eq_true
    intro j
    obtain ⟨i,rfl⟩ := position (e.forward.arity v) j
    rw [e.forward.operand,mem_work]
    exact of_decide_eq_true ok i

theorem live_work (s r : Finset V) : Q.live (e.work s) (e.work r) = e.work (P.live s r) := by
  ext w
  obtain ⟨u,rfl⟩ := e.vertices.surjective w
  change e.forward.vertex u ∈ _ ↔ e.forward.vertex u ∈ _
  simp only [live,Finset.mem_filter,mem_work]
  refine and_congr_right fun _ => and_congr_right fun _ => or_congr ?_ ?_
  · constructor
    · rintro ⟨j,h⟩
      obtain ⟨i,rfl⟩ := position e.forward.count j
      exact ⟨i,e.left.injective ((e.forward.output i).symm.trans h)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,e.forward.output i⟩
  · constructor
    · rintro ⟨w,m,j,h⟩
      obtain ⟨v,k,rfl⟩ := Finset.mem_image.mp m
      obtain ⟨i,rfl⟩ := position (e.forward.arity v) j
      exact ⟨v,k,i,e.left.injective ((e.forward.operand v i).symm.trans h)⟩
    · rintro ⟨v,m,i,rfl⟩
      exact ⟨_,(e.mem_work _ _).mpr m,_,e.forward.operand v i⟩

theorem peak_work (s r : Finset V) (xs : List V) :
    Q.peak (e.work s) (e.work r) (xs.map e.forward.vertex) = P.peak s r xs := by
  induction xs generalizing r with
  | nil => rfl
  | cons v xs ih =>
    rw [List.map_cons,peak,peak,e.erase_work,ih,e.live_work]
    rw [show (e.work (P.live s r)).card = _ from Finset.card_image_of_injective _ e.left.injective]

theorem costs_le (s : Finset V) : P.costs s ⊆ Q.costs (e.work s) := by
  intro k m
  obtain ⟨xs,h,rfl⟩ := Finset.mem_image.mp m
  have l := e.legal ((P.mem_orders s xs).mp h)
  exact Finset.mem_image.mpr ⟨_,(Q.mem_orders _ _).mpr l,e.peak_work s s xs⟩

/-- The whole attainable set, hence also its minimum, is intrinsic to
ordered incidence with the chosen work and output policy. -/
theorem costs_eq (s : Finset V) : Q.costs (e.work s) = P.costs s := by
  have back : e.symm.work (e.work s) = s := by
    ext u
    rw [← e.mem_work s u, ← e.symm.mem_work (e.work s)]
    change _ ↔ e.backward.vertex (e.forward.vertex u) ∈ _
    rw [e.left u]
  exact Finset.Subset.antisymm (by simpa only [back] using e.symm.costs_le (e.work s)) (e.costs_le s)

end Renaming
end Incidence.RootedPorts
