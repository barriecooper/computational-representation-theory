module

public import CRT.Representations.Feedback.CliqueBag
public import CRT.Representations.Feedback.RingFan
public import CRT.Representations.Feedback.OwnerStars
public import Mathlib.Data.Fintype.Option

/-!
# A shared stop turns dense overlap into a clique

Use narrow for the path of two-position bags and separation for the
actual binary cache products. The hub is the root named none. The stop
is a different none, one option layer further out.
-/

@[expose] public section
namespace Incidence.Stop
open Bags Join ChargedRunner ChargedRunner.Cache
variable {n : ℕ}

/-- A hub and one leaf per edge bag. -/
abbrev Root (n : ℕ) := Option (RingFan.B n)

/-- Only the hub needs to check each leaf. -/
def star (i j : Root n) := i.isNone && j.isSome

/-- One edge per bag along the existing fan traversal. -/
def layout (n : ℕ) : Layout (Root n) (RingFan.B n) :=
  ⟨RingFan.path n n,fun b => [none,some b],fun i => i.getD 0⟩

private theorem changeBags {B X : Type} {bag : B → Set X} {e : B → B → Prop}
    {J : Set B} (t : Tables.Tree bag e J) :
    Tables.Tree (fun b => {i : Option B | i ∈ [none,some b]}) e J := by
  induction t with
  | root => exact .root _
  | @attach U i j _ old fresh link _ ih =>
    refine .attach ih old fresh link ?_
    rintro l m (_|a) u v
    · simp
    simp at u v
    exact (fresh (by rwa [← v,u])).elim

/-- Restrict a certified path to edge bags. Each non-hub variable
occurs once, so no further running-intersection hypothesis is needed. -/
theorem narrow {A : Type} (p : Problem (Root n) A) (e : p.active = star) :
    Bags.Valid p (layout n) 1 := by
  let q : Problem (RingFan.V n) Unit := ⟨fun _ => [],RingFan.adjacent,
    fun _ _ _ _ => true,fun _ _ => 0⟩
  have v := RingFan.valid q rfl
  refine ⟨v.unique,v.all,?_,?_,?_,changeBags v.running,fun _ => by simp [layout]⟩
  · rintro (_|i) <;> simp [layout]
  · simp [layout]
  · rintro (_|i) (_|j) h <;> simp [e,star] at h
    exact ⟨j,by simp [layout],by simp [layout]⟩

/-- A single legal letter leads to the stop, where it is rejected. -/
def base (n : ℕ) : ChargedRunner (Option (Root n)) Unit (Option (Root n)) ℕ where
  see := id
  step x _ := x.map fun _ => (1,none)

/-- Complete colour memory at roots and stop. -/
abbrev State (n : ℕ) := Option (Root n) × Bool

/-- One charged implementation carrying its colour to the terminal. -/
def lift (n : ℕ) : ChargedRunner (State n) Unit (Option (Root n)) ℕ where
  see := Prod.fst
  step x _ := x.1.map fun _ => (1,(none,x.2))

/-- Two starts at each root, with an explicitly enumerated lookup table. -/
def market (n : ℕ) : Market (Root n) (State n) (Option (Root n)) :=
  ⟨Prod.fst,fun _ => true,some,fun i => [(some i,false),(some i,true)],
    none :: (List.finRange (n+1)).map some |>.flatMap (fun i =>
      [(some i,false),(some i,true)]) |>.append [(none,false),(none,true)],
    fun t => t.getD none,fun x => x.2.toNat⟩

/-- Hub first, then leaves in numerical order. -/
def ids (n : ℕ) : List (Root n) := none :: (List.finRange (n+1)).map some

/-- Projection and owner certificates for complete testing. -/
theorem safe (n : ℕ) : Safe (lift n) (base n) (market n) (ids n) (fun _ _ => true) := by
  refine ⟨⟨fun _ => rfl,by rintro ⟨_|_,_⟩ _ <;> rfl⟩,?_,?_,?_,fun _ _ _ _ _ => .inr rfl⟩
  · rintro ⟨_|i,b⟩
    · cases b <;> simp [market]
    cases i <;> cases b <;> simp [market]
  · rintro (_|i) <;> simp [ids]
  · rintro (_|i)
    · exact ⟨[()],1,rfl⟩
    exact self _

/-- Each root reaches only itself and the common stop. -/
theorem endpoints (i : Root n) (t : Option (Root n)) (m : t ∈ (base n).orbit (some i)) :
    t = none ∨ t = some i := by
  obtain ⟨w,c,h⟩ := m
  rcases w with _|⟨a,_|⟨b,w⟩⟩ <;> simp [follow,base] at h <;> simp [← h.2]

/-- The star connects the stop fibre. All other fibres are singletons. -/
theorem sparse (n : ℕ) : Sparse (lift n) (base n) (market n) (ids n) star := by
  refine ⟨safe n,?_⟩
  intro t c h i j u v
  cases t with
  | none =>
    have k (x : Root n) : c none = c x := by
      cases x with
      | none => rfl
      | some b => exact h _ _ rfl ⟨[()],1,rfl⟩ ⟨[()],1,rfl⟩
    exact (k i).symm.trans (k j)
  | some t =>
    have a := endpoints i _ u
    have b := endpoints j _ v
    simp at a b
    rw [← a,← b]

/-- Both constant colours define genuine permitted sections. -/
theorem constant (n : ℕ) (b : Bool) :
    Allowed (lift n) (base n) (market n) (fun t => (t,b)) := by
  refine ⟨⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩,?_⟩
  · rintro (_|i) _ <;> rfl
  · intro i; cases b <;> simp [market]

/-- The implemented cache with either interaction graph. -/
def instanceFor (n : ℕ) (e : Root n → Root n → Bool) :=
  problem (lift n) (market n) (ids n) e

/-- Filtering keeps exactly the two listed pins at every root. -/
theorem two (e : Root n → Root n → Bool) (i : Root n) :
    ((instanceFor n e).domain i).length = 2 := by
  let P := lift n
  let M := market n
  have keep (b : Bool) : prepare P M (some i,b) ∈ localRows P M i := by
    rw [local_iff P M (safe n).full]
    have g := constant n b
    have k (z) (m : z ∈ P.orbit (some i,b)) : (z.1,b) = z :=
      g.1.forced (x := (some i,b)) rfl m
    refine ⟨rfl,g.2 i,rfl,fun _ _ => rfl,?_⟩
    intro u m v l h
    change u.1 = v.1 at h
    exact (k u m).symm.trans ((congrArg (fun t => (t,b)) h).trans (k v l))
  change (fetch (bank P M (ids n)) i).length = 2
  rw [fetch_bank P M _ _ ((safe n).listed i)]
  have f (b : Bool) := (List.mem_filter.mp (keep b)).2
  unfold localRows
  rw [show M.candidates i = [(some i,false),(some i,true)] from rfl]
  simp only [List.map_cons,List.map_nil,List.filter_cons,f,List.filter_nil]
  rfl

/-- Every dense certificate forces a full product on the traversal. -/
theorem mandatory {B : Type} [DecidableEq B] {e : Root n → Root n → Bool}
    (a : Safe (lift n) (base n) (market n) (ids n) e)
    {l : Layout (Root n) B} {w : ℕ} (v : Bags.Valid (instanceFor n e) l w) :
    n+2 ≤ w+1 ∧ ∃ b ∈ nodes l.shape,
      (tuples (instanceFor n e) (l.bag b)).length = 2^(n+2) := by
  have h (i j : Root n) (d : i ≠ j) : (instanceFor n e).active i j = true :=
    (a.overlap i j none ⟨[()],1,rfl⟩ ⟨[()],1,rfl⟩).resolve_left d
  simpa [Root,RingFan.B] using dense v h (two e)

/-- In contrast, all raw products and adjacent scans on the sparse
layout have linear upper bounds, before any benefit from filtering. -/
theorem separation (n : ℕ) :
    generatedCount (instanceFor n star) (layout n) (layout n).shape ≤ (n+1)*4 ∧
    (run (input (instanceFor n star) (layout n)) (layout n).shape).2 ≤ n*16 := by
  have v := narrow (instanceFor n star) rfl
  have h (i) := (two (n := n) star i).le
  have a := all_products v h (RingFan.path n n)
  have b := scans v h (RingFan.path n n)
  rw [RingFan.length] at a b
  exact ⟨a,b.1.trans b.2⟩

/-- The same solver returns equal optional minima on any certified
dense layout and the sparse path. -/
theorem equivalent {B : Type} [DecidableEq B] {e : Root n → Root n → Bool}
    (a : Safe (lift n) (base n) (market n) (ids n) e)
    {l : Layout (Root n) B} {w : ℕ} (v : Bags.Valid (instanceFor n e) l w) :
    (buy (lift n) (market n) (ids n) e l).map Prod.snd =
      (buy (lift n) (market n) (ids n) star (layout n)).map Prod.snd :=
  a.sparse.samePrice v (market n).owner star (sparse n) (narrow (instanceFor n star) rfl)

private theorem distinctIds (n : ℕ) : (ids n).Nodup := by
  apply List.nodup_cons.mpr
  exact ⟨by simp,(List.nodup_finRange _).map (Option.some_injective _)⟩

private theorem filtered (xs : List (Root n)) (t : Option (Root n)) :
    fibre (xs.map fun j => (j,(base n).reach (some j))) t =
      xs.filter (fun j => decide (t ∈ (base n).reach (some j))) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    unfold fibre at *
    simp only [List.map_cons,List.filter_cons]
    split <;> simp_all

/-- Building spokes from the actual base table produces exactly the
width-one interaction predicate, independently of state order. -/
theorem built (ts : List (Option (Root n))) (full : ∀ t, t ∈ ts) (i j : Root n) :
    (probe (i,j) ((base n).construct some (market n).owner (ids n) ts).1).1 = star i j := by
  let : BEq (Root n) := instBEqOfDecidableEq
  apply Bool.eq_iff_iff.mpr
  rw [(probe_spec _ _).1,construct,counted_eq,List.mem_flatMap]
  constructor
  · rintro ⟨t,_,h⟩
    rw [spokes,List.mem_map] at h
    obtain ⟨a,m,k⟩ := h
    cases k
    rw [filtered] at m
    obtain ⟨ne,u⟩ := ((distinctIds n).filter _).mem_erase_iff.mp m
    have p := (List.mem_filter.mp u).2
    rw [decide_eq_true_eq,reach_iff] at p
    rcases endpoints j t p with rfl|rfl
    · cases j
      · exact (ne rfl).elim
      rfl
    exact (ne rfl).elim
  · intro h
    cases i <;> cases j <;> simp [star] at h
    rename_i b
    refine ⟨none,full _,List.mem_map.mpr ⟨some b,?_,rfl⟩⟩
    rw [List.mem_erase_of_ne (by simp [market])]
    exact ((base n).fibre_mem some (ids n) (safe n).listed none _).mpr ⟨[()],1,rfl⟩

/-- Cache preparation is the same on dense and sparse graphs. -/
theorem prep (n : ℕ) :
    (measuredBank (lift n) (market n) (ids n)).2 = 2*(n+2) := by
  rw [bank_calls]
  have h (xs : List (Root n)) : (xs.flatMap (market n).candidates).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 2 + _ = _
      omega
  change starts (market n) (ids n) = _
  rw [starts,h]
  simp [ids]

end Incidence.Stop
