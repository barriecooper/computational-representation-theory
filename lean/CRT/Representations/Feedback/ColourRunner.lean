module

public import CRT.Representations.Feedback.MultiRoot
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option

/-!
# Retained states and hypergraph transversals

A root for each row can use any colour in that row. Its only step
goes to the terminal of that colour. All terminals have the same
observations and no outgoing steps. Use `within` for the two-way
budget transfer and `common` for coherent reconstruction.
-/

@[expose] public section
noncomputable section
namespace Incidence.ColourRunner
open ChargedRunner Finset
open scoped Classical
variable {I A : Type} (S : I → Finset A)

/-- The ambient carrier includes even colours occurring in no row. -/
abbrev State := (Σ i, ↥(S i)) ⊕ A

/-- Observe the row at a root and a common stop symbol at every terminal. -/
def project : State S → Option I
  | .inl p => some p.1
  | .inr _ => none

/-- Base machine with one unit-price letter at each visible root. -/
def base (I : Type) : ChargedRunner (Option I) Unit (Option I) ℕ where
  see := id
  step y _ := y.map fun _ => (1,none)

/-- The fixed implementation remembers which colour was chosen. -/
def concrete : ChargedRunner (State S) Unit (Option I) ℕ where
  see := project S
  step x _ := match x with
    | .inl p => some (1,.inr p.2.val)
    | .inr _ => none

/-- Projection reflects rejection at the terminals and preserves all root edges. -/
theorem exactMap : (concrete S).Hom (base I) (project S) :=
  ⟨fun _ => rfl,by rintro (_|_) _ <;> rfl⟩

/-- The empty test separates observations. Exact projection guarantees
every longer external test agrees within a fibre. -/
theorem residual (x y : State S) :
    (concrete S).Same (concrete S) x y ↔ project S x = project S y := by
  constructor
  · intro h
    have e := congrFun h []
    simpa [view,concrete] using e
  · intro e
    unfold Same
    rw [(exactMap S).view_eq,(exactMap S).view_eq,e]

/-- Distinct colours remain distinct states despite equal charged residuals. -/
theorem copies {a b : A} (h : a ≠ b) :
    (Sum.inr a : State S) ≠ .inr b ∧ (concrete S).Same (concrete S) (.inr a) (.inr b) :=
  ⟨fun e => h (Sum.inr.inj e),(residual S _ _).mpr rfl⟩

/-- No root is needed for the terminal when the family has a row. -/
theorem cover (I : Type) [Nonempty I] : (base I).Covers some := by
  rintro (_|i)
  · exact ⟨Classical.arbitrary I,[()],1,rfl⟩
  · exact ⟨i,self _⟩

/-- Allowed colours give a representative of each base state. -/
theorem onto [Nonempty I] (rows : ∀ i, (S i).Nonempty) : Function.Surjective (project S) := by
  rintro (_|i)
  · obtain ⟨a,_⟩ := rows (Classical.arbitrary I)
    exact ⟨.inr a,rfl⟩
  · obtain ⟨a,h⟩ := rows i
    exact ⟨.inl ⟨i,a,h⟩,rfl⟩

/-- A hit need only occur somewhere in each row. -/
def Hits (H : Finset A) := ∀ i, ∃ a ∈ S i, a ∈ H

/-- The root lift determined by a row-wise choice. -/
def start (a : ∀ i, ↥(S i)) (i : I) : State S := .inl ⟨i,a i⟩

/-- Every root contributes itself and exactly one terminal. -/
theorem endpoints (i : I) (a : ↥(S i)) (z : State S) :
    z ∈ (concrete S).orbit (.inl ⟨i,a⟩) ↔ z = .inl ⟨i,a⟩ ∨ z = .inr a.val := by
  constructor
  · rintro ⟨_|⟨u,_|⟨v,w⟩⟩,c,e⟩
    · exact Or.inl (by simpa [follow] using (congrArg (Option.map Prod.snd) e).symm)
    · exact Or.inr (by simpa [follow,concrete] using (congrArg (Option.map Prod.snd) e).symm)
    · simp [follow,concrete] at e
  · rintro (rfl|rfl)
    · exact self _
    · exact ⟨[()],1,rfl⟩

/-- Coherence on two pinned regions tests the actual terminal choices. -/
theorem agree (i j : I) (a : ↥(S i)) (b : ↥(S j)) :
    (concrete S).CompatibleStarts (project S) (.inl ⟨i,a⟩) (.inl ⟨j,b⟩) ↔
      a.val = b.val := by
  constructor
  · intro h
    exact Sum.inr.inj (h _ ((endpoints S i a _).mpr (.inr rfl))
      _ ((endpoints S j b _).mpr (.inr rfl)) rfl)
  · intro e u hu v hv
    rcases (endpoints S i a u).mp hu with rfl|rfl <;>
      rcases (endpoints S j b v).mp hv with rfl|rfl <;> simp [project,e]
    rintro rfl
    exact ⟨rfl,heq_of_eq (Subtype.ext e)⟩

private theorem lift_form (i : I) (x : State S) (h : project S x = some i) :
    ∃ a : ↥(S i), x = .inl ⟨i,a⟩ := by
  rcases x with ⟨j,a⟩|b
  · obtain rfl : j = i := Option.some.inj h
    exact ⟨a,rfl⟩
  · cases h

variable [Fintype I] [Fintype A]

/-- Disjoint counting of required roots and distinct colours actually used. -/
theorem count (a : ∀ i, ↥(S i)) :
    ((concrete S).bundle (start S a)).card =
      Fintype.card I + (univ.image fun i => (a i).val).card := by
  let p := fun i => (⟨i,a i⟩ : Σ i, ↥(S i))
  have e : (concrete S).bundle (start S a) =
      (univ.image p).disjSum (univ.image fun i => (a i).val) := by
    ext z
    rw [mem_bundle]
    cases z <;> simp [start,endpoints,p,eq_comm]
  rw [e,card_disjSum,card_image_of_injective _ (show Function.Injective p from
    fun _ _ d => congrArg Sigma.fst d),card_univ]

variable [Nonempty I]

/-- Retention within the root count plus k is equivalent to a hitting
set of size at most k. Even a redundant retained set supplies a witness. -/
theorem within (k : ℕ) :
    (∃ U, (concrete S).Retains (project S) (fun _ => True) U ∧
      U.card ≤ Fintype.card I + k) ↔ ∃ H, Hits S H ∧ H.card ≤ k := by
  constructor
  · rintro ⟨U,g,b⟩
    obtain ⟨x,p,sub⟩ := g.extract some
    choose a ha using fun i => lift_form S i (x i) (p i).1
    have e : x = start S a := funext ha
    rw [e] at sub
    have d := (card_le_card sub).trans b
    rw [count] at d
    exact ⟨univ.image fun i => (a i).val,fun i => ⟨_,(a i).property,
      mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩,Nat.le_of_add_le_add_left d⟩
  · rintro ⟨H,g,b⟩
    choose a ha d using g
    let v := fun i => (⟨a i,ha i⟩ : ↥(S i))
    have p : (concrete S).Picks (project S) (fun _ => True) some (start S v) :=
      fun _ => ⟨rfl,fun _ _ => trivial⟩
    refine ⟨_,p.retains (exactMap S) (cover I),?_⟩
    rw [count]
    apply Nat.add_le_add_left
    refine (card_le_card ?_).trans b
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact d i

omit [Nonempty I] [Fintype I] in
/-- The whole ambient palette hits every nonempty row. -/
theorem possible (rows : ∀ i, (S i).Nonempty) :
    ∃ k : ℕ, ∃ H, Hits S H ∧ H.card ≤ k := by
  refine ⟨_,univ,?_,le_rfl⟩
  intro i
  obtain ⟨a,h⟩ := rows i
  exact ⟨a,h,mem_univ _⟩

/-- Minimum hitting-set size for nonempty rows, computed classically. -/
def transversal (rows : ∀ i, (S i).Nonempty) := Nat.find (possible S rows)

omit [Nonempty I] [Fintype I] in
/-- A small transversal exists precisely at and above the optimum. -/
theorem hits_iff (rows : ∀ i, (S i).Nonempty) (k : ℕ) :
    (∃ H, Hits S H ∧ H.card ≤ k) ↔ transversal S rows ≤ k := by
  refine ⟨fun e => Nat.find_min' (possible S rows) e,fun h => ?_⟩
  obtain ⟨H,g,d⟩ := Nat.find_spec (possible S rows)
  exact ⟨H,g,d.trans h⟩

/-- Exact attained state count for the fixed runner. Each root costs one
state and each distinct terminal used costs one further state. -/
theorem optimum (rows : ∀ i, (S i).Nonempty) :
    (concrete S).Minimum (project S) (fun _ => True)
      (Fintype.card I + transversal S rows) := by
  have lo (U) (g : (concrete S).Retains (project S) (fun _ => True) U) :
      Fintype.card I + transversal S rows ≤ U.card := by
    have d := g.lower
    rw [Fintype.card_option] at d
    have b := (hits_iff S rows (U.card - Fintype.card I)).mp
      ((within S _).mp ⟨U,g,by omega⟩)
    omega
  obtain ⟨U,g,b⟩ := (within S _).mpr ((hits_iff S rows _).mpr le_rfl)
  exact ⟨⟨U,g,b.antisymm (lo U g)⟩,lo⟩

/-- The shared base terminal must have one colour acceptable to every
row. This is exactly the lower bound of one state per residual. -/
theorem common :
    (∃ s, (concrete S).Section (base I) (project S) (fun _ => True) s) ↔
      ∃ a, ∀ i, a ∈ S i := by
  rw [← exactSize (exactMap S),Fintype.card_option]
  constructor
  · rintro ⟨⟨U,g,e⟩,_⟩
    obtain ⟨H,d,b⟩ := (within S 1).mp ⟨U,g,e.le⟩
    obtain ⟨a,_,ha⟩ := d (Classical.arbitrary I)
    refine ⟨a,fun i => ?_⟩
    obtain ⟨z,hz,m⟩ := d i
    exact (card_le_one.mp b z m a ha) ▸ hz
  · rintro ⟨a,h⟩
    obtain ⟨U,g,b⟩ := (within S 1).mpr ⟨{a},fun i => ⟨a,h i,by simp⟩,by simp⟩
    have lo (V) (d : (concrete S).Retains (project S) (fun _ => True) V) :
        Fintype.card I + 1 ≤ V.card := by simpa using d.lower
    exact ⟨⟨U,g,b.antisymm (lo U g)⟩,lo⟩

end Incidence.ColourRunner
