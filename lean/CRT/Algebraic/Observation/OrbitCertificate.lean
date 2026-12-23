module

public import CRT.Algebraic.Observation.PlaneBudget

/-!
# Small certificates for constrained recovery

Keep labels, including duplicates, and rotate only repeated-coordinate
representatives. Every successful design contains a successful pair or
three nonzero distinct scales. Hereditary feasibility and monotone cost
then reduce the global comparison to those candidates.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three.Design
open Finset
variable {I : Type} (v : I → Plane)

/-- Canonicalise the representative, without changing the offer label. -/
def Reduced := ∀ i, D (v i) = 0 → v i = ![v i 0,v i 0]

/-- Full recovery of the six marked coefficients. -/
def Recovers (s : Finset I) := Function.Injective (observe (fun i : s => v i.val))

/-- Extra observations cannot spoil recovery. -/
theorem extend {s t : Finset I} (h : s ⊆ t) (a : Recovers v s) : Recovers v t := by
  unfold Recovers at *
  rw [injective_iff_map_eq_zero] at *
  intro u e
  apply a
  rw [vanish] at *
  exact fun i => e ⟨_,h i.property⟩

variable [DecidableEq I]

/-- Two types of candidates, tested without assembling the batch matrix. -/
def Ticket (s : Finset I) :=
  (∃ i j, s = {i,j} ∧ D (v i) ≠ 0 ∧ v j ≠ 0 ∧ Q (v j) ≠ Q (v i)) ∨
  (∃ i j k, s = {i,j,k} ∧ (∀ x ∈ s, v x = ![v x 0,v x 0]) ∧
    v i 0 ≠ 0 ∧ v j 0 ≠ 0 ∧ v k 0 ≠ 0 ∧
    v i 0 ≠ v j 0 ∧ v i 0 ≠ v k 0 ∧ v j 0 ≠ v k 0)

/-- Each ticket is sufficient for the actual readout differential. -/
theorem sound {s : Finset I} (a : Ticket v s) : Recovers v s := by
  unfold Recovers
  rcases a with ⟨i,j,rfl,d,n,q⟩|⟨i,j,k,rfl,h,x,y,z,b,c,e⟩
  · exact (select _ ⟨i,by simp⟩ d).mpr ⟨⟨j,by simp⟩,n,q⟩
  let f := fun l : ↥({i,j,k} : Finset I) => v l.val 0
  have eq : (fun l : ↥({i,j,k} : Finset I) => v l.val) =
      fun l => ![f l,f l] := funext fun l => h _ l.property
  rw [eq]
  exact interpolate f ⟨i,by simp⟩ ⟨j,by simp⟩ ⟨k,by simp⟩ x y z b c e

/-- Every successful subpool has a pair or triple certificate. The
origin and repeated scales are allowed throughout. -/
theorem certificate (red : Reduced v) (s : Finset I) :
    Recovers v s ↔ ∃ t ⊆ s, Ticket v t := by
  refine ⟨?_,fun ⟨_,h,a⟩ => extend v h (sound v a)⟩
  intro a
  by_cases e : ∃ i : s, D (v i.val) ≠ 0
  · obtain ⟨i,d⟩ := e
    obtain ⟨j,n,q⟩ := (select (fun l : s => v l.val) i d).mp a
    exact ⟨{i.val,j.val},by simp [Finset.insert_subset_iff,i.property,j.property],.inl ⟨_,_,rfl,d,n,q⟩⟩
  push Not at e
  let f := fun i : s => v i.val 0
  have eq : (fun i : s => v i.val) = fun i => ![f i,f i] :=
    funext fun i => red _ (e i)
  unfold Recovers at a
  rw [eq] at a
  have nextScale (x y : ℂ) : ∃ i, f i ≠ 0 ∧ f i ≠ x ∧ f i ≠ y := by
    by_contra! h
    exact two_scales f x y (by intro i; specialize h i; tauto) a
  obtain ⟨i,x,_,_⟩ := nextScale 0 0
  obtain ⟨j,y,b,_⟩ := nextScale (f i) 0
  obtain ⟨k,z,c,d⟩ := nextScale (f i) (f j)
  have sub : ({i.val,j.val,k.val} : Finset I) ⊆ s := by
    simp [Finset.insert_subset_iff,i.property,j.property,k.property]
  exact ⟨_,sub,.inr ⟨_,_,_,rfl,fun l m => red l (e ⟨l,sub m⟩),x,y,z,b.symm,c.symm,d.symm⟩⟩

/-- Exact decision at every inclusive budget. Minimising over tickets
therefore preserves infeasibility and the minimum value, allowing ties. -/
theorem affordable (red : Reduced v) (ok : Finset I → Prop) (cost : Finset I → ℕ)
    (down : ∀ ⦃s t⦄, s ⊆ t → ok t → ok s)
    (cheap : ∀ ⦃s t⦄, s ⊆ t → cost s ≤ cost t) (pool : Finset I) (n : ℕ) :
    (∃ s ⊆ pool, ok s ∧ Recovers v s ∧ cost s ≤ n) ↔
      ∃ s ⊆ pool, ok s ∧ Ticket v s ∧ cost s ≤ n := by
  constructor
  · rintro ⟨s,m,h,a,b⟩
    obtain ⟨t,e,k⟩ := (certificate v red s).mp a
    exact ⟨t,e.trans m,down e h,k,(cheap e).trans b⟩
  rintro ⟨s,m,h,a,b⟩
  exact ⟨s,m,h,sound v a,b⟩

omit [DecidableEq I] in
/-- A permission or calibration key used by several batches is paid once. -/
theorem union_price {R : Type} [DecidableEq R] (need : I → Finset R)
    {s t : Finset I} (h : s ⊆ t) :
    (s.biUnion need).card ≤ (t.biUnion need).card := by
  apply card_le_card
  intro r m
  obtain ⟨i,e,a⟩ := mem_biUnion.mp m
  exact mem_biUnion.mpr ⟨i,h e,a⟩

end Incidence.Three.Design
