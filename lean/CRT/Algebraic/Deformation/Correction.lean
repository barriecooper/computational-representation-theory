module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Common corrections for individually feasible equations

Start with `exact` for a family of linear equations, possibly with
different codomains. For two rows `difference_apply` computes the
obstruction directly in the source, without choosing a linear section.
-/

@[expose] public section
noncomputable section
namespace Incidence.Correction
open LinearMap Submodule
variable {K X : Type} [Field K] [AddCommGroup X] [Module K X]

section Family
variable {I : Type} {Y : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]
  (D : X →ₗ[K] ∀ i, Y i)

/-- One coordinate of the shared correction operator. -/
def row (i : I) : X →ₗ[K] Y i := (LinearMap.proj i).comp D

/-- Data admitting a possibly different correction in each row. -/
abbrev Feasible := ∀ i, (row D i).range

/-- The same operator with each coordinate restricted to its image. -/
def joint : X →ₗ[K] Feasible D := LinearMap.pi fun i => (row D i).rangeRestrict

/-- The discrepancy space forgets changes by one shared correction. -/
abbrev Gap := Feasible D ⧸ (joint D).range

/-- Forget the separate feasibility proofs. -/
def forget : Feasible D →ₗ[K] (∀ i, Y i) := LinearMap.pi fun i =>
  (row D i).range.subtype.comp (LinearMap.proj i)

/-- Canonical inclusion into the full cokernel. -/
def includeGap : Gap D →ₗ[K] ((∀ i, Y i) ⧸ D.range) :=
  (joint D).range.liftQ (D.range.mkQ.comp (forget D)) (by
    rintro _ ⟨x,rfl⟩
    exact (Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩)

/-- On representatives the inclusion only erases range membership. -/
theorem include_apply (z : Feasible D) :
    includeGap D ((joint D).range.mkQ z) = D.range.mkQ (forget D z) := rfl

/-- A feasible tuple has zero class precisely when all rows share a solution. -/
theorem solve (z : Feasible D) :
    (joint D).range.mkQ z = 0 ↔ ∃ x, ∀ i, D x i = (z i).val := by
  rw [mkQ_apply, Quotient.mk_eq_zero]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,fun _ => rfl⟩
  · rintro ⟨x,h⟩
    exact ⟨x,funext fun i => Subtype.ext (h i)⟩

/-- Joint equivalence of feasible representatives already holds in the
smaller quotient. -/
theorem injective : Function.Injective (includeGap D) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro z hz
  obtain ⟨z,rfl⟩ := (joint D).range.mkQ_surjective z
  rw [LinearMap.mem_ker,include_apply,mkQ_apply,Quotient.mk_eq_zero] at hz
  obtain ⟨x,h⟩ := hz
  exact (solve D z).mpr ⟨x,congrFun h⟩

/-- Pass from the joint cokernel to each individual cokernel. -/
def components : ((∀ i, Y i) ⧸ D.range) →ₗ[K] (∀ i, Y i ⧸ (row D i).range) :=
  D.range.liftQ (LinearMap.pi fun i => (row D i).range.mkQ.comp (LinearMap.proj i)) (by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    exact (Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩)

/-- The gap is exactly the part invisible to every component test.
No finite index set or finite dimension is needed. -/
theorem exact : (includeGap D).range = (components D).ker := by
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨v,rfl⟩ := (joint D).range.mkQ_surjective v
    apply LinearMap.mem_ker.mpr
    funext i
    exact (Quotient.mk_eq_zero _).mpr (v i).property
  · intro h
    obtain ⟨v,rfl⟩ := D.range.mkQ_surjective z
    have h' (i : I) : v i ∈ (row D i).range :=
      (Quotient.mk_eq_zero _).mp (congrFun (LinearMap.mem_ker.mp h) i)
    exact ⟨(joint D).range.mkQ (fun i => ⟨v i,h' i⟩),rfl⟩

/-- An empty or singleton family has no discrepancy. -/
theorem trivial_gap [Subsingleton I] (z : Gap D) : z = 0 := by
  obtain ⟨v,rfl⟩ := (joint D).range.mkQ_surjective z
  apply (solve D v).mpr
  classical
  by_cases h : Nonempty I
  · obtain ⟨i⟩ := h
    obtain ⟨x,hx⟩ := (v i).property
    exact ⟨x,fun j => by rw [Subsingleton.elim j i]; exact hx⟩
  · exact ⟨0,fun i => (h ⟨i⟩).elim⟩

end Family

section Two
variable {Y : Bool → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]
    (D : X →ₗ[K] ∀ i, Y i)

/-- Freedom to vary either of the two lifts independently. -/
def freedom := (row D false).ker ⊔ (row D true).ker

/-- Put the first equation on x and the second on zero. -/
def firstOnly : X →ₗ[K] Feasible D :=
  LinearMap.pi fun i => if i then 0 else (row D i).rangeRestrict

/-- Present the discrepancy by a single source vector. -/
def present : X →ₗ[K] Gap D := (joint D).range.mkQ.comp (firstOnly D)

/-- Subtracting the common correction y leaves just the first row of x−y. -/
theorem present_sub (v : Feasible D) {x y : X}
    (hx : D x false = (v false).val) (hy : D y true = (v true).val) :
    present D (x-y) = (joint D).range.mkQ v := by
  have e : firstOnly D (x-y) = v - joint D y := by
    funext i
    apply Subtype.ext
    cases i
    · change D (x-y) false = (v false).val - D y false
      rw [map_sub,Pi.sub_apply,hx]
    · change 0 = (v true).val - D y true
      rw [hy,sub_self]
  rw [present,LinearMap.comp_apply,e,map_sub,
    show (joint D).range.mkQ (joint D y) = 0 from (Quotient.mk_eq_zero _).mpr ⟨y,rfl⟩,sub_zero]

/-- Every feasible pair admits such a difference representative. -/
theorem onto : Function.Surjective (present D) := by
  intro z
  obtain ⟨v,rfl⟩ := (joint D).range.mkQ_surjective z
  obtain ⟨x,hx⟩ := (v false).property
  obtain ⟨y,hy⟩ := (v true).property
  exact ⟨x-y,present_sub D v hx hy⟩

/-- The two homogeneous kernels account for exactly the ambiguity. -/
theorem kernel : (present D).ker = freedom D := by
  ext x
  rw [LinearMap.mem_ker,present,LinearMap.comp_apply,solve]
  constructor
  · rintro ⟨y,h⟩
    have e : row D false y = row D false x := h false
    exact mem_sup.mpr ⟨x-y,LinearMap.mem_ker.mpr (by rw [map_sub,e,sub_self]),
      y,LinearMap.mem_ker.mpr (h true),sub_add_cancel _ _⟩
  · intro h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp h
    refine ⟨b,?_⟩
    rintro (_|_)
    · change row D false b = row D false (a+b)
      rw [map_add,LinearMap.mem_ker.mp ha,zero_add]
    · exact LinearMap.mem_ker.mp hb

/-- Canonical two-equation discrepancy in the correction space. -/
def difference : Gap D ≃ₗ[K] X ⧸ freedom D :=
  ((present D).quotKerEquivOfSurjective (onto D)).symm.trans
    (quotEquivOfEq _ _ (kernel D))

/-- Compute with any individual lifts. The class is independent of both choices. -/
theorem difference_apply (v : Feasible D) {x y : X}
    (hx : D x false = (v false).val) (hy : D y true = (v true).val) :
    difference D ((joint D).range.mkQ v) = (freedom D).mkQ (x-y) := by
  rw [← present_sub D v hx hy]
  let e := (present D).quotKerEquivOfSurjective (onto D)
  change (quotEquivOfEq _ _ (kernel D)) (e.symm (e (Submodule.Quotient.mk (x-y)))) = _
  rw [e.symm_apply_apply]
  rfl

/-- Every feasible pair glues precisely when the two kernels span. -/
theorem spanning : (∀ z : Gap D, z = 0) ↔ freedom D = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro x _
    rw [← kernel]
    exact h (present D x)
  · intro h z
    obtain ⟨x,rfl⟩ := onto D z
    exact LinearMap.mem_ker.mp (show x ∈ (present D).ker by rw [kernel,h]; trivial)

/-- Dimension of all discrepancies, regardless of which datum is prescribed. -/
theorem dimension [Module.Finite K X] :
    Module.finrank K (Gap D) + Module.finrank K (freedom D) = Module.finrank K X := by
  rw [(difference D).finrank_eq]
  exact (freedom D).finrank_quotient_add_finrank

end Two

/-- Two coordinates and their sum. -/
def triple (K : Type) [Field K] : (K × K) →ₗ[K] (Option Bool → K) :=
  LinearMap.pi fun i => match i with
    | none => LinearMap.fst K K K
    | some false => LinearMap.snd K K K
    | some true => LinearMap.fst K K K + LinearMap.snd K K K

/-- Demand zero on the coordinates and one on their sum. -/
def rhs (K : Type) [Field K] : Option Bool → K
  | some true => 1
  | _ => 0

/-- Any two rows can share a correction, but no correction solves all three. -/
theorem pairwise_fails (K : Type) [Field K] :
    (∀ i j, ∃ x, triple K x i = rhs K i ∧ triple K x j = rhs K j) ∧
    ¬ ∃ x, ∀ i, triple K x i = rhs K i := by
  constructor
  · rintro (_|(_|_)) (_|(_|_)) <;>
      first | exact ⟨(0,0),rfl,rfl⟩
            | (refine ⟨(0,1),?_,?_⟩ <;> simp [triple,rhs]; done)
            | (refine ⟨(1,0),?_,?_⟩ <;> simp [triple,rhs])
  · rintro ⟨⟨x,y⟩,h⟩
    have hx : x = 0 := h none
    have hy : y = 0 := h (some false)
    have hz : x + y = 1 := h (some true)
    simp [hx,hy] at hz

end Incidence.Correction
