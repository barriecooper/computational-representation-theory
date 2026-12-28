module

public import CRT.Algebraic.Observation.RadialObserver

/-!
# Pricing incomplete scalar quadratic data

Specify values on axes and selected pair sums. The minimum possible
rank of a symmetric completion controls the price, with two ranks per
complex product. No unobserved entry is forced to vanish.
-/

@[expose] public section
noncomputable section
namespace Incidence.Radial
open MvPolynomial MELMultivariateFiltration ProductWitnessTangent ProjectiveProductPrograms
variable {I : Type} {n k : ℕ}

/-- A single scalar trace with no restriction on the program away
from the promised lines. -/
def Scalar (v : I → Fin n → ℂ) (y : I → ℂ) (k : ℕ) :=
  Buys v (fun _ : Fin 1 => y) k

/-- Scalar completion needs just one rank bound. -/
theorem scalar (v : I → Fin n → ℂ) (y : I → ℂ) :
    Scalar v y k ↔ ∃ p : Polynomials n, p.IsHomogeneous 2 ∧
      (∀ j, eval (v j) p = y j) ∧ (polarization p).rank ≤ 2*k := by
  rw [Scalar,realize]
  constructor
  · rintro ⟨F,h,e,b⟩
    refine ⟨F 0,h 0,e 0,?_⟩
    have a := b.rank_le (h 0) (Submodule.subset_span (Set.mem_range_self 0))
    rwa [quadraticPolarization,homogeneousComponent_eq_self (h 0)] at a
  · rintro ⟨p,h,e,b⟩
    have a : (quadraticPolarization p).rank ≤ 2*k := by
      rwa [quadraticPolarization,homogeneousComponent_eq_self h]
    obtain ⟨q,hq⟩ := (quadratic_exact_iff_rank h.totalDegree_le).mpr a
    refine ⟨fun _ => p,fun _ => h,fun _ => e,?_⟩
    have w : ∃ w : TupleProgram n k (Fin 1), w.output = fun _ => p :=
      ⟨⟨q.program,fun _ => q.readout ()⟩,funext fun _ => hq⟩
    have r := (quadratic_tuple_iff_shared_budget _ (fun _ => h.totalDegree_le)).mp w
    simpa only [homogeneousComponent_eq_self h] using r

/-- Every polar matrix defines a homogeneous quadratic polynomial. -/
theorem matrixHom (M : Matrix (Fin n) (Fin n) ℂ) :
    (matrixQuadratic M).IsHomogeneous 2 := by
  change (∑ i, ∑ j, (M i j / 2) • ((X i : Polynomials n) * X j)).IsHomogeneous 2
  refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => ?_
  rw [smul_eq_C_mul]
  exact ((isHomogeneous_X ℂ i).mul (isHomogeneous_X ℂ j)).C_mul _

private theorem single (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    eval (Pi.single i 1) (matrixQuadratic M) = M i i / 2 := by
  simp [matrixQuadratic,Pi.single_apply]

private theorem pair (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    eval (Pi.single i 1 + Pi.single j 1) (matrixQuadratic M) =
      M i i / 2 + M i j / 2 + M j i / 2 + M j j / 2 := by
  simp [matrixQuadratic,Pi.single_apply,mul_add,Finset.sum_add_distrib]
  ring

/-- A symmetric completion is in the polar convention, twice the
coefficient matrix of the quadratic form. -/
theorem polar_matrix (M : Matrix (Fin n) (Fin n) ℂ) (h : M.IsSymm) :
    polarization (matrixQuadratic M) = M := by
  ext i j
  change eval _ (matrixQuadratic M) - eval _ (matrixQuadratic M) -
    eval _ (matrixQuadratic M) + eval _ (matrixQuadratic M) = _
  have zero : eval 0 (matrixQuadratic M) = 0 := by simp [matrixQuadratic]
  rw [pair,single,single,zero,h.apply i j]
  ring

/-- Scalar price as a symmetric rank feasibility problem for arbitrary
directional tests. -/
theorem matrixTest (v : I → Fin n → ℂ) (y : I → ℂ) :
    Scalar v y k ↔ ∃ M : Matrix (Fin n) (Fin n) ℂ, M.IsSymm ∧
      (∀ j, eval (v j) (matrixQuadratic M) = y j) ∧ M.rank ≤ 2*k := by
  rw [scalar]
  constructor
  · rintro ⟨p,h,e,r⟩
    exact ⟨_,polarization_isSymm p,by rwa [matrixQuadratic_polarization h],r⟩
  · rintro ⟨M,h,e,r⟩
    exact ⟨_,matrixHom M,e,by rwa [polar_matrix M h]⟩

/-- Edges may be listed in either orientation. All axes are included. -/
abbrev Tests (E : Fin n → Fin n → Prop) :=
  Fin n ⊕ {p : Fin n × Fin n // E p.1 p.2}

/-- The actual direction sent to the observer. -/
def direction (E : Fin n → Fin n → Prop) : Tests E → Fin n → ℂ :=
  Sum.elim (fun i => Pi.single i 1) (fun p => Pi.single p.val.1 1 + Pi.single p.val.2 1)

/-- Read the local quadratic determined by the diagonal and measured
entries of the polar matrix. -/
def values (E : Fin n → Fin n → Prop) (A : Matrix (Fin n) (Fin n) ℂ) : Tests E → ℂ :=
  Sum.elim (fun i => A i i / 2) (fun p =>
    A p.val.1 p.val.1 / 2 + A p.val.1 p.val.2 + A p.val.2 p.val.2 / 2)

/-- Exact matrix completion test, including conflicting orientations. -/
theorem completion (E : Fin n → Fin n → Prop) (A : Matrix (Fin n) (Fin n) ℂ) :
    Scalar (direction E) (values E A) k ↔
      ∃ M : Matrix (Fin n) (Fin n) ℂ, M.IsSymm ∧ (∀ i, M i i = A i i) ∧
        (∀ i j, E i j → M i j = A i j) ∧ M.rank ≤ 2*k := by
  rw [matrixTest]
  constructor
  · rintro ⟨M,h,e,r⟩
    have d (i) : M i i = A i i := by
      have a := e (.inl i)
      change eval (Pi.single i 1) (matrixQuadratic M) = A i i / 2 at a
      rw [single] at a
      exact (div_left_inj₀ (by norm_num : (2:ℂ) ≠ 0)).mp a
    refine ⟨M,h,d,?_,r⟩
    intro i j a
    have b := e (.inr ⟨(i,j),a⟩)
    change eval (Pi.single i 1 + Pi.single j 1) (matrixQuadratic M) =
      A i i / 2 + A i j + A j j / 2 at b
    rw [pair,d i,d j,h.apply i j] at b
    linear_combination b
  · rintro ⟨M,h,d,a,r⟩
    refine ⟨M,h,?_,r⟩
    rintro (i|⟨⟨i,j⟩,hij⟩)
    · exact (single M i).trans (by rw [d]; rfl)
    · apply (pair M i j).trans
      rw [d i,d j,h.apply i j,a i j hij]
      simp [values]
      ring

end Incidence.Radial
