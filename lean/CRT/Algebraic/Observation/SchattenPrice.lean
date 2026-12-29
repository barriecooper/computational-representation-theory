module

public import CRT.Algebraic.Observation.FrameCoupling
public import CRT.Algebraic.Observation.CouplingAssembly

/-!
# Sharp Schatten prices on active diagonal data

`balancedMoment` computes the singular moments for every positive
exponent. `schattenPrice` closes both directions for 2 ≤ p ≤ 4 using
one arbitrary-degree program on the lower side and the balanced
homogeneous construction on the upper side. Set q = p / 2 throughout.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure
open Module Matrix LinearMap ProjectiveProductPrograms
open scoped InnerProductSpace
variable {n k h : ℕ} {s : Fin n → ℝ} {q : ℝ}

/-- A diagonal energy formula determines all singular moments,
including with repeated weights or null directions. -/
theorem diagonalMoment (A : Sq n) (w : Fin n → ℝ)
    (diag : ∀ x : Port n, ‖portMap A x‖^2 = ∑ i, ‖x i‖^2 * w i) (q : ℝ) :
    moment q A = ∑ i, (w i)^q := by
  let F := portMap A
  have op : F.adjoint.comp F = portMap (spectrum w) := by
    apply (ext_inner_map _ _).mp
    intro x
    have e : ⟪F x,F x⟫_ℂ = (‖portMap A x‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K _
    rw [LinearMap.comp_apply,adjoint_inner_left,e,← Complex.ofReal_pow,diag,
      Complex.ofReal_sum,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    change _ = x i * star ((spectrum w *ᵥ x.ofLp) i)
    rw [spectrum,mulVec_diagonal,star_mul,Complex.star_def,
      Complex.conj_ofReal,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.ofReal_mul]
  have hn : finrank ℂ (Port n) = n := by simp [Port]
  let H := F.isSymmetric_adjoint_comp_self
  let b := H.eigenvectorBasis hn
  let z (i : Fin n) := F.singularValues i ^ 2
  have support (i j : Fin n) (ne : b i j ≠ 0) : z i = w j := by
    have eig : F.adjoint.comp F (b i) = (z i : ℂ) • b i := by
      unfold z
      rw [F.sq_singularValues_fin hn]
      exact H.apply_eigenvectorBasis hn i
    rw [op] at eig
    have e : (spectrum w *ᵥ (b i).ofLp) j = (z i : ℂ) * b i j :=
      congrArg (fun x : Port n => x j) eig
    rw [spectrum,mulVec_diagonal] at e
    exact Complex.ofReal_injective (mul_right_cancel₀ ne e.symm)
  have rows (j : Fin n) : ∑ i, ‖b i j‖^2 = 1 := by
    simpa [EuclideanSpace.inner_single_right] using
      b.sum_sq_norm_inner_right (EuclideanSpace.single j 1)
  calc
    moment q A = ∑ i, ∑ j, ‖b i j‖^2 * (z i)^q := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul,← EuclideanSpace.norm_sq_eq,b.orthonormal.1,one_pow,one_mul]
    _ = ∑ i, ∑ j, ‖b i j‖^2 * (w j)^q := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : b i j = 0
      · simp [h]
      rw [support i j h]
    _ = _ := by rw [Finset.sum_comm]; simp only [← Finset.sum_mul,rows,one_mul]

/-- The balanced stripe has squared singular values exactly the
opposite products on the tail and zero elsewhere. -/
theorem balancedMoment (p : ∀ i, 0 < s i) (hq : 0 < q) (h : ℕ) :
    moment q (balanced h s) = pairSum h (fun i => s i ^ q) := by
  rw [diagonalMoment _ (fun i => if h ≤ i.val then s i * s (flipAt h i) else 0)]
  · apply Finset.sum_congr rfl
    intro i _
    split
    · exact Real.mul_rpow (p i).le (p _).le
    · exact Real.zero_rpow hq.ne'
  · intro x
    rw [EuclideanSpace.norm_sq_eq]
    exact balancedEnergy p h x.ofLp

/-- Achievable products of p-th powers, counting every multiplication
in one shared bank and allowing higher-degree terms. -/
def costs (s : Fin n → ℝ) (k : ℕ) (q : ℝ) : Set ℝ :=
  {v | ∃ (P : TupleProgram (n+n) k Unit) (A D : Sq n),
    polar n P = block A (spectrum s) D ∧ v = moment q A * moment q D}

/-- Independent of the lower-bound argument, every positive moment
target from reverse pairing is achievable by an actual program. -/
theorem attainMoment (p : ∀ i, 0 < s i) (hq : 0 < q) (hn : h ≤ n) (eq : n+h = 2*k) :
    pairSum h (fun i => s i ^ q)^2 ∈ costs s k q := by
  obtain ⟨P,e,_⟩ := (bank _ _ _).mp (balancedFits p hn eq)
  exact ⟨P,_,_,e,by rw [balancedMoment p hq,sq]⟩

/-- All-program minimum in powered units, p = 2q. At q = 1 this
certifies the squared Frobenius product for any intermediate budget. -/
theorem schattenPrice (p : ∀ i, 0 < s i) (m : Antitone s) (lo : 1 ≤ q) (hi : q ≤ 2)
    (hn : h ≤ n) (eq : n+h = 2*k) :
    IsLeast (costs s k q) (pairSum h (fun i => s i ^ q)^2) := by
  refine ⟨attainMoment p (by linarith) hn eq,?_⟩
  rintro v ⟨P,A,D,e,rfl⟩
  exact momentLower p m lo hi hn eq (ofProgram e)

end Incidence.Pure
