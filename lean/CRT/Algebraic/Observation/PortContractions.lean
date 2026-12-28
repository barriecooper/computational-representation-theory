module

public import CRT.Algebraic.Observation.ActiveSpectrum
public import CRT.Algebraic.Observation.AllMoments
public import CRT.Algebraic.Observation.KernelReturn

/-!
# Metric control for rectangular port changes

An isometric column embedding, its transpose and their adjoints all
contract. Bound the whole singular profile after moving both ports,
then compare programs at the original product count.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Kernel
open Matrix Module ProjectiveProductPrograms
open scoped InnerProductSpace
variable {m n u v k : ℕ} {q : ℝ}

/-- Both maps used in the polar congruence are Euclidean contractions. -/
def Short (U : Rect m n) :=
  (∀ x, ‖U.toEuclideanLin x‖ ≤ ‖x‖) ∧
    (∀ y, ‖U.transpose.toEuclideanLin y‖ ≤ ‖y‖)

private theorem pair {U : Rect m n} (a : Uᴴ * U = 1) :
    (∀ x, ‖U.toEuclideanLin x‖ ≤ ‖x‖) ∧ (∀ y, ‖Uᴴ.toEuclideanLin y‖ ≤ ‖y‖) := by
  let F := U.toEuclideanLin
  have e : F.adjoint.comp F = LinearMap.id := by
    unfold F
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    exact (toLpLin_mul_same 2 Uᴴ U).symm.trans (by rw [a,toLpLin_one])
  have f (x) : ‖F x‖ = ‖x‖ := by
    have t : ⟪F x,F x⟫_ℂ = ⟪x,x⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right,← LinearMap.comp_apply,e,LinearMap.id_apply]
    simpa using congrArg norm t
  refine ⟨fun x => (f x).le,fun y => ?_⟩
  rw [toEuclideanLin_conjTranspose_eq_adjoint]
  change ‖F.adjoint y‖ ≤ ‖y‖
  by_cases z : F.adjoint y = 0
  · rw [z,norm_zero]; positivity
  have t := norm_inner_le_norm (𝕜 := ℂ) (F (F.adjoint y)) y
  rw [← LinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K,norm_pow,
    RCLike.norm_ofReal,abs_norm,f] at t
  exact le_of_mul_le_mul_left (by nlinarith) (norm_pos_iff.mpr z)

/-- An orthonormal column map contracts in all orientations required
for compression and re-embedding. -/
theorem shortFrame {U : Rect m n} (a : Uᴴ * U = 1) : Short U ∧ Short Uᴴ := by
  have b : (Uᴴᵀ)ᴴ * Uᴴᵀ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose,conjTranspose_conjTranspose,
      ← transpose_mul,a,transpose_one]
  obtain ⟨l,r⟩ := pair b
  rw [conjTranspose_transpose_eq_transpose_conjTranspose,conjTranspose_conjTranspose] at r
  exact ⟨⟨(pair a).1,r⟩,⟨(pair a).2,l⟩⟩

/-- A transpose interchanges the two contraction requirements. -/
theorem Short.transposed {U : Rect m n} (a : Short U) : Short U.transpose :=
  ⟨a.2,by rw [transpose_transpose]; exact a.1⟩

private theorem pad (A : Sq n) (hq : 0 < q) (t : ℕ) (a : n ≤ t) :
    moment q A = ∑ i ∈ Finset.range t, ((portMap A).singularValues i ^ 2)^q := by
  rw [moment,Fin.sum_univ_eq_sum_range (fun i => ((portMap A).singularValues i ^ 2)^q)]
  apply Finset.sum_subset (Finset.range_mono a)
  intro i _ hi
  rw [(portMap A).singularValues_of_finrank_le (by simpa [Port] using
      (not_lt.mp (mt Finset.mem_range.mpr hi))),zero_pow (by decide : 2 ≠ 0),
    Real.zero_rpow hq.ne']

/-- Congruence by a short port map cannot raise any positive moment. -/
theorem Short.moment_le {U : Rect m n} (a : Short U) (A : Sq m) (hq : 0 < q) :
    moment q (U.transpose * A * U) ≤ moment q A := by
  have b (x) : ‖portMap (U.transpose * A * U) x‖ ≤ ‖portMap A (U.toEuclideanLin x)‖ := by
    change ‖toLpLin 2 2 (U.transpose * A * U) x‖ ≤ _
    rw [toLpLin_mul_same,toLpLin_mul_same]
    exact a.2 (portMap A (U.toEuclideanLin x))
  rw [pad _ hq (m+n) (by omega),pad A hq (m+n) (by omega)]
  apply Finset.sum_le_sum
  intro i _
  exact Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀
    ((portMap _).singularValues_nonneg _) (contractSingular (portMap A)
      (portMap (U.transpose * A * U)) U.toEuclideanLin a.1 b i) _) hq.le

/-- Exact set of powered joint costs of rectangular programs. -/
def prices (B : Rect m n) (k : ℕ) (q : ℝ) : Set ℝ :=
  {w | ∃ (p : TupleProgram (m+n) k Unit) (A : Sq m) (D : Sq n),
    table m n p = fromBlocks A B B.transpose D ∧ w = moment q A * moment q D}

/-- Transfer any witness across two specified contractions. -/
theorem cheaper {B : Rect m n} {X : Rect m u} {Y : Rect n v} {w : ℝ}
    (x : Short X) (y : Short Y) (hq : 0 < q) (a : w ∈ prices B k q) :
    ∃ z ∈ prices (X.transpose * B * Y) k q, z ≤ w := by
  obtain ⟨p,A,D,e,rfl⟩ := a
  obtain ⟨r,g⟩ := portTransport e X Y
  exact ⟨_,⟨r,_,_,g,rfl⟩,mul_le_mul (x.moment_le A hq) (y.moment_le D hq)
    (by unfold moment; positivity) (by unfold moment; positivity)⟩

end Incidence.Pure.Kernel
