module

public import CRT.Algebraic.Observation.DualLift

/-!
# A second test from a kernel vector

`Partner` records the real geometry of the fixed ports. The involution
S exchanges the two prices. Its commutator with the response F is twice
the skew isometry L. Test the certificate on S applied to a dual lift,
not only on S applied to the original kernel.
-/

@[expose] public section
noncomputable section
namespace Incidence.Guard
open LinearMap Module
open scoped InnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {F S L P : V →ₗ[ℝ] V} {g s G H : ℝ}

/-- Identities used by the obstruction. P projects onto the expensive
space. Its kernel and range are exchanged by the port sign S. -/
structure Partner (F S L P : V →ₗ[ℝ] V) : Prop where
  /-- Self-adjointness over the real numbers. -/
  sym : ∀ x y, ⟪F x,y⟫_ℝ = ⟪x,F y⟫_ℝ
  /-- Orthogonal projection. -/
  proj : ∀ x, P (P x) = P x
  /-- Moving the projection to the other argument. -/
  adj : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ
  /-- The sign preserves lengths. -/
  sign : ∀ x, ‖S x‖ = ‖x‖
  /-- The sign is involutive. -/
  twice : ∀ x, S (S x) = x
  /-- The sign exchanges price subspaces. -/
  flip : ∀ x, P (S x) = S (x - P x)
  /-- The alternating map preserves lengths. -/
  iso : ∀ x, ‖L x‖ = ‖x‖
  /-- Skew-adjointness on the real space. -/
  skew : ∀ x y, ⟪x,L y⟫_ℝ = -⟪L x,y⟫_ℝ
  /-- The alternating map preserves the expensive subspace and its complement. -/
  commute : ∀ x, P (L x) = L (P x)
  /-- The fixed mixed block supplies this exact defect. -/
  defect : ∀ x, F (S x) = S (F x) + (2:ℝ) • L x

/-- Uncentered form of a two-form certificate. -/
def Bound (F P : V →ₗ[ℝ] V) (g s : ℝ) :=
  ∀ x, ‖P x‖^2 ≤ g*‖F x‖^2 + s*‖x‖^2

namespace Partner
variable (t : Partner F S L P)
include t

/-- The complementary projection uses exactly the remaining mass. -/
theorem split (x : V) : ‖P (S x)‖^2 = ‖x‖^2 - ‖P x‖^2 := by
  have e := t.adj x (P x)
  rw [t.proj,real_inner_self_eq_norm_sq] at e
  rw [t.flip,t.sign,norm_sub_sq_real,← e]
  ring

/-- A nonzero kernel already bounds the multiplier on both sides. -/
theorem range (z : ∃ u, F u = 0 ∧ u ≠ 0) (a : Bound F P g s) :
    0 ≤ s ∧ 1 ≤ 4*g+2*s := by
  obtain ⟨u,e,nz⟩ := z
  have h := a u
  have k := a (S u)
  rw [e,norm_zero] at h
  rw [t.split,t.defect,e,map_zero,zero_add,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    t.iso,t.sign] at k
  have v := sq_pos_of_pos (norm_pos_iff.mpr nz)
  constructor
  · apply (mul_le_mul_iff_left₀ v).mp
    linarith [sq_nonneg ‖P u‖]
  apply (mul_le_mul_iff_left₀ v).mp
  linarith

/-- Normalize by the cheap component alone. Small kernel tilt is a
consequence of the certificate, with no assumption about either port. -/
theorem tilted (z : ∃ u, F u = 0 ∧ u ≠ 0) (a : Bound F P G H) (h : H < 1) :
    ∃ p q, P p = 0 ∧ ‖p‖ = 1 ∧ F (p+q) = 0 ∧ P q = q ∧ (1-H)*‖q‖^2 ≤ H := by
  obtain ⟨u,e,nz⟩ := z
  have k := a u
  rw [e,norm_zero] at k
  let v := u - P u
  have d : ‖v‖^2 = ‖u‖^2 - ‖P u‖^2 := by
    have b := t.split u
    rwa [t.flip,t.sign] at b
  have pos : 0 < ‖v‖ := by
    have r := mul_lt_mul_of_pos_right h (sq_pos_of_pos (norm_pos_iff.mpr nz))
    nlinarith [norm_nonneg v]
  refine ⟨‖v‖⁻¹ • v,‖v‖⁻¹ • P u,?_,?_,?_,?_,?_⟩
  · simp [v,t.proj]
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ pos.ne']
  · rw [← smul_add,show v+P u = u from sub_add_cancel _ _,map_smul,e,smul_zero]
  · rw [map_smul,t.proj]
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div,div_pow,
    ← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos pos),d]
  linarith

private theorem innerSign (x y : V) : ⟪S x,S y⟫_ℝ = ⟪x,y⟫_ℝ := by
  have e := t.sign (x+y)
  rw [map_add] at e
  have v := congrArg (fun z : ℝ => z^2) e
  rw [norm_add_sq_real,norm_add_sq_real,t.sign,t.sign] at v
  linarith

/-- Lower test on the complementary projection of a lifted vector. -/
theorem lower {p : V} (hp : P p = 0) (unit : ‖p‖ = 1) (x : V) :
    ⟪L p,x⟫_ℝ - 1/4 ≤ ‖P (S x)‖^2 := by
  have e : ⟪L p,P x⟫_ℝ = 0 := by rw [← t.adj,t.commute,hp,map_zero,inner_zero_left]
  have d := sq_nonneg ‖L p - (2:ℝ) • (x-P x)‖
  rw [norm_sub_sq_real,real_inner_smul_right,inner_sub_right,e,t.iso,unit,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at d
  rw [t.flip,t.sign]
  linarith

/-- The same inner product enters the lifted response and its monitor.
Keep the error pairing with Sp until the final cancellation. -/
theorem partnerEq {p q x e : V} (unit : ‖p‖ = 1) (pq : P p = 0) (qq : P q = q)
    (ker : F (p+q) = 0) (lift : F x + e = S p) :
    2*⟪L p,x⟫_ℝ = 1 - ⟪S p,e⟫_ℝ - ⟪S q,e⟫_ℝ - 2*⟪L q,x⟫_ℝ := by
  have d := t.sym (S (p+q)) x
  have orth : ⟪q,p⟫_ℝ = 0 := by rw [← qq,t.adj,pq,inner_zero_right]
  rw [t.defect,ker,map_zero,zero_add,real_inner_smul_left,map_add L,inner_add_left,
    eq_sub_of_add_eq lift,inner_sub_right,t.innerSign,inner_add_left,orth,real_inner_self_eq_norm_sq,
    unit,map_add S,inner_add_left] at d
  linarith

/-- Response of the sign-flipped lift, before estimating the error. -/
theorem partnerSq {p x e : V} (unit : ‖p‖ = 1) (lift : F x + e = S p) :
    ‖F (S x)‖^2 = 1 + 4*‖x‖^2 + ‖e‖^2 - 4*⟪L p,x⟫_ℝ -
      2*⟪S p,e⟫_ℝ - 4*⟪S e,L x⟫_ℝ := by
  have w := t.innerSign (S p) e
  rw [t.twice] at w
  rw [t.defect,eq_sub_of_add_eq lift,map_sub,t.twice,norm_add_sq_real,norm_sub_sq_real,
    inner_sub_left,real_inner_smul_right,real_inner_smul_right,t.skew p,w,unit,
    t.sign,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),t.iso]
  ring

end Partner
end Incidence.Guard
