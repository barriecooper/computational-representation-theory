module

public import CRT.Algebraic.Deformation.Lifting.LocalBudget

/-! Compare the corner of the joint algebra to the generated algebra in image
coordinates. The dimension test requires no global saturation. -/

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module ProductWitnessTangent ProjectiveProductPrograms Filter Topology
noncomputable section

variable {n m k t : ℕ} {X : Fin k → Sq n} {e : Sq n}

theorem Block.compress_mul (B : Block e m) (x y : Sq n) (hy : y*e=e*y) :
    B.K * (x*y) * B.J = (B.K*x*B.J) * (B.K*y*B.J) := by
  rw [Matrix.mul_assoc (B.K*x),← Matrix.mul_assoc B.J,← Matrix.mul_assoc B.J,B.jk,
    ← hy,Matrix.mul_assoc y,B.j_right,← Matrix.mul_assoc B.K,← Matrix.mul_assoc]

/-- Restriction of the generated algebra is exactly the generated
algebra of the restriction, including its local identity. -/
theorem Block.generated (B : Block e m) (hc : ∀ x ∈ joint X, x*e=e*x) (z : Sq m) :
    z ∈ joint (B.restrict X) ↔ ∃ x ∈ joint X, B.K*x*B.J=z := by
  constructor
  · intro h
    unfold joint at h
    induction h using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨X i,Algebra.subset_adjoin ⟨i,rfl⟩,rfl⟩
    | algebraMap r =>
      exact ⟨_,(joint X).algebraMap_mem r,by
        simp [Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.smul_mul,B.kj]⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨x,hx,rfl⟩ := hx
      obtain ⟨y,hy,rfl⟩ := hy
      exact ⟨_,(joint X).add_mem hx hy,by rw [Matrix.mul_add,Matrix.add_mul]⟩
    | mul _ _ _ _ hx hy =>
      obtain ⟨x,hx,rfl⟩ := hx
      obtain ⟨y,hy,rfl⟩ := hy
      exact ⟨_,(joint X).mul_mem hx hy,B.compress_mul x y (hc _ hy)⟩
  · rintro ⟨x,hx,rfl⟩
    unfold joint at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨i,rfl⟩
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,B.kj]
      exact (joint _).toSubmodule.smul_mem _ (joint _).one_mem
    | add _ _ _ _ hx hy =>
      rw [Matrix.mul_add,Matrix.add_mul]
      exact (joint _).add_mem hx hy
    | mul x y _ hy hx hy' =>
      rw [B.compress_mul x y (hc y hy)]
      exact (joint _).mul_mem hx hy'

/-- On the image of left multiplication by the idempotent the compression
is faithful. Its inverse is zero extension. -/
def cornerEquiv (a : joint X) (B : Block a.val m)
    (hc : ∀ x ∈ joint X, x*a.val=a.val*x) :
    (LinearMap.mul ℂ _ a).range ≃ₗ[ℂ] joint (B.restrict X) := by
  let f : (LinearMap.mul ℂ _ a).range →ₗ[ℂ] joint (B.restrict X) :=
    { toFun := fun x => ⟨B.K*x.val.val*B.J,(B.generated hc _).mpr ⟨_,x.val.property,rfl⟩⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change B.K*(x.val.val+y.val.val)*B.J = _ + _
        rw [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by
        intro r x
        apply Subtype.ext
        change B.K*(r • x.val.val)*B.J = r • (B.K*x.val.val*B.J)
        rw [Matrix.mul_smul,Matrix.smul_mul] }
  apply LinearEquiv.ofBijective f
  have back (x : (LinearMap.mul ℂ _ a).range) :
      B.J*(f x).val*B.K = x.val.val := by
    obtain ⟨x,y,rfl⟩ := x
    change B.J*(B.K*(a.val*y.val)*B.J)*B.K = a.val*y.val
    rw [← Matrix.mul_assoc B.K,B.k_left,← Matrix.mul_assoc B.J,← Matrix.mul_assoc,
      B.jk,Matrix.mul_assoc,B.jk,Matrix.mul_assoc,hc _ y.property,← Matrix.mul_assoc]
    have ha : a.val*a.val=a.val := by
      calc
        _ = a.val*(B.J*B.K) := congrArg (a.val * ·) B.jk.symm
        _ = _ := by rw [← Matrix.mul_assoc,B.j_right,B.jk]
    rw [ha]
  constructor
  · intro x y h
    exact Subtype.ext (Subtype.ext ((back x).symm.trans (h.symm ▸ back y)))
  · intro z
    obtain ⟨x,hx,he⟩ := (B.generated hc _).mp z.property
    refine ⟨⟨_,⟨⟨x,hx⟩,rfl⟩⟩,Subtype.ext ?_⟩
    change B.K*(a.val*x)*B.J=z.val
    rw [← Matrix.mul_assoc,B.k_left,he]

theorem chart_normalized (Y : Fin k → Sq m) (b : Fin k → ℂ) (h : mixedContraction Y b = 1) :
    chart b Y = Y := by
  funext i
  unfold chart
  rw [h,inv_one,Matrix.one_mul]
  rfl

/-- The half-rank upper bound applies to every corner, even if the
global dimension bound is strict. At saturation use border_idempotent. -/
theorem border_corner_bound (T : Tensor (t+t) (t+t) k) (b : Fin k → ℂ)
    (hb : IsUnit (mixedContraction T b).det)
    (ht : T ∈ closure (programs (t+t) k t))
    (a : joint (chart b T)) (ha : a*a=a) :
    2 * finrank ℂ (LinearMap.mul ℂ _ a).range ≤ a.val.rank := by
  have he : a.val*a.val=a.val := congrArg Subtype.val ha
  obtain ⟨s,hs,hw⟩ := restrict_budget (limit := true) hb ht a.val a.property he
  obtain ⟨B⟩ := block_exists he hs
  have hc (x) (hx : x ∈ joint (chart b T)) : x*a.val=a.val*x :=
    congrArg Subtype.val (chart_commutes (border_chart T b hb ht) ⟨x,hx⟩ a)
  have hu := B.unit _ b (chart_unit T b hb)
  have h := border_joint_bound (t := s) (B.restrict (chart b T)) b
    (by rw [hu]; simp) (hw B)
  have hh := chart_normalized _ b hu
  rw [hh] at h
  rw [(cornerEquiv a B hc).finrank_eq,hs]
  omega

end
end Incidence.BilinearTensor
