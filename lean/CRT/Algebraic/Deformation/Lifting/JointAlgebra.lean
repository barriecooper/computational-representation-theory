module

public import CRT.Algebraic.Deformation.Lifting.ExactPencil
public import CRT.Algebraic.Deformation.Lifting.PlaneCollision

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module ProductWitnessTangent ProjectiveProductPrograms Filter Topology
noncomputable section

variable {n k t d : ℕ}

def chart (b : Fin k → ℂ) (T : Tensor n n k) (i : Fin k) : Sq n :=
  (mixedContraction T b)⁻¹ * slice T i

def joint (X : Fin k → Sq n) := Algebra.adjoin ℂ (Set.range X)

theorem joint_words (X : Fin k → Sq n) :
    (joint X).toSubmodule = Submodule.span ℂ
      (Set.range fun l : List (Fin k) => (l.map X).prod) := by
  rw [joint,Algebra.adjoin_eq_span]
  congr 1
  ext x
  constructor
  · intro hx
    change x ∈ Submonoid.closure (Set.range X) at hx
    induction hx using Submonoid.closure_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact ⟨[i],by simp⟩
    | one => exact ⟨[],rfl⟩
    | mul x y _ _ h g =>
      obtain ⟨l,rfl⟩ := h
      obtain ⟨r,rfl⟩ := g
      exact ⟨l++r,by simp⟩
  · rintro ⟨l,rfl⟩
    apply Submonoid.list_prod_mem
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact Submonoid.subset_closure ⟨i,rfl⟩

/-- Keep the same polynomial expression at every tuple. -/
theorem joint_section (X : Fin k → Sq n) (a : Sq n) (ha : a ∈ joint X) :
    ∃ f : (Fin k → Sq n) → Sq n, Continuous f ∧ f X = a ∧ ∀ Y, f Y ∈ joint Y := by
  unfold joint at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨fun Y => Y i,continuous_apply _,rfl,fun Y => Algebra.subset_adjoin ⟨i,rfl⟩⟩
  | algebraMap r =>
    exact ⟨_,continuous_const,rfl,fun Y => (joint Y).algebraMap_mem r⟩
  | add _ _ _ _ hf hg =>
    obtain ⟨f,hf,rfl,h⟩ := hf
    obtain ⟨g,hg,rfl,j⟩ := hg
    exact ⟨_,hf.add hg,rfl,fun Y => (joint Y).add_mem (h Y) (j Y)⟩
  | mul _ _ _ _ hf hg =>
    obtain ⟨f,hf,rfl,h⟩ := hf
    obtain ⟨g,hg,rfl,j⟩ := hg
    exact ⟨_,hf.matrix_mul hg,rfl,fun Y => (joint Y).mul_mem (h Y) (j Y)⟩

def model (U : Matrix (Fin n) (Double t) ℂ) (V : Matrix (Double t) (Fin n) ℂ) :
    (Fin t → ℂ) →ₗ[ℂ] Sq n where
  toFun z := U * diagonal (repeated z) * V
  map_add' x y := by
    have h : repeated (x+y) = repeated x + repeated y := by funext i; cases i <;> rfl
    rw [h,show diagonal (repeated x + repeated y) = _ from (diagonal_add (repeated x) (repeated y)).symm,Matrix.mul_add,Matrix.add_mul]
  map_smul' c x := by
    have h : repeated (c • x) = c • repeated x := by funext i; cases i <;> rfl
    rw [h,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]; rfl

structure PairedChart (X : Fin k → Sq n) (t : ℕ) where
  U : Matrix (Fin n) (Double t) ℂ
  V : Matrix (Double t) (Fin n) ℂ
  uv : U * V = 1
  vu : V * U = 1
  weights : Fin k → Fin t → ℂ
  eqn : ∀ i, X i = model U V (weights i)

variable {X : Fin k → Sq n}

theorem PairedChart.product (p : PairedChart X t) (x y : Fin t → ℂ) :
    model p.U p.V (x*y) = model p.U p.V x * model p.U p.V y := by
  change p.U * diagonal _ * p.V = (p.U * diagonal _ * p.V) * (p.U * diagonal _ * p.V)
  rw [Matrix.mul_assoc _ p.V (p.U * _ * _),← Matrix.mul_assoc p.V,← Matrix.mul_assoc p.V,p.vu,Matrix.one_mul,
    Matrix.mul_assoc p.U _ (diagonal _ * p.V),← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal]
  have h : repeated (x*y) = fun i => repeated x i * repeated y i := by
    funext i; cases i <;> rfl
  rw [h,Matrix.mul_assoc]

theorem PairedChart.covers (p : PairedChart X t) (a : Sq n) (ha : a ∈ joint X) :
    ∃ z, model p.U p.V z = a := by
  unfold joint at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact ⟨_,(p.eqn i).symm⟩
  | algebraMap r =>
    have he : model p.U p.V 1 = 1 := by
      have h : repeated (1 : Fin t → ℂ) = fun _ => 1 := by funext i; cases i <;> rfl
      change p.U * diagonal (repeated (1 : Fin t → ℂ)) * p.V = (1 : Sq n)
      rw [h,diagonal_one,Matrix.mul_one,p.uv]
    exact ⟨r • 1,by rw [map_smul,he,Algebra.algebraMap_eq_smul_one]⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨x+y,map_add _ _ _⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨x*y,p.product x y⟩

theorem border_chart (T : Tensor (t+t) (t+t) k) (b : Fin k → ℂ)
    (hb : IsUnit (mixedContraction T b).det)
    (ht : T ∈ closure (Set.range (@tensorOfOutput (t+t) (t+t) t k))) :
    chart b T ∈ closure {Y | Nonempty (PairedChart Y t)} := by
  have hc : Continuous (fun S : Tensor (t+t) (t+t) k => mixedContraction S b) :=
    continuous_mixedContraction.comp (continuous_id.prodMk continuous_const)
  have hi := continuousAt_matrix_inv (mixedContraction T b) (by
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]; exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp hb))
  have hd : ContinuousAt (chart b) T := by
    apply continuousAt_pi.mpr
    intro i
    exact (hi.comp (f := fun S : Tensor (t+t) (t+t) k => mixedContraction S b) hc.continuousAt).mul (show ContinuousAt (fun S : Tensor (t+t) (t+t) k => slice S i) T from (continuous_apply i).continuousAt)
  have hu : ∀ᶠ S in 𝓝 T, IsUnit (mixedContraction S b).det := by
    simp only [isUnit_iff_ne_zero]
    exact hc.matrix_det.continuousAt.eventually_ne (isUnit_iff_ne_zero.mp hb)
  apply mem_closure_iff_frequently.mpr
  apply hd.frequently
  apply ((mem_closure_iff_frequently.mp ht).and_eventually hu).mono
  rintro S ⟨hs,hi'⟩
  obtain ⟨U,V,w,h₁,h₂,h₃⟩ := (exact_regular_iff S b hi').mp hs
  exact ⟨⟨U,V,h₁,h₂,w,h₃⟩⟩

end
end Incidence.BilinearTensor
