module

public import CRT.Algebraic.Deformation.Lifting.SeparatingSlice
public import CRT.Algebraic.Deformation.Lifting.ExactJets
public import CRT.Algebraic.Deformation.Lifting.JointPencil

@[expose] public section

namespace Incidence.BilinearTensor

open Polynomial Matrix Module
noncomputable section

variable {t k : ℕ}

/-- A spectral hypothesis only. Jordan blocks of size two are allowed. -/
def Separates (A : Sq (t+t)) : Prop :=
  (∀ z, A.charpoly.rootMultiplicity z ≤ 2) ∧
  ∃ a : Fin t → ℂ, Function.Injective a ∧
    ∀ z, Module.End.HasEigenvalue A.toLin' z ↔ ∃ i, a i = z

def PairTest (A : Sq (t+t)) : Prop :=
  ∃ p : ℂ[X], p.Monic ∧ p.natDegree = t ∧ A.charpoly = p^2 ∧ aeval A p = 0

private theorem anchor_jets (A : Sq (t+t)) (ha : Separates A) (ht : PairTest A) (z : ℂ) :
    Even (A.charpoly.rootMultiplicity z) ∧
      finrank ℂ (pencilCycles A z 1) = A.charpoly.rootMultiplicity z := by
  obtain ⟨p,hm,_,hs,he⟩ := ht
  have hr : A.charpoly.rootMultiplicity z = p.rootMultiplicity z + p.rootMultiplicity z := by
    rw [hs,pow_two,rootMultiplicity_mul (mul_ne_zero hm.ne_zero hm.ne_zero)]
  refine ⟨⟨_,hr⟩,le_antisymm (pencil_cycle_bound A z 1) ?_⟩
  have hd := ha.1 z
  have hu : p.rootMultiplicity z ≤ 1 := by omega
  rw [← (pencil_saturation A p hm.ne_zero).mp he z,(pencilCycleEquiv A _ _).finrank_eq,
    (pencilCycleEquiv A _ _).finrank_eq]
  exact Submodule.finrank_mono ((Module.End.genEigenspace A.toLin' z).monotone
    (by exact_mod_cast hu))

private theorem paired_columns (A : Sq (t+t))
    (U : Matrix (Fin (t+t)) (Double t) ℂ) (V : Matrix (Double t) (Fin (t+t)) ℂ)
    (w : Fin t → ℂ) (hv : V * U = 1) (he : A = U * diagonal (repeated w) * V)
    (j : Double t) : Module.End.HasEigenvector A.toLin' (repeated w j) (U.col j) := by
  constructor
  · apply Module.End.mem_eigenspace_iff.mpr
    have h : A * U = U * diagonal (repeated w) := by
      rw [he,Matrix.mul_assoc,hv,Matrix.mul_one]
    rw [toLin'_apply,← mulVec_single_one,mulVec_mulVec,h,mulVec_single_one,mulVec_single_one]
    ext i
    simp [col,mul_diagonal,mul_comm]
  · intro hh
    have h := congrArg (fun y => (V *ᵥ y) j) hh
    change (V *ᵥ U.col j) j = (V *ᵥ 0) j at h
    rw [← mulVec_single_one,mulVec_mulVec,hv,one_mulVec,mulVec_zero] at h
    simp at h

/-- Scalar action on a separating slice gives one basis for all outputs. -/
theorem separated_basis (A : Sq (t+t)) (ha : Separates A) (ht : PairTest A)
    (B : Fin k → Sq (t+t)) (hc : ∀ i, A * B i = B i * A)
    (hp : ∀ i (x : ℂ), PairTest (A + x • B i)) :
    ∃ (U : Matrix (Fin (t+t)) (Double t) ℂ) (V : Matrix (Double t) (Fin (t+t)) ℂ)
      (z : Fin k → Fin t → ℂ), U * V = 1 ∧ V * U = 1 ∧
        ∀ i, B i = U * diagonal (repeated (z i)) * V := by
  obtain ⟨U,V,w,hu,hv,he⟩ := paired_of_simple_jets A (anchor_jets A ha ht)
  obtain ⟨a,hi,hs⟩ := ha.2
  have hw (j : Fin t) : ∃ i, a i = w j :=
    (hs _).mp (Module.End.hasEigenvalue_of_hasEigenvector
      (paired_columns A U V w hv he (.inl j)))
  choose f hf using hw
  have hh (i) : ∃ b : Fin t → ℂ, ∀ j v, A *ᵥ v = a j • v → B i *ᵥ v = b j • v := by
    apply scalar_on_separated A _ (hc i) a hi (fun j => (hs _).mpr ⟨j,rfl⟩)
    intro x
    obtain ⟨p,hm,hd,_,hz⟩ := hp i x
    exact ⟨p,hm.ne_zero,hd,hz⟩
  choose b hb using hh
  let z := fun i => b i ∘ f
  refine ⟨U,V,z,hu,hv,fun i => ?_⟩
  have hd : B i * U = U * diagonal (repeated (z i)) := by
    ext l j
    let r := Sum.elim f f j
    have hr : a r = repeated w j := by cases j <;> exact hf _
    have hz : b i r = repeated (z i) j := by cases j <;> rfl
    have h := hb i r (U.col j) (by rw [hr]; exact (paired_columns A U V w hv he j).apply_eq_smul)
    rw [hz] at h
    rw [mul_diagonal,mul_comm]
    exact congrFun h l
  rw [← hd,Matrix.mul_assoc,hu,Matrix.mul_one]

def normalized (T : Tensor (t+t) (t+t) k) (b d : Fin k → ℂ) : Sq (t+t) :=
  (mixedContraction T b)⁻¹ * mixedContraction T d

theorem joint_pair_tests (T : Tensor (t+t) (t+t) k) (b d : Fin k → ℂ)
    (hb : IsUnit (mixedContraction T b).det)
    (h : T ∈ closure (Set.range (@tensorOfOutput (t+t) (t+t) t k))) :
    (∀ e, normalized T b d * normalized T b e = normalized T b e * normalized T b d) ∧
      ∀ e, PairTest (normalized T b e) := by
  refine ⟨fun e => ?_,fun e => border_regular_pencil T h b e hb⟩
  unfold normalized
  rw [Matrix.mul_assoc,Matrix.mul_assoc (mixedContraction T b)⁻¹ (mixedContraction T e)]
  congr 1
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc (mixedContraction T e),Matrix.inv_def,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,joint_border_identity T h b d e]

theorem separated_joint_iff (T : Tensor (t+t) (t+t) k) (b d : Fin k → ℂ)
    (hb : IsUnit (mixedContraction T b).det) (ha : Separates (normalized T b d)) :
    T ∈ Set.range (@tensorOfOutput (t+t) (t+t) t k) ↔
      (∀ e, normalized T b d * normalized T b e = normalized T b e * normalized T b d) ∧
      ∀ e, PairTest (normalized T b e) := by
  constructor
  · exact fun ht => joint_pair_tests T b d hb (subset_closure ht)
  · rintro ⟨hc,hp⟩
    let B := fun i => (mixedContraction T b)⁻¹ * slice T i
    have hs (i) : B i = normalized T b (Pi.single i 1) := by
      unfold B normalized
      congr 1
      ext u v
      simp [mixedContraction,Pi.single_apply,ite_mul,slice]
    apply (exact_regular_iff T b hb).mpr
    apply separated_basis _ ha (hp d) B (fun i => by rw [hs]; exact hc _)
    intro i x
    have he : normalized T b d + x • B i = normalized T b (d + x • Pi.single i 1) := by
      rw [hs]
      unfold normalized
      rw [← Matrix.mul_smul,← Matrix.mul_add]
      congr 1
      ext u v
      simp [mixedContraction,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
    rw [he]
    exact hp _

theorem separated_border_exact (T : Tensor (t+t) (t+t) k) (b d : Fin k → ℂ)
    (hb : IsUnit (mixedContraction T b).det) (ha : Separates (normalized T b d)) :
    T ∈ closure (Set.range (@tensorOfOutput (t+t) (t+t) t k)) ↔
      T ∈ Set.range (@tensorOfOutput (t+t) (t+t) t k) :=
  ⟨fun ht => (separated_joint_iff T b d hb ha).mpr (joint_pair_tests T b d hb ht),
    fun ht => subset_closure ht⟩

end
end Incidence.BilinearTensor
