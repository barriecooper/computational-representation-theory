module

public import CRT.Algebraic.Deformation.Lifting.PlaneDegeneration
public import CRT.Algebraic.Deformation.Lifting.BorderPencil
public import CRT.Algebraic.Deformation.Lifting.FourPencil
public import CRT.Algebraic.Deformation.Lifting.InputTransport

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix ProductWitnessTangent ProjectiveProductPrograms

variable {n t : ℕ}

theorem complete_direction (T : Tensor (n+1) (n+1) 2) (b : Fin 2 → ℂ)
    (hb : IsUnit (mixedContraction T b).det) :
    ∃ L : Sq 2, IsUnit L ∧ L 0 = b := by
  by_cases h : b 0 = 0
  · have hn : b 1 ≠ 0 := by
      intro hz
      have he : mixedContraction T b = 0 := by
        ext; simp [mixedContraction,Fin.sum_univ_two,h,hz]
      simp [he] at hb
    refine ⟨Matrix.of ![b,![1,0]],(Matrix.isUnit_iff_isUnit_det _).mpr ?_,rfl⟩
    simp [det_fin_two,hn]
  · refine ⟨Matrix.of ![b,![0,1]],(Matrix.isUnit_iff_isUnit_det _).mpr ?_,rfl⟩
    simp [det_fin_two,h]

/-- Direction independence is imposed only on the output coordinate change.
The two tensor slices may themselves be dependent. -/
theorem pencil_transport (T : Tensor n n 2) (L : Sq 2) (hl : IsUnit L)
    (hb : IsUnit (mixedContraction T (L 0)).det) (s : ℕ) :
    let S := Set.range (@tensorOfOutput n n s 2)
    let B := (mixedContraction T (L 0))⁻¹ * mixedContraction T (L 1)
    (T ∈ S ↔ planePair 1 B ∈ S) ∧ (T ∈ closure S ↔ planePair 1 B ∈ closure S) := by
  let A := mixedContraction T (L 0)
  have hu : IsUnit A⁻¹ := ⟨⟨A⁻¹,A,nonsing_inv_mul _ hb,mul_nonsing_inv _ hb⟩,rfl⟩
  obtain ⟨U,hU⟩ := hu
  have he : inputChange U (1 : (Sq n)ˣ) (mixOutputs L T) =
      planePair 1 (A⁻¹ * mixedContraction T (L 1)) := by
    funext i
    change (U.val * mixedContraction T (L i) * (1 : Sq n) : Sq n) = _
    rw [hU,Matrix.mul_one]
    fin_cases i
    · exact nonsing_inv_mul _ hb
    · rfl
  obtain ⟨h₁,h₂⟩ := input_images_invariant U 1 (mixOutputs L T) s
  rw [he] at h₁ h₂
  obtain ⟨h₃,h₄⟩ := mixed_images_invariant L hl T s
  exact ⟨h₃.symm.trans h₁.symm,h₄.symm.trans h₂.symm⟩

theorem four_regular_border (T : Tensor 4 4 2) (L : Sq 2) (hl : IsUnit L)
    (hb : IsUnit (mixedContraction T (L 0)).det) :
    let B := (mixedContraction T (L 0))⁻¹ * mixedContraction T (L 1)
    T ∈ closure (Set.range (@tensorOfOutput 4 4 2 2)) ↔
      ∃ h : Polynomial ℂ, h.Monic ∧ h.natDegree = 2 ∧ B.charpoly = h^2 ∧
        Polynomial.aeval B h = 0 :=
  (pencil_transport T L hl hb 2).2.trans (four_border_iff _)

theorem regular_exact_pencil (T : Tensor (t+t) (t+t) 2) (L : Sq 2) (hl : IsUnit L)
    (hb : IsUnit (mixedContraction T (L 0)).det) :
    let B := (mixedContraction T (L 0))⁻¹ * mixedContraction T (L 1)
    T ∈ Set.range (@tensorOfOutput (t+t) (t+t) t 2) ↔
      ∃ (U : Matrix (Fin (t+t)) (Double t) ℂ) (V : Matrix (Double t) (Fin (t+t)) ℂ)
        (z : Fin t → ℂ), U * V = 1 ∧ V * U = 1 ∧ B = U * diagonal (repeated z) * V := by
  let B := (mixedContraction T (L 0))⁻¹ * mixedContraction T (L 1)
  have hi : mixedContraction (planePair 1 B) ![1,0] = 1 := by
    ext; simp [mixedContraction,planePair,Fin.sum_univ_two]
  refine (pencil_transport T L hl hb t).1.trans ?_
  rw [exact_regular_iff _ ![1,0] (by rw [hi,det_one]; exact isUnit_one)]
  unfold PairedBasis
  rw [hi,inv_one]
  constructor
  · rintro ⟨U,V,z,hu,hv,h⟩
    refine ⟨U,V,z 1,hu,hv,?_⟩
    simpa [slice,planePair,B] using h 1
  · rintro ⟨U,V,z,hu,hv,h⟩
    refine ⟨U,V,![fun _ => 1,z],hu,hv,fun i => ?_⟩
    fin_cases i
    · have he : repeated (fun _ : Fin t => (1 : ℂ)) = fun _ => 1 := by
        funext j; cases j <;> rfl
      change (1 : Sq (t+t)) * 1 = U * diagonal (repeated (fun _ => 1)) * V
      rw [he,diagonal_one,Matrix.mul_one,Matrix.mul_one,hu]
    · rw [Matrix.one_mul]; exact h

theorem regular_border_pencil_iff (T : Tensor (t+t) (t+t) 2) (L : Sq 2) (hl : IsUnit L)
    (hb : IsUnit (mixedContraction T (L 0)).det) :
    let B := (mixedContraction T (L 0))⁻¹ * mixedContraction T (L 1)
    T ∈ closure (Set.range (@tensorOfOutput (t+t) (t+t) t 2)) ↔
      ∃ h : Polynomial ℂ, h.Monic ∧ h.natDegree = t ∧ B.charpoly = h^2 ∧
        Polynomial.aeval B h = 0 := by
  constructor
  · intro ht
    exact border_regular_pencil T ht (L 0) (L 1) hb
  · rintro ⟨p,hm,hd,hs,hz⟩
    exact (pencil_transport T L hl hb t).2.mpr (border_of_annihilator t _ p hm hd hs hz)

end Incidence.BilinearTensor
