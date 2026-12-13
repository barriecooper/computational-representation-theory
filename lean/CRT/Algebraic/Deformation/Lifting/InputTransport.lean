module

public import CRT.Algebraic.Deformation.Lifting.ContractionFlags

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped Matrix

noncomputable section

def inputMap (L : Matrix (Fin r) (Fin s) ℂ) : AffineCoordinates r s ℂ := ⟨0,L⟩

theorem input_variable (L : Matrix (Fin r) (Fin s) ℂ) (i : Fin r) :
    (inputMap L).substitution (X i) = ∑ j, C (L i j)*X j := by
  simp [AffineCoordinates.substitution,inputMap,AffineCoordinates.map,AffineCoordinates.values]

theorem input_linear (L : Matrix (Fin r) (Fin s) ℂ) (i : Fin r) :
    ((inputMap L).substitution (X i)).IsHomogeneous 1 := by
  rw [input_variable]
  exact IsHomogeneous.sum _ _ _ (fun j _ => (isHomogeneous_X _ j).C_mul _)

theorem input_unit (L : Matrix (Fin r) (Fin s) ℂ) (i : Fin r) (j : Fin s) :
    eval (Pi.single j 1) ((inputMap L).substitution (X i)) = L i j := by
  rw [input_variable]
  simp [Pi.single_apply]

theorem input_component (L : Matrix (Fin r) (Fin s) ℂ) (f : Polynomials r) (n : ℕ) :
    homogeneousComponent n ((inputMap L).substitution f) =
      (inputMap L).substitution (homogeneousComponent n f) := by
  induction f using MvPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add,ha,hb]
  | monomial d c =>
    have h : (monomial d c).IsHomogeneous d.degree := isHomogeneous_monomial _ rfl
    have he : ((inputMap L).substitution (monomial d c)).IsHomogeneous d.degree := by
      have hv : ∀ i, (((inputMap L).map (C : ℂ →+* Polynomials s)).values X i).IsHomogeneous 1 := by
        intro i
        simpa only [AffineCoordinates.substitution,aeval_X] using input_linear L i
      have hh := h.eval₂ (C : ℂ →+* Polynomials s) _ (fun x => isHomogeneous_C _ x) hv
      rw [one_mul] at hh
      exact hh
    rw [homogeneousComponent_of_mem he,homogeneousComponent_of_mem h]
    split <;> simp

/-- Bilinear congruence for the actual full quadratic observation, with
all other degrees allowed in the substituted polynomial. -/
theorem input_polarization (L : Matrix (Fin r) (Fin s) ℂ) (f : Polynomials r) :
    quadraticPolarization ((inputMap L).substitution f) =
      Lᵀ * quadraticPolarization f * L := by
  unfold quadraticPolarization
  rw [input_component]
  induction f using MvPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add,ha,hb,Matrix.mul_add,Matrix.add_mul]
  | monomial d c =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    split_ifs with hd
    · obtain ⟨e, he, hedeg⟩ := Finsupp.exists_le_degree_eq d 1 (by omega)
      obtain ⟨g, rfl⟩ := le_iff_exists_add.mp he
      have hg : g.degree = 1 := by rw [map_add, hedeg] at hd; omega
      obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff e).mp hedeg
      obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff g).mp hg
      rw [← show c * 1 = c by simp, ← monomial_mul_monomial, ← X_pow_eq_monomial, pow_one,
        ← C_mul_X_eq_monomial,mul_assoc,← smul_eq_C_mul,map_smul,map_smul,map_smul,
        Matrix.mul_smul,Matrix.smul_mul,map_mul]
      congr 1
      ext a b
      rw [polarization_mul_linear (input_linear L i) (input_linear L j)]
      simp only [input_unit,Matrix.mul_apply,Matrix.transpose_apply,
        polarization_mul_linear (isHomogeneous_X ℂ _) (isHomogeneous_X ℂ _),eval_X]
      simp [Pi.single_apply,mul_ite,ite_mul,mul_add,add_mul,Finset.sum_add_distrib]
    · simp

theorem pull_polarization (L : Matrix (Fin r) (Fin s) ℂ) (p : TupleProgram r t ι) (i : ι) :
    quadraticPolarization (((inputMap L).pullTuple p).output i) =
      Lᵀ * quadraticPolarization (p.output i) * L := by
  rw [AffineCoordinates.output_pull,input_polarization]

end
end Incidence.ProductWitnessTangent

namespace Incidence.BilinearTensor

open ProductWitnessTangent ProjectiveProductPrograms
open scoped Matrix

/-- Substitute the two input blocks independently. The left coordinate
matrix is transposed so that the observed action is P T Q. -/
def blockInput (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (m+n)) (Fin (m+n)) ℂ :=
  Fin.addCases (fun i => Fin.addCases (fun j => P j i) (fun _ => 0))
    (fun i => Fin.addCases (fun _ => 0) (fun j => Q i j))

theorem input_mixed_entry (p : TupleProgram (m+n) t (Fin k)) (i : Fin k) (u : Fin m) (v : Fin n) :
    quadraticPolarization (p.output i) (Fin.castAdd n u) (Fin.natAdd m v) =
      tensorOfOutput p i u v := by
  have huv : Fin.castAdd n u ≠ Fin.natAdd m v := by
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_castAdd,Fin.val_natAdd] at he
    omega
  rw [quadraticPolarization_offDiagonal _ huv]
  rfl

theorem input_compiler (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (p : TupleProgram (m+n) t (Fin k)) :
    tensorOfOutput ((inputMap (blockInput P Q)).pullTuple p) = inputChange P Q (tensorOfOutput p) := by
  funext i u v
  rw [← input_mixed_entry,pull_polarization]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_add,blockInput,
    Fin.addCases_left,Fin.addCases_right,zero_mul,mul_zero,Finset.sum_const_zero,zero_add,add_zero,
    input_mixed_entry,inputChange,Matrix.of_apply]

theorem input_exact (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    {T : Tensor m n k} (h : T ∈ Set.range (@tensorOfOutput m n t k)) :
    inputChange P Q T ∈ Set.range (@tensorOfOutput m n t k) := by
  obtain ⟨p,rfl⟩ := h
  exact ⟨_,input_compiler P Q p⟩

theorem input_border (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    {T : Tensor m n k} (h : T ∈ closure (Set.range (@tensorOfOutput m n t k))) :
    inputChange P Q T ∈ closure (Set.range (@tensorOfOutput m n t k)) := by
  have hc : Continuous (inputChange P Q : Tensor m n k → Tensor m n k) := by
    change Continuous (fun T : Tensor m n k => fun i u v => (P * Matrix.of (T i) * Q) u v)
    simp only [Matrix.mul_apply,Matrix.of_apply]
    fun_prop
  let S := Set.range (@tensorOfOutput m n t k)
  have hsub : S ⊆ inputChange P Q ⁻¹' closure S := fun _ ht => subset_closure (input_exact P Q ht)
  exact closure_minimal hsub (isClosed_closure.preimage hc) h

theorem input_images_invariant (U : (Matrix (Fin m) (Fin m) ℂ)ˣ)
    (W : (Matrix (Fin n) (Fin n) ℂ)ˣ) (T : Tensor m n k) (t : ℕ) :
    let S := Set.range (@tensorOfOutput m n t k)
    (inputChange U W T ∈ S ↔ T ∈ S) ∧
    (inputChange U W T ∈ closure S ↔ T ∈ closure S) := by
  have inv (S : Set (Tensor m n k)) (h : ∀ P Q, ∀ X ∈ S, inputChange P Q X ∈ S) :
      inputChange U W T ∈ S ↔ T ∈ S := by
    refine ⟨fun hx => ?_,h U W T⟩
    have he := h (↑U⁻¹) (↑W⁻¹) _ hx
    exact (inputChange_cancel T U W) ▸ he
  exact ⟨inv _ (fun P Q _ => input_exact P Q),inv _ (fun P Q _ => input_border P Q)⟩

end Incidence.BilinearTensor
