module

public import CRT.Algebraic.Observation.PartnerPrice

/-!
# A dimension-free separating interval for the fixed pins
-/

@[expose] public section
noncomputable section
namespace Incidence.Guard.Partner
open LinearMap Module
open scoped InnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [FiniteDimensional ℝ V] {F S L P : V →ₗ[ℝ] V} {G H U B : ℝ}

private theorem reject (t : Partner F S L P) (z : ∃ u, F u = 0 ∧ u ≠ 0)
    {g s : ℝ} (a : Bound F P g s) (lg : g ≤ G) (ls : s ≤ H)
    (data : 0 < G ∧ 0 < H ∧ H < 1 ∧ 0 ≤ U ∧ G ≤ U^2 ∧ 0 ≤ B ∧ H ≤ (1-H)*B^2 ∧
      (4*G+H)*G+(1+4*G)*B*U+H*(4*G*U+1/2+(1/2+2*G)*B)^2/(16*G^2) < 1/4+G) :
    False := by
  obtain ⟨i,j,k,l,m,n,o,p⟩ := data
  exact p.not_ge (t.price z (fun y => (a y).trans (add_le_add
    (mul_le_mul_of_nonneg_right lg (sq_nonneg _))
    (mul_le_mul_of_nonneg_right ls (sq_nonneg _)))) i j k l m n o)

/-- Every singular partner violates the whole-cone implication, even
with a slightly relaxed cap. No compactness of the design set is needed. -/
theorem gap (t : Partner F S L P) (z : ∃ u, F u = 0 ∧ u ≠ 0) :
    ¬ ∀ x, ‖F x‖^2 ≤ 25/64*‖x‖^2 → ‖P x‖^2 ≤ 251/2000*‖x‖^2 := by
  intro ok
  obtain ⟨u,e,nz⟩ := z
  have pos := norm_pos_iff.mpr nz
  obtain ⟨g,_,a⟩ := (multiplier (form F (25/64)) (form P (251/2000))
    ⟨u,by rw [e,norm_zero]; nlinarith⟩).mp (fun y h => sub_nonpos.mpr (ok y (sub_nonpos.mp h)))
  have c : Bound F P g (251/2000-25/64*g) := by
    intro y
    linear_combination a y
  have z := show ∃ u, F u = 0 ∧ u ≠ 0 from ⟨u,e,nz⟩
  obtain ⟨lo,hi⟩ := t.range z c
  by_cases g0 : g ≤ 247/1000
  · exact reject (G := 247/1000) (H := 357/10000) (U := 498/1000) (B := 193/1000)
      t z c g0 (by linarith) (by norm_num)
  by_cases g1 : g ≤ 265/1000
  · exact reject (G := 265/1000) (H := 291/10000) (U := 516/1000) (B := 174/1000)
      t z c g1 (by linarith) (by norm_num)
  by_cases g2 : g ≤ 286/1000
  · exact reject (G := 286/1000) (H := 220/10000) (U := 536/1000) (B := 150/1000)
      t z c g2 (by linarith) (by norm_num)
  by_cases g3 : g ≤ 312/1000
  · exact reject (G := 312/1000) (H := 138/10000) (U := 560/1000) (B := 119/1000)
      t z c g3 (by linarith) (by norm_num)
  exact reject (G := 322/1000) (H := 37/10000) (U := 568/1000) (B := 61/1000)
    t z c (by linarith) (by linarith) (by norm_num)

end Incidence.Guard.Partner
