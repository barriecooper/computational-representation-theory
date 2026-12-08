module

public import CRT.Algebraic.Deformation.Results.QuiverSpecialization

@[expose] public section

namespace Incidence.DiamondRepresentation

open Matrix MvPolynomial
open MELMultivariateFiltration ProductWitnessQuiver

/-- Scalar arrow maps on the fixed labeled diamond, in the order
0→1, 0→2, 1→3, 2→3. Every vertex space is a copy of ℂ. -/
abbrev Representation := Fin 4 → ℂ

def source : Fin 4 → Fin 4 := ![0, 0, 1, 2]
def target : Fin 4 → Fin 4 := ![1, 2, 3, 3]

def Commutes (M N : Representation) (f : Fin 4 → ℂ) : Prop :=
  ∀ e, N e * f (source e) = f (target e) * M e

theorem commutes_iff (M N : Representation) (f : Fin 4 → ℂ) :
    Commutes M N f ↔ N 0 * f 0 = f 1 * M 0 ∧ N 1 * f 0 = f 2 * M 1 ∧
      N 2 * f 1 = f 3 * M 2 ∧ N 3 * f 2 = f 3 * M 3 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩ e
    fin_cases e
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃

/-- Each vertex map must be an isomorphism, with the same source and
target labels throughout. -/
def Isomorphic (M N : Representation) : Prop :=
  ∃ f : Fin 4 → ℂ, (∀ i, f i ≠ 0) ∧ Commutes M N f

theorem Commutes.identity (M : Representation) : Commutes M M 1 := by
  intro e
  simp

theorem Commutes.comp {L M N : Representation} {f g : Fin 4 → ℂ}
    (hf : Commutes L M f) (hg : Commutes M N g) : Commutes L N (g * f) := by
  intro e
  calc
    N e * (g * f) (source e) = (N e * g (source e)) * f (source e) := by
      rw [Pi.mul_apply, mul_assoc]
    _ = (g * f) (target e) * L e := by
      rw [hg e, mul_assoc, hf e, ← mul_assoc, Pi.mul_apply]

theorem Commutes.inverse {M N : Representation} {f : Fin 4 → ℂ}
    (h : Commutes M N f) (hn : ∀ i, f i ≠ 0) : Commutes N M (fun i => (f i)⁻¹) := by
  intro e
  field_simp [hn]
  linear_combination -(h e)

theorem isomorphic_zero_iff {M N : Representation} (h : Isomorphic M N) (e : Fin 4) :
    M e = 0 ↔ N e = 0 := by
  obtain ⟨f, hf, hc⟩ := h
  have he := hc e
  constructor
  · intro hM
    rw [hM, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_right (hf _)
  · intro hN
    rw [hN, zero_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (hf _)

noncomputable def pathRatio (M : Representation) : ℂ := (M 0 * M 2) / (M 1 * M 3)

def Active (M : Representation) : Prop := ∀ e, M e ≠ 0

theorem path_squares {M N : Representation} {f : Fin 4 → ℂ} (h : Commutes M N f) :
    (N 0 * N 2) * f 0 = f 3 * (M 0 * M 2) ∧
    (N 1 * N 3) * f 0 = f 3 * (M 1 * M 3) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := (commutes_iff _ _ _).mp h
  constructor
  · linear_combination N 2 * h₀ + M 0 * h₂
  · linear_combination N 3 * h₁ + M 1 * h₃

theorem pathRatio_eq_of_isomorphic {M N : Representation} (hm : Active M) (hn : Active N)
    (h : Isomorphic M N) : pathRatio M = pathRatio N := by
  obtain ⟨f, hf, hc⟩ := h
  obtain ⟨hp, hq⟩ := path_squares hc
  unfold pathRatio
  apply (div_eq_div_iff (mul_ne_zero (hm 1) (hm 3)) (mul_ne_zero (hn 1) (hn 3))).mpr
  apply mul_right_cancel₀ (hf 0)
  linear_combination (M 0 * M 2) * hq - (M 1 * M 3) * hp

theorem isomorphic_of_pathRatio_eq {M N : Representation} (hm : Active M) (hn : Active N)
    (h : pathRatio M = pathRatio N) : Isomorphic M N := by
  let f : Fin 4 → ℂ := ![1, N 0 / M 0, N 1 / M 1, (N 0 * N 2) / (M 0 * M 2)]
  refine ⟨f, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact one_ne_zero
    · exact div_ne_zero (hn 0) (hm 0)
    · exact div_ne_zero (hn 1) (hm 1)
    · exact div_ne_zero (mul_ne_zero (hn 0) (hn 2)) (mul_ne_zero (hm 0) (hm 2))
  · rw [commutes_iff]
    change N 0 * 1 = (N 0 / M 0) * M 0 ∧ N 1 * 1 = (N 1 / M 1) * M 1 ∧
      N 2 * (N 0 / M 0) = ((N 0 * N 2) / (M 0 * M 2)) * M 2 ∧
      N 3 * (N 1 / M 1) = ((N 0 * N 2) / (M 0 * M 2)) * M 3
    unfold pathRatio at h
    have hcross := (div_eq_div_iff (mul_ne_zero (hm 1) (hm 3)) (mul_ne_zero (hn 1) (hn 3))).mp h
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [hm 0]
    · field_simp [hm 1]
    · field_simp [hm 0, hm 2]
    · field_simp [hm 0, hm 1, hm 2]
      linear_combination hcross

theorem isomorphic_iff_pathRatio (M N : Representation) (hm : Active M) (hn : Active N) :
    Isomorphic M N ↔ pathRatio M = pathRatio N :=
  ⟨pathRatio_eq_of_isomorphic hm hn, isomorphic_of_pathRatio_eq hm hn⟩

theorem paths_cancel_iff (M : Representation) (hm : Active M) :
    M 0 * M 2 + M 1 * M 3 = 0 ↔ pathRatio M = -1 := by
  unfold pathRatio
  rw [div_eq_iff (mul_ne_zero (hm 1) (hm 3)), neg_one_mul, add_eq_zero_iff_eq_neg]

/-- Extract the four indicated arrow maps from the actual propagation
matrix at the numerical input one. -/
noncomputable def actual (a : ℂ) : Representation :=
  fun e => aeval (fun _ : Fin 1 => (1 : ℂ)) (propagation (diamondFamily a) (target e) (source e))

theorem actual_eq (a : ℂ) : actual a = ![1, 1, 1, -a] := by
  funext e
  fin_cases e
  · change aeval _ (propagation (diamondFamily a) 1 0) = 1
    simp [diamondFamily_A10]
  · change aeval _ (propagation (diamondFamily a) 2 0) = 1
    simp [diamondFamily_A20]
  · change aeval _ (propagation (diamondFamily a) 3 1) = 1
    simp [diamondFamily_A31]
  · change aeval _ (propagation (diamondFamily a) 3 2) = -a
    simp [diamondFamily_A32]

theorem actual_active_iff (a : ℂ) : Active (actual a) ↔ a ≠ 0 := by
  rw [actual_eq]
  constructor
  · intro h
    exact neg_ne_zero.mp (h 3)
  · intro ha e
    fin_cases e <;> simp [ha]

theorem actual_ratio (a : ℂ) : pathRatio (actual a) = -1 / a := by
  rw [actual_eq]
  simp [pathRatio, div_eq_mul_inv]

theorem every_active_ratio (z : ℂ) (hz : z ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ pathRatio (actual a) = z := by
  refine ⟨-1 / z, div_ne_zero (neg_ne_zero.mpr one_ne_zero) hz, ?_⟩
  rw [actual_ratio]
  field_simp

/-- On this family, numerical endpoint cancellation occurs at the same
point as the zero signed sum of the two path weights. -/
theorem actual_transfer_zero_iff (a : ℂ) :
    aeval (fun _ : Fin 1 => (1 : ℂ)) (transfer (diamondFamily a) 3 0) = 0 ↔ a = 1 := by
  rw [diamondFamily_transfer_first_to_last]
  have h : aeval (fun _ : Fin 1 => (1 : ℂ)) ((1 - C a) * X 0 ^ 2) = 1 - a := by
    simp
  rw [h, sub_eq_zero, eq_comm]

theorem paths_cancel_preserved {M N : Representation} (h : Isomorphic M N) :
    M 0 * M 2 + M 1 * M 3 = 0 ↔ N 0 * N 2 + N 1 * N 3 = 0 := by
  obtain ⟨f, hf, hc⟩ := h
  obtain ⟨hp, hq⟩ := path_squares hc
  have he : (N 0 * N 2 + N 1 * N 3) * f 0 = f 3 * (M 0 * M 2 + M 1 * M 3) := by
    rw [add_mul, mul_add, hp, hq]
  constructor
  · intro hm
    rw [hm, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_right (hf 0)
  · intro hn
    rw [hn, zero_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (hf 3)

theorem diamondFamily_full_propagation (a : ℂ) :
    propagation (diamondFamily a) =
      Matrix.of ![![0, 0, 0, 0], ![X 0, 0, 0, 0], ![X 0, 0, 0, 0], ![0, X 0, -C a * X 0, 0]] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact propagation_zero_of_le (diamondFamily a) 0 0 (by decide)
  · exact propagation_zero_of_le (diamondFamily a) 0 1 (by decide)
  · exact propagation_zero_of_le (diamondFamily a) 0 2 (by decide)
  · exact propagation_zero_of_le (diamondFamily a) 0 3 (by decide)
  · exact diamondFamily_A10 a
  · exact propagation_zero_of_le (diamondFamily a) 1 1 (by decide)
  · exact propagation_zero_of_le (diamondFamily a) 1 2 (by decide)
  · exact propagation_zero_of_le (diamondFamily a) 1 3 (by decide)
  · exact diamondFamily_A20 a
  · exact diamondFamily_A21 a
  · exact propagation_zero_of_le (diamondFamily a) 2 2 (by decide)
  · exact propagation_zero_of_le (diamondFamily a) 2 3 (by decide)
  · exact diamondFamily_A30 a
  · exact diamondFamily_A31 a
  · exact diamondFamily_A32 a
  · exact propagation_zero_of_le (diamondFamily a) 3 3 (by decide)

def FullCommutes (a b : ℂ) (f : Fin 4 → ℂ) : Prop :=
  ∀ i j : Fin 4, j < i →
    aeval (fun _ : Fin 1 => (1 : ℂ)) (propagation (diamondFamily b) i j) * f j =
      f i * aeval (fun _ : Fin 1 => (1 : ℂ)) (propagation (diamondFamily a) i j)

theorem fullCommutes_iff (a b : ℂ) (f : Fin 4 → ℂ) :
    FullCommutes a b f ↔ Commutes (actual a) (actual b) f := by
  constructor
  · intro h
    exact (commutes_iff _ _ _).mpr ⟨h 1 0 (by decide), h 2 0 (by decide),
      h 3 1 (by decide), h 3 2 (by decide)⟩
  · intro h i j hij
    obtain ⟨h₀, h₁, h₂, h₃⟩ := (commutes_iff _ _ _).mp h
    fin_cases i <;> fin_cases j
    · exact ((by decide : ¬ ((0 : Fin 4) < 0)) hij).elim
    · exact ((by decide : ¬ ((1 : Fin 4) < 0)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 4) < 0)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 4) < 0)) hij).elim
    · exact h₀
    · exact ((by decide : ¬ ((1 : Fin 4) < 1)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 4) < 1)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 4) < 1)) hij).elim
    · exact h₁
    · change aeval _ (propagation (diamondFamily b) 2 1) * f 1 =
        f 2 * aeval _ (propagation (diamondFamily a) 2 1)
      rw [diamondFamily_A21 a, diamondFamily_A21 b]
      simp
    · exact ((by decide : ¬ ((2 : Fin 4) < 2)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 4) < 2)) hij).elim
    · change aeval _ (propagation (diamondFamily b) 3 0) * f 0 =
        f 3 * aeval _ (propagation (diamondFamily a) 3 0)
      rw [diamondFamily_A30 a, diamondFamily_A30 b]
      simp
    · exact h₂
    · exact h₃
    · exact ((by decide : ¬ ((3 : Fin 4) < 3)) hij).elim

end Incidence.DiamondRepresentation
