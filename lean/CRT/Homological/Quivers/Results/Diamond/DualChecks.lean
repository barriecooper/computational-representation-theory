module

public import CRT.Homological.Quivers.Results.Diamond.ImageAlgebra

@[expose] public section

namespace Incidence.DiamondRepresentation

open Matrix

/-- Long reversed paths are indexed by the original paths they pair with. -/
def reversedPathPairing (u v : ℂ × ℂ) : ℂ := u.1 * v.1 + u.2 * v.2

theorem diamond_orthogonal_relation (a : ℂ) (v : ℂ × ℂ) :
    reversedPathPairing (a, 1) v = 0 ↔ ∃ c : ℂ, v = c • ((1 : ℂ), -a) := by
  constructor
  · intro h
    refine ⟨v.1, Prod.ext (by simp) ?_⟩
    change a * v.1 + 1 * v.2 = 0 at h
    change v.2 = v.1 * -a
    linear_combination h
  · rintro ⟨c, rfl⟩
    change a * (c * 1) + 1 * (c * -a) = 0
    ring

def diamondAdjacency {S : Type*} [Semiring S] (rightArrow : S) : MatrixFour S :=
  Matrix.of ![![0, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, rightArrow, 0]]

def longEntry {S : Type*} [Semiring S] : MatrixFour S := Matrix.single 3 0 1

/-- The coefficient matrices record the existing degree-one and degree-two
supports, with the right terminal coordinate zero precisely in the tree. -/
theorem diamond_hilbert_coordinates (r : ℂ) :
    diamondAdjacency r = incidenceLinear (0, ![1, 1, 1, r], 0) ∧
      (longEntry : MatrixFour ℂ) = incidenceLinear (0, 0, 1) := by
  constructor <;> rw [incidence_entries] <;> apply Matrix.ext <;> intro i j
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> simp [longEntry, Matrix.single]

theorem diamondAdjacency_square {S : Type*} [CommRing S] (r : S) :
    diamondAdjacency r * diamondAdjacency r = (1 + r) • (longEntry : MatrixFour S) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [diamondAdjacency, longEntry, Matrix.single, add_comm]

theorem diamond_longEntry_products {S : Type*} [CommRing S] (r : S) :
    diamondAdjacency r * longEntry = 0 ∧ longEntry * diamondAdjacency r = 0 ∧
    (longEntry : MatrixFour S) * longEntry = 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [diamondAdjacency, longEntry, Matrix.single]

/-- Primal Hilbert matrix in target–source order. The final argument
selects the terminal right arrow and the independent long entry persists. -/
def diamondHilbert {S : Type*} [CommRing S] (s r : S) : MatrixFour S :=
  1 + s • diamondAdjacency r + s ^ 2 • longEntry

/-- Dual transpose at negative degree variable. The reversed-path
calculation gives one long entry for the diamond and zero for the tree. -/
def reversedHilbertAtNeg {S : Type*} [CommRing S] (s r : S) : MatrixFour S :=
  1 - s • diamondAdjacency r + (r * s ^ 2) • longEntry

theorem diamond_hilbert_inverse {S : Type*} [CommRing S] (s r : S) :
    diamondHilbert s r * reversedHilbertAtNeg s r = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [diamondHilbert, reversedHilbertAtNeg, diamondAdjacency, longEntry,
      Matrix.single]
  ring

theorem polynomial_hilbert_diamond :
    diamondHilbert (Polynomial.X : ParameterRing) 1 *
      reversedHilbertAtNeg (Polynomial.X : ParameterRing) 1 = 1 :=
  diamond_hilbert_inverse _ _

theorem polynomial_hilbert_tree :
    diamondHilbert (Polynomial.X : ParameterRing) 0 *
      reversedHilbertAtNeg (Polynomial.X : ParameterRing) 0 = 1 :=
  diamond_hilbert_inverse _ _

end Incidence.DiamondRepresentation
