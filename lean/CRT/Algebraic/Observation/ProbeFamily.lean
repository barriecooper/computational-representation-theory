module

public import CRT.Algebraic.Observation.NullHub

/-!
# Independent tests of a common null chart

One private axis reads each hub coordinate. The whole family costs
one product per independent test.
-/

@[expose] public section
noncomputable section
namespace Incidence.Radial
variable {n k : ℕ}

/-- First half of the input coordinates. -/
def firstHalf (n : ℕ) (i : Fin (n+n)) := i.val < n

/-- Directed cross readings pairing each hub axis with its own probe. -/
def matched (n : ℕ) : Matrix (Fin (n+n)) (Fin (n+n)) ℂ :=
  Matrix.of fun i j => if n + i.val = j.val ∧ i.val < n then 1 else 0

/-- The gap above one local product grows without bound. -/
theorem matchedPrice (n : ℕ) :
    let E := hubPairs (firstHalf n) (fun _ _ => True)
    Scalar (direction E) (values E (matched n)) k ↔ n ≤ k := by
  have diag (i) : matched n i i = 0 := by
    simp only [matched,Matrix.of_apply,ite_eq_right_iff]
    intro h
    omega
  have null (i j) (_ : firstHalf n i) (p : firstHalf n j) : matched n i j = 0 := by
    unfold firstHalf at p
    simp only [matched,Matrix.of_apply,ite_eq_right_iff]
    intro h
    omega
  dsimp only
  refine (fullHub _ _ diag null).trans ?_
  let b : Fin n → {i // firstHalf n i} := fun i => ⟨Fin.castAdd n i,i.isLt⟩
  let D := (matched n).submatrix (Subtype.val : {i // firstHalf n i} → Fin (n+n)) id
  have eq : D.submatrix b (Fin.natAdd n) = 1 := by
    ext i j
    simp [D,b,matched,Matrix.one_apply,Fin.ext_iff,Nat.add_comm n]
  constructor
  · intro r
    have a := D.rank_submatrix_le b (Fin.natAdd n)
    rw [eq,Matrix.rank_one,Fintype.card_fin] at a
    exact a.trans r
  · classical
    intro r
    apply D.rank_le_card_height.trans
    let u : {i // firstHalf n i} → Fin n := fun i => ⟨i.val.val,i.property⟩
    have a := Fintype.card_le_of_injective u
      (fun _ _ e => Subtype.ext (Fin.ext (congrArg (Fin.val (n := n)) e)))
    rw [Fintype.card_fin] at a
    exact a.trans r

end Incidence.Radial
