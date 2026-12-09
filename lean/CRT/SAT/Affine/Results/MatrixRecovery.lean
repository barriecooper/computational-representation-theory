module

public import CRT.SAT.Affine.Rows.Composition
public import CRT.SAT.Affine.Rows.Semantics
import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

namespace Incidence.AffineRows

open AffineGraph
open AffineSummary (IsAffine bitEquiv bit_xor)

def matrixRows (a : Fin m → Bits m) : Rows (m + m) :=
  (List.finRange m).map fun i =>
    ((Row.mk (Vector.ofFn (a i)) false).rename (Fin.castAdd m)).add (pin (Fin.natAdd m i) false)

theorem matrixRows_correct (a : Fin m → Bits m) (z : Bits (m + m)) :
    Holds (matrixRows a) z ↔ ∀ i,
      z (Fin.natAdd m i) = (Row.mk (Vector.ofFn (a i)) false).eval (z ∘ Fin.castAdd m) := by
  have he (a b : Bool) : (a ^^ b) = false ↔ b = a := by
    cases a <;> cases b <;> decide
  simp only [matrixRows, Holds, List.forall_mem_map, List.mem_finRange, forall_const, Row.Holds,
    Row.eval_add, Row.rename_eval, eval_pin]
  apply forall_congr'
  intro i
  have hr (r p : Row (m + m)) : (r.add p).rhs = (r.rhs ^^ p.rhs) := rfl
  rw [hr, Row.rename_rhs]
  exact he _ _

theorem matrixRows_query (a b : Fin m → Bits m) (j : Fin m) :
    Holds (matrixRows a) (Fin.addCases (basis j) (fun i => b i j)) ↔ ∀ i, b i j = a i j := by
  rw [matrixRows_correct]
  have hf : Fin.addCases (basis j) (fun i => b i j) ∘ Fin.castAdd m = basis j := by
    funext i
    simp
  simp only [hf, Fin.addCases_right, Row.eval_basis, get_ofFn]

/-- A basis query recovers each matrix column from exact boundary membership. -/
theorem matrix_code_bound (m b : Nat) (code : (Fin m → Bits m) → Bits b)
    (query : Bits b → Bits (m + m) → Bool)
    (ok : ∀ a z, query (code a) z = true ↔ Holds (matrixRows a) z) :
    m * m ≤ b := by
  have inj : Function.Injective code := by
    intro a d he
    funext i j
    let z : Bits (m + m) := Fin.addCases (basis j) (fun q => a q j)
    have ha : Holds (matrixRows a) z := (matrixRows_query a a j).mpr fun _ => rfl
    have hd := (ok d z).mp (he ▸ (ok a z).mpr ha)
    exact (matrixRows_query d a j).mp hd i
  have hc := Nat.card_le_card_of_injective code inj
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa [pow_mul] using hc

#print axioms summary_affine
#print axioms matrix_code_bound

end Incidence.AffineRows
