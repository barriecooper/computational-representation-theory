module

public import Incidence.AffineRowComposition
import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

namespace Incidence.AffineRows

open AffineGraph
open AffineSummary (IsAffine bitEquiv bit_xor)

private theorem xor_cross (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem and_xor (a b c : Bool) :
    (a && (b ^^ c)) = ((a && b) ^^ (a && c)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem Row.eval_xor (r : Row k) (x y : Bits k) :
    r.eval (fun i => x i ^^ y i) = (r.eval x ^^ r.eval y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [eval_succ]
    rw [show restrict (fun i => x i ^^ y i) =
      (fun i => restrict x i ^^ restrict y i) from rfl, ih, and_xor]
    exact xor_cross _ _ _ _

def Row.linear (r : Row k) : (Fin k → F₂) →ₗ[F₂] F₂ where
  toFun x := bitEquiv (r.eval (bitEquiv.symm ∘ x))
  map_add' x y := by
    have hx : bitEquiv.symm ∘ (x + y) =
        (fun i => bitEquiv.symm (x i) ^^ bitEquiv.symm (y i)) := by
      funext i
      apply bitEquiv.injective
      simp only [Function.comp_apply, Pi.add_apply, Equiv.apply_symm_apply, bit_xor]
    rw [hx, r.eval_xor, bit_xor]
    rfl
  map_smul' c x := by
    obtain ⟨b, rfl⟩ := bitEquiv.surjective c
    cases b
    · change bitEquiv (r.eval (bitEquiv.symm ∘ ((0 : F₂) • x))) =
        (0 : F₂) • bitEquiv (r.eval (bitEquiv.symm ∘ x))
      rw [zero_smul, zero_smul]
      exact congrArg bitEquiv (r.eval_zero)
    · change bitEquiv (r.eval (bitEquiv.symm ∘ ((1 : F₂) • x))) =
        (1 : F₂) • bitEquiv (r.eval (bitEquiv.symm ∘ x))
      rw [one_smul, one_smul]

theorem Row.affine (r : Row k) : IsAffine (fun x : Fin k → F₂ => r.Holds (bitEquiv.symm ∘ x)) := by
  have singleton : IsAffine (fun x : F₂ => x = bitEquiv r.rhs) := by
    refine Or.inr ⟨bitEquiv r.rhs, ⊥, fun x => ?_⟩
    rw [Submodule.mem_bot, sub_eq_zero]
  have h := singleton.preimage r.linear
  change IsAffine (fun x => bitEquiv (r.eval (bitEquiv.symm ∘ x)) = bitEquiv r.rhs) at h
  simpa only [Equiv.apply_eq_iff_eq, Holds] using h

theorem rows_affine (rs : Rows k) : IsAffine (fun x : Fin k → F₂ => Holds rs (bitEquiv.symm ∘ x)) := by
  induction rs with
  | nil =>
    exact Or.inr ⟨0, ⊤, fun _ => by simp [Holds]⟩
  | cons r rs ih =>
    simpa only [Holds, List.forall_mem_cons] using r.affine.inter ih

theorem summary_affine (s : Option (Rows k)) :
    IsAffine (fun x : Fin k → F₂ => Accepts s (bitEquiv.symm ∘ x)) := by
  cases s with
  | none => exact Or.inl (fun _ h => h)
  | some rs => exact rows_affine rs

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
