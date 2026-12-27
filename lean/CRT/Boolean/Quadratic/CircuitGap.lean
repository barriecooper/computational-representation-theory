module

public import CRT.Boolean.Quadratic.Transport
public import CRT.Boolean.Quadratic.Separation

/-! # Conventional circuit optima on six inputs and their extensions
See `circuit_gap` for the base case and `family` for arbitrary padding.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic.XAG

open Separation

/-- The same five outputs require six shared binary ANDs, or seven at depth one. -/
theorem circuit_gap :
    IsLeast {k | Realizes false outputs k} 6 ∧ IsLeast {k | Realizes true outputs k} 7 :=
  ⟨least_iff.mpr six_vs_seven.1,least_iff.mpr six_vs_seven.2⟩

/-- Extra unused inputs and constant-one outputs preserve both sharp bounds. -/
theorem family (n m : ℕ) :
    let q := extend outputs (fun (_ : Fin m) (_ : Fin 6 ⊕ Fin n → F) => (1 : F))
    IsLeast {k | Realizes false q k} 6 ∧ IsLeast {k | Realizes true q k} 7 := by
  dsimp only
  rw [padded _ _ (fun _ => const_pol _),padded _ _ (fun _ => const_pol _)]
  exact circuit_gap

/-- Even with no inputs a shared free readout supplies both constants. -/
theorem constants (t : Bool) :
    Realizes t (fun b : Bool => fun _ : Empty → F => if b then 1 else 0) 0 := by
  refine ⟨_,.nil,rfl,fun b => ?_⟩
  cases b
  · exact ⟨.xor .one .one,by funext; exact CharTwo.add_self_eq_zero (1 : F),fun _ => Nat.zero_le _⟩
  · exact ⟨.one,rfl,fun _ => Nat.zero_le _⟩

/-- Repeated references share a single product. XOR cancellation leaves its path visible. -/
theorem cancellation :
    let p := (Gates.nil : Gates (Fin 2) Empty).gate (.input 0) (.input 1)
    let e : Expr (Fin 2) (Option Empty) := .xor (.wire none) (.wire none)
    p.count = 1 ∧ e.eval p.values = 0 ∧ e.depth p.depths = 1 := by
  exact ⟨rfl,by funext x; exact CharTwo.add_self_eq_zero (x 0 * x 1),rfl⟩

end Incidence.BooleanQuadratic.XAG
