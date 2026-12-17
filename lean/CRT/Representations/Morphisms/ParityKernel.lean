module

public import CRT.Representations.Morphisms.ParityRows
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Fintype.Pigeonhole

/-! # Modular cancellation for every parity row at once -/

@[expose] public section
noncomputable section
namespace Incidence.RootedPorts.Parity
open Tables Tables.Affine Finsupp
open scoped Classical
variable {k H : Type} [Field k] [CharP k 2] [AddCommGroup H] [Module Bit H]

theorem invisible [Fintype H] (f : H →ₗ[Bit] Pair) (big : 4 < Nat.card H) :
    send f (∑ x : H, single x (1:k)) = 0 := by
  have lt : Fintype.card Pair < Fintype.card H := by
    rw [Nat.card_eq_fintype_card] at big
    simpa [Pair,Bit,Fintype.card_fun,ZMod.card] using big
  obtain ⟨x,y,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f lt
  let a := x - y
  have nz : a ≠ 0 := sub_ne_zero.mpr ne
  have z : f a = 0 := by simp [a,h]
  have dbl : a + a = 0 := by
    simpa only [add_smul,one_smul,zero_smul] using congrArg (fun t : Bit => t • a) (show (1:Bit) + 1 = 0 by decide)
  rw [map_sum]
  apply Finset.sum_involution (fun t _ => t + a)
  · intro t _
    simp only [send,lmapDomain_apply,mapDomain_single,map_add,z,add_zero]
    rw [← single_add,CharTwo.add_self_eq_zero,single_zero]
  · intro t _ _
    exact fun e => nz (add_left_cancel (e.trans (add_zero t).symm))
  · intros; exact Finset.mem_univ _
  · intro t _
    rw [add_assoc,dbl,add_zero]

variable {V I : Type} (p : I → Fin 3 → V) [Finite V]

theorem all_ones (big : 4 < Nat.card (space p)) :
    ∃ m : Arrow p →₀ k, (∀ f, m f = 1) ∧ rows (layer p) target m = 0 := by
  let _ := Fintype.ofFinite (space p)
  let w : space p →₀ k := ∑ s, single s 1
  refine ⟨send (assign p) w,?_,?_⟩
  · intro f
    obtain ⟨s,rfl⟩ := (correspondence p).surjective f
    rw [show correspondence p s = assign p s from rfl]
    change mapDomain (assign p) w (assign p s) = _
    rw [mapDomain_apply_of_injective (show Function.Injective (assign p) from
      (correspondence p).injective)]
    simp [w,Finset.sum_apply,single_apply]
  funext v
  rw [← write_rows]
  change send (put v) (send (observeAt p v) w) = 0
  rw [invisible (observeAt p v) big,map_zero]

end Incidence.RootedPorts.Parity
