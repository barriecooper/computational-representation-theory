module

public import CRT.Algebraic.Observation.ThreeCharacters
public import CRT.Algebraic.Observation.Sharp

/-!
# Unrestricted limits for the marked coefficient actions

The two line characters exhaust the source. `limits` applies the
general deficit and its sharpness to both six-slot targets.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three
open Representation Module Spectrum

/-- Keep only the trivial and alternating types. -/
def lines : Bool → Representation ℂ G ℂ
  | false => constant
  | true => alternating

/-- Both chosen types are simple. -/
instance (i : Bool) : IsIrreducible (lines i) := line_simple _

/-- Distinct traces at a transposition certify inequivalence. -/
theorem separate : Separated (U := fun _ => ℂ) lines := by
  intro i j e
  constructor
  intro f
  have g := congrFun (char_iso f) a
  cases i <;> cases j <;> first | contradiction |
    norm_num [lines,trivial_table.first,sign_table.first] at g

/-- No other type occurs in the two moving coefficients. -/
theorem complete : Full (U := fun _ => ℂ) lines source := by
  have u := capacities.2.2
  unfold Full
  rw [Fintype.sum_bool]
  simp only [Copies,lines,finrank_self,one_mul,finrank_prod]
  change (counts source).2.1 + (counts source).1 = 1+1
  rw [u]

private theorem loss {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (θ : Representation ℂ G W) (u v w : ℕ) (e : counts θ = (u,v,w)) :
    deficit (U := fun _ => ℂ) lines source θ = (1-v)+(1-u) := by
  have z := capacities.2.2
  unfold deficit
  rw [Fintype.sum_bool]
  simp only [Copies,lines,finrank_self,one_mul]
  change (counts source).2.1 - (counts θ).2.1 + ((counts source).1 - (counts θ).1) = _
  rw [z,e]
/-- One compulsory kernel dimension for two triples and none for the
regular representation. Both bounds are attained without probe restrictions. -/
theorem limits :
    (∀ T : IntertwiningMap source double, 1 ≤ finrank ℂ T.toLinearMap.ker) ∧
    (∃ T : IntertwiningMap source double, finrank ℂ T.toLinearMap.ker = 1) ∧
    (∃ T : IntertwiningMap source regular, finrank ℂ T.toLinearMap.ker = 0) := by
  have u := loss double _ _ _ capacities.1
  have v := loss regular _ _ _ capacities.2.1
  refine ⟨fun T => ?_,?_,?_⟩
  · have h := bound (U := fun _ => ℂ) lines source double T separate
    rw [u] at h; exact h
  · obtain ⟨T,h⟩ := sharp (U := fun _ => ℂ) lines source double separate complete
    exact ⟨T,h.trans u⟩
  · obtain ⟨T,h⟩ := sharp (U := fun _ => ℂ) lines source regular separate complete
    exact ⟨T,h.trans v⟩

/-- Every equivariant observation into the two triples kills this same
nonzero direction, even if unrelated to polynomial evaluations. -/
theorem blind (T : IntertwiningMap source double) : T (1,0) = 0 := by
  let j : IntertwiningMap alternating source :=
    ⟨LinearMap.inl ℂ ℂ ℂ,by
      intro g
      apply LinearMap.ext
      intro v
      change (alternating g v,0) = (alternating g v,constant g 0)
      rw [map_zero]⟩
  have z : finrank ℂ (IntertwiningMap alternating double) = 0 :=
    congrArg (fun x => x.2.1) capacities.1
  let _ := Module.finrank_zero_iff.mp z
  exact DFunLike.congr_fun (show T.comp j = 0 from Subsingleton.elim _ _) 1

end Incidence.Three
