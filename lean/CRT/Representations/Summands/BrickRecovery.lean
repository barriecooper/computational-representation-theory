module

public import CRT.Representations.Summands.ActionProbes

/-! # Recover the earlier brick formula from all arrow relations -/

@[expose] public section
noncomputable section
namespace Incidence.Summands
open CategoryTheory Probes
variable {I : Type} {W X Y Z : Rep I}

open scoped TensorProduct
variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] (B : T → Rep I)

def brickPair (X : Rep I) (h : Orthogonal B) :
    Balanced B X (forget I) (Space B X) where
  pair i := ((TensorProduct.mk ℂ (B i).V (Hom (B i) X)).flip).compr₂ (pureAt B X i)
  slide i j a f v := (balance B h i j v a f).symm

theorem pure_sum {U : Type} [AddCommGroup U] [Module ℂ U]
    (g : ∀ i, Piece B X i →ₗ[ℂ] U) (t : T) (v : Piece B X t) :
    (∑ i, (g i).comp (LinearMap.proj i)) (pureAt B X t v) = g t v := by
  rw [LinearMap.sum_apply,Finset.sum_eq_single t]
  · simp [pureAt]
  · intro i _ ne
    simp [pureAt,ne]
  · simp

/-- In the orthogonal case the unquotiented tensor family already has
exactly the coend relations, with the two tensor factors reversed. -/
def brickCoend (X : Rep I) (h : Orthogonal B) :
    Coend B X (forget I) ≃ₗ[ℂ] Space B X := by
  let G := generators B X (forget I)
  let r : Space B X →ₗ[ℂ] Coend B X (forget I) :=
    ∑ i, (TensorProduct.lift (G.pair i).flip).comp (LinearMap.proj i)
  have e (t : T) (x : (B t).V) (f : Hom (B t) X) :
      r (pureAt B X t (x ⊗ₜ[ℂ] f)) = G.pair t f x := by
    exact pure_sum B (X := X) (fun i => TensorProduct.lift (G.pair i).flip) t _
  refine LinearEquiv.ofLinearMap (descend (brickPair B X h)) r ?_ ?_
  · apply on_pure
    intro i x f
    rw [LinearMap.comp_apply,e]
    exact descend_apply (brickPair B X h) i f x
  apply on_generators
  intro i f x
  rw [LinearMap.comp_apply,descend_apply]
  exact e i x f

theorem brick_evaluation (h : Orthogonal B) :
    (evaluation B X).comp (brickCoend B X h).toLinearMap = evalAt B (forget I) X := by
  apply on_generators
  intro i f x
  change evaluation B X (descend (brickPair B X h) _) = _
  rw [descend_apply]
  exact (Summands.evaluate B (X := X) i x f).trans (eval_pair B (forget I) i f x).symm

theorem from_density (h : Orthogonal B) (A : Presentation B X J) :
    Function.Bijective (evaluation B X) := by
  have e : evaluation B X = (evalAt B (forget I) X).comp (brickCoend B X h).symm.toLinearMap := by
    rw [← brick_evaluation B h]
    apply LinearMap.ext
    intro x
    exact congrArg (evaluation B X) ((brickCoend B X h).apply_symm_apply x).symm
  rw [e]
  exact (reconstruction (forget I) (resolve A)).bijective.comp (brickCoend B X h).symm.bijective

end Incidence.Summands
