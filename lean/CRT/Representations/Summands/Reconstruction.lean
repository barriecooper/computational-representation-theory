module

public import CRT.Representations.Summands.ProbeCoend

/-! # Evaluation, transport and the canonical inverse

Reconstruct vectors as well as arrows. Evaluation sends each probe vector along its attached
map. The split resolution builds an inverse, while naturality explains why changing the
resolution does not change the reconstructed transport.
-/

@[expose] public section
noncomputable section
namespace Incidence.Probes
open CategoryTheory CategoryTheory.Preadditive
universe u
variable {k : Type} [Field k] {C : Type u} [Category.{0} C] [Preadditive C] [Linear k C]
  {T J : Type} {P : T → C} {X Y Z : C}

variable [DecidableEq T] (P) (F : Realization k C)

/-- Evaluate a formal probe pair in the target realization. Functoriality respects the sliding
relations, so this map needs no splitting. -/
def evalAt (X : C) := descend (evaluate P X F)

theorem eval_pair (i : T) (f : P i ⟶ X) (v : F.V (P i)) :
    evalAt P F X ((generators P X F).pair i f v) = F.map f v :=
  descend_apply (evaluate P X F) i f v

/-- Change the target by postcomposing the arrow in each pair. The vector stays at its original
probe. -/
def transport (g : X ⟶ Y) : Coend P X F →ₗ[k] Coend P Y F :=
  descend
    { pair := fun i => ((generators P Y F).pair i).comp ((post (P := P) g).app i)
      slide := by
        intro i j a f v
        change (generators P Y F).pair i ((a ≫ f) ≫ g) v =
          (generators P Y F).pair j (f ≫ g) (F.map a v)
        rw [Category.assoc,(generators P Y F).slide] }

theorem transport_pair (g : X ⟶ Y) (i : T) (f : P i ⟶ X) (v : F.V (P i)) :
    transport P F g ((generators P X F).pair i f v) =
      (generators P Y F).pair i (f ≫ g) v := by
  rw [transport,descend_apply]
  rfl

theorem transport_id (X : C) : transport P F (𝟙 X) = LinearMap.id := by
  apply on_generators
  intro i f v
  rw [transport_pair,Category.comp_id]
  rfl

theorem transport_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    transport P F (f ≫ g) = (transport P F g).comp (transport P F f) := by
  apply on_generators
  intro i a v
  rw [LinearMap.comp_apply,transport_pair,transport_pair,transport_pair,Category.assoc]

theorem natural (g : X ⟶ Y) :
    (evalAt P F Y).comp (transport P F g) = (F.map g).comp (evalAt P F X) := by
  apply on_generators
  intro i f v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,transport_pair,eval_pair,eval_pair,F.comp]

variable {P} [Fintype J] (R : Resolution P X J)

/-- A finite split identity at X makes evaluation a linear equivalence. The quotient identifies
different probe descriptions of the same vector. There is no bound here on the work of
finding the splitting. -/
def reconstruction : Coend P X F ≃ₗ[k] F.V X :=
  LinearEquiv.ofLinearMap (evalAt P F X) (expand (generators P X F) R)
    (by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply,expand,LinearMap.sum_apply,map_sum,eval_pair,
        LinearMap.id_apply,total R F])
    (by
      apply on_generators
      intro i f v
      rw [LinearMap.comp_apply,eval_pair,expand_apply]
      rfl)

/-- Reconstruct before or after applying a morphism. With resolutions at both ends the two
answers agree in the target coend, even if the chosen expansions differ. -/
theorem inverse_natural {L : Type} [Fintype L] (S : Resolution P Y L) (g : X ⟶ Y)
    (x : F.V X) : transport P F g ((reconstruction F R).symm x) =
      (reconstruction F S).symm (F.map g x) := by
  apply (reconstruction F S).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (DFunLike.congr_fun (natural P F g) _).trans
    (congrArg (F.map g) ((reconstruction F R).apply_symm_apply x))

end Incidence.Probes
