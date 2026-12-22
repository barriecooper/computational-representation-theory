module

public import CRT.Representations.Feedback.ChargedLift
public import CRT.Representations.Feedback.ChargedLinear
public import CRT.Algebraic.Deformation.CommonSection

/-!
# Linear coherent representatives of charged residuals

For total linear actions with fixed per-letter fees, use `residualEquiv`
to identify the charged core with the persistent quotient. Then
`linearCriterion` applies the existing common-section obstruction.
For example, a choice of complementary subspace must be stable under
*all* generators. Failure here alone says nothing about nonlinear choices.
-/

@[expose] public section
noncomputable section

namespace Incidence.LinearMessage

open LinearMap Module

variable {F V Y α : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup Y] [Module F Y] (T : α → V →ₗ[F] V) (A : V →ₗ[F] Y)
  (p : α → ℕ)

/-- All states admit all generators at the same letter-dependent prices. -/
abbrev total := licensed T A (fun _ a => some (p a))

/-- Present the residual experiment in linear quotient coordinates. -/
abbrev quotientRunner := total (advance T A) (observe T A) p

/-- The persistent projection commutes with observation, charge and action. -/
theorem packetHom : (total T A p).Hom (quotientRunner T A p) (ker (future T A)).mkQ :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

/-- The charged residual fibres are exactly persistent cosets. -/
theorem code_iff (x y : V) :
    (total T A p).code x = (total T A p).code y ↔
      (ker (future T A)).mkQ x = (ker (future T A)).mkQ y := by
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  exact ⟨fun h => (ordinary T A p x y).mp (congrArg Subtype.val h),
    fun h => Subtype.ext ((ordinary T A p x y).mpr h)⟩

/-- The two quotient carriers correspond canonically. Choice of a preimage
in the construction does not affect the result on any coset. -/
def residualEquiv : (V ⧸ ker (future T A)) ≃ Set.range (total T A p).view where
  toFun q := (total T A p).code (Function.surjInv (ker (future T A)).mkQ_surjective q)
  invFun r := (ker (future T A)).mkQ (Function.surjInv (total T A p).onto r)
  left_inv q := ((code_iff T A p _ _).mp (Function.surjInv_eq (total T A p).onto _)).trans
    (Function.surjInv_eq (ker (future T A)).mkQ_surjective q)
  right_inv r := ((code_iff T A p _ _).mpr
    (Function.surjInv_eq (ker (future T A)).mkQ_surjective _)).trans
    (Function.surjInv_eq (total T A p).onto r)

/-- The comparison sends the message of any state to its actual code. -/
theorem compare_mk (x : V) :
    residualEquiv T A p ((ker (future T A)).mkQ x) = (total T A p).code x :=
  (code_iff T A p _ _).mpr (Function.surjInv_eq (ker (future T A)).mkQ_surjective _)

/-- The bijection respects the full charged experiments, including steps. -/
theorem compareHom :
    (quotientRunner T A p).Hom (total T A p).core (residualEquiv T A p) := by
  have h := (total T A p).core_hom (total T A p).cancel
  constructor
  · intro q
    obtain ⟨x,rfl⟩ := (ker (future T A)).mkQ_surjective q
    rw [compare_mk,h.1]
    rfl
  · intro q a
    obtain ⟨x,rfl⟩ := (ker (future T A)).mkQ_surjective q
    rw [compare_mk,h.2,(packetHom T A p).2]
    change some (p a,(total T A p).code (T a x)) =
      some (p a,residualEquiv T A p ((ker (future T A)).mkQ (T a x)))
    rw [compare_mk]

/-- Exact sequence of the stable invisible kernel, the supplied state
space and its persistent quotient, with the restricted and induced actions. -/
def persistentSequence : Extension.Sequence F α (ker (future T A)) V
    (V ⧸ ker (future T A)) where
  inc := (ker (future T A)).subtype
  π := (ker (future T A)).mkQ
  mono := Subtype.val_injective
  onto := (ker (future T A)).mkQ_surjective
  exactness := by rw [Submodule.ker_mkQ,Submodule.range_subtype]
  lower a := (T a).restrict (invariant T A a)
  act a := (T a,advance T A a)
  left _ _ := rfl
  right _ _ := rfl

/-- A linear section in residual coordinates exists exactly when the joint
defect vanishes. No additional eligibility restriction is imposed here. -/
theorem linearCriterion :
    (persistentSequence T A).obstruction = 0 ↔
      ∃ s : (V ⧸ ker (future T A)) →ₗ[F] V,
        (total T A p).Section (quotientRunner T A p) (ker (future T A)).mkQ (fun _ => True) s := by
  rw [Extension.Sequence.vanishes]
  constructor
  · rintro ⟨s,r,g⟩
    refine ⟨s,ChargedRunner.section_of_edges (packetHom T A p) r (fun _ => trivial) ?_⟩
    intro q a c z e
    change some (p a,advance T A a q) = some (c,z) at e
    cases Option.some.inj e
    exact congrArg (fun v => some (p a,v)) (g a q)
  · rintro ⟨s,g⟩
    refine ⟨s,g.1,fun a q => ?_⟩
    exact (Prod.mk.inj (Option.some.inj (g.2.2.2 q a))).2

/-- On the canonical charged core, require linearity only after reading
the residual in its persistent quotient coordinates. This avoids assuming
an ambient vector space structure on optional answers. -/
theorem coreLinear :
    (persistentSequence T A).obstruction = 0 ↔
      ∃ s : (V ⧸ ker (future T A)) →ₗ[F] V,
        (total T A p).Section (total T A p).core (total T A p).code
          (fun _ => True) (s ∘ (residualEquiv T A p).symm) := by
  rw [linearCriterion T A p]
  let e := residualEquiv T A p
  have h := compareHom T A p
  have sq (x : V) : e ((ker (future T A)).mkQ x) = (total T A p).code x :=
    compare_mk T A p x
  have ob := h.1
  have st := h.2
  change ∀ q, (total T A p).core.see (e q) = _ at ob
  change ∀ q a, (total T A p).core.step (e q) a =
    ((quotientRunner T A p).step q a).map (fun z => (z.1,e z.2)) at st
  constructor
  · rintro ⟨s,r,_,v,w⟩
    refine ⟨s,?_,fun _ => trivial,?_,?_⟩
    · intro y
      change (total T A p).code (s (e.symm y)) = y
      rw [← sq,r,e.apply_symm_apply]
    · intro y
      obtain ⟨q,rfl⟩ := e.surjective y
      change (total T A p).see (s (e.symm (e q))) = _
      rw [e.symm_apply_apply,v,ob]
    · intro y a
      obtain ⟨q,rfl⟩ := e.surjective y
      change (total T A p).step (s (e.symm (e q))) a =
        ((total T A p).core.step (e q) a).map (fun z => (z.1,s (e.symm z.2)))
      simp [st,w,Option.map_map,Function.comp_def]
  · rintro ⟨s,r,_,v,w⟩
    refine ⟨s,?_,fun _ => trivial,?_,?_⟩
    · intro q
      apply e.injective
      rw [sq]
      have t := r (e q)
      change (total T A p).code (s (e.symm (e q))) = e q at t
      rwa [e.symm_apply_apply] at t
    · intro q
      have t := v (e q)
      change (total T A p).see (s (e.symm (e q))) = _ at t
      rwa [e.symm_apply_apply,ob] at t
    · intro q a
      have t := w (e q) a
      change (total T A p).step (s (e.symm (e q))) a =
        ((total T A p).core.step (e q) a).map (fun z => (z.1,s (e.symm z.2))) at t
      simpa [st,Option.map_map,Function.comp_def] using t

end Incidence.LinearMessage
