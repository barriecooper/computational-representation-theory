module

public import CRT.Algebraic.Deformation.StagedAction

/-!
# One correction for a family of section equations

Given an exact sequence and matching generator actions, ask whether a
single linear right inverse intertwines every generator. Start with
`Sequence.vanishes`. It tests whether the errors of any initial lift lie
in the image of one shared correction operator. Solving each row with
its own correction need not give a common section.
-/

@[expose] public section
noncomputable section
namespace Incidence.Extension
open LinearMap
variable {K I N E Q : Type} [Field K] [AddCommGroup N] [Module K N]
  [AddCommGroup E] [Module K E] [AddCommGroup Q] [Module K Q]

/-- An operator on the extension together with its proposed quotient action. -/
abbrev Pair (K E Q : Type) [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup Q] [Module K Q] := Module.End K E × Module.End K Q

/-- The lift followed by the extension action agrees with acting before lifting. -/
def Commutes (a : Pair K E Q) (s : Q →ₗ[K] E) := ∀ q, a.1 (s q) = s (a.2 q)

/-- One linear right inverse works for every supplied generator. -/
def Common (π : E →ₗ[K] Q) (a : I → Pair K E Q) :=
  ∃ s : Q →ₗ[K] E, (∀ q, π (s q) = q) ∧ ∀ i, Commutes (a i) s

/-- Quantifiers reversed: a fresh section may be chosen for each algebra element. -/
def Separate (π : E →ₗ[K] Q) (a : I → Pair K E Q) :=
  ∀ b ∈ Algebra.adjoin K (Set.range a), ∃ s : Q →ₗ[K] E,
    (∀ q, π (s q) = q) ∧ Commutes b s

/-- Intertwining the generators suffices for their entire unital algebra. -/
theorem generated {a : I → Pair K E Q} {s : Q →ₗ[K] E}
    (h : ∀ i, Commutes (a i) s) (b) (hb : b ∈ Algebra.adjoin K (Set.range a)) :
    Commutes b s := by
  induction hb using Algebra.adjoin_induction with
  | mem _ m => obtain ⟨i,rfl⟩ := m; exact h i
  | algebraMap c => exact fun q => (map_smul s c q).symm
  | add x y _ _ u v =>
    intro q
    change x.1 (s q) + y.1 (s q) = s (x.2 q + y.2 q)
    rw [u q,v q,map_add]
  | mul x y _ _ u v =>
    intro q
    exact (congrArg x.1 (v q)).trans (u _)

/-- A common lift can be reused for every individual algebra element. -/
theorem Common.separate {π : E →ₗ[K] Q} {a : I → Pair K E Q} (h : Common π a) :
    Separate π a := by
  obtain ⟨s,r,c⟩ := h
  exact fun b m => ⟨s,r,generated c b m⟩

/-- Exactness and the two generator squares. No free-algebra or group
hypothesis is imposed on the supplied operators. -/
structure Sequence (K I N E Q : Type) [Field K] [AddCommGroup N] [Module K N]
    [AddCommGroup E] [Module K E] [AddCommGroup Q] [Module K Q] where
  inc : N →ₗ[K] E
  π : E →ₗ[K] Q
  mono : Function.Injective inc
  onto : Function.Surjective π
  exactness : ker π = range inc
  lower : I → Module.End K N
  act : I → Pair K E Q
  left : ∀ i n, (act i).1 (inc n) = inc (lower i n)
  right : ∀ i x, π ((act i).1 x) = (act i).2 (π x)

namespace Sequence
variable (S : Sequence K I N E Q)

/-- The single coboundary operator has one shared domain across all rows. -/
def boundary : (Q →ₗ[K] N) →ₗ[K] (I → Q →ₗ[K] N) where
  toFun h i := (S.lower i).comp h - h.comp (S.act i).2
  map_add' h k := by ext; simp; abel
  map_smul' c h := by ext; simp [smul_sub]

/-- Choose an initial linear right inverse, with no equivariance requirement. -/
def lift : Q →ₗ[K] E :=
  (S.π.exists_rightInverse_of_surjective (range_eq_top.mpr S.onto)).choose

/-- Projection recovers the original quotient vector after the initial lift. -/
theorem lift_eq (q : Q) : S.π (S.lift q) = q :=
  DFunLike.congr_fun (S.π.exists_rightInverse_of_surjective (range_eq_top.mpr S.onto)).choose_spec q

/-- Choose a retraction of the inclusion to express errors in kernel coordinates. -/
def back : E →ₗ[K] N :=
  (S.inc.exists_leftInverse_of_injective (ker_eq_bot.mpr S.mono)).choose

/-- The retraction recovers exact coordinates on vectors killed by projection. -/
theorem recover {x : E} (h : S.π x = 0) : S.inc (S.back x) = x := by
  obtain ⟨n,rfl⟩ := show x ∈ range S.inc by rw [← S.exactness,mem_ker]; exact h
  exact congrArg S.inc (DFunLike.congr_fun
    (S.inc.exists_leftInverse_of_injective (ker_eq_bot.mpr S.mono)).choose_spec n)

/-- Every included vector is invisible to the quotient. -/
theorem zero_inc (n : N) : S.π (S.inc n) = 0 := by
  rw [← mem_ker,S.exactness]
  exact ⟨n,rfl⟩

/-- Record the failure to intertwine in kernel coordinates for each generator. -/
def error (s : Q →ₗ[K] E) (i : I) : Q →ₗ[K] N :=
  S.back.comp (((S.act i).1.comp s) - s.comp (S.act i).2)

/-- For a right inverse the discrepancy really belongs to the included kernel. -/
theorem factor {s : Q →ₗ[K] E} (hs : ∀ q, S.π (s q) = q) (i : I) (q : Q) :
    S.inc (S.error s i q) = (S.act i).1 (s q) - s ((S.act i).2 q) :=
  S.recover (x := (S.act i).1 (s q) - s ((S.act i).2 q)) (by simp [S.right,hs])

/-- Changing the section changes the error by one common coboundary. -/
theorem difference {s t : Q →ₗ[K] E} (hs : ∀ q, S.π (s q) = q)
    (ht : ∀ q, S.π (t q) = q) :
    S.error s - S.error t ∈ range S.boundary := by
  let h := S.back.comp (s-t)
  have e (q) : S.inc (h q) = s q - t q :=
    S.recover (x := s q - t q) (by rw [map_sub,hs,ht,sub_self])
  refine ⟨h,?_⟩
  ext i q
  apply S.mono
  change S.inc (S.lower i (h q) - h ((S.act i).2 q)) =
    S.inc (S.error s i q - S.error t i q)
  rw [map_sub,map_sub,← S.left,e,e,map_sub,S.factor hs,S.factor ht]
  abel

/-- An ambient cokernel class represented by a relation-compatible family. -/
def obstruction := (range S.boundary).mkQ (S.error S.lift)

/-- The same cokernel class results from every initial right inverse. -/
theorem independent {s : Q →ₗ[K] E} (hs : ∀ q, S.π (s q) = q) :
    (range S.boundary).mkQ (S.error s) = S.obstruction := by
  rw [obstruction,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact S.difference hs S.lift_eq

/-- The joint defect vanishes exactly when a single linear section respects all actions. -/
theorem vanishes : S.obstruction = 0 ↔ Common S.π S.act := by
  constructor
  · rw [obstruction,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    rintro ⟨h,e⟩
    refine ⟨S.lift - S.inc.comp h, fun q => ?_, fun i q => ?_⟩
    · simp [S.lift_eq,S.zero_inc]
    · have a := congrArg S.inc (DFunLike.congr_fun (congrFun e i) q)
      change S.inc (S.lower i (h q) - h ((S.act i).2 q)) = S.inc (S.error S.lift i q) at a
      rw [map_sub,← S.left,S.factor S.lift_eq] at a
      change (S.act i).1 (S.lift q - S.inc (h q)) = S.lift ((S.act i).2 q) - S.inc (h ((S.act i).2 q))
      rw [map_sub]
      rw [← sub_eq_zero] at a ⊢
      refine Eq.trans ?_ (congrArg Neg.neg a |>.trans (neg_zero))
      abel
  · rintro ⟨s,hs,c⟩
    have z : S.error s = 0 := by
      ext i q
      apply S.mono
      change S.inc (S.error s i q) = S.inc 0
      rw [S.factor hs,c i q,sub_self,map_zero]
    rw [← S.independent hs,z,map_zero]

end Sequence
end Incidence.Extension
