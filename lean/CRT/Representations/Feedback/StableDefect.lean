module

public import CRT.Representations.Feedback.WalkDefect

/-!
# Persistent path-independent messages

The same interval handles a sum of legally compared directed differences
or all loop differences. The lower endpoint generates forced identifications.
The upper endpoint is the existing optimal persistent message kernel.
-/

@[expose] public section

noncomputable section
namespace Incidence.Connection

open LinearMap Module LinearMessage

variable {F V Y : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup Y] [Module F Y]

variable {α β : Type} (T : α → Module.End F V) (A : V →ₗ[F] Y)
  (W N : Submodule F V)

/-- Force exactly the identifications required by defect removal and reusability. -/
def closure : Submodule F V := sInf {L | W ≤ L ∧ Stable T L}

/-- Every initial defect is forced. -/
theorem seed : W ≤ closure T W := le_sInf fun _ h => h.1

/-- The forced identifications are stable. -/
theorem closed : Stable T (closure T W) := by
  intro a x hx
  exact Submodule.mem_sInf.mpr fun L h => h.2 a (Submodule.mem_sInf.mp hx L h)

/-- An encoder kills the defects, admits updates on its image and supplies the reader
exactly when its kernel lies in the stable part of the interval. -/
theorem interval {M : Type} [AddCommGroup M] [Module F M] (E : V →ₗ[F] M) :
    (W ≤ ker E ∧ (∀ a, ∃ U : range E →ₗ[F] range E,
      ∀ x, U (E.rangeRestrict x) = E.rangeRestrict (T a x)) ∧ Supplies E A) ↔
    closure T W ≤ ker E ∧ Stable T (ker E) ∧ ker E ≤ ker (future T A) := by
  rw [updates,factor]
  exact ⟨fun ⟨h,s,k⟩ => ⟨sInf_le ⟨h,s⟩,s,largest T A _ k s⟩,
    fun ⟨h,s,k⟩ => ⟨(seed T W).trans h,s,k.trans (now T A)⟩⟩

/-- Testing either endpoint decides feasibility even for an empty interval. -/
theorem feasible :
    (∃ L, W ≤ L ∧ Stable T L ∧ L ≤ ker A) ↔ W ≤ ker (future T A) := by
  constructor
  · rintro ⟨L,h,s,k⟩
    exact h.trans (largest T A L k s)
  · exact fun h => ⟨_,h,invariant T A,now T A⟩

/-- Equivalent forward test by the smallest stable hull. -/
theorem forward : closure T W ≤ ker A ↔ W ≤ ker (future T A) := by
  refine ⟨fun k => (feasible T A W).mp ⟨_,seed T W,closed T W,k⟩,fun k => ?_⟩
  exact le_trans (sInf_le (s := {L | W ≤ L ∧ Stable T L}) ⟨k,invariant T A⟩) (now T A)

/-- Updates at any stable kernel. -/
def step (s : Stable T N) (a : α) := N.mapQ N (T a) (s a)

/-- Unique comparison along any inclusion of stable kernels, in particular out of
the lower endpoint and into the upper one. All squares commute on the whole quotient. -/
theorem between (L : Submodule F V) (s : Stable T N) (u : Stable T L) (h : N ≤ L) :
    ∃! q : (V ⧸ N) →ₗ[F] (V ⧸ L), Function.Surjective q ∧
      (∀ x, q (N.mkQ x) = L.mkQ x) ∧ ∀ a z, q (step T N s a z) = step T L u a (q z) := by
  refine ⟨N.mapQ L LinearMap.id h,⟨?_,fun _ => rfl,?_⟩,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := L.mkQ_surjective y
    exact ⟨N.mkQ x,rfl⟩
  · intro a z
    obtain ⟨x,rfl⟩ := N.mkQ_surjective z
    rfl
  · intro q hq
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := N.mkQ_surjective z
    exact hq.2.1 x

/-- Enlarging the update menu grows the lower endpoint. -/
theorem moreSteps (U : β → Module.End F V) (inc : ∀ a, ∃ b, T a = U b) :
    closure T W ≤ closure U W := by
  refine sInf_le ⟨seed U W,?_⟩
  intro a
  obtain ⟨b,h⟩ := inc a
  rw [h]
  exact closed U W b

/-- More observations or updates shrink the upper endpoint. -/
theorem moreTests {Z : Type} [AddCommGroup Z] [Module F Z]
    (U : β → Module.End F V) (B : V →ₗ[F] Z)
    (inc : ∀ a, ∃ b, T a = U b) (reads : ker B ≤ ker A) :
    ker (future U B) ≤ ker (future T A) := by
  apply largest T A _ ((now U B).trans reads)
  intro a
  obtain ⟨b,h⟩ := inc a
  rw [h]
  exact invariant U B b

variable [FiniteDimensional F V]

/-- Failure for a family of legal pairs yields an actual pair, common input and
short separating continuation, even if the initial failure involved a sum. -/
theorem separate {X J : Type} [AddCommGroup X] [Module F X]
    (P Q : J → X →ₗ[F] V) :
    (¬ (⨆ j, defect (P j) (Q j)) ≤ ker (future T A)) ↔
    ∃ j x, ∃ w : List α, w.length ≤ finrank F (ker A) ∧
      A (run T w (P j x)) ≠ A (run T w (Q j x)) := by
  rw [← finite_test,iSup_le_iff]
  constructor
  · intro h
    by_contra! bad
    apply h
    intro j
    rintro _ ⟨x,rfl⟩
    apply (horizon _ _ _ _).mpr
    intro w hw
    change A (run T w (P j x - Q j x)) = 0
    rw [map_sub,map_sub,sub_eq_zero]
    exact bad j x w hw
  · rintro ⟨j,x,w,l,d⟩ h
    have m := (horizon T A _ _).mp (h j ⟨x,rfl⟩) w l
    exact d (by simpa [sub_eq_zero] using m)

/-- The least reusable width, with the path constraint imposed on the same packet. -/
theorem optimum (ok : W ≤ ker (future T A)) :
    IsLeast {k : ℕ | ∃ E : V →ₗ[F] (Fin k → F),
      W ≤ ker E ∧ Stable T (ker E) ∧ Supplies E A} (price (future T A)) := by
  obtain ⟨h,s⟩ := persistent_packet T A
  refine ⟨⟨packet (future T A),by rwa [packet_ker],s,h⟩,?_⟩
  rintro k ⟨E,_,u,g⟩
  exact width _ E ((factor _ _).mpr (largest T A _ ((factor _ _).mp g) u))

end Incidence.Connection
