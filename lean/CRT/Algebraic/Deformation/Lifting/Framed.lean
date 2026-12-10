module

public import CRT.Algebraic.Feedback.Singular

@[expose] public section

namespace Incidence.Linearized

variable {R V W P Y : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup P] [Module R P] [AddCommGroup Y] [Module R Y]

/-- The permitted forcing and the direct readout are independent of the
internal state equation. -/
structure System (R V W P Y : Type*) [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [AddCommGroup P] [Module R P] [AddCommGroup Y] [Module R Y] where
  state : V →ₗ[R] W
  forcing : P →ₗ[R] W
  observe : V →ₗ[R] Y
  direct : P →ₗ[R] Y

variable (F : System R V W P Y)

def System.obstruction : P →ₗ[R] W ⧸ LinearMap.range F.state :=
  (LinearMap.range F.state).mkQ.comp F.forcing

abbrev System.Lift (p : P) := AffineFeedback.Fibre F.state (F.forcing p)

theorem System.lift_iff (p : P) : Nonempty (F.Lift p) ↔ F.obstruction p = 0 :=
  (AffineFeedback.forcingClass_eq_zero_iff F.state (F.forcing p)).symm

def System.ambiguity : Submodule R Y := LinearMap.range (F.observe.comp (LinearMap.ker F.state).subtype)

theorem System.attainable_iff {p : P} (base : F.Lift p) (y : Y) :
    (∃ v : F.Lift p, F.observe v.val + F.direct p = y) ↔
      y - (F.observe base.val + F.direct p) ∈ F.ambiguity :=
  AffineFeedback.attainable_iff F.state F.observe base (F.direct p) y

abbrev System.Admissible := LinearMap.ker F.obstruction

theorem System.projected_output_eq {p : P} (v w : F.Lift p) :
    F.ambiguity.mkQ (F.observe v.val + F.direct p) =
      F.ambiguity.mkQ (F.observe w.val + F.direct p) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero F.ambiguity).mpr
  have hk : v.val - w.val ∈ LinearMap.ker F.state := by
    apply LinearMap.mem_ker.mpr
    rw [map_sub, v.property, w.property, sub_self]
  refine ⟨⟨v.val - w.val, hk⟩, ?_⟩
  change F.observe (v.val - w.val) = _
  rw [map_sub, add_sub_add_right_eq_sub]

noncomputable def System.chooseLift (p : F.Admissible) : F.Lift p.val :=
  Classical.choice ((F.lift_iff p.val).mpr (LinearMap.mem_ker.mp p.property))

/-- The output modulo invisible choices of state is canonical on admissible
parameters, even though the construction uses an arbitrary lift. -/
noncomputable def System.response : F.Admissible →ₗ[R] Y ⧸ F.ambiguity where
  toFun p := F.ambiguity.mkQ (F.observe (F.chooseLift p).val + F.direct p.val)
  map_add' p q := by
    let lift : F.Lift (p + q).val :=
      ⟨(F.chooseLift p).val + (F.chooseLift q).val, by
        change F.state (_ + _) = F.forcing (p.val + q.val)
        rw [map_add, map_add, (F.chooseLift p).property, (F.chooseLift q).property]⟩
    rw [F.projected_output_eq (F.chooseLift (p + q)) lift]
    simp only [lift, Submodule.coe_add, map_add]
    abel
  map_smul' a p := by
    let lift : F.Lift (a • p).val :=
      ⟨a • (F.chooseLift p).val, by
        change F.state (a • _) = F.forcing (a • p.val)
        rw [map_smul, map_smul, (F.chooseLift p).property]⟩
    rw [F.projected_output_eq (F.chooseLift (a • p)) lift]
    simp only [lift, Submodule.coe_smul, map_smul, RingHom.id_apply]
    rw [← smul_add, map_smul]

theorem System.response_eq (p : F.Admissible) (v : F.Lift p.val) :
    F.response p = F.ambiguity.mkQ (F.observe v.val + F.direct p.val) :=
  F.projected_output_eq (F.chooseLift p) v

def System.eliminate (e : V ≃ₗ[R] W) : P →ₗ[R] Y :=
  F.direct + F.observe.comp (e.symm.toLinearMap.comp F.forcing)

theorem System.eliminate_eq (e : V ≃ₗ[R] W) (he : e.toLinearMap = F.state)
    (p : P) (v : F.Lift p) : F.eliminate e p = F.observe v.val + F.direct p := by
  have hv : e v.val = F.forcing p := by
    change e.toLinearMap v.val = _
    rw [he, v.property]
  simp [System.eliminate, ← hv, add_comm]

section Comparison

variable {V' W' P' Y' : Type*}
  [AddCommGroup V'] [Module R V'] [AddCommGroup W'] [Module R W']
  [AddCommGroup P'] [Module R P'] [AddCommGroup Y'] [Module R Y']

/-- A comparison transports both equations and readouts by specified
linear maps. It need not be invertible or preserve cost. -/
structure System.Map (G : System R V' W' P' Y') where
  states : V →ₗ[R] V'
  targets : W →ₗ[R] W'
  parameters : P →ₗ[R] P'
  observations : Y →ₗ[R] Y'
  state_square : G.state.comp states = targets.comp F.state
  forcing_square : G.forcing.comp parameters = targets.comp F.forcing
  observe_square : G.observe.comp states = observations.comp F.observe
  direct_square : G.direct.comp parameters = observations.comp F.direct

variable {F} {G : System R V' W' P' Y'} (T : F.Map G)

def System.Map.lift {p : P} (v : F.Lift p) : G.Lift (T.parameters p) :=
  ⟨T.states v.val, by
    calc
      _ = T.targets (F.state v.val) := LinearMap.congr_fun T.state_square v.val
      _ = _ := by rw [v.property]; exact (LinearMap.congr_fun T.forcing_square p).symm⟩

theorem System.Map.readout {p : P} (v : F.Lift p) :
    G.observe (T.lift v).val + G.direct (T.parameters p) =
      T.observations (F.observe v.val + F.direct p) := by
  rw [map_add]
  exact congrArg₂ (· + ·) (LinearMap.congr_fun T.observe_square v.val)
    (LinearMap.congr_fun T.direct_square p)

def System.Map.cokernel :
    (W ⧸ LinearMap.range F.state) →ₗ[R] (W' ⧸ LinearMap.range G.state) :=
  (LinearMap.range F.state).mapQ (LinearMap.range G.state) T.targets (by
    rintro _ ⟨v, rfl⟩
    exact ⟨T.states v, LinearMap.congr_fun T.state_square v⟩)

theorem System.Map.obstruction_natural (p : P) :
    T.cokernel (F.obstruction p) = G.obstruction (T.parameters p) := by
  change Submodule.Quotient.mk (T.targets (F.forcing p)) = Submodule.Quotient.mk _
  exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun T.forcing_square p).symm

end Comparison

end Incidence.Linearized
