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

/-- The output modulo the readout changes induced by the state kernel is canonical on admissible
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

/-- The attainable relation represented over the admissible parameter submodule. -/
noncomputable def System.relation : Submodule R (F.Admissible × Y) :=
  LinearMap.ker ((F.response.comp (LinearMap.fst R _ _)) -
    (F.ambiguity.mkQ.comp (LinearMap.snd R _ _)))

theorem System.mem_relation (p : F.Admissible) (y : Y) :
    (p, y) ∈ F.relation ↔ ∃ v : F.Lift p.val, F.observe v.val + F.direct p.val = y := by
  change F.response p - F.ambiguity.mkQ y = 0 ↔ _
  rw [sub_eq_zero, F.response_eq p (F.chooseLift p), F.attainable_iff (F.chooseLift p)]
  rw [eq_comm, ← sub_eq_zero, ← map_sub]
  exact Submodule.Quotient.mk_eq_zero _

theorem System.relation_zero_parameter (y : Y) :
    (0, y) ∈ F.relation ↔ y ∈ F.ambiguity := by
  change F.response 0 - F.ambiguity.mkQ y = 0 ↔ _
  rw [map_zero, zero_sub, neg_eq_zero]
  exact Submodule.Quotient.mk_eq_zero _

theorem System.relation_projects_onto (p : F.Admissible) : ∃ y, (p, y) ∈ F.relation :=
  ⟨_, (F.mem_relation _ _).mpr ⟨F.chooseLift p, rfl⟩⟩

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

def System.Map.kernel : LinearMap.ker F.state →ₗ[R] LinearMap.ker G.state :=
  (T.states.comp (LinearMap.ker F.state).subtype).codRestrict _ fun v => by
    apply LinearMap.mem_ker.mpr
    change (G.state.comp T.states) v.val = 0
    rw [T.state_square, LinearMap.comp_apply, LinearMap.mem_ker.mp v.property, map_zero]

def System.Map.admissible : F.Admissible →ₗ[R] G.Admissible :=
  (T.parameters.comp F.Admissible.subtype).codRestrict _ fun p => by
    apply LinearMap.mem_ker.mpr
    change G.obstruction (T.parameters p.val) = 0
    rw [← T.obstruction_natural, LinearMap.mem_ker.mp p.property, map_zero]

theorem System.Map.mapsAmbiguity : F.ambiguity ≤ G.ambiguity.comap T.observations := by
  rintro _ ⟨v, rfl⟩
  exact ⟨T.kernel v, LinearMap.congr_fun T.observe_square v.val⟩

def System.Map.outputQuotient : (Y ⧸ F.ambiguity) →ₗ[R] (Y' ⧸ G.ambiguity) :=
  F.ambiguity.mapQ G.ambiguity T.observations T.mapsAmbiguity

theorem System.Map.response_natural :
    G.response.comp T.admissible = T.outputQuotient.comp F.response := by
  ext p
  change G.response (T.admissible p) = T.outputQuotient (F.response p)
  rw [G.response_eq (T.admissible p) (T.lift (F.chooseLift p)),
    F.response_eq p (F.chooseLift p)]
  exact congrArg G.ambiguity.mkQ (T.readout (F.chooseLift p))

def System.Map.id (F : System R V W P Y) : F.Map F where
  states := LinearMap.id
  targets := LinearMap.id
  parameters := LinearMap.id
  observations := LinearMap.id
  state_square := by simp
  forcing_square := by simp
  observe_square := by simp
  direct_square := by simp

variable {V'' W'' P'' Y'' : Type*}
  [AddCommGroup V''] [Module R V''] [AddCommGroup W''] [Module R W'']
  [AddCommGroup P''] [Module R P''] [AddCommGroup Y''] [Module R Y'']
  {H : System R V'' W'' P'' Y''}

def System.Map.comp (U : G.Map H) : F.Map H where
  states := U.states.comp T.states
  targets := U.targets.comp T.targets
  parameters := U.parameters.comp T.parameters
  observations := U.observations.comp T.observations
  state_square := by rw [← LinearMap.comp_assoc, U.state_square, LinearMap.comp_assoc,
    T.state_square, ← LinearMap.comp_assoc]
  forcing_square := by rw [← LinearMap.comp_assoc, U.forcing_square, LinearMap.comp_assoc,
    T.forcing_square, ← LinearMap.comp_assoc]
  observe_square := by rw [← LinearMap.comp_assoc, U.observe_square, LinearMap.comp_assoc,
    T.observe_square, ← LinearMap.comp_assoc]
  direct_square := by rw [← LinearMap.comp_assoc, U.direct_square, LinearMap.comp_assoc,
    T.direct_square, ← LinearMap.comp_assoc]

@[simp] theorem System.Map.comp_lift (U : G.Map H) {p : P} (v : F.Lift p) :
    (T.comp U).lift v = U.lift (T.lift v) := rfl

@[simp] theorem System.Map.comp_kernel (U : G.Map H) :
    (T.comp U).kernel = U.kernel.comp T.kernel := rfl

@[simp] theorem System.Map.comp_admissible (U : G.Map H) :
    (T.comp U).admissible = U.admissible.comp T.admissible := rfl

@[simp] theorem System.Map.comp_cokernel (U : G.Map H) :
    (T.comp U).cokernel = U.cokernel.comp T.cokernel := by
  apply Submodule.linearMap_qext
  rfl

@[simp] theorem System.Map.comp_outputQuotient (U : G.Map H) :
    (T.comp U).outputQuotient = U.outputQuotient.comp T.outputQuotient := by
  apply Submodule.linearMap_qext
  rfl

@[simp] theorem System.Map.id_comp : (System.Map.id F).comp T = T := by
  cases T
  rfl

@[simp] theorem System.Map.comp_id : T.comp (System.Map.id G) = T := by
  cases T
  rfl

@[simp] theorem System.Map.id_kernel : (System.Map.id F).kernel = LinearMap.id := rfl

@[simp] theorem System.Map.id_admissible :
    (System.Map.id F).admissible = LinearMap.id := rfl

@[simp] theorem System.Map.id_cokernel : (System.Map.id F).cokernel = LinearMap.id := by
  apply Submodule.linearMap_qext
  rfl

@[simp] theorem System.Map.id_outputQuotient :
    (System.Map.id F).outputQuotient = LinearMap.id := by
  apply Submodule.linearMap_qext
  rfl

theorem System.Map.relation_transport {p : F.Admissible} {y : Y}
    (h : (p, y) ∈ F.relation) : (T.admissible p, T.observations y) ∈ G.relation := by
  obtain ⟨v, rfl⟩ := (F.mem_relation p y).mp h
  exact (G.mem_relation _ _).mpr ⟨T.lift v, T.readout v⟩

/-- Two comparisons inverse on every part of the framed data. -/
structure System.Iso (F : System R V W P Y) (G : System R V' W' P' Y') where
  forward : F.Map G
  backward : G.Map F
  left_inv : forward.comp backward = System.Map.id F
  right_inv : backward.comp forward = System.Map.id G

def System.Iso.kernel (e : F.Iso G) : LinearMap.ker F.state ≃ₗ[R] LinearMap.ker G.state :=
  LinearEquiv.ofLinearMap e.forward.kernel e.backward.kernel
    (by rw [← System.Map.comp_kernel, e.right_inv, System.Map.id_kernel])
    (by rw [← System.Map.comp_kernel, e.left_inv, System.Map.id_kernel])

def System.Iso.admissible (e : F.Iso G) : F.Admissible ≃ₗ[R] G.Admissible :=
  LinearEquiv.ofLinearMap e.forward.admissible e.backward.admissible
    (by rw [← System.Map.comp_admissible, e.right_inv, System.Map.id_admissible])
    (by rw [← System.Map.comp_admissible, e.left_inv, System.Map.id_admissible])

def System.Iso.cokernel (e : F.Iso G) : (W ⧸ LinearMap.range F.state) ≃ₗ[R] (W' ⧸ LinearMap.range G.state) :=
  LinearEquiv.ofLinearMap e.forward.cokernel e.backward.cokernel
    (by rw [← System.Map.comp_cokernel, e.right_inv, System.Map.id_cokernel])
    (by rw [← System.Map.comp_cokernel, e.left_inv, System.Map.id_cokernel])

def System.Iso.outputQuotient (e : F.Iso G) : (Y ⧸ F.ambiguity) ≃ₗ[R] (Y' ⧸ G.ambiguity) :=
  LinearEquiv.ofLinearMap e.forward.outputQuotient e.backward.outputQuotient
    (by rw [← System.Map.comp_outputQuotient, e.right_inv, System.Map.id_outputQuotient])
    (by rw [← System.Map.comp_outputQuotient, e.left_inv, System.Map.id_outputQuotient])

end Comparison

end Incidence.Linearized
