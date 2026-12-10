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

/-- Attainability at an arbitrary parameter, including inadmissible parameters. -/
def System.Attains (p : P) (y : Y) : Prop :=
  ∃ v : F.Lift p, F.observe v.val + F.direct p = y

theorem System.attains_iff_relation (p : P) (y : Y) :
    F.Attains p y ↔ ∃ a : F.Admissible, a.val = p ∧ (a, y) ∈ F.relation := by
  constructor
  · rintro ⟨v, hv⟩
    let a : F.Admissible := ⟨p, LinearMap.mem_ker.mpr ((F.lift_iff p).mp ⟨v⟩)⟩
    exact ⟨a, rfl, (F.mem_relation a y).mpr ⟨v, hv⟩⟩
  · rintro ⟨a, rfl, h⟩
    exact (F.mem_relation a y).mp h

section Series

variable {U Z O : Type*} [AddCommGroup U] [Module R U]
  [AddCommGroup Z] [Module R Z] [AddCommGroup O] [Module R O]
  (G : System R U Z Y O)

/-- The state stores the upstream state, shared observation and downstream state.
The middle residual enforces the upstream readout equation. -/
def System.series : System R (V × Y × U) (W × Y × Z) P O where
  state :=
    (F.state.comp (LinearMap.fst R V (Y × U))).prod
      (((LinearMap.fst R Y U).comp (LinearMap.snd R V (Y × U)) -
          F.observe.comp (LinearMap.fst R V (Y × U))).prod
        ((-G.forcing).coprod G.state |>.comp (LinearMap.snd R V (Y × U))))
  forcing := F.forcing.prod (F.direct.prod 0)
  observe := (G.direct.coprod G.observe).comp (LinearMap.snd R V (Y × U))
  direct := 0

theorem System.series_attains (p : P) (o : O) :
    (F.series G).Attains p o ↔ ∃ y, F.Attains p y ∧ G.Attains y o := by
  constructor
  · rintro ⟨⟨⟨v, y, u⟩, h⟩, ho⟩
    change (F.state v, y - F.observe v, -G.forcing y + G.state u) =
      (F.forcing p, F.direct p, 0) at h
    change G.direct y + G.observe u + 0 = o at ho
    refine ⟨y, ⟨⟨v, congrArg Prod.fst h⟩, ?_⟩, ⟨⟨u, ?_⟩, ?_⟩⟩
    · have hm := congrArg (fun x : W × Y × Z => x.2.1) h
      exact ((sub_eq_iff_eq_add.mp hm).trans (add_comm _ _)).symm
    · have hz := congrArg (fun x : W × Y × Z => x.2.2) h
      exact (neg_add_eq_zero.mp hz).symm
    · simpa [add_comm] using ho
  · rintro ⟨y, ⟨v, hv⟩, ⟨u, hu⟩⟩
    refine ⟨⟨(v.val, y, u.val), ?_⟩, ?_⟩
    · change (F.state v.val, y - F.observe v.val, -G.forcing y + G.state u.val) =
        (F.forcing p, F.direct p, 0)
      rw [v.property, u.property, neg_add_cancel, ← hv]
      simp
    · change G.direct y + G.observe u.val + 0 = o
      simpa [add_comm] using hu

/-- When the upstream state equation is invertible, retain the actual
downstream state and eliminate the upstream state and shared value. -/
def System.seriesLiftEliminate (e : V ≃ₗ[R] W) (he : e.toLinearMap = F.state) (p : P) :
    (F.series G).Lift p ≃ G.Lift (F.eliminate e p) where
  toFun x := ⟨x.val.2.2, by
    have h := x.property
    change (F.state x.val.1, x.val.2.1 - F.observe x.val.1,
        -G.forcing x.val.2.1 + G.state x.val.2.2) =
      (F.forcing p, F.direct p, 0) at h
    have h1 : F.state x.val.1 = F.forcing p := congrArg Prod.fst h
    have h2 : x.val.2.1 - F.observe x.val.1 = F.direct p :=
      congrArg (fun a : W × Y × Z => a.2.1) h
    have h3 : -G.forcing x.val.2.1 + G.state x.val.2.2 = 0 :=
      congrArg (fun a : W × Y × Z => a.2.2) h
    have hy : x.val.2.1 = F.eliminate e p :=
      (sub_eq_iff_eq_add.mp h2).trans ((add_comm _ _).trans (F.eliminate_eq e he p ⟨_, h1⟩).symm)
    exact (neg_add_eq_zero.mp h3).symm.trans (congrArg G.forcing hy)⟩
  invFun u := ⟨(e.symm (F.forcing p), F.eliminate e p, u.val), by
    change (F.state (e.symm (F.forcing p)), F.eliminate e p - F.observe (e.symm (F.forcing p)),
        -G.forcing (F.eliminate e p) + G.state u.val) =
      (F.forcing p, F.direct p, 0)
    have hv : F.state (e.symm (F.forcing p)) = F.forcing p := by
      rw [← he]; exact e.apply_symm_apply _
    rw [u.property, neg_add_cancel, hv, F.eliminate_eq e he p ⟨_, hv⟩]
    simp⟩
  left_inv x := by
    apply Subtype.ext
    have h := x.property
    change (F.state x.val.1, x.val.2.1 - F.observe x.val.1,
        -G.forcing x.val.2.1 + G.state x.val.2.2) =
      (F.forcing p, F.direct p, 0) at h
    have h1 : F.state x.val.1 = F.forcing p := congrArg Prod.fst h
    have h2 : x.val.2.1 - F.observe x.val.1 = F.direct p :=
      congrArg (fun a : W × Y × Z => a.2.1) h
    apply Prod.ext
    · change e.symm (F.forcing p) = x.val.1
      apply e.injective
      rw [e.apply_symm_apply]
      exact h1.symm.trans (LinearMap.congr_fun he.symm x.val.1)
    · apply Prod.ext
      · change F.eliminate e p = x.val.2.1
        rw [F.eliminate_eq e he p ⟨_, h1⟩]
        exact ((sub_eq_iff_eq_add.mp h2).trans (add_comm _ _)).symm
      · rfl
  right_inv _ := rfl

theorem System.seriesLiftEliminate_readout (e : V ≃ₗ[R] W) (he : e.toLinearMap = F.state)
    (p : P) (x : (F.series G).Lift p) :
    (F.series G).observe x.val + (F.series G).direct p =
      G.observe (F.seriesLiftEliminate G e he p x).val + G.direct (F.eliminate e p) := by
  have h := x.property
  change (F.state x.val.1, x.val.2.1 - F.observe x.val.1,
      -G.forcing x.val.2.1 + G.state x.val.2.2) =
    (F.forcing p, F.direct p, 0) at h
  have h1 : F.state x.val.1 = F.forcing p := congrArg Prod.fst h
  have h2 : x.val.2.1 - F.observe x.val.1 = F.direct p :=
    congrArg (fun a : W × Y × Z => a.2.1) h
  change G.direct x.val.2.1 + G.observe x.val.2.2 + 0 =
    G.observe x.val.2.2 + G.direct (F.eliminate e p)
  rw [F.eliminate_eq e he p ⟨_, h1⟩, (sub_eq_iff_eq_add.mp h2).trans (add_comm _ _)]
  rw [add_zero, add_comm (G.direct _)]

end Series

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

@[simp] theorem System.Iso.backward_parameter (e : F.Iso G) (p : P) :
    e.backward.parameters (e.forward.parameters p) = p :=
  congrArg (fun T : F.Map F => T.parameters p) e.left_inv

/-- Actual states in a fibre correspond over the explicitly transported parameter. -/
def System.Iso.liftEquiv (e : F.Iso G) (p : P) :
    F.Lift p ≃ G.Lift (e.forward.parameters p) where
  toFun := e.forward.lift
  invFun v := ⟨(e.backward.lift v).val, by
    rw [(e.backward.lift v).property, e.backward_parameter]⟩
  left_inv v := Subtype.ext (congrArg (fun T : F.Map F => T.states v.val) e.left_inv)
  right_inv v := Subtype.ext (congrArg (fun T : G.Map G => T.states v.val) e.right_inv)

theorem System.Iso.attains_iff (e : F.Iso G) (p : P) (y : Y) :
    G.Attains (e.forward.parameters p) (e.forward.observations y) ↔ F.Attains p y := by
  constructor
  · rintro ⟨u, hu⟩
    let v := (e.liftEquiv p).symm u
    have hev : e.forward.lift v = u := (e.liftEquiv p).apply_symm_apply u
    have hi : Function.Injective e.forward.observations := by
      intro a b h
      have inv (z : Y) : e.backward.observations (e.forward.observations z) = z :=
        congrArg (fun T : F.Map F => T.observations z) e.left_inv
      rw [← inv a, ← inv b, h]
    refine ⟨v, hi ?_⟩
    rw [← e.forward.readout, hev, hu]
  · rintro ⟨v, rfl⟩
    exact ⟨e.forward.lift v, e.forward.readout v⟩

theorem System.Iso.relation_iff (e : F.Iso G) (p : F.Admissible) (y : Y) :
    (e.forward.admissible p, e.forward.observations y) ∈ G.relation ↔
      (p, y) ∈ F.relation := by
  rw [G.mem_relation, F.mem_relation]
  exact e.attains_iff p.val y

theorem System.Iso.obstruction_eq_zero_iff (e : F.Iso G) (p : P) :
    G.obstruction (e.forward.parameters p) = 0 ↔ F.obstruction p = 0 := by
  rw [← F.lift_iff, ← G.lift_iff]
  exact ⟨fun ⟨v⟩ => ⟨(e.liftEquiv p).symm v⟩, fun ⟨v⟩ => ⟨e.liftEquiv p v⟩⟩

theorem System.Iso.ambiguity_iff (e : F.Iso G) (y : Y) :
    e.forward.observations y ∈ G.ambiguity ↔ y ∈ F.ambiguity := by
  rw [← G.relation_zero_parameter, ← F.relation_zero_parameter]
  simpa only [map_zero] using e.relation_iff 0 y

theorem System.Map.eq_of_components {A B : F.Map G}
    (hs : A.states = B.states) (ht : A.targets = B.targets)
    (hp : A.parameters = B.parameters) (ho : A.observations = B.observations) : A = B := by
  cases A
  cases B
  simp_all

end Comparison

section SeriesAssociativity

variable {U Z O U' Z' O' : Type*} [AddCommGroup U] [Module R U]
  [AddCommGroup Z] [Module R Z] [AddCommGroup O] [Module R O]
  [AddCommGroup U'] [Module R U'] [AddCommGroup Z'] [Module R Z']
  [AddCommGroup O'] [Module R O']

/-- Rebracket the five entries of the state or residual of a triple series. -/
def seriesReassoc {A B C D E : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    [AddCommGroup E] [Module R E] :
    ((A × B × C) × D × E) ≃ₗ[R] (A × B × C × D × E) where
  toFun x := (x.1.1, x.1.2.1, x.1.2.2, x.2.1, x.2.2)
  invFun x := ((x.1, x.2.1, x.2.2.1), x.2.2.2.1, x.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (F : System R V W P Y) (G : System R U Z Y O) (H : System R U' Z' O O')

/-- The witness comparison preserves the parameter and readout, and
rebrackets the internal states, shared values and equation residuals. -/
def System.seriesAssocMap : ((F.series G).series H).Map (F.series (G.series H)) where
  states := seriesReassoc.toLinearMap
  targets := seriesReassoc.toLinearMap
  parameters := LinearMap.id
  observations := LinearMap.id
  state_square := by
    apply LinearMap.ext
    rintro ⟨⟨v, y, u⟩, o, w⟩
    change (F.state v, y - F.observe v, -G.forcing y + G.state u,
        -G.direct y + (o - G.observe u), -0 + (-H.forcing o + H.state w)) =
      (F.state v, y - F.observe v, -G.forcing y + G.state u,
        o - (G.direct y + G.observe u), -H.forcing o + H.state w)
    simp only [neg_zero, zero_add]
    congr 3
    abel_nf
  forcing_square := by
    apply LinearMap.ext
    intro p
    rfl
  observe_square := by
    apply LinearMap.ext
    rintro ⟨⟨v, y, u⟩, o, w⟩
    change 0 + (H.direct o + H.observe w) = H.direct o + H.observe w
    exact zero_add _
  direct_square := by simp [System.series]

def System.seriesAssoc : ((F.series G).series H).Iso (F.series (G.series H)) where
  forward := F.seriesAssocMap G H
  backward :=
    { states := seriesReassoc.symm.toLinearMap
      targets := seriesReassoc.symm.toLinearMap
      parameters := LinearMap.id
      observations := LinearMap.id
      state_square := by
        apply LinearMap.ext
        rintro ⟨v, y, u, o, w⟩
        change ((F.state v, y - F.observe v, -G.forcing y + G.state u),
            o - (G.direct y + G.observe u), -H.forcing o + H.state w) =
          ((F.state v, y - F.observe v, -G.forcing y + G.state u),
            -G.direct y + (o - G.observe u), -0 + (-H.forcing o + H.state w))
        simp only [neg_zero, zero_add]
        congr 2
        abel_nf
      forcing_square := by apply LinearMap.ext; intro p; rfl
      observe_square := by
        apply LinearMap.ext
        rintro ⟨v, y, u, o, w⟩
        change H.direct o + H.observe w = 0 + (H.direct o + H.observe w)
        exact (zero_add _).symm
      direct_square := by simp [System.series] }
  left_inv := rfl
  right_inv := rfl

end SeriesAssociativity

section ErasureControl

variable (R : Type*) [CommRing R]

/-- At zero forcing the free state is observed. At nonzero forcing there is
no state, because the state map is zero. -/
def System.freeState : System R R R R R :=
  ⟨0, LinearMap.id, LinearMap.id, 0⟩

def System.zeroSystem : System R R R R R :=
  ⟨0, 0, 0, 0⟩

def System.eraseFreeState : (System.freeState R).Map (System.zeroSystem R) where
  states := 0
  targets := 0
  parameters := 0
  observations := 0
  state_square := by simp [System.freeState, System.zeroSystem]
  forcing_square := by simp [System.freeState, System.zeroSystem]
  observe_square := by simp [System.freeState, System.zeroSystem]
  direct_square := by simp [System.freeState, System.zeroSystem]

theorem System.eraseFreeState_obstruction [Nontrivial R] :
    (System.freeState R).obstruction 1 ≠ 0 ∧
      (System.eraseFreeState R).cokernel ((System.freeState R).obstruction 1) = 0 := by
  constructor
  · intro h
    obtain ⟨v⟩ := ((System.freeState R).lift_iff 1).mpr h
    exact zero_ne_one v.property
  · rw [System.Map.obstruction_natural]
    change (System.zeroSystem R).obstruction 0 = 0
    exact map_zero _

theorem System.eraseFreeState_ambiguity [Nontrivial R] :
    (1 : R) ∈ (System.freeState R).ambiguity ∧ (1 : R) ≠ 0 ∧
      (System.eraseFreeState R).observations 1 = 0 :=
  ⟨⟨⟨1, rfl⟩, rfl⟩, one_ne_zero, rfl⟩

end ErasureControl

end Incidence.Linearized
