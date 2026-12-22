module

public import CRT.Algebraic.Deformation.OrbitSignals

/-! # The same diagram splits for free gains and fails for tied gains -/

@[expose] public section
noncomputable section
namespace Incidence.Extension.Orbit
open PortJet Gluing Pencil
open LinearMap

/-- Copy the marked slots along a generator shift. -/
def tableAction (i : Bool) := PortJet.copy ℂ ℂ (shift i)

/-- Encode a pencil state by tied orbit gains. -/
def slots := gains.comp orbit

/-- Applying a generator before encoding agrees with shifting the slots. -/
theorem slot_pull (i : Bool) (x : Space) :
    slots (op i x) = slots x ∘ (move i).vertex := by
  rw [slots,comp_apply,translate]
  rfl

/-- The orbit encoding retains the original state. -/
theorem slot_injective : Function.Injective slots := by
  intro x y h
  apply orbit_injective
  rw [← reads (orbit x),← reads (orbit y)]
  exact congrArg (fun u => observe (solve labels rules wf point u)) h

/-- Measured response with the orbit gains tied together. -/
abbrev A := measuredResponse rules wf point slots observe labels

/-- Evaluation recovers the marked orbit. -/
theorem evaluated (x : Space) : A x = orbit x := reads _

/-- The measured response separates states. -/
theorem detected : Function.Injective A := by
  intro x y h
  rw [evaluated,evaluated] at h
  exact orbit_injective h

/-- Initial test reads t and the total test keeps the entire marked slot. -/
def tied (i : Bool) : Filtered A π LinearMap.id :=
  measured rules wf point slots observe π (move i) rfl (pair i) (tableAction i)
    (slot_pull i) (kills i) (fun _ => rfl)

/-- Identify the pencil with the tied staged extension. -/
def comparison : Bridge π pair (staged tied).π (staged tied).act :=
  slotBridge LinearMap.id LinearMap.id (fun _ => rfl)
    (fun x e => detected (e.trans (map_zero A).symm)) π
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (vector 0 0))
    (fun q => by change π (q • vector 0 0) = q; rw [map_smul,Pencil.unit,smul_eq_mul,mul_one])
    pair tied (fun _ _ => rfl) kills

/-- Every element of the tied algebra admits a section. -/
theorem individually : Separate (staged tied).π (staged tied).act :=
  comparison.separate Pencil.separate

/-- No one section works throughout the tied algebra. -/
theorem jointly : (staged tied).obstruction ≠ 0 := by
  intro h
  exact nonsplit (comparison.symm.common ((staged tied).vanishes.mp h))

/-- In particular the finite one-operator reflection tests pass. -/
theorem reflected (i : Bool) :
    BilinearTensor.ReflectsDepth (tied i).tail.transport (tied i).allRows.transport
      (later A π LinearMap.id).transport
      (Module.finrank ℂ (Defect (joint A π) (LinearMap.id.comp (ker π).subtype))) := by
  let S := staged tied
  have fin := Module.Finite.of_injective (comparison.mid.symm.toLinearMap.comp S.inc)
    (comparison.mid.symm.injective.comp S.mono)
  apply (tied i).section_iff.mp
  obtain ⟨s,r,c⟩ := individually _ (Algebra.subset_adjoin ⟨i,rfl⟩)
  exact ⟨s,fun q => (c q).symm,r⟩

/-- Expanded response retaining internal residuals. -/
abbrev Full := expanded rules wf point slots observe labels
/-- Forget internal coordinates and retain the pencil state. -/
abbrev projection := snd ℂ (Vertex → ℂ) Space

/-- Staged actions before internal elimination. -/
def restored (i : Bool) : Filtered Full (π.comp projection) projection :=
  expandedAction rules wf point slots observe π (move i) rfl (pair i) (tableAction i)
    (slot_pull i) (kills i) (fun _ => rfl)

/-- Compare restored and measured sequences through elimination. -/
def eliminateBridge : Bridge (staged restored).π (staged restored).act
    (staged tied).π (staged tied).act :=
  eliminationBridge rules wf point slots observe π restored tied (fun _ _ => rfl)

/-- Both quantifiers survive restoring every internal residual equation. -/
theorem prediction : Separate (staged restored).π (staged restored).act ∧
    (staged restored).obstruction ≠ 0 :=
  ⟨eliminateBridge.symm.separate individually,fun h =>
    jointly ((staged tied).vanishes.mpr (eliminateBridge.common ((staged restored).vanishes.mp h)))⟩

/-- For independent gains test the last coordinate in each copy. -/
def lastRow := PortJet.copy ℂ ℂ (fun m : Tag => (m,(5 : Fin 6)))

/-- Insert the free last coordinates with other entries zero. -/
def put : (Tag → ℂ) →ₗ[ℂ] Table where
  toFun z k := if k.2 = 5 then z k.1 else 0
  map_add' x y := by funext k; split <;> simp_all
  map_smul' c x := by funext k; simp

/-- Insertion splits the last-coordinate test. -/
theorem put_last (z : Tag → ℂ) : lastRow (put z) = z := by
  funext m
  change (if (5 : Fin 6) = 5 then z m else 0) = z m
  simp

/-- Couple the free table shift to its last-coordinate action. -/
def freePair (i : Bool) : Pair ℂ Table (Tag → ℂ) :=
  (tableAction i,PortJet.copy ℂ ℂ (fun m => product m (some (some i))))

/-- Evaluate the last-coordinate test on tied data. -/
theorem restriction (x : Space) (m : Tag) :
    lastRow (orbit x) m = if m = none then π x else 0 := by
  rcases m with _|(_|i)
  · rfl
  · rfl
  · exact kills i x

/-- Measured response with independent gains. -/
abbrev Free := measuredResponse rules wf point gains observe labels

/-- Staged actions on independent gains. -/
def unrestricted (i : Bool) : Filtered Free lastRow LinearMap.id :=
  measured rules wf point gains observe lastRow (move i) rfl (freePair i) (tableAction i)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- For exactly the same observer and diagram, unrestricted gain tables
admit a common lift by coordinate insertion. -/
theorem free_split : (staged unrestricted).obstruction = 0 := by
  have inj : Function.Injective Free := by
    intro x y h
    exact (reads x).symm.trans (h.trans (reads y))
  let b := slotBridge LinearMap.id LinearMap.id (fun _ => rfl)
    (fun x e => inj (e.trans (map_zero Free).symm)) lastRow put put_last
    freePair unrestricted (fun _ _ => rfl) (fun _ _ => rfl)
  exact (staged unrestricted).vanishes.mpr (b.common ⟨put,put_last,fun _ _ => rfl⟩)

end Incidence.Extension.Orbit
