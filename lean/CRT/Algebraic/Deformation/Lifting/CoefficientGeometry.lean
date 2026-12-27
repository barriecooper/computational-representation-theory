module

public import CRT.Algebraic.Deformation.ParameterFamilies

/-!
# Coordinates of a tuple program
Start with Slot and slotValue for the raw coefficients bounded by slotHeight.
The dependent index records how many earlier registers are available.
-/

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms

/-- One variable for each operand slot at each stage, and each readout slot. -/
abbrev Slot (r t : Nat) (ι : Type) :=
  ((j : Fin t) × (Bool × Fin (1 + (r + j.val)))) ⊕ (ι × Fin (1 + (r + t)))

theorem slot_finite (r t : Nat) (ι : Type) [Finite ι] : Finite (Slot r t ι) := inferInstance

/-- Read a raw operand or readout coefficient, before evaluating the inputs. -/
def slotValue (p : TupleProgram r t ι) : Slot r t ι → ℂ
  | .inl ⟨j, false, k⟩ => (operands p.program j).1 k
  | .inl ⟨j, true, k⟩ => (operands p.program j).2 k
  | .inr (i, k) => p.readout i k

def slotDirection (d : Direction r t ι) : Slot r t ι → ℂ
  | .inl ⟨j, false, k⟩ => (d.1 j).1 k
  | .inl ⟨j, true, k⟩ => (d.1 j).2 k
  | .inr (i, k) => d.2 i k

/-- Reconstruct the indexed program from the chronological operand slots. -/
def programOfStages : {t : Nat} → StageForms r t ℂ → Program r t
  | 0, _ => .empty
  | t + 1, c =>
    (programOfStages c.prefix).push (c (Fin.last t)).1 (c (Fin.last t)).2

theorem operands_programOfStages (c : StageForms r t ℂ) :
    operands (programOfStages c) = c := by
  induction t with
  | zero => funext i; exact i.elim0
  | succ t ih =>
    funext j
    cases j using Fin.lastCases with
    | last => simp [programOfStages, operands]
    | cast i => simpa [programOfStages, operands, StageForms.prefix] using congrFun (ih c.prefix) i

def tupleOfSlots (c : Slot r t ι → ℂ) : TupleProgram r t ι :=
  ⟨programOfStages (fun j => (fun k => c (.inl ⟨j, false, k⟩), fun k => c (.inl ⟨j, true, k⟩))),
    fun j k => c (.inr (j, k))⟩

theorem slotValue_tupleOfSlots (c : Slot r t ι → ℂ) : slotValue (tupleOfSlots c) = c := by
  funext k
  rcases k with ⟨j, side, k⟩ | ⟨j, k⟩
  · cases side <;> simp [slotValue, tupleOfSlots, operands_programOfStages]
  · rfl

/-- Coefficients in the arithmetic inputs are polynomials in the actual
coefficient slots, obtained by running the same stage interpreter. -/
noncomputable def universalOutput (r t : Nat) (ι : Type) (i : ι) :
    MvPolynomial (Fin r) (MvPolynomial (Slot r t ι) ℂ) :=
  evaluateForm X (fun k => C (X (.inr (i, k))))
    (evaluateStages X (fun j => (fun k => C (X (.inl ⟨j, false, k⟩)),
      fun k => C (X (.inl ⟨j, true, k⟩)))))

theorem evaluateStages_baseline (p : Program r t) :
    evaluateStages X (fun j => (C ∘ (operands p j).1, C ∘ (operands p j).2)) =
      p.registers := by
  induction p with
  | empty => funext j; exact j.elim0
  | push p l h ih =>
    have hprefix : StageForms.prefix (r := r) (fun j => (C ∘ (operands (p.push l h) j).1,
        C ∘ (operands (p.push l h) j).2) :
        StageForms r (_ + 1) (Polynomials r)) =
        fun j => (C ∘ (operands p j).1, C ∘ (operands p j).2) := by
      funext j
      simp [StageForms.prefix, operands]
    rw [evaluateStages, hprefix, ih]
    simp only [operands, Fin.lastCases_last, Program.registers]
    simp only [Function.comp_def]
    rw [evaluateForm_baseline, evaluateForm_baseline]

theorem universalOutput_specialize (p : TupleProgram r t ι) (i : ι) :
    MvPolynomial.map (eval (slotValue p)) (universalOutput r t ι i) = p.output i := by
  unfold universalOutput
  rw [evaluateForm_map]
  simp only [Function.comp_def]
  rw [evaluateStages_map]
  simp only [Function.comp_def, map_X, map_C, eval_X, slotValue]
  have h := evaluateStages_baseline p.program
  simp only [Function.comp_def] at h
  rw [h, evaluateForm_baseline]
  rfl

theorem output_coefficient_polynomial (p : TupleProgram r t ι) (i : ι) (m : Fin r →₀ Nat) :
    (p.output i).coeff m = eval (slotValue p) ((universalOutput r t ι i).coeff m) := by
  rw [← universalOutput_specialize p i, coeff_map]

theorem output_degree_bound (p : TupleProgram r t ι) (i : ι) :
    (p.output i).totalDegree ≤ 2 ^ t :=
  p.program.output_degree_le (p.readout i)

/-- Bounded exponents give a concrete finite coordinate box containing the
support of every output of the given budget. -/
abbrev DegreeBox (r t : Nat) := Fin r → Fin (2 ^ t + 1)

noncomputable def boxExponent (e : DegreeBox r t) : Fin r →₀ Nat :=
  Finsupp.equivFunOnFinite.symm (fun i => (e i).val)

noncomputable def coordinates (p : TupleProgram r t ι) : ι × DegreeBox r t → ℂ :=
  fun (i, e) => (p.output i).coeff (boxExponent e)

theorem supported_in_box {f : Polynomials r} {m : Fin r →₀ Nat}
    (degree : f.totalDegree ≤ 2 ^ t) (hm : f.coeff m ≠ 0) :
    ∃ e : DegreeBox r t, boxExponent e = m := by
  have hd := (le_totalDegree (mem_support_iff.mpr hm)).trans degree
  have hbound (j : Fin r) : m j < 2 ^ t + 1 := by
    apply Nat.lt_succ_of_le
    apply le_trans _ hd
    by_cases hj : j ∈ m.support
    · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hj
    · simp [Finsupp.notMem_support_iff.mp hj]
  refine ⟨fun j => ⟨m j, hbound j⟩, ?_⟩
  exact Finsupp.equivFunOnFinite.symm_apply_apply m

theorem output_supported_in_box (p : TupleProgram r t ι) (i : ι) {m : Fin r →₀ Nat}
    (hm : (p.output i).coeff m ≠ 0) :
    ∃ e : DegreeBox r t, boxExponent e = m :=
  supported_in_box (output_degree_bound p i) hm

theorem coordinates_determine_output {p q : TupleProgram r t ι} (h : coordinates p = coordinates q) :
    p.output = q.output := by
  funext i
  apply MvPolynomial.ext
  intro m
  by_cases hp : (p.output i).coeff m = 0
  · by_cases hq : (q.output i).coeff m = 0
    · exact hp.trans hq.symm
    · obtain ⟨e, rfl⟩ := output_supported_in_box q i hq
      exact congrFun h (i, e)
  · obtain ⟨e, rfl⟩ := output_supported_in_box p i hp
    exact congrFun h (i, e)

def PolynomialFamily.specialize (f : PolynomialFamily r t ι) (value : ℂ) : TupleProgram r t ι :=
  ⟨programOfStages (fun j => (fun k => ((f.stages j).1 k).eval value,
    fun k => ((f.stages j).2 k).eval value)), fun i k => (f.readout i k).eval value⟩

theorem PolynomialFamily.specialize_output (f : PolynomialFamily r t ι) (value : ℂ) (i : ι) :
    (f.specialize value).output i = (f.output i).eval (C value) := by
  symm
  let ev := Polynomial.evalRingHom (C value : Polynomials r)
  change ev (f.output i) = _
  unfold PolynomialFamily.output
  rw [evaluateForm_map]
  simp only [Function.comp_def]
  rw [evaluateStages_map]
  have hC (x : Polynomials r) : ev (Polynomial.C x) = x := Polynomial.eval_C
  have hmap (p : Polynomial ℂ) : ev (Polynomial.mapRingHom C p) = C (p.eval value) := by
    change (p.map C).eval (C value) = _
    exact Polynomial.eval_map_apply _ _
  simp only [Function.comp_def, hC, hmap]
  have h := evaluateStages_baseline (f.specialize value).program
  simp only [PolynomialFamily.specialize, operands_programOfStages, Function.comp_def] at h
  rw [h, evaluateForm_baseline]
  rfl

/-- The existing first jet is the derivative along the affine slot line,
in each of the finite target coordinates. -/
theorem coordinate_first_jet (p : TupleProgram r t ι) (d : Direction r t ι)
    (i : ι) (e : DegreeBox r t) :
    (((affinePath p d).output i).coeff 1).coeff (boxExponent e) =
      (J p d i).coeff (boxExponent e) := by
  rw [PolynomialFamily.output_coeff_one (affinePath_based p d), affinePath_direction]

end Incidence.ProductWitnessTangent
