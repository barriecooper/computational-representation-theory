module

public import CRT.Transformations.Reciprocal.Comparison
public import CRT.Transformations.Reciprocal.Localization
public import CRT.Transformations.Reciprocal.Schedule
public import CRT.Representations.Sections.IntrinsicCost
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

namespace Incidence.Specialization

open MvPolynomial Matrix PresentationContraction

variable {R S : Type*} [CommRing R] [CommRing S]

theorem specialize_reading {V : Type*} (φ : R →+* S) (a : V → R) (p : MvPolynomial V R) :
    eval (φ ∘ a) (map φ p) = φ (eval a p) :=
  (map_eval φ a p).symm

theorem specialize_residuals {V E : Type*} (φ : R →+* S)
    (a : V → R) (F : E → MvPolynomial V R) (h : ∀ i, eval a (F i) = 0) :
    ∀ i, eval (φ ∘ a) (map φ (F i)) = 0 := by
  intro i
  rw [specialize_reading, h, map_zero]

/-- Only the selected internal columns are differentiated. -/
noncomputable def evaluatedJacobian {V E I : Type*} (column : I → V)
    (F : E → MvPolynomial V R) (a : V → R) : Matrix E I R :=
  fun i j => eval a (pderiv (column j) (F i))

theorem specialize_jacobian {V E I : Type*} (column : I → V)
    (φ : R →+* S) (a : V → R) (F : E → MvPolynomial V R) :
    evaluatedJacobian column (fun i => map φ (F i)) (φ ∘ a) =
      (evaluatedJacobian column F a).map φ := by
  ext i j
  exact (congrArg (eval (φ ∘ a)) pderiv_map).trans (specialize_reading φ a _)

section Transport

variable {V E I D J : Type*}
variable [Fintype E] [Fintype I] [Fintype D] [Fintype J]
variable [DecidableEq E] [DecidableEq I] [DecidableEq D] [DecidableEq J]

/-- Transport maps and homotopies between the same fixed evaluated complexes. -/
noncomputable def specialize_contraction (φ : R →+* S) (a : V → R)
    (colF : I → V) (colG : J → V) (F : E → MvPolynomial V R)
    (G : D → MvPolynomial V R)
    (w : Contraction (evaluatedJacobian colF F a) (evaluatedJacobian colG G a)) :
    Contraction (evaluatedJacobian colF (fun i => map φ (F i)) (φ ∘ a))
      (evaluatedJacobian colG (fun i => map φ (G i)) (φ ∘ a)) := by
  rw [specialize_jacobian, specialize_jacobian]
  exact w.map φ

noncomputable def specialize_comparison (φ : R →+* S) (a : V → R)
    (colF : I → V) (colG : J → V) (F : I → MvPolynomial V R)
    (G : J → MvPolynomial V R)
    (w : Comparison (evaluatedJacobian colF F a) (evaluatedJacobian colG G a)) :
    Comparison (evaluatedJacobian colF (fun i => map φ (F i)) (φ ∘ a))
      (evaluatedJacobian colG (fun i => map φ (G i)) (φ ∘ a)) := by
  rw [specialize_jacobian, specialize_jacobian]
  exact w.map φ

end Transport

theorem specialize_reciprocal (φ : R →+* S) {t r : R} (h : t * r = 1) :
    φ t * φ r = 1 := by
  rw [← map_mul, h, map_one]

noncomputable def scaled (t : R) : MvPolynomial Unit R := C t * X ()
noncomputable def divided : MvPolynomial Unit R := X ()

@[simp] theorem eval_scaled (φ : R →+* S) (t : R) (u : S) :
    eval₂ φ (fun _ => u) (scaled t) = φ t * u := by simp [scaled]
@[simp] theorem eval_divided (φ : R →+* S) (u : S) :
    eval₂ φ (fun _ => u) (divided (R := R)) = u := by simp [divided]

theorem scaled_unit_fiber (φ : R →+* S) (t : R) (r u : S) (hr : φ t * r = 1) :
    eval₂ φ (fun _ => u) (scaled t) = 0 ↔
      eval₂ φ (fun _ => u) (divided (R := R)) = 0 := by
  simp only [eval_scaled, eval_divided]
  constructor
  · intro h
    calc
      u = r * (φ t * u) := by rw [← mul_assoc, mul_comm r (φ t), hr, one_mul]
      _ = 0 := by rw [h, mul_zero]
  · rintro rfl
    exact mul_zero _

theorem scaled_zero_no_retained_map [Nontrivial S] (φ : R →+* S) (t : R)
    (ht : φ t = 0) :
    ¬ ∃ f : S → S, (∀ u, eval₂ φ (fun _ => u) (scaled t) = 0 →
      eval₂ φ (fun _ => f u) (divided (R := R)) = 0 ∧ f u = u) := by
  rintro ⟨f, hf⟩
  have h := hf 1 (by simp [ht])
  exact one_ne_zero (h.2.symm.trans (by simpa using h.1))

noncomputable def scalar (t : R) : Matrix Unit Unit R := fun _ _ => t

@[simp] theorem scalar_mul (a b : R) : scalar a * scalar b = scalar (a * b) := by
  ext i j
  simp [scalar, Matrix.mul_apply]

@[simp] theorem scalar_one : scalar (1 : R) = 1 := by
  ext ⟨⟩ ⟨⟩
  simp [scalar]

@[simp] theorem scalar_zero : scalar (0 : R) = 0 := rfl

theorem scaled_jacobian (t u : R) :
    evaluatedJacobian id (fun _ : Unit => scaled t) (fun _ => u) = scalar t := by
  ext ⟨⟩ ⟨⟩
  simp [evaluatedJacobian, scaled, scalar]

theorem divided_jacobian (u : R) :
    evaluatedJacobian id (fun _ : Unit => divided) (fun _ => u) = scalar (1 : R) := by
  ext ⟨⟩ ⟨⟩
  simp [evaluatedJacobian, divided, scalar]

noncomputable def scaled_row_change (t r : R) (h : t * r = 1) :
    Contraction (scalar t) (scalar (1 : R)) := by
  simpa using Contraction.rowChange (scalar (1 : R)) (scalar t) (scalar r)
    (by simp [mul_comm r t, h]) (by simp [h])

/-- The vector 1 is a kernel witness and represents a nonzero cokernel class at zero. -/
theorem zero_kernel_cokernel [Nontrivial R] :
    (scalar (0 : R)) *ᵥ (fun _ => 1) = 0 ∧
    (fun _ : Unit => (1 : R)) ≠ 0 ∧
    (∀ v, (scalar (0 : R)) *ᵥ v ≠ fun _ => 1) ∧
    (∀ v, scalar (1 : R) *ᵥ v = 0 → v = 0) ∧
    (∀ w, ∃ v, scalar (1 : R) *ᵥ v = w) := by
  have hn : (fun _ : Unit => (1 : R)) ≠ 0 := fun h =>
    one_ne_zero (congrFun h ())
  exact ⟨by simp, hn, fun v => by simpa using Ne.symm hn,
    fun v h => by simpa using h, fun w => ⟨w, by simp⟩⟩

noncomputable def graphRow : MvPolynomial (Unit ⊕ Unit) R :=
    X (.inr ()) - (X (.inl ())) ^ 2

noncomputable def graphResidual (t : R) : Unit ⊕ Unit → MvPolynomial (Unit ⊕ Unit) R :=
  Sum.elim (fun _ => C t * X (.inl ())) (fun _ => graphRow)

theorem graph_fiber (φ : R →+* S) (t : R) (u z : S) :
    (∀ i, eval₂ φ (Sum.elim (fun _ => u) (fun _ => z)) (graphResidual t i) = 0) ↔
    eval₂ φ (fun _ => u) (scaled t) = 0 ∧ z = u ^ 2 := by
  simp [Sum.forall, graphResidual, eval₂_sub, eval₂_pow, graphRow, sub_eq_zero]

theorem graph_jacobian (t u z : R) :
    evaluatedJacobian id (graphResidual t) (Sum.elim (fun _ => u) (fun _ => z)) =
      fromBlocks (scalar t) 0 (-scalar (2 * u)) 1 := by
  ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
    simp [evaluatedJacobian, graphResidual, graphRow, scalar, pow_two, two_mul]

noncomputable def graph_contraction (t u z : R) :
    Contraction
      (evaluatedJacobian id (graphResidual t) (Sum.elim (fun _ => u) (fun _ => z)))
      (scalar t) :=
  graph_jacobian t u z ▸ Contraction.append (scalar t) (scalar (2 * u))

theorem duplicate_fiber (φ : R →+* S) (y : S) :
    (∀ _ : Fin 2, eval₂ φ (fun _ => y) (divided (R := R)) = 0) ↔ y = 0 := by
  simp

noncomputable def duplicateJacobian : Matrix (Fin 2) Unit R := fun _ _ => 1
noncomputable def rowDifference : Matrix Unit (Fin 2) R :=
  fun _ j => if j = 0 then 1 else -1

theorem duplicate_jacobian (y : R) :
    evaluatedJacobian id (fun _ : Fin 2 => divided) (fun _ => y) = duplicateJacobian := by
  ext i ⟨⟩
  simp [evaluatedJacobian, divided, duplicateJacobian]

theorem rowDifference_annihilates :
    (rowDifference : Matrix Unit (Fin 2) R) * duplicateJacobian (R := R) = 0 := by
  ext ⟨⟩ ⟨⟩
  simp [rowDifference, duplicateJacobian, Matrix.mul_apply, Fin.sum_univ_two]

/-- Even an unsplit homotopy inverse would force the row difference to vanish. -/
theorem duplicate_no_homotopy_equivalence [Nontrivial R] :
    ¬ ∃ (p : Matrix Unit (Fin 2) R) (i : Matrix (Fin 2) Unit R)
      (g : Matrix Unit Unit R) (h : Matrix Unit (Fin 2) R),
      i = duplicateJacobian * g ∧ i * p + duplicateJacobian * h = 1 := by
  rintro ⟨p, i, g, h, rfl, he⟩
  have hz : (rowDifference : Matrix Unit (Fin 2) R) = 0 := by
    calc
      rowDifference = rowDifference * (1 : Matrix (Fin 2) (Fin 2) R) :=
        (Matrix.mul_one _).symm
      _ = 0 := by
        rw [← he, Matrix.mul_add]
        simp only [← Matrix.mul_assoc, rowDifference_annihilates, Matrix.zero_mul, add_zero]
  exact (one_ne_zero : (1 : R) ≠ 0) (by simpa [rowDifference] using congrFun (congrFun hz ()) (0 : Fin 2))

theorem duplicate_no_contraction [Nontrivial R] (y : R) :
    ¬ Nonempty (Contraction
      (evaluatedJacobian id (fun _ : Fin 2 => divided) (fun _ => y))
      (evaluatedJacobian id (fun _ : Unit => divided) (fun _ => y))) := by
  rw [duplicate_jacobian, divided_jacobian, scalar_one]
  rintro ⟨w⟩
  exact duplicate_no_homotopy_equivalence
    ⟨w.p₁, w.i₁, w.i₀, w.h, by simpa using w.i_chain.symm, w.hom₁⟩

/-- Reversing the signs of both rows of the graph is an invertible row change. -/
noncomputable def negated_graph_contraction (t u z : R) :
    Contraction
      (-evaluatedJacobian id (graphResidual t) (Sum.elim (fun _ => u) (fun _ => z)))
      (scalar t) :=
  let J := evaluatedJacobian id (graphResidual t) (Sum.elim (fun _ => u) (fun _ => z))
  have changeRows : Contraction (-J) J := by
    simpa using Contraction.rowChange J (-1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R) (-1) (by simp) (by simp)
  changeRows.trans (graph_contraction t u z)

section Observable

inductive Coordinate
  | x | y | z | reciprocal

open Coordinate

def valuation (a b c r : R) : Coordinate → R
  | x => a
  | y => b
  | z => c
  | reciprocal => r

noncomputable def dividedRow : MvPolynomial Coordinate R := X y - X x
noncomputable def observableGraph : MvPolynomial Coordinate R := X z - X y ^ 2
noncomputable def reciprocalRow (t : R) : MvPolynomial Coordinate R := C t * X reciprocal - 1

/-- The raw and divided sections share the same polynomial reading in the ambient space. -/
noncomputable def reading : MvPolynomial Coordinate R := X z

def RawSectionAt (φ : R →+* S) (t : R) (v : Coordinate → S) : Prop :=
  eval₂Hom φ v (C t * dividedRow) = 0 ∧
  eval₂Hom φ v observableGraph = 0 ∧ eval₂Hom φ v (reciprocalRow t) = 0

def DividedSectionAt (φ : R →+* S) (v : Coordinate → S) : Prop :=
  eval₂Hom φ v dividedRow = 0 ∧ eval₂Hom φ v observableGraph = 0

theorem raw_section_on_unit_open (φ : R →+* S) (t : R) (a r : S) (hr : φ t * r = 1) :
    RawSectionAt φ t (valuation a a (a ^ 2) r) := by
  simp [RawSectionAt, eval₂_sub, eval₂_pow, dividedRow, observableGraph, reciprocalRow, valuation, hr]

theorem unit_open_solution (φ : R →+* S) (t : R) (a b c r : S)
    (hr : φ t * r = 1) :
    RawSectionAt φ t (valuation a b c r) ↔ b = a ∧ c = a ^ 2 := by
  have cancel : φ t * (b - a) = 0 ↔ b = a := by
    simpa [sub_eq_zero] using scaled_unit_fiber φ t r (b - a) hr
  simp only [RawSectionAt, dividedRow, observableGraph, reciprocalRow, map_sub, map_mul,
    map_pow, eval₂Hom_X', eval₂Hom_C, map_one, valuation, hr, sub_self, and_true,
    cancel, sub_eq_zero]
  exact and_congr_right fun h => by rw [h]

theorem raw_special_fiber (φ : R →+* S) (t : R) (ht : φ t = 0) (a b c r : S) :
    (eval₂Hom φ (valuation a b c r) (C t * dividedRow) = 0 ∧
      eval₂Hom φ (valuation a b c r) observableGraph = 0) ↔ c = b ^ 2 := by
  simp [eval₂_sub, eval₂_pow, dividedRow, observableGraph, valuation, ht, sub_eq_zero]

/-- At input zero, the free internal slot gives a different value of the
same reading on the raw residual fibre. -/
theorem raw_special_reading_differs [Nontrivial S] (φ : R →+* S) (t : R)
    (ht : φ t = 0) :
    let v := valuation (0 : S) 1 1 0
    (eval₂Hom φ v (C t * dividedRow) = 0 ∧ eval₂Hom φ v observableGraph = 0) ∧
      eval₂Hom φ v reading ≠ (0 : S) ^ 2 := by
  dsimp only
  exact ⟨(raw_special_fiber φ t ht 0 1 1 0).mpr (by simp), by simp [reading, valuation]⟩

theorem raw_section_obstruction [Nontrivial S] (φ : R →+* S) (t : R) (ht : φ t = 0) :
    ¬ ∃ v, RawSectionAt φ t v := by
  rintro ⟨v, _, _, hv⟩
  simp [reciprocalRow, eval₂_sub, ht] at hv

theorem divided_section (φ : R →+* S) (a r : S) :
    DividedSectionAt φ (valuation a a (a ^ 2) r) := by
  simp [DividedSectionAt, eval₂_sub, eval₂_pow, dividedRow, observableGraph, valuation]

/-- Restriction from the base to its away localization matches the generic observable.
The reciprocal slot is supplied by the unit on that localization. -/
theorem localized_section_and_reading (t : R) (a : R) :
    let L := Localization.Away t
    let ι := algebraMap R L
    ∃ r : L, RawSectionAt ι t (valuation (ι a) (ι a) ((ι a) ^ 2) r) ∧
      eval₂Hom ι (valuation (ι a) (ι a) ((ι a) ^ 2) r) reading =
        ι (eval (valuation a a (a ^ 2) 0) (reading (R := R))) := by
  dsimp only
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t
  let r := (↑u⁻¹ : Localization.Away t)
  have hr : algebraMap R (Localization.Away t) t * r = 1 := by
    rw [← hu]
    exact u.mul_inv
  exact ⟨r, raw_section_on_unit_open _ t _ r hr, by simp [reading, valuation]⟩

theorem no_localization_extension_at_zero [Nontrivial S] (φ : R →+* S) (t : R)
    (ht : φ t = 0) :
    ¬ ∃ g : Localization.Away t →+* S,
      g.comp (algebraMap R (Localization.Away t)) = φ := by
  rintro ⟨g, hg⟩
  have h := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t).map g
  change IsUnit ((g.comp (algebraMap R (Localization.Away t))) t) at h
  rw [hg, ht] at h
  exact not_isUnit_zero h

/-- A concrete evaluation of the universal coefficient parameter. -/
theorem universal_special_fiber [Nontrivial R] :
    let t : MvPolynomial Unit R := X ()
    let atZero := eval (fun _ : Unit => (0 : R))
    (¬ ∃ v, RawSectionAt atZero t v) ∧
      (∀ a : R, DividedSectionAt atZero (valuation a a (a ^ 2) 0) ∧
        eval₂Hom atZero (valuation a a (a ^ 2) 0) reading = a ^ 2) := by
  dsimp only
  exact ⟨raw_section_obstruction _ _ (by simp), fun a =>
    ⟨divided_section _ a 0, by simp [reading, valuation]⟩⟩

end Observable

section Schedule

open ReciprocalSchedule

/-- The same reciprocal instruction succeeds with a supplied inverse answer
and has no successful run at zero with any sound oracle. -/
theorem reciprocal_schedule (oracle : R → Option R) (state : Option Unit → R) :
    run oracle state (invertProduct []) =
      (oracle (state none)).map (Function.update state none) ∧
    cost (invertProduct (V := Unit) (R := R) []) = (0, 0, 1) := by
  exact ⟨by simp [run_invertProduct], by simp [cost_invertProduct]⟩

theorem reciprocal_schedule_with_inverse (oracle : R → Option R)
    (state : Option Unit → R) (r : R) (hr : oracle (state none) = some r) :
    run oracle state (invertProduct []) = some (Function.update state none r) := by
  rw [(reciprocal_schedule oracle state).1, hr]
  rfl

theorem reciprocal_schedule_at_zero [Nontrivial R] (oracle : R → Option R)
    (sound : ∀ a r, oracle a = some r → a * r = 1) (state : Option Unit → R)
    (ht : state none = 0) :
    run oracle state (invertProduct []) = none := by
  rw [(reciprocal_schedule oracle state).1, ht]
  cases h : oracle 0 with
  | none => rfl
  | some r => exact ((zero_ne_one : (0 : R) ≠ 1) (by simpa using sound 0 r h)).elim

def squareCode : List (Instruction Unit R) :=
  [.mul () (.register ()) (.register ())]

theorem square_schedule (oracle : R → Option R) (a : R) :
    run oracle (fun _ => a) squareCode = some (fun _ => a ^ 2) := by
  simp [squareCode, run, Instruction.run, Operand.read, pow_two]
  funext ⟨⟩
  simp

omit [CommRing R] in
theorem square_schedule_cost : cost (squareCode (R := R)) = (0, 1, 0) := rfl

/-- One multiplication computes the observable square. The reciprocal slot,
when required, is a supplied input checked by the raw polynomial equations. -/
def squareWitnesses (t : R) (requireReciprocal : Bool) : WitnessClass R R where
  Template := R
  cost _ := (cost (squareCode (R := R))).2.1
  realizes r U f := ∀ a ∈ U, f a = a * a ∧
    (requireReciprocal = true → RawSectionAt (RingHom.id R) t (valuation a a (a ^ 2) r))
  restrict hsub h a ha := h a (hsub ha)
  congr heq h a ha := ⟨(heq ha).symm.trans (h a ha).1, (h a ha).2⟩

theorem square_raw_finite (t r : R) (hr : t * r = 1) :
    (squareWitnesses t true).Within Set.univ (fun a => a ^ 2) 1 := by
  refine ⟨r, ?_, by simp [squareWitnesses, square_schedule_cost]⟩
  intro a _
  exact ⟨pow_two a, fun _ => raw_section_on_unit_open _ t a r hr⟩

theorem square_raw_empty_at_zero [Nontrivial R] :
    (squareWitnesses (0 : R) true).intrinsic Set.univ (fun a => a ^ 2) = ⊤ := by
  apply (WitnessClass.intrinsic_eq_top_iff _).mpr
  rintro ⟨r, h⟩
  exact raw_section_obstruction (RingHom.id R) 0 rfl
    ⟨_, (h 0 (Set.mem_univ 0)).2 rfl⟩

theorem square_observable_finite (t : R) :
    (squareWitnesses t false).Within Set.univ (fun a => a ^ 2) 1 := by
  refine ⟨(0 : R), ?_, by simp [squareWitnesses, square_schedule_cost]⟩
  intro a _
  exact ⟨pow_two a, by simp⟩

end Schedule

end Incidence.Specialization
