module

public import CRT.Analytic.EML.Principal
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace Incidence.EMLCircuit

open Complex MvPolynomial Filter Topology
universe u

variable {V : Type u} {Scalar : Type*} [Fintype V] (C : EMLCircuit V Scalar)

/-- Compatibility is imposed only on the output cone. Lift witnesses are indexed
by the producing gate, independently of how many times its value is used. -/
structure Compatible (s : Scalar → ℂ) (U : Set ℂ) where
  value : V → ℂ → ℂ
  lift : V → ℂ → ℂ
  analyticValue : ∀ v, C.dag.Reachable v → AnalyticOnNhd ℂ (value v) U
  input : ∀ v a, C.dag.Reachable v → C.dag.node v = .input a →
    Set.EqOn (value v) id U
  scalar : ∀ v a, C.dag.Reachable v → C.dag.node v = .scalar a →
    Set.EqOn (value v) (fun _ => s a) U
  gate : ∀ v n (h : C.dag.node v = .gate () n), C.dag.Reachable v →
    let u := C.dag.operand v (C.port v h 0)
    let w := C.dag.operand v (C.port v h 1)
    AnalyticOnNhd ℂ (lift v) U ∧
      Set.EqOn (fun z => exp (lift v z)) (value w) U ∧
      Set.EqOn (value v) (fun z => exp (value u z) - lift v z) U

/-- The state has one coordinate and three entries per distinct reachable gate.
Fixed scalar values are coefficients over ℂ. -/
def ODEGate := {v : V // C.dag.Reachable v ∧ ∃ n, C.dag.node v = .gate () n}

abbrev ODEIndex := Option (C.ODEGate × Fin 3)

noncomputable def odeDerivative (v : V) (hv : C.dag.Reachable v) :
    MvPolynomial C.ODEIndex ℂ :=
  match h : C.dag.node v with
  | .input _ => 1
  | .scalar _ => 0
  | .gate () n =>
    let g : C.ODEGate := ⟨v, hv, n, h⟩
    let p := C.port v h 0
    let q := C.port v h 1
    X (some (g, 1)) * odeDerivative (C.dag.operand v p) (C.operand_reachable hv p) -
      X (some (g, 2)) * odeDerivative (C.dag.operand v q) (C.operand_reachable hv q)
termination_by (C.dag.rank v).val
decreasing_by all_goals exact C.dag.operand_lt v _

noncomputable def odeField : C.ODEIndex → MvPolynomial C.ODEIndex ℂ
  | none => 1
  | some (g, i) => by
    classical
    let n := Classical.choose g.property.2
    have h := Classical.choose_spec g.property.2
    let p := C.port g.val h 0
    let q := C.port g.val h 1
    exact ![C.odeDerivative g.val g.property.1,
      X (some (g, 1)) * C.odeDerivative (C.dag.operand g.val p)
        (C.operand_reachable g.property.1 p),
      -(X (some (g, 2)) ^ 2) * C.odeDerivative (C.dag.operand g.val q)
        (C.operand_reachable g.property.1 q)] i

variable {s : Scalar → ℂ} {U : Set ℂ}

noncomputable def odeTrajectory (A : C.Compatible s U) (z : ℂ) : C.ODEIndex → ℂ
  | none => z
  | some (g, i) => by
    classical
    have h := Classical.choose_spec g.property.2
    exact ![A.value g.val z, exp (A.value (C.dag.operand g.val (C.port g.val h 0)) z),
      (A.value (C.dag.operand g.val (C.port g.val h 1)) z)⁻¹] i

variable (A : C.Compatible s U)

private theorem localEq {f g : ℂ → ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (h : Set.EqOn f g U) : f =ᶠ[nhds z] g :=
  Filter.mem_of_superset (hU.mem_nhds hz) h

private theorem gateDerivatives (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    {v n} (h : C.dag.node v = .gate () n) (hv : C.dag.Reachable v)
    {du dv : ℂ}
    (hu : HasDerivAt (A.value (C.dag.operand v (C.port v h 0))) du z)
    (hw : HasDerivAt (A.value (C.dag.operand v (C.port v h 1))) dv z) :
    let u := A.value (C.dag.operand v (C.port v h 0))
    let w := A.value (C.dag.operand v (C.port v h 1))
    HasDerivAt (A.value v) (exp (u z) * du - (w z)⁻¹ * dv) z ∧
      HasDerivAt (fun t => exp (u t)) (exp (u z) * du) z ∧
      HasDerivAt (fun t => (w t)⁻¹) (-((w z)⁻¹)^2 * dv) z := by
  dsimp
  obtain ⟨ha, he, hg⟩ := A.gate v n h hv
  let w := A.value (C.dag.operand v (C.port v h 1))
  have hw0 : w z ≠ 0 := by dsimp [w]; rw [← he hz]; exact exp_ne_zero _
  have hl := (ha z hz).differentiableAt.hasDerivAt
  have hl' := hl.cexp.congr_of_eventuallyEq (localEq hU hz he).symm
  have heq := hw.unique hl'
  have hez : exp (A.lift v z) = w z := he hz
  rw [hez] at heq
  have hlv : deriv (A.lift v) z = (w z)⁻¹ * dv := by
    rw [heq, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
  refine ⟨?_, hu.cexp, ?_⟩
  · rw [← hlv]
    exact (hu.cexp.sub hl).congr_of_eventuallyEq (localEq hU hz hg)
  · convert hw.inv hw0 using 1
    simp [div_eq_mul_inv, inv_pow, mul_comm]

theorem hasDerivAt_value (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (v : V) (hv : C.dag.Reachable v) :
    HasDerivAt (A.value v) (MvPolynomial.eval (C.odeTrajectory A z) (C.odeDerivative v hv)) z := by
  rw [odeDerivative]
  split
  · rename_i a h
    simpa using (hasDerivAt_id z).congr_of_eventuallyEq (localEq hU hz (A.input v a hv h))
  · rename_i a h
    simpa using (hasDerivAt_const z (s a)).congr_of_eventuallyEq
      (localEq hU hz (A.scalar v a hv h))
  · rename_i n h
    have hu := hasDerivAt_value hU hz _ (C.operand_reachable hv (C.port v h 0))
    have hw := hasDerivAt_value hU hz _ (C.operand_reachable hv (C.port v h 1))
    have hg := (gateDerivatives C A hU hz h hv hu hw).1
    have hn : Classical.choose (show ∃ k, C.dag.node v = .gate () k from ⟨n, h⟩) = n :=
      (OperandNode.gate.inj ((Classical.choose_spec (show ∃ k, C.dag.node v = .gate () k from
        ⟨n, h⟩)).symm.trans h)).2
    simpa [odeTrajectory, hn] using hg
termination_by (C.dag.rank v).val
decreasing_by all_goals exact C.dag.operand_lt v _


/-- Each coordinate of the trajectory satisfies its polynomial equation.
At the coordinate indexed by none the derivative is one. -/
theorem hasDerivAt_trajectory (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (i : C.ODEIndex) :
    HasDerivAt (fun t => C.odeTrajectory A t i)
      (MvPolynomial.eval (C.odeTrajectory A z) (C.odeField i)) z := by
  rcases i with _ | ⟨g, i⟩
  · simpa [odeTrajectory, odeField] using hasDerivAt_id' z
  have h := Classical.choose_spec g.property.2
  have hu := C.hasDerivAt_value A hU hz _ (C.operand_reachable g.property.1 (C.port g.val h 0))
  have hw := C.hasDerivAt_value A hU hz _ (C.operand_reachable g.property.1 (C.port g.val h 1))
  have hg := gateDerivatives C A hU hz h g.property.1 hu hw
  fin_cases i
  · simpa [odeTrajectory, odeField] using C.hasDerivAt_value A hU hz g.val g.property.1
  · simpa [odeTrajectory, odeField] using hg.2.1
  · simpa [odeTrajectory, odeField] using hg.2.2

theorem analyticOnNhd_trajectory (i : C.ODEIndex) :
    AnalyticOnNhd ℂ (fun z => C.odeTrajectory A z i) U := by
  intro z hz
  rcases i with _ | ⟨g, i⟩
  · exact analyticAt_id
  have h := Classical.choose_spec g.property.2
  have hu := A.analyticValue _ (C.operand_reachable g.property.1 (C.port g.val h 0)) z hz
  have hw := A.analyticValue _ (C.operand_reachable g.property.1 (C.port g.val h 1)) z hz
  have he := (A.gate _ _ h g.property.1).2.1 hz
  have hw0 : A.value (C.dag.operand g.val (C.port g.val h 1)) z ≠ 0 := by
    rw [← he]
    exact exp_ne_zero _
  fin_cases i
  · exact A.analyticValue g.val g.property.1 z hz
  · exact hu.cexp'
  · exact hw.inv hw0

theorem odeField_nonsingular (state : C.ODEIndex → ℂ) :
    (fun i => MvPolynomial.eval state (C.odeField i)) ≠ 0 := by
  intro h
  have hn := congrFun h none
  simp [odeField] at hn

noncomputable def odeOutput (s : Scalar → ℂ) : MvPolynomial C.ODEIndex ℂ :=
  match h : C.dag.node C.output with
  | .input _ => X none
  | .scalar a => MvPolynomial.C (s a)
  | .gate () n => X (some (⟨C.output, C.output_reachable, n, h⟩, 0))

theorem eval_odeOutput {z : ℂ} (hz : z ∈ U) :
    MvPolynomial.eval (C.odeTrajectory A z) (C.odeOutput s) = A.value C.output z := by
  rw [odeOutput]
  split
  · rename_i a h
    simpa [odeTrajectory] using (A.input _ a C.output_reachable h hz).symm
  · rename_i a h
    simpa using (A.scalar _ a C.output_reachable h hz).symm
  · simp [odeTrajectory]

theorem totalDegree_odeOutput : (C.odeOutput s).totalDegree ≤ 1 := by
  rw [odeOutput]
  split <;> simp

noncomputable instance : Fintype C.ODEGate := by
  classical
  unfold ODEGate
  infer_instance

theorem card_odeIndex :
    Fintype.card C.ODEIndex = 3 * Fintype.card C.ODEGate + 1 := by
  simp [ODEIndex, Nat.mul_comm]


/-- Count gates at or below a vertex's rank, counting each producer once. -/
noncomputable def gatesThrough (v : V) : Finset C.ODEGate := by
  classical
  exact Finset.univ.filter (fun g => (C.dag.rank g.val).val ≤ (C.dag.rank v).val)

private theorem card_gatesThrough_operand_lt {v : V} {n : ℕ}
    (h : C.dag.node v = .gate () n) (hv : C.dag.Reachable v) (i : C.dag.Port v) :
    (C.gatesThrough (C.dag.operand v i)).card < (C.gatesThrough v).card := by
  classical
  have hr := C.dag.operand_lt v i
  apply Finset.card_lt_card
  rw [ssubset_iff_subset_ne]
  constructor
  · intro g hg
    simp only [gatesThrough, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact hg.trans hr.le
  · intro he
    let g : C.ODEGate := ⟨v, hv, n, h⟩
    have hm : g ∈ C.gatesThrough v := by
      unfold gatesThrough
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_refl _⟩
    rw [← he] at hm
    unfold gatesThrough at hm
    exact (not_le_of_gt hr) (Finset.mem_filter.mp hm).2

theorem totalDegree_odeDerivative (v : V) (hv : C.dag.Reachable v) :
    (C.odeDerivative v hv).totalDegree ≤ (C.gatesThrough v).card := by
  rw [odeDerivative]
  split
  · simp
  · simp
  · rename_i n h
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    all_goals
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_X]
      rw [Nat.add_comm 1]
      apply Nat.succ_le_of_lt
      exact (totalDegree_odeDerivative _ (C.operand_reachable hv _)).trans_lt
        (C.card_gatesThrough_operand_lt h hv _)
termination_by (C.dag.rank v).val
decreasing_by all_goals exact C.dag.operand_lt v _

private theorem card_gatesThrough_le (v : V) :
    (C.gatesThrough v).card ≤ Fintype.card C.ODEGate :=
  Finset.card_le_univ _

theorem totalDegree_odeField (i : C.ODEIndex) :
    (C.odeField i).totalDegree ≤ Fintype.card C.ODEGate + 1 := by
  rcases i with _ | ⟨g, i⟩
  · simp [odeField]
  have h := Classical.choose_spec g.property.2
  have hg := C.totalDegree_odeDerivative g.val g.property.1
  have hg' := hg.trans (C.card_gatesThrough_le g.val)
  have hp (i : Fin 2) :
      (C.odeDerivative (C.dag.operand g.val (C.port g.val h i))
        (C.operand_reachable g.property.1 _)).totalDegree < Fintype.card C.ODEGate :=
    ((C.totalDegree_odeDerivative _ _).trans_lt
      (C.card_gatesThrough_operand_lt h g.property.1 _)).trans_le (C.card_gatesThrough_le _)
  fin_cases i
  · change (C.odeDerivative g.val g.property.1).totalDegree ≤ _
    omega
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_X]
    have := hp 0
    omega
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_neg, totalDegree_X_pow]
    have := hp 1
    omega


theorem odeField_of_card_eq_zero (hs : Fintype.card C.ODEGate = 0) (i : C.ODEIndex) :
    C.odeField i = 1 := by
  rcases i with _ | ⟨g, i⟩
  · rfl
  · exact ((Fintype.card_pos_iff.mpr ⟨g⟩).ne' hs).elim

/-- The principal evaluation provides compatible lifts on its open safe locus. -/
noncomputable def principalCompatible (s : Scalar → ℂ) :
    C.Compatible s {z | C.safe s C.output z} where
  value := C.value s
  lift v := open Classical in if h : C.dag.node v = .gate () 2 then
      fun z => log (C.value s (C.dag.operand v (C.port v h 1)) z)
    else fun _ => 0
  analyticValue v hv z hz := C.analyticAt_value v (C.safe_of_reachable hz hv)
  input _ _ _ h _ _ := C.value_input h
  scalar _ _ _ h _ _ := C.value_scalar h
  gate v n h hv := by
    have hn := C.binary v n h
    subst n
    simp only [dite_eq_left h]
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      have hg := (C.safe_gate h).mp (C.safe_of_reachable hz hv)
      exact (C.analyticAt_value _ hg.2.1).clog hg.2.2
    · intro z hz
      exact exp_log (fun he => zero_notMem_slitPlane (he ▸
        ((C.safe_gate h).mp (C.safe_of_reachable hz hv)).2.2))
    · intro z _
      exact C.value_gate h


/-- Forgetting reachability embeds the distinct reachable gates among the stored producers. -/
theorem card_odeGate_le_storedGateCount :
    Fintype.card C.ODEGate ≤ C.dag.storedGateCount := by
  rw [OperandDAG.storedGateCount, Nat.card_eq_fintype_card]
  let forget : C.ODEGate → C.dag.Gate := fun g =>
    ⟨g.val, by
      obtain ⟨n, hn⟩ := g.property.2
      simp [hn, OperandNode.isGate]⟩
  exact Fintype.card_le_of_injective forget (fun _ _ h => Subtype.ext (congrArg (fun g : C.dag.Gate => g.val) h))

/-- The external multiplicity estimate of Binyamini, arXiv:1406.1858v2,
Corollary 1, equation (4), in local time coordinates centered at zero.
The finite coordinate type labels the coordinates of complex affine space. -/
def PolynomialMultiplicityEstimate : Prop :=
  ∀ {ι : Type u} [Fintype ι] [Nonempty ι]
    (Q : ι → MvPolynomial ι ℂ) (P : MvPolynomial ι ℂ) (γ : ℂ → ι → ℂ)
    (U : Set ℂ) (p q : ℕ),
    IsOpen U → 0 ∈ U →
    (∀ i, AnalyticOnNhd ℂ (fun z => γ z i) U) →
    (∀ z ∈ U, ∀ i, HasDerivAt (fun t => γ t i) (MvPolynomial.eval (γ z) (Q i)) z) →
    (fun i => MvPolynomial.eval (γ 0) (Q i)) ≠ 0 →
    Fintype.card ι - 1 ≤ p → 1 ≤ q →
    P.totalDegree ≤ p → (∀ i, (Q i).totalDegree ≤ q) →
    analyticOrderAt (fun z => MvPolynomial.eval (γ z) P) 0 ≠ ⊤ →
    analyticOrderNatAt (fun z => MvPolynomial.eval (γ z) P) 0 ≤
      2 ^ (Fintype.card ι + 1) * (p + (Fintype.card ι - 1) * (q - 1)) ^ Fintype.card ι

private theorem power_order (k : ℕ) :
    analyticOrderAt (fun z : ℂ => z ^ k) 0 = k := by
  simpa [Pi.pow_def] using (analyticOrderAt_centeredMonomial (z₀ := (0 : ℂ)) (n := k))

theorem Compatible.odeGate_card_pos_of_power {n : ℕ} (hn : 0 < n)
    (hU : IsOpen U) (hz : 0 ∈ U)
    (hPower : A.value C.output =ᶠ[nhds 0] fun z => z ^ (2 ^ n : ℕ)) :
    0 < Fintype.card C.ODEGate := by
  by_contra! hcard
  have hk : 1 < (2 : ℕ) ^ n := one_lt_pow₀ (by decide) hn.ne'
  have horder := (analyticOrderAt_congr hPower).trans (power_order (2 ^ n))
  cases h : C.dag.node C.output with
  | input a =>
    have he : A.value C.output =ᶠ[nhds 0] id :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun _ hx => A.input _ _ C.output_reachable h hx)
    have he' := analyticOrderAt_congr he
    rw [analyticOrderAt_id, horder] at he'
    exact hk.ne' (by exact_mod_cast he')
  | scalar a =>
    have he : A.value C.output =ᶠ[nhds 0] fun _ => s a :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun _ hx => A.scalar _ _ C.output_reachable h hx)
    have he' := analyticOrderAt_congr he
    by_cases hs : s a = 0 <;> simp [analyticOrderAt_const, hs, horder] at he'
  | gate a k =>
    cases a
    exact (Nat.not_lt_of_ge hcard) (Fintype.card_pos_iff.mpr ⟨⟨_, C.output_reachable, k, h⟩⟩)

/-- Conditional numerical bound for any compatible lift near zero. -/
theorem Compatible.power_multiplicity_bound (estimate : PolynomialMultiplicityEstimate.{u})
    {n : ℕ} (hn : 0 < n) (hU : IsOpen U) (hz : 0 ∈ U)
    (hPower : A.value C.output =ᶠ[nhds 0] fun z => z ^ (2 ^ n : ℕ)) :
    let g := Fintype.card C.ODEGate
    2 ^ n ≤ 2 ^ (3 * g + 2) * (3 * g * (g + 1)) ^ (3 * g + 1) := by
  let g := Fintype.card C.ODEGate
  have hg : 0 < g := Compatible.odeGate_card_pos_of_power C A hn hU hz hPower
  have he : (fun z => MvPolynomial.eval (C.odeTrajectory A z) (C.odeOutput s)) =ᶠ[nhds 0]
      fun z => z ^ (2 ^ n : ℕ) :=
    Filter.EventuallyEq.trans
      (Filter.eventually_of_mem (hU.mem_nhds hz) (fun _ hx => C.eval_odeOutput A hx)) hPower
  have ho := (analyticOrderAt_congr he).trans (power_order (2 ^ n))
  have hb := estimate C.odeField (C.odeOutput s) (C.odeTrajectory A) U (3 * g) (g + 1)
    hU hz (C.analyticOnNhd_trajectory A) (fun _ hx => C.hasDerivAt_trajectory A hU hx)
    (C.odeField_nonsingular _) (by rw [C.card_odeIndex]; simp [g]) (by omega)
    ((C.totalDegree_odeOutput (s := s)).trans (by omega)) C.totalDegree_odeField
    (by rw [ho]; simp)
  rw [analyticOrderNatAt, ho, ENat.toNat_natCast, C.card_odeIndex] at hb
  change 2 ^ n ≤ 2 ^ (3 * g + 2) * (3 * g * (g + 1)) ^ (3 * g + 1)
  have ha : 3 * g + 1 + 1 = 3 * g + 2 := by omega
  have hd : 3 * g + 1 - 1 = 3 * g := by omega
  have hq : g + 1 - 1 = g := by omega
  change 2 ^ n ≤ 2 ^ (3 * g + 1 + 1) *
    (3 * g + (3 * g + 1 - 1) * (g + 1 - 1)) ^ (3 * g + 1) at hb
  rw [ha, hd, hq] at hb
  rwa [Nat.mul_add, Nat.mul_one, Nat.add_comm (3 * g * g)]

/-- A principal representation near zero supplies the trajectory on the full open safe locus. -/
theorem Represents.reachable_power_multiplicity_bound (estimate : PolynomialMultiplicityEstimate.{u})
    {n : ℕ} (hn : 0 < n) (hU : U ∈ nhds 0)
    (h : C.Represents s U (fun z => z ^ (2 ^ n : ℕ))) :
    let g := Fintype.card C.ODEGate
    0 < g ∧ 2 ^ n ≤ 2 ^ (3 * g + 2) * (3 * g * (g + 1)) ^ (3 * g + 1) := by
  have hzero := Represents.definedOn C h 0 (mem_of_mem_nhds hU)
  have he : (C.principalCompatible s).value C.output =ᶠ[nhds 0] fun z => z ^ (2 ^ n : ℕ) :=
    Filter.eventually_of_mem hU fun z hz =>
      Option.some.inj ((C.eval_eq_some_of_safe (Represents.definedOn C h z hz)).symm.trans (h z hz))
  have hb := Compatible.power_multiplicity_bound C (C.principalCompatible s)
    estimate hn (C.isOpen_defined s) hzero he
  have hp := Compatible.odeGate_card_pos_of_power C (C.principalCompatible s)
    hn (C.isOpen_defined s) hzero he
  exact ⟨hp, hb⟩

/-- A principal representation near zero supplies the trajectory on the full open safe locus. -/
theorem Represents.power_multiplicity_bound (estimate : PolynomialMultiplicityEstimate.{u})
    {n : ℕ} (hn : 0 < n) (hU : U ∈ nhds 0)
    (h : C.Represents s U (fun z => z ^ (2 ^ n : ℕ))) :
    let g := C.dag.storedGateCount
    2 ^ n ≤ 2 ^ (3 * g + 2) * (3 * g * (g + 1)) ^ (3 * g + 1) := by
  obtain ⟨hp, hb⟩ := Represents.reachable_power_multiplicity_bound C estimate hn hU h
  have hg := C.card_odeGate_le_storedGateCount
  dsimp only at hb ⊢
  refine hb.trans ?_
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
  let k := C.dag.storedGateCount
  have hbase : 3 * Fintype.card C.ODEGate * (Fintype.card C.ODEGate + 1) ≤
      3 * k * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hexp : 3 * Fintype.card C.ODEGate + 1 ≤ 3 * k + 1 := by omega
  exact (Nat.pow_le_pow_left hbase _).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hexp)

/-- The open disk about one contains a neighbourhood of zero exactly when its radius exceeds one. -/
theorem Represents.disk_power_multiplicity_bound (estimate : PolynomialMultiplicityEstimate.{u})
    {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 1 < r)
    (h : C.Represents s (Metric.ball 1 r) (fun z => z ^ (2 ^ n : ℕ))) :
    let g := C.dag.storedGateCount
    2 ^ n ≤ 2 ^ (3 * g + 2) * (3 * g * (g + 1)) ^ (3 * g + 1) :=
  Represents.power_multiplicity_bound C estimate hn
    (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, Complex.dist_eq] using hr)) h

end Incidence.EMLCircuit
