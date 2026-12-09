module

public import CRT.Representations.Sections.PolynomialCircuit

@[expose] public section

namespace Incidence
open Set Polynomial
open scoped ENat Topology

structure PolynomialTemplate where
  Vertex : Type
  [finiteVertex : Fintype Vertex]
  circuit : PolynomialCircuit Vertex

attribute [instance] PolynomialTemplate.finiteVertex

/-- Finite ranked DAGs with free complex scalars and stored binary operation cost. -/
noncomputable def polynomialClass : WitnessClass ℂ ℂ where
  Template := PolynomialTemplate
  cost t := t.circuit.dag.storedGateCount
  realizes t U f := EqOn t.circuit.evaluate f U
  restrict hUV h := fun _ hx => h (hUV hx)
  congr hfg h := h.trans hfg

theorem polynomial_eq_of_open {U : Set ℂ} (ho : IsOpen U) (hn : U.Nonempty)
    {p q : ℂ[X]} (h : EqOn (fun x => p.eval x) (fun x => q.eval x) U) : p = q := by
  obtain ⟨x, hx⟩ := hn
  exact p.eq_of_infinite_eval_eq q
    ((infinite_of_mem_nhds x (ho.mem_nhds hx)).mono h)

private theorem realizes_squaring {U : Set ℂ} {f : ℂ → ℂ} (n : ℕ)
    (h : EqOn (fun x => x ^ (2 ^ n)) f U) : polynomialClass.Within U f n := by
  refine ⟨⟨Fin (n + 1), PolynomialCircuit.squaring n⟩, ?_, ?_⟩
  · intro x hx
    change (PolynomialCircuit.squaring n).polynomial.eval x = f x
    simpa [PolynomialCircuit.polynomial_squaring] using h hx
  · exact (PolynomialCircuit.stored_squaring n).le

theorem power_budget_lower {U : Set ℂ} {f : ℂ → ℂ} {n k : ℕ}
    (ho : IsOpen U) (hn : U.Nonempty) (hf : EqOn (fun x => x ^ (2 ^ n)) f U)
    (hw : polynomialClass.Within U f k) : n ≤ k := by
  obtain ⟨⟨V, D⟩, hD, hc⟩ := hw
  have he : D.polynomial = X ^ (2 ^ n) :=
    polynomial_eq_of_open ho hn (fun x hx => by
      simpa [PolynomialCircuit.evaluate] using (hD hx).trans (hf hx).symm)
  have hdegree := D.natDegree_le
  rw [he, natDegree_X_pow] at hdegree
  exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hdegree).trans hc

theorem polynomial_no_finite_gap {U : Set ℂ} {f : ℂ → ℂ} (ho : IsOpen U)
    (hn : U.Nonempty) (hfinite : polynomialClass.intrinsic U f ≠ ⊤) :
    polynomialClass.localCost U f = polynomialClass.intrinsic U f := by
  apply le_antisymm (polynomialClass.localCost_le_intrinsic ho)
  obtain ⟨x, hx⟩ := hn
  obtain ⟨t, ht⟩ := not_not.mp (fun h => hfinite (polynomialClass.intrinsic_eq_top_iff.mpr h))
  apply le_trans _ (le_iSup (fun y : U => polynomialClass.pointCost U f y.val) ⟨x, hx⟩)
  apply le_iInf
  rintro ⟨N, hNo, hxN, hNU⟩
  apply le_iInf
  rintro ⟨q, hq⟩
  change PolynomialTemplate at t q
  have he : q.circuit.polynomial = t.circuit.polynomial :=
    polynomial_eq_of_open hNo ⟨x, hxN⟩
      (fun _ hy => (hq hy).trans (ht (hNU hy)).symm)
  have hglobal : polynomialClass.realizes q U f := by
    intro y hy
    change q.circuit.polynomial.eval y = f y
    rw [he]
    exact ht hy
  exact iInf_le (fun q : {q // polynomialClass.realizes q U f} =>
    (polynomialClass.cost q.val : ℕ∞)) ⟨q, hglobal⟩

/-- Any two disjoint nonempty open disks give this example by instantiating
the opens. The left observation is the input and the right is zero. -/
theorem piecewise_input_zero_gap {U V : Set ℂ} {f : ℂ → ℂ}
    (hoU : IsOpen U) (hoV : IsOpen V) (hnU : U.Nonempty) (hnV : V.Nonempty)
    (hU : EqOn id f U) (hV : EqOn (fun _ => 0) f V) :
    polynomialClass.localCost (U ∪ V) f = 0 ∧
      polynomialClass.intrinsic (U ∪ V) f = ⊤ := by
  constructor
  · apply le_antisymm _ bot_le
    apply polynomialClass.localCost_le_iff.mpr
    intro x hx
    rcases hx with hx | hx
    · exact ⟨⟨U, hoU, hx, subset_union_left⟩, realizes_squaring 0 (fun _ hx => by simpa using hU hx)⟩
    · refine ⟨⟨V, hoV, hx, subset_union_right⟩,
        ⟨Unit, PolynomialCircuit.constant 0⟩, ?_, ?_⟩
      · intro x hx
        change (PolynomialCircuit.constant 0).polynomial.eval x = f x
        simpa [PolynomialCircuit.polynomial_constant] using hV hx
      · exact (PolynomialCircuit.stored_constant 0).le
  · apply polynomialClass.intrinsic_eq_top_iff.mpr
    rintro ⟨⟨W, D⟩, h⟩
    have hX : D.polynomial = X := polynomial_eq_of_open hoU hnU (fun x hx => by
      simpa [PolynomialCircuit.evaluate] using (h (Or.inl hx)).trans (hU hx).symm)
    have h0 : D.polynomial = 0 := polynomial_eq_of_open hoV hnV (fun x hx => by
      simpa [PolynomialCircuit.evaluate] using (h (Or.inr hx)).trans (hV hx).symm)
    exact X_ne_zero (hX.symm.trans h0)

/-- Open disks centred at the positive integers. -/
noncomputable def powerDisk (i : ℕ) : Set ℂ := Metric.ball ((i + 1 : ℕ) : ℂ) (1 / 4)

theorem powerDisk_center (i : ℕ) : ((i + 1 : ℕ) : ℂ) ∈ powerDisk i :=
  Metric.mem_ball_self (by norm_num)

theorem powerDisk_disjoint {i j : ℕ} (h : i ≠ j) :
    Disjoint (powerDisk i) (powerDisk j) := by
  apply Metric.ball_disjoint_ball
  rw [Complex.dist_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne h with hij | hji
  · have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    push_cast
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
    push_cast
    rw [abs_of_nonneg (by linarith)]
    linarith

open Classical in
theorem two_disk_gap :
    let f (x : ℂ) := if x ∈ powerDisk 0 then x else 0
    polynomialClass.localCost (powerDisk 0 ∪ powerDisk 1) f = 0 ∧
      polynomialClass.intrinsic (powerDisk 0 ∪ powerDisk 1) f = ⊤ := by
  dsimp
  apply piecewise_input_zero_gap Metric.isOpen_ball Metric.isOpen_ball
    ⟨_, powerDisk_center 0⟩ ⟨_, powerDisk_center 1⟩
  · intro x hx
    exact (ite_eq_left hx).symm
  · intro x hx
    have hn : x ∉ powerDisk 0 :=
      fun h => disjoint_left.mp (powerDisk_disjoint (by decide : 0 ≠ 1)) h hx
    exact (ite_eq_right hn).symm

open Classical in
noncomputable def piecewisePower (x : ℂ) : ℂ :=
  if h : ∃ i, x ∈ powerDisk i then x ^ (2 ^ (Classical.choose h + 1)) else 0

theorem piecewisePower_on_disk (i : ℕ) :
    EqOn (fun x : ℂ => x ^ (2 ^ (i + 1))) piecewisePower (powerDisk i) := by
  intro x hx
  have h : ∃ j, x ∈ powerDisk j := ⟨i, hx⟩
  have he : Classical.choose h = i := by
    by_contra hn
    exact Set.disjoint_left.mp (powerDisk_disjoint hn) (Classical.choose_spec h) hx
  rw [piecewisePower, dite_eq_left h, he]

theorem piecewisePower_holomorphic : DifferentiableOn ℂ piecewisePower (⋃ i, powerDisk i) := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have he : piecewisePower =ᶠ[𝓝 x] (fun y : ℂ => y ^ (2 ^ (i + 1))) :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hi) (piecewisePower_on_disk i).symm
  exact (((differentiableAt_id : DifferentiableAt ℂ id x).pow _).congr_of_eventuallyEq he).differentiableWithinAt

theorem piecewisePower_pointCost {i : ℕ} {x : ℂ} (hx : x ∈ powerDisk i) :
    polynomialClass.pointCost (⋃ i, powerDisk i) piecewisePower x = ((i + 1 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · exact polynomialClass.pointCost_le_iff.mpr
      ⟨⟨powerDisk i, Metric.isOpen_ball, hx, subset_iUnion powerDisk i⟩,
        realizes_squaring (i + 1) (piecewisePower_on_disk i)⟩
  · have hn : ¬ polynomialClass.pointCost (⋃ i, powerDisk i) piecewisePower x ≤ (i : ℕ∞) := by
      intro h
      obtain ⟨⟨N, ho, hxN, _⟩, hw⟩ := polynomialClass.pointCost_le_iff.mp h
      have hbad := power_budget_lower (ho.inter Metric.isOpen_ball) ⟨x, hxN, hx⟩
        (fun _ hy => piecewisePower_on_disk i hy.2)
        (polynomialClass.within_restrict hw inter_subset_left)
      omega
    simpa only [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt (lt_of_not_ge hn)

theorem piecewisePower_no_uniform_budget (n : ℕ) :
    ¬ polynomialClass.localCost (⋃ i, powerDisk i) piecewisePower ≤ (n : ℕ∞) := by
  intro h
  let x : (⋃ i, powerDisk i) := ⟨((n + 1 : ℕ) : ℂ), mem_iUnion.mpr ⟨n, powerDisk_center n⟩⟩
  have hx := (le_iSup (fun y : (⋃ i, powerDisk i) =>
    polynomialClass.pointCost (⋃ i, powerDisk i) piecewisePower y.val) x).trans h
  change polynomialClass.pointCost (⋃ i, powerDisk i) piecewisePower (((n + 1 : ℕ) : ℂ)) ≤ _ at hx
  rw [piecewisePower_pointCost (powerDisk_center n)] at hx
  exact (Nat.not_succ_le_self n) (by exact_mod_cast hx)

theorem piecewisePower_pointwise_finite {x : ℂ} (hx : x ∈ ⋃ i, powerDisk i) :
    polynomialClass.pointCost (⋃ i, powerDisk i) piecewisePower x ≠ ⊤ := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  rw [piecewisePower_pointCost hi]
  exact ENat.natCast_ne_top _

theorem connected_local_polynomial {U : Set ℂ} {f : ℂ → ℂ}
    (hc : IsPreconnected U) (hn : U.Nonempty)
    (hl : ∀ x ∈ U, ∃ n, polynomialClass.LocallyWithin U f x n) :
    ∃ t, polynomialClass.realizes t U f := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨_, W, t, ht, _⟩ := hl x hx
  -- Use all open sets on which this same polynomial works, including away from x.
  let A : Set ℂ := ⋃ (N : {N : Set ℂ // IsOpen N ∧ N ⊆ U ∧
    polynomialClass.realizes t N f}), N.val
  let B : Set ℂ := ⋃ (N : {N : Set ℂ // IsOpen N ∧ Disjoint N A}), N.val
  have hA : IsOpen A := isOpen_iUnion fun N => N.property.1
  have hB : IsOpen B := isOpen_iUnion fun N => N.property.1
  have hxA : x ∈ A := mem_iUnion.mpr ⟨⟨W.val, W.property.1, W.property.2.2, ht⟩, W.property.2.1⟩
  have hBA : Disjoint B A := by
    apply disjoint_left.mpr
    intro y hy hya
    obtain ⟨N, hyN⟩ := mem_iUnion.mp hy
    exact disjoint_left.mp N.property.2 hyN hya
  have hcover : U ⊆ A ∪ B := by
    intro y hy
    obtain ⟨_, N, q, hq, _⟩ := hl y hy
    change PolynomialTemplate at t q
    by_cases hd : Disjoint N.val A
    · exact Or.inr (mem_iUnion.mpr ⟨⟨N.val, N.property.1, hd⟩, N.property.2.1⟩)
    · obtain ⟨z, hzN, hzA⟩ := not_disjoint_iff.mp hd
      obtain ⟨M, hzM⟩ := mem_iUnion.mp hzA
      have he : q.circuit.polynomial = t.circuit.polynomial :=
        polynomial_eq_of_open (N.property.1.inter M.property.1) ⟨z, hzN, hzM⟩
          (fun _ h => (hq h.1).trans (M.property.2.2 h.2).symm)
      have htN : polynomialClass.realizes t N.val f := by
        intro w hw
        change t.circuit.polynomial.eval w = f w
        rw [← he]
        exact hq hw
      exact Or.inl (mem_iUnion.mpr ⟨⟨N.val, N.property.1, N.property.2.2, htN⟩, N.property.2.1⟩)
  have hsub := hc.subset_left_of_subset_union hA hB hBA.symm hcover ⟨x, hx, hxA⟩
  refine ⟨t, fun y hy => ?_⟩
  obtain ⟨N, hyN⟩ := mem_iUnion.mp (hsub hy)
  exact N.property.2.2 hyN

end Incidence
