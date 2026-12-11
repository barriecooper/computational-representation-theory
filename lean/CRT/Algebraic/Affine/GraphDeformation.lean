module

public import CRT.Algebraic.Affine.GraphEnergy
public import CRT.Algebraic.Geometry.Results.StableLaurent

@[expose] public section

namespace Incidence.AffineGraph.Graph

open scoped BigOperators
open Filter

noncomputable section

variable {V E W : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- Quotienting vertices relabels endpoints while keeping all edge
occurrences, including parallel edges and edges that become loops. -/
def contract (q : V → W) : Graph W E := ⟨q ∘ G.source, q ∘ G.target⟩

omit [Fintype V] [Fintype E] in
theorem contract_delta (q : V → W) (u : W → ℝ) :
    (G.contract q).deltaOver u = G.deltaOver (u ∘ q) := rfl

omit [Fintype V] in
theorem contract_energy (q : V → W) (w : E → ℝ) (u : W → ℝ) :
    (G.contract q).energy w u = G.energy w (u ∘ q) := rfl

omit [Fintype V] [Fintype E] in
theorem contracted_edge_loop (q : V → W) (i : E) (h : q (G.source i) = q (G.target i))
    (u : W → ℝ) : (G.contract q).deltaOver u i = 0 := by
  change u (q (G.target i)) - u (q (G.source i)) = 0
  rw [h, sub_self]

def pushMass [DecidableEq W] (q : V → W) (m : V → ℝ) (a : W) : ℝ :=
  ∑ v, if q v = a then m v else 0

theorem pushMass_pairing [Fintype W] [DecidableEq W] (q : V → W) (m : V → ℝ) (x y : W → ℝ) :
    pairing (pushMass q m) x y = pairing m (x ∘ q) (y ∘ q) := by
  unfold pairing pushMass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp_rw [ite_mul, zero_mul]
  simp [Finset.sum_ite_eq]

theorem pushMass_positive [DecidableEq W] (q : V → W) (hq : Function.Surjective q)
    (m : V → ℝ) (hm : ∀ v, 0 < m v) : ∀ a, 0 < pushMass q m a := by
  intro a
  obtain ⟨v,rfl⟩ := hq a
  have h : m v ≤ pushMass q m (q v) := by
    have hh := Finset.single_le_sum (s := Finset.univ)
      (f := fun u => if q u = q v then m u else 0)
      (fun u _ => by split <;> simp [(hm u).le]) (Finset.mem_univ v)
    simpa [pushMass] using hh
  exact (hm v).trans_le h

/-- The contracted operator is the compression in the induced mass pairing. -/
theorem contract_laplacian_pairing [Fintype W] [DecidableEq V] [DecidableEq W]
    (q : V → W) (hq : Function.Surjective q) (m : V → ℝ) (hm : ∀ v, 0 < m v)
    (w : E → ℝ) (x y : W → ℝ) :
    pairing (pushMass q m) x ((G.contract q).laplacian (pushMass q m) w y) =
      pairing m (x ∘ q) (G.laplacian m w (y ∘ q)) := by
  rw [Graph.laplacian, Graph.laplacian,
    (G.contract q).adjoint_pairing _ _ (fun a => (pushMass_positive q hq m hm a).ne'),
    G.adjoint_pairing _ _ (fun v => (hm v).ne'), G.contract_delta, G.contract_delta]

/-- Delete the chosen occurrence while keeping the same vertex ambient. -/
def delete (i : E) : Graph V {e : E // e ≠ i} :=
  ⟨G.source ∘ Subtype.val, G.target ∘ Subtype.val⟩

omit [Fintype V] in
theorem energy_update [DecidableEq E] (w : E → ℝ) (i : E) (t : ℝ) (x : V → ℝ) :
    G.energy (Function.update w i t) x =
      (∑ e ∈ Finset.univ.erase i, w e * (G.deltaOver x e)^2) +
        t * (G.deltaOver x i)^2 := by
  unfold Graph.energy pairing
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Function.update_self]
  congr 1
  · apply Finset.sum_congr rfl
    intro e he
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
    ring
  · ring

omit [Fintype V] in
theorem delete_energy [DecidableEq E] (w : E → ℝ) (i : E) (x : V → ℝ) :
    (G.delete i).energy (fun e => w e.val) x =
      ∑ e ∈ Finset.univ.erase i, w e * (G.deltaOver x e)^2 := by
  unfold Graph.energy pairing
  change (∑ e : {e : E // e ≠ i}, w e.val * _ * _) = _
  simp_rw [show ∀ e : {e : E // e ≠ i}, (G.delete i).deltaOver x e =
    G.deltaOver x e.val from fun _ => rfl, mul_assoc, ← pow_two]
  rw [← Finset.filter_ne', ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]

omit [Fintype V] in
theorem deletion_limit [DecidableEq E] (w : E → ℝ) (i : E) (x : V → ℝ) :
    Tendsto (fun t : ℝ => G.energy (Function.update w i t) x) (nhds 0)
      (nhds ((G.delete i).energy (fun e => w e.val) x)) := by
  simp only [G.energy_update, G.delete_energy]
  exact (continuous_const.add (continuous_id.mul continuous_const)).tendsto' _ _ (by simp)

omit [Fintype V] in
/-- If the remaining weights are nonnegative, an energy cap controls the
squared discrepancy at the penalized edge. -/
theorem contraction_bound [DecidableEq E] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (i : E) {t B : ℝ} (ht : 0 < t) (x : V → ℝ)
    (hB : G.energy (Function.update w i t) x ≤ B) :
    (G.deltaOver x i)^2 ≤ B / t := by
  rw [G.energy_update] at hB
  have h : 0 ≤ ∑ e ∈ Finset.univ.erase i, w e * (G.deltaOver x e)^2 :=
    Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _)
  apply (le_div_iff₀ ht).mpr
  nlinarith

omit [Fintype V] in
theorem contraction_limit [DecidableEq E] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (i : E) (B : ℝ) (x : ℝ → V → ℝ)
    (hB : ∀ᶠ t in atTop, G.energy (Function.update w i t) (x t) ≤ B) :
    Tendsto (fun t => G.deltaOver (x t) i) atTop (nhds 0) := by
  have hs : Tendsto (fun t => (G.deltaOver (x t) i)^2) atTop (nhds 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hB] with t ht h
      exact G.contraction_bound w hw i ht (x t) h
    · simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := B)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  simpa [Function.comp_def, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using
    (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hs

omit [Fintype V] in
theorem contraction_agreement [Fintype W] [DecidableEq E] (q : V → W)
    (w : E → ℝ) (i : E) (t : ℝ) (h : q (G.source i) = q (G.target i))
    (u : W → ℝ) :
    G.energy (Function.update w i t) (u ∘ q) = (G.contract q).energy w u := by
  rw [contract_energy]
  have hz : G.deltaOver (u ∘ q) i = 0 := G.contracted_edge_loop q i h u
  calc
    _ = G.energy (Function.update w i (w i)) (u ∘ q) := by
      rw [G.energy_update, G.energy_update, hz]
      simp
    _ = _ := by rw [Function.update_eq_self]

end

end Incidence.AffineGraph.Graph

namespace Incidence.AffineGraph

noncomputable section

/-- Converting a squared coercivity estimate to a residual-over-gap estimate. -/
theorem sqrt_coercive_bound {stateEnergy residualEnergy gap : ℝ}
    (hs : 0 ≤ stateEnergy) (hg : 0 < gap) (h : gap * stateEnergy ≤ residualEnergy) :
    Real.sqrt stateEnergy ≤ Real.sqrt residualEnergy / Real.sqrt gap := by
  have hr : 0 ≤ residualEnergy := (mul_nonneg hg.le hs).trans h
  rw [← Real.sqrt_div hr]
  exact Real.sqrt_le_sqrt ((le_div_iff₀ hg).mpr (by rwa [mul_comm]))

/-- The internal vertex in the actual two-edge path is eliminated by a
weighted average. This is an energy minimization, with finite weights. -/
def twoEdgePath : Graph (Fin 3) Bool :=
  ⟨fun e => if e then 1 else 0, fun e => if e then 2 else 1⟩

def pathState (x y z : ℝ) : Fin 3 → ℝ := ![x,y,z]

theorem path_energy (a b x y z : ℝ) :
    twoEdgePath.energy (fun i => if i then b else a) (pathState x y z) =
      a*(y-x)^2 + b*(z-y)^2 := by
  simp [Graph.energy, pairing, Graph.deltaOver, twoEdgePath, pathState]
  ring

theorem path_elimination (a b x y z : ℝ) (h : 0 < a+b) :
    twoEdgePath.energy (fun i => if i then b else a) (pathState x y z) =
      (a*b/(a+b))*(z-x)^2 + (a+b)*(y-(a*x+b*z)/(a+b))^2 := by
  rw [path_energy]
  field_simp
  ring

theorem path_minimum (a b x z : ℝ) (h : 0 < a+b) :
    ∃ y, twoEdgePath.energy (fun i => if i then b else a) (pathState x y z) =
      (a*b/(a+b))*(z-x)^2 ∧ ∀ q,
        (a*b/(a+b))*(z-x)^2 ≤
          twoEdgePath.energy (fun i => if i then b else a) (pathState x q z) := by
  refine ⟨(a*x+b*z)/(a+b), ?_, fun q => ?_⟩
  · rw [path_elimination _ _ _ _ _ h]
    ring
  · rw [path_elimination _ _ _ _ _ h]
    exact le_add_of_nonneg_right (mul_nonneg h.le (sq_nonneg _))

end

end Incidence.AffineGraph
