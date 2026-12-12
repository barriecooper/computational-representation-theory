module

public import CRT.Algebraic.Affine.GraphDeformation

@[expose] public section

namespace Incidence.AffineGraph

open Filter

noncomputable section

def pathWeights (t : ℝ) : Bool → ℝ := fun e => if e then 1 else t

def fastValue (t : ℝ) : ℝ := t+1 + Real.sqrt (t^2-t+1)

def slowValue (t : ℝ) : ℝ := t+1 - Real.sqrt (t^2-t+1)

def pathMode (t value : ℝ) : Fin 3 → ℝ := pathState t (t-value) (value-2*t)

theorem path_laplacian (t x y z : ℝ) :
    twoEdgePath.laplacian (fun _ => 1) (pathWeights t) (pathState x y z) =
      pathState (t*(x-y)) (t*(y-x)+(y-z)) (z-y) := by
  funext i
  fin_cases i <;>
    simp [Graph.laplacian, Graph.incidenceAdjoint, Graph.deltaOver, twoEdgePath, pathState, pathWeights] <;>
    ring

theorem path_mode (t value : ℝ) (h : value^2-2*(t+1)*value+3*t = 0) :
    twoEdgePath.laplacian (fun _ => 1) (pathWeights t) (pathMode t value) = value • pathMode t value := by
  rw [pathMode, path_laplacian]
  funext i
  fin_cases i <;> simp [pathState] <;> nlinarith only [h]

theorem pathMode_nonzero (t value : ℝ) (ht : t ≠ 0) : pathMode t value ≠ 0 := by
  intro h
  exact ht (congrFun h 0)

private theorem radicand_nonneg (t : ℝ) : 0 ≤ t^2-t+1 := by
  nlinarith [sq_nonneg (t-1/2)]

theorem fast_eigenvector (t : ℝ) :
    twoEdgePath.laplacian (fun _ => 1) (pathWeights t) (pathMode t (fastValue t)) =
      fastValue t • pathMode t (fastValue t) := by
  apply path_mode
  unfold fastValue
  nlinarith only [Real.sq_sqrt (radicand_nonneg t)]

theorem slow_eigenvector (t : ℝ) :
    twoEdgePath.laplacian (fun _ => 1) (pathWeights t) (pathMode t (slowValue t)) =
      slowValue t • pathMode t (slowValue t) := by
  apply path_mode
  unfold slowValue
  nlinarith only [Real.sq_sqrt (radicand_nonneg t)]

theorem fast_diverges : Tendsto fastValue atTop atTop := by
  refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem slow_converges : Tendsto slowValue atTop (nhds (3/2)) := by
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hf : Tendsto (fun t : ℝ => 1-t⁻¹+t⁻¹^2) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hi |>.add (hi.pow 2)
  have hs : Tendsto (fun t : ℝ => Real.sqrt (1-t⁻¹+t⁻¹^2)) atTop (nhds 1) := by
    exact (Real.continuous_sqrt.tendsto' 1 1 Real.sqrt_one).comp hf
  have hd : Tendsto (fun t : ℝ => 1+t⁻¹+Real.sqrt (1-t⁻¹+t⁻¹^2)) atTop (nhds 2) := by
    simpa [show (1:ℝ)+1=2 by norm_num] using (tendsto_const_nhds (x := (1 : ℝ))).add hi |>.add hs
  refine ((tendsto_const_nhds (x := (3 : ℝ))).div hd (by norm_num)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hrad : t^2-t+1 = t^2*(1-t⁻¹+t⁻¹^2) := by field_simp [ht.ne']
  have hsq : Real.sqrt (t^2-t+1) = t * Real.sqrt (1-t⁻¹+t⁻¹^2) := by
    rw [hrad, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  have hsquare := Real.sq_sqrt (radicand_nonneg t)
  have hfac : slowValue t * fastValue t = 3*t := by
    unfold slowValue fastValue
    nlinarith only [hsquare]
  have hfast : fastValue t = t*(1+t⁻¹+Real.sqrt (1-t⁻¹+t⁻¹^2)) := by
    unfold fastValue
    rw [hsq]
    field_simp [ht.ne']
  have hpos : 0 < 1+t⁻¹+Real.sqrt (1-t⁻¹+t⁻¹^2) := by positivity
  apply (div_eq_iff hpos.ne').mpr
  rw [hfast] at hfac
  have he : t * (slowValue t * (1+t⁻¹+Real.sqrt (1-t⁻¹+t⁻¹^2))) = t*3 := by
    convert hfac using 1 <;> ring
  exact mul_left_cancel₀ ht.ne' he.symm

def pathContract : Fin 3 → Bool := fun v => v = 2

theorem path_pushMass (b : Bool) :
    Graph.pushMass pathContract (fun _ => (1 : ℝ)) b = if b then 1 else 2 := by
  cases b <;> norm_num [Graph.pushMass, pathContract, Fin.sum_univ_succ]

theorem path_contracted_eigenvalue (t : ℝ) :
    (twoEdgePath.contract pathContract).laplacian (Graph.pushMass pathContract (fun _ => 1))
      (pathWeights t) (fun b => if b then 2 else -1) =
      (3/2 : ℝ) • (fun b : Bool => if b then 2 else -1) := by
  funext b
  cases b <;>
    norm_num [Graph.laplacian, Graph.incidenceAdjoint, Graph.deltaOver, Graph.contract,
      pathContract, path_pushMass, twoEdgePath, pathWeights]

theorem path_unit_mass_eigenvalue (t : ℝ) :
    (twoEdgePath.contract pathContract).laplacian (fun _ => 1)
      (pathWeights t) (fun b => if b then 1 else -1) =
      (2 : ℝ) • (fun b : Bool => if b then 1 else -1) := by
  funext b
  cases b <;>
    norm_num [Graph.laplacian, Graph.incidenceAdjoint, Graph.deltaOver, Graph.contract,
      pathContract, twoEdgePath, pathWeights]

/-- A normalized choice of slow eigenvector, using first coordinate one.
The limiting vector pulls back the corresponding contracted eigenvector. -/
def scaledSlowMode (t : ℝ) : Fin 3 → ℝ :=
  pathState 1 (1-slowValue t/t) (slowValue t/t-2)

theorem scaledSlow_eigenvector (t : ℝ) (ht : t ≠ 0) :
    twoEdgePath.laplacian (fun _ => 1) (pathWeights t) (scaledSlowMode t) =
      slowValue t • scaledSlowMode t := by
  let s := slowValue t
  have h : s^2-2*(t+1)*s+3*t = 0 := by
    dsimp [s,slowValue]
    nlinarith only [Real.sq_sqrt (radicand_nonneg t)]
  unfold scaledSlowMode
  rw [path_laplacian]
  funext i
  fin_cases i <;> simp [pathState] <;> field_simp [ht] <;> nlinarith only [h]

theorem slowMode_converges :
    Tendsto scaledSlowMode atTop (nhds (pathState 1 1 (-2))) := by
  have h : Tendsto (fun t : ℝ => slowValue t / t) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using slow_converges.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · simp [scaledSlowMode,pathState]
  · simpa [scaledSlowMode,pathState] using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  · simpa [scaledSlowMode,pathState] using h.sub (tendsto_const_nhds (x := (2 : ℝ)))

theorem slowMode_is_pullback :
    pathState 1 1 (-2) = (fun b : Bool => if b then (-2 : ℝ) else 1) ∘ pathContract := by
  funext i
  fin_cases i <;> norm_num [pathState,pathContract,Function.comp_def]


end

end Incidence.AffineGraph
