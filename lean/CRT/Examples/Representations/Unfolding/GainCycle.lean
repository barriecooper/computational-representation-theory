module

public import CRT.Algebraic.Deformation.Lifting.OrderedEnergy
public import CRT.Examples.Representations.Unfolding.GainBudget
public import CRT.Algebraic.Affine.ContractedHodge

/-!
# A marked forest supplying both ports of a gain cycle

Two unit-input forest roots supply independent Euclidean coordinates.
Copy each reading to its two incident ports and take destination minus
transported source. `implemented` derives the family, `effective` computes
the normal coefficient. Only the two upstream coordinates are charged.
-/

@[expose] public section
noncomputable section
namespace Incidence.GainCycle
open LinearMap Budget Relative Filter SquareForest
open scoped Topology RealInnerProductSpace

/-- Unit metrics on the two vertices and the two edge occurrences. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Opposite directed edges with source indexed by the edge itself. -/
def cycle : AffineGraph.Graph (Fin 2) (Fin 2) := ⟨id,![1,0]⟩

/-- The two copies of a vertex reading are tied by the endpoint labels. -/
def label : Fin 2 × Bool → Fin 2 :=
  fun p => if p.2 then cycle.target p.1 else cycle.source p.1

/-- Gain incidence on the marked cycle. The argument is a pair of edge
transports, independent of the Euclidean metrics. -/
def boundary (g : Fin 2 → ℝ) : Plane →ₗ[ℝ] Plane where
  toFun x := WithLp.toLp 2 fun i => x (cycle.target i) - g i * x (cycle.source i)
  map_add' x y := by ext i; simp; ring
  map_smul' r x := by ext i; simp; ring

/-- Execute the eliminated gain program before copying its root observations
to source and target ports. The readout is external to the forest. -/
def machine (k : ℝ) (g : Fin 2 → ℝ) : Plane →ₗ[ℝ] Plane :=
  (boundary g).comp (bank k 2)

/-- Operational identity with actual forest gains and a single copy map. -/
theorem ports (k : ℝ) (g : Fin 2 → ℝ) (x : Plane) (i : Fin 2) :
    let p := PortJet.copy ℝ ℝ label (gains 2 1 k x.ofLp)
    machine k g x i = p (i,true) - g i * p (i,false) := by
  change bank k 2 x (cycle.target i) - g i * bank k 2 x (cycle.source i) = _
  rw [bank_apply,bank_apply]
  rfl

/-- Row coordinates on the two unit metric spaces. -/
def mat (a b c d : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun x := !₂[a*x 0 + b*x 1,c*x 0 + d*x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

/-- Ordinary incidence at the common base. -/
def A := mat (-1) 1 1 (-1)

/-- The two nonzero gain derivatives have opposite signs. -/
def B := mat (-1) 0 0 1

/-- Only the return transport has a direct quadratic correction. -/
def C (c : ℝ) := mat 0 0 0 (-c)

/-- Both implementations agree on the entire upstream input space. -/
theorem implemented (k t : ℝ) (c : ℝ → ℝ) :
    machine k ![1+t,1-t+t^2*c t] = jet A B (fun s => (C (c s)).toContinuousLinearMap) t := by
  ext x i
  rw [ports,independent]
  change _ = A x i + t * B x i + t^2 * C (c t) x i
  fin_cases i <;> simp [PortJet.copy,label,cycle,A,B,C,mat] <;> ring

private theorem constant (x : ker A) : x.val 1 = x.val 0 := by
  have h := congrArg (fun y : Plane => y 0) (mem_ker.mp x.property)
  simp [A,mat] at h
  linarith

/-- First-order motion of any constant vertex field can be compensated. -/
theorem tangent : ker A ≤ (range A).comap B := by
  intro x hx
  have h := constant ⟨x,hx⟩
  refine ⟨!₂[x 0,0],?_⟩
  change x 1 = x 0 at h
  ext i
  fin_cases i <;> simp [A,B,mat,h]

private theorem normal (x : Plane) (h : x 1 = x 0) : x ∈ (range A)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  rintro _ ⟨v,rfl⟩
  simp [PiLp.inner_apply,Fin.sum_univ_two,A,mat,h]
  ring

/-- The first-order lift contributes half the constant mode. The direct
term subtracts c/2. Thus reciprocal gains cancel the entire coefficient. -/
theorem effective (c : ℝ) (x : ker A) :
    velocity A (corrected A B (C c)) x = ((1-c)/2) • x.val := by
  have h := constant x
  let v : Plane := !₂[-x.val 0,0]
  have hv : A v = -B x.val := by
    ext i
    fin_cases i <;> simp [A,B,v,mat,h]
  rw [← compensation A B (C c) tangent x v hv]
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact (range A)ᗮ.smul_mem _ (normal _ h)
  · rw [Submodule.orthogonal_orthogonal]
    refine ⟨!₂[0,(1+c)/2*x.val 0],?_⟩
    ext i
    fin_cases i <;> simp [A,B,C,v,mat,h] <;> ring

/-- Constant unit normal target, also a legal unit vertex direction. -/
def unit : Plane := !₂[Real.sqrt (1/2),Real.sqrt (1/2)]

/-- The two equal coordinates use the Euclidean normalisation. -/
theorem unit_norm : ‖unit‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  norm_num [unit,Real.norm_eq_abs,sq_abs,Real.sq_sqrt]

/-- Realise the unit normal as a vertex field in the old kernel. -/
def mode : ker A := ⟨unit,by
  rw [LinearMap.mem_ker]
  ext i
  fin_cases i <;> simp [A,unit,mat]⟩

private theorem price (R : ℝ) (hR : 0 ≤ R) :
    curve A (corrected A B (C 0)) unit R = max 0 (1 - R/2) := by
  unfold curve
  rw [Submodule.starProjection_eq_self_iff.mpr (normal unit rfl)]
  let W := velocity A (corrected A B (C 0))
  let r := min R 2
  have hr : 0 ≤ r := le_min hR (by norm_num)
  have m : ‖mode‖ = 1 := unit_norm
  apply le_antisymm
  · have l := least W unit R (r • mode) (by
      rw [norm_smul,m,Real.norm_of_nonneg hr,mul_one]; exact min_le_left _ _)
    apply l.trans
    rw [map_smul,show W mode = ((1-0:ℝ)/2) • unit from effective 0 mode,
      smul_smul,show ∀ a : ℝ, a • unit - unit = (a-1) • unit from fun a => by rw [sub_smul,one_smul],norm_smul,unit_norm,Real.norm_eq_abs]
    unfold r
    rw [abs_of_nonpos (by linarith [min_le_right R (2:ℝ)])]
    rcases le_total R 2 with e|e
    · rw [min_eq_left e]; exact le_trans (by linarith) (le_max_right _ _)
    · rw [min_eq_right e]; exact le_trans (by norm_num) (le_max_left _ _)
  · refine max_le (norm_nonneg _) ?_
    let u := fit W unit R
    have b : ‖u.val‖ ≤ R := feasible W unit R hR
    have d := norm_sub_norm_le unit (W u)
    rw [norm_sub_rev,unit_norm] at d
    apply le_trans _ d
    unfold W
    rw [effective,norm_smul,Real.norm_eq_abs]
    norm_num
    linarith

/-- The implemented affine cycle has limiting error max(0,1-R/2).
The least scaled budget for the unit normal is therefore two. -/
theorem radius (k R : ℝ) (hR : 0 < R) :
    Tendsto (fun t => value (machine k ![1+t,1-t]) unit (R / t^2)) (𝓝[≠] 0)
      (𝓝 (max 0 (1-R/2))) := by
  have e (t : ℝ) := implemented k t (fun _ => 0)
  simp only [mul_zero,add_zero] at e
  simp only [e,← price R hR.le]
  exact second_law A B (C 0) _ unit R tangent tendsto_const_nhds hR

/-- The return edge now uses the inverse gain. Both derivatives are
unchanged but the normal target remains at limiting distance one. -/
theorem inverse_radius (k R : ℝ) (hR : 0 < R) :
    Tendsto (fun t => value (machine k ![1+t,(1+t)⁻¹]) unit (R / t^2)) (𝓝[≠] 0)
      (𝓝 1) := by
  let c := fun t : ℝ => (1+t)⁻¹
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have p := ht.const_add 1
  rw [add_zero] at p
  have hc : Tendsto c (𝓝[≠] 0) (𝓝 1) := by simpa [c] using p.inv₀ one_ne_zero
  have eq (s : ℝ) : (C s).toContinuousLinearMap = s • (C 1).toContinuousLinearMap := by
    ext x i
    change C s x i = s * C 1 x i
    fin_cases i <;> simp [C,mat]
  have hl : Tendsto (fun t => (C (c t)).toContinuousLinearMap) (𝓝[≠] 0)
      (𝓝 (C 1).toContinuousLinearMap) := by
    refine Tendsto.congr' (Eventually.of_forall fun t => (eq (c t)).symm) ?_
    simpa using hc.smul_const (C 1).toContinuousLinearMap
  have l := second_law A B (C 1) _ unit R tangent hl hR
  unfold curve value at l
  rw [effective,Submodule.starProjection_eq_self_iff.mpr (normal unit rfl)] at l
  simp only [sub_self,zero_div,zero_smul,zero_sub,norm_neg,unit_norm] at l
  refine l.congr' ?_
  filter_upwards [p.eventually_ne one_ne_zero] with t ne
  have e : (1+t)⁻¹ = 1-t+t^2*c t := by unfold c; field_simp; ring
  rw [e,implemented]
  rfl

private theorem embed : Function.Injective (toSpanSingleton ℝ (ker A) mode) := by
  have ne : mode ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖mode‖ = 1 from unit_norm]; norm_num)
  intro x y e
  change x • mode = y • mode at e
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul,e,sub_self] :
    (x-y) • mode = 0)).resolve_right ne)

private theorem coefficient : minmax ℝ (velocity A (corrected A B (C 0))) = 1/2 := by
  let W := velocity A (corrected A B (C 0))
  have e (x : ker A) : ‖W x‖ = 1/2 * ‖x‖ := by
    unfold W
    rw [effective,norm_smul,Real.norm_eq_abs]
    norm_num
  have a : (1/2 : ℝ) ∈ trials ℝ W :=
    ⟨by norm_num,toSpanSingleton ℝ _ mode,embed,fun z => (e _).le⟩
  refine le_antisymm (csInf_le ⟨0,fun _ h => h.1⟩ a) (le_csInf ⟨_,a⟩ ?_)
  rintro r ⟨_,i,hi,b⟩
  have d := b 1
  rw [e] at d
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr (show i 1 ≠ 0 from
    fun q => one_ne_zero (hi (q.trans (map_zero i).symm))))).mp d

/-- Smallest unit-metric gain Laplacian energy divided by t⁴ tends to 1/4. -/
theorem spectrum (k : ℝ) :
    Tendsto (fun t => minmax ℝ (machine k ![1+t,1-t]) ^ 2 / t^4)
      (𝓝[≠] 0) (𝓝 (1/4)) := by
  have l := second_energy ℝ A B (C 0) (fun _ => (C 0).toContinuousLinearMap)
    tangent tendsto_const_nhds _ embed
  have e (t : ℝ) := implemented k t (fun _ => 0)
  simp only [mul_zero,add_zero] at e
  rw [coefficient,show (1/2:ℝ)^2 = 1/4 by norm_num] at l
  simp only [e]
  exact l

/-- Independent completed square on the original ports. For s equal
to the positive root, s+t is positive and x₁=(s+t)x₀ attains equality. -/
theorem energy_check (k t s : ℝ) (hs : s^2 = 1+t^2) (x : Plane) :
    (s+t) * (‖machine k ![1+t,1-t] x‖^2 - (s-1)^2 * ‖x‖^2) =
      2 * ((s+t)*x 0 - x 1)^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,ports,independent,Real.norm_eq_abs,sq_abs]
  change (s+t) * (((x 1 - (1+t)*x 0)^2 + (x 0 - (1-t)*x 1)^2) -
    (s-1)^2 * (x 0 ^ 2 + x 1 ^ 2)) = _
  linear_combination (-(s+t) * (x 0 ^ 2 + x 1 ^ 2) + 2 * x 1 ^ 2) * hs

end Incidence.GainCycle
