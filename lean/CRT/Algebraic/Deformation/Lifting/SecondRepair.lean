module

public import CRT.Algebraic.Deformation.Lifting.BudgetLaw

/-!
# Second-order repair with a fixed target

Use `second_law` when the first variation takes the whole old kernel
into the image. The quadratic coefficient may vary in operator norm.
The proof tracks scaled inputs directly, without changing either metric.
-/

@[expose] public section
noncomputable section
namespace Incidence.Budget
open LinearMap Linearized Relative Filter
open scoped Topology InnerProductSpace
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable (A B C : X →ₗ[ℝ] Y) (L : ℝ → X →L[ℝ] Y)

/-- Minimum-norm reconstruction after projecting to the old range. -/
def liftOld : Y →ₗ[ℝ] X := (ker A)ᗮ.subtype.comp (reconstructLinear A)

/-- The corrected quadratic coefficient before restricting and projecting. -/
def corrected := C - B.comp ((liftOld A).comp B)

/-- A quadratic germ. Off zero L is the second divided remainder. -/
def jet (t : ℝ) := A + t • B + (t^2) • (L t).toLinearMap

private theorem image (y : Y) : A (liftOld A y) = (range A).starProjection y :=
  reconstruct_image A y

private theorem section_eq (x : X) : A (liftOld A (A x)) = A x :=
  (image A _).trans (Submodule.starProjection_eq_self_iff.mpr (mem_range_self A x))

/-- Vanishing normal motion makes the projected quadratic answer independent
of the chosen first-order compensator. -/
theorem compensation (h : ker A ≤ (range A).comap B) (u : ker A) (v : X)
    (hv : A v = -B u.val) :
    (range A)ᗮ.starProjection (C u.val + B v) = velocity A (corrected A B C) u := by
  have e : A (liftOld A (B u.val)) = B u.val :=
    (image A _).trans (Submodule.starProjection_eq_self_iff.mpr (h u.property))
  have g : B (v + liftOld A (B u.val)) ∈ range A :=
    h (mem_ker.mpr (by rw [map_add,hv,e,neg_add_cancel]))
  have k := Submodule.starProjection_eq_self_iff.mpr g
  change _ = (range A)ᗮ.starProjection (C u.val - B (liftOld A (B u.val)))
  rw [← sub_eq_zero,← map_sub,show C u.val + B v - (C u.val - B (liftOld A (B u.val))) =
    B (v + liftOld A (B u.val)) by rw [map_add]; abel,
    Submodule.starProjection_orthogonal_val,k,sub_self]

omit [FiniteDimensional ℝ X] in
private theorem applied (t : ℝ) (x : X) :
    jet A B L t x = A x + t • B x + L t (t^2 • x) := by
  rw [map_smul]
  rfl

/-- An exact residual identity. The old-image contribution of the first
derivative reappears after scaling, even for an affine family. -/
theorem normal_identity (h : ker A ≤ (range A).comap B) (t : ℝ) (x : X) :
    let z := t^2 • x
    let f := jet A B L t x
    (range A)ᗮ.starProjection f = (range A)ᗮ.starProjection
      (corrected A B C z + ((L t - C.toContinuousLinearMap) z +
        B (liftOld A (t • f - t • L t z)))) := by
  intro z f
  have k : B (x - liftOld A (A x)) ∈ range A :=
    h (mem_ker.mpr (by rw [map_sub,section_eq,sub_self]))
  have m : t • f - t • L t z = A (t • x) + B z := by
    unfold f z
    rw [applied,smul_add,add_sub_cancel_right,smul_add,smul_smul,← pow_two,map_smul,map_smul]
  rw [m,← sub_eq_zero,← map_sub]
  have e : f - (corrected A B C z + ((L t - C.toContinuousLinearMap) z +
      B (liftOld A (A (t • x) + B z)))) = A x + t • B (x - liftOld A (A x)) := by
    change f - (C z - B (liftOld A (B z)) + (L t z - C z + _)) = _
    simp only [map_add,map_smul,map_sub,smul_sub]
    unfold f z
    rw [applied]
    abel
  rw [e,Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_eq_self_iff.mpr ((range A).add_mem (mem_range_self A x)
      ((range A).smul_mem t k)),sub_self]

omit [FiniteDimensional ℝ X] in
private theorem small_apply {D : ℝ → X →L[ℝ] Y} {z : ℝ → X} {R : ℝ}
    (hd : Tendsto D (𝓝[≠] 0) (𝓝 0)) (hz : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖z t‖ ≤ R) :
    Tendsto (fun t => D t (z t)) (𝓝[≠] 0) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (show Tendsto (fun t => ‖D t‖ * R) _ _ by
    simpa using hd.norm.mul_const R)
  filter_upwards [hz] with t b
  exact ((D t).le_opNorm _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))

variable [FiniteDimensional ℝ Y] (y : Y) (R : ℝ)

private theorem lower_second (h : ker A ≤ (range A).comap B)
    (hL : Tendsto L (𝓝[≠] 0) (𝓝 C.toContinuousLinearMap))
    (x : ℝ → X) (hz : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖t^2 • x t‖ ≤ R)
    (hf : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖jet A B L t (x t)‖ ≤ 2 * ‖y‖) :
    ∃ e : ℝ → ℝ, Tendsto e (𝓝[≠] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), curve A (corrected A B C) y R ≤
        ‖jet A B L t (x t) - y‖ + e t := by
  let z := fun t : ℝ => t^2 • x t
  let f := fun t => jet A B L t (x t)
  let u := fun t => (ker A).orthogonalProjectionOnto (z t)
  let D := corrected A B C
  let E := fun t => (L t - C.toContinuousLinearMap) (z t) +
    B (liftOld A (t • f t - t • L t (z t)))
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have tf : Tendsto (fun t => t • f t) (𝓝[≠] 0) (𝓝 0) :=
    ht.zero_smul_isBoundedUnder_le ⟨_,hf⟩
  have tl : Tendsto (fun t => t • L t (z t)) (𝓝[≠] 0) (𝓝 0) :=
    small_apply (D := fun t => t • L t) (by simpa using ht.smul hL) hz
  have te : Tendsto E (𝓝[≠] 0) (𝓝 0) := by
    have p := small_apply (D := fun t => L t - C.toContinuousLinearMap)
      (by simpa using hL.sub_const C.toContinuousLinearMap) hz
    have q := ((B.comp (liftOld A)).continuous_of_finiteDimensional.tendsto _).comp (tf.sub tl)
    simpa only [sub_zero,map_zero,add_zero] using! p.add q
  have ta : Tendsto (fun t => A (z t)) (𝓝[≠] 0) (𝓝 0) := by
    have b : Tendsto (fun t => t • B (z t)) (𝓝[≠] 0) (𝓝 0) :=
      small_apply (D := fun t => t • B.toContinuousLinearMap)
        (by simpa using ht.smul_const B.toContinuousLinearMap) hz
    have a := (ht.smul (tf.sub tl)).sub b
    simp only [sub_zero,smul_zero] at a
    refine a.congr' (Eventually.of_forall fun t => ?_)
    simp only [f,z,applied,smul_add,add_sub_cancel_right,map_smul,smul_smul,pow_two]
  have tu : Tendsto (fun t => z t - (u t).val) (𝓝[≠] 0) (𝓝 0) := by
    obtain ⟨c,hc,g⟩ := positive_gap A
    refine squeeze_zero_norm' ?_ (show Tendsto (fun t => ‖A (z t)‖ / c) _ _ by
      simpa using ta.norm.div_const c)
    filter_upwards with t
    have d := g ⟨_,(ker A).sub_starProjection_mem_orthogonal (z t)⟩
    change c * ‖z t - (u t).val‖ ≤ ‖A (z t - (u t).val)‖ at d
    rw [map_sub,mem_ker.mp (u t).property,sub_zero] at d
    exact (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact d)
  have td := (D.continuous_of_finiteDimensional.tendsto _).comp tu
  refine ⟨fun t => ‖D (z t - (u t).val) + E t‖,by
    simpa only [map_zero,zero_add,norm_zero] using! (td.add te).norm,?_⟩
  filter_upwards [hz] with t htz
  let P := (range A)ᗮ.starProjection
  refine (least (velocity A D) (P y) R (u t)
    (((ker A).norm_starProjection_apply_le _).trans htz)).trans ?_
  have eq : P (f t) = P (D (z t) + E t) := normal_identity A B C L h t _
  change ‖P (D (u t).val) - P y‖ ≤ ‖f t - y‖ + _
  rw [show P (D (u t).val) - P y =
    P (f t - y) - P (D (z t - (u t).val) + E t) by
    rw [map_sub P,eq]; simp only [map_add,map_sub]; abel]
  exact (norm_sub_le _ _).trans (add_le_add ((range A)ᗮ.norm_starProjection_apply_le _)
    ((range A)ᗮ.norm_starProjection_apply_le _))

omit [FiniteDimensional ℝ Y] in
/-- Recovery at a prescribed kernel point, including on the boundary.
A scalar tending to one reserves room for both compensators. -/
theorem second_recover (h : ker A ≤ (range A).comap B)
    (hL : Tendsto L (𝓝[≠] 0) (𝓝 C.toContinuousLinearMap)) (hR : 0 < R)
    (u : ker A) (hu : ‖u‖ ≤ R) :
    ∃ x : ℝ → X, (∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖x t‖ ≤ R / t^2) ∧
      Tendsto (fun t => t^2 • x t) (𝓝[≠] 0) (𝓝 u.val) ∧
      Tendsto (fun t => jet A B L t (x t) - y) (𝓝[≠] 0)
        (𝓝 (velocity A (corrected A B C) u - (range A)ᗮ.starProjection y)) := by
  let v := -liftOld A (B u.val)
  have hv : A v = -B u.val := by
    unfold v
    rw [map_neg,image,Submodule.starProjection_eq_self_iff.mpr (show B u.val ∈ range A from h u.property)]
  let w := liftOld A (y - (C u.val + B v))
  let z := fun t : ℝ => u.val + t • (v + t • w)
  let a := fun t => R / max R ‖z t‖
  let x := fun t => a t • ((t^2)⁻¹ • z t)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have tv : Tendsto (fun t : ℝ => v + t • w) (𝓝[≠] 0) (𝓝 v) := by
    simpa using (ht.smul_const w).const_add v
  have tz : Tendsto z (𝓝[≠] 0) (𝓝 u.val) := by simpa only [zero_smul,add_zero] using! (ht.smul tv).const_add u.val
  have ta : Tendsto a (𝓝[≠] 0) (𝓝 1) := by
    have m := (tendsto_const_nhds (x := R)).max tz.norm
    rw [max_eq_left (show ‖u.val‖ ≤ R from hu)] at m
    simpa [div_self hR.ne'] using! (tendsto_const_nhds (x := R)).div m hR.ne'
  have eq : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t^2 • x t = a t • z t := by
    filter_upwards [self_mem_nhdsWithin] with t (ne : t ≠ 0)
    unfold x
    rw [smul_comm,smul_inv_smul₀ (pow_ne_zero 2 ne)]
  refine ⟨x,?_,?_,?_⟩
  · filter_upwards [eq,self_mem_nhdsWithin] with t e (ne : t ≠ 0)
    apply (le_div_iff₀ (sq_pos_of_ne_zero ne)).mpr
    rw [mul_comm,← Real.norm_of_nonneg (sq_nonneg t),← norm_smul,e,norm_smul,
      Real.norm_of_nonneg (show 0 ≤ a t by unfold a; positivity)]
    exact (mul_le_mul_of_nonneg_left (le_max_right R ‖z t‖)
      (show 0 ≤ a t by unfold a; positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
  · refine Tendsto.congr' (eq.mono fun _ e => e.symm) ?_
    simpa using ta.smul tz
  · have e : A w + B v + C.toContinuousLinearMap u.val - y =
        velocity A (corrected A B C) u - (range A)ᗮ.starProjection y := by
      rw [← compensation A B C h u v hv]
      unfold w
      rw [image,Submodule.starProjection_orthogonal_val,Submodule.starProjection_orthogonal_val]
      simp only [map_sub,show C.toContinuousLinearMap u.val = C u.val from rfl]
      abel
    rw [← e]
    have b := (B.continuous_of_finiteDimensional.tendsto _).comp tv
    have l := (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hL.prodMk_nhds tz)
    have lim := (ta.smul (((tendsto_const_nhds (x := A w)).add b).add l)).sub_const y
    rw [one_smul] at lim
    refine lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ne : t ≠ 0)
    change a t • (A w + B (v + t • w) + L t (z t)) - y = _
    have j : jet A B L t (z t) = t^2 • (A w + B (v + t • w) + L t (z t)) := by
      rw [applied,map_smul]
      unfold z
      simp only [map_add,map_smul,mem_ker.mp u.property,hv,zero_add,smul_add,smul_neg,
        smul_smul,← pow_two]
      rw [mul_comm t (t^2)]
      abel
    unfold x
    rw [map_smul,map_smul,j,inv_smul_smul₀ (pow_ne_zero 2 ne)]

/-- Second-order budget law for all fixed targets and positive radii.
The old normal derivative must vanish on the entire kernel. Both signs
of time are allowed and the limiting minimisation includes the boundary. -/
theorem second_law (h : ker A ≤ (range A).comap B)
    (hL : Tendsto L (𝓝[≠] 0) (𝓝 C.toContinuousLinearMap)) (hR : 0 < R) :
    Tendsto (fun t => value (jet A B L t) y (R / t^2)) (𝓝[≠] 0)
      (𝓝 (curve A (corrected A B C) y R)) := by
  let x := fun t => fit (jet A B L t) y (R / t^2)
  have hz : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖t^2 • x t‖ ≤ R := by
    filter_upwards [self_mem_nhdsWithin] with t (ne : t ≠ 0)
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg t),mul_comm]
    exact (le_div_iff₀ (sq_pos_of_ne_zero ne)).mp (feasible _ _ _ (by positivity))
  have hf : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖jet A B L t (x t)‖ ≤ 2 * ‖y‖ := by
    filter_upwards with t
    have b : ‖jet A B L t (x t) - y‖ ≤ ‖y‖ := by
      simpa [value,x] using least (jet A B L t) y (R / t^2) 0 (by simp; positivity)
    rw [two_mul]
    exact (norm_le_norm_sub_add _ y).trans (add_le_add_left b _)
  obtain ⟨e,he,lo⟩ := lower_second A B C L y R h hL x hz hf
  obtain ⟨u,hu,_,hi⟩ := second_recover A B C L y R h hL hR
    (fit (velocity A (corrected A B C)) ((range A)ᗮ.starProjection y) R)
    (feasible _ _ _ hR.le)
  have lim := he.const_sub (curve A (corrected A B C) y R)
  rw [sub_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim hi.norm ?_ ?_
  · exact lo.mono fun _ b => sub_le_iff_le_add.mpr b
  · exact hu.mono fun t b => least _ _ _ (u t) b


/-- Vanishing limiting error requires reachability of the projected target
and precisely the minimum-norm reconstruction budget. If that norm is zero,
every positive radius works and the positive radii have infimum zero. -/
theorem second_threshold (h : ker A ≤ (range A).comap B)
    (hL : Tendsto L (𝓝[≠] 0) (𝓝 C.toContinuousLinearMap)) (hR : 0 < R) :
    let W := velocity A (corrected A B C)
    let p := (range A)ᗮ.starProjection y
    Tendsto (fun t => value (jet A B L t) y (R / t^2)) (𝓝[≠] 0) (𝓝 0) ↔
      p ∈ range W ∧ ‖reconstruct W p‖ ≤ R := by
  intro W p
  have l := second_law A B C L y R h hL hR
  constructor
  · intro t
    have e : value W p R = 0 := tendsto_nhds_unique l t
    obtain ⟨u,_,hu⟩ := (vanishes W p R hR.le).mp e
    exact ⟨⟨u,hu⟩,(threshold W p R ⟨u,hu⟩ hR.le).mp e⟩
  · rintro ⟨hp,b⟩
    have e : curve A (corrected A B C) y R = 0 := (threshold W p R hp hR.le).mpr b
    rw [e] at l
    exact l

end Incidence.Budget
