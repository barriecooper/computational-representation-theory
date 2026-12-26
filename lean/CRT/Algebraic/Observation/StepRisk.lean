module

public import CRT.Algebraic.Observation.Placement

/-!
# Sharp finite step risk
After quotienting nuisance, bounded drift is an adversarial shift in the
coefficient. The same bound applies to any raw data admitting the stated
orthogonal decomposition.
-/

@[expose] public section
noncomputable section
namespace Incidence.Design
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- Raw observation model with a residual column v and nuisance subspace N. -/
def Safe (N : Submodule ℂ E) (v : E) (R δ r : ℝ) (F : E → ℂ) :=
  ∀ c b : ℂ, ‖b‖ ≤ R → ∀ n ∈ N, ∀ y : E,
    ‖y - ((c+b) • v + n)‖ ≤ δ → ‖F y - c‖ ≤ r

/-- Exact minimax radius for a bounded coefficient shift. -/
theorem minimax (N : Submodule ℂ E) (v : E) (hv : v ∈ Nᗮ) (p : 0 < ‖v‖)
    {R δ : ℝ} (hR : 0 ≤ R) (hd : 0 ≤ δ) :
    IsLeast {r | ∃ F, Safe N v R δ r F} (R + δ/‖v‖) := by
  let D : ℂ →ₗ[ℂ] E := LinearMap.id.smulRight v
  have h : Recovery.Least D ‖v‖ := by
    refine ⟨p,fun x => ?_,1,norm_one,?_⟩
    · simp [D,norm_smul,mul_comm]
    · simp [D]
  constructor
  · refine ⟨fun y => Recovery.estimate D h.injective (Nᗮ.starProjection y),?_⟩
    intro c b hb n hn y hy
    have k := Nᗮ.norm_starProjection_apply_le (y - ((c+b) • v + n))
    rw [map_sub,map_add,map_smul,Nᗮ.starProjection_eq_self_iff.mpr hv,
      Nᗮ.starProjection_apply_eq_zero_iff.mpr (show n ∈ (Nᗮ)ᗮ by simpa using hn),add_zero] at k
    have e := Recovery.upper h δ (c+b) _ (k.trans hy)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (c+b) c).trans
      (by rw [add_sub_cancel_left,add_comm R]; exact add_le_add e hb)
  · rintro r ⟨F,hF⟩
    let u : ℂ := δ / (‖v‖ : ℂ)
    have a : ‖u • v‖ ≤ δ := by
      rw [norm_smul]
      simp [u,abs_of_nonneg hd,div_mul_cancel₀ _ p.ne']
    have b : ‖(R : ℂ)‖ ≤ R := by simp [abs_of_nonneg hR]
    have e := hF (R+u) (-R) (by simpa using b) 0 N.zero_mem 0 (by
      rw [show (R:ℂ)+u + -R = u by abel,add_zero,zero_sub,norm_neg]; exact a)
    have f := hF (-(R+u)) R b 0 N.zero_mem 0 (by
      rw [show -((R:ℂ)+u) + R = -u by abel,add_zero,zero_sub,norm_neg,neg_smul,norm_neg]
      exact a)
    have t := norm_sub_le (F 0 - -(R+u)) (F 0 - (R+u))
    have z : ‖(R:ℂ)+u‖ = R+δ/‖v‖ := by
      rw [show (R:ℂ)+u = ↑(R+δ/‖v‖ : ℝ) by simp [u],Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    rw [show F 0 - -(R+u) - (F 0 - (R+u)) = 2*((R:ℂ)+u) by ring,norm_mul,z,
      show ‖(2:ℂ)‖ = 2 by simp] at t
    linarith

/-- The capped balancing rule, expressed without square roots. -/
theorem optimal {B A t s T : ℝ} (b : 0 ≤ B) (p : 0 < t) (q : 0 < s) (w : s ≤ T)
    (h : B*t^2 = A ∨ t = T ∧ B*T^2 ≤ A) :
    B*t + A/t ≤ B*s + A/s := by
  field_simp
  rcases h with rfl | ⟨rfl,k⟩
  · nlinarith [mul_nonneg b (sq_nonneg (s-t))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr w) (show 0 ≤ A-B*s*t by
      nlinarith [mul_le_mul_of_nonneg_left w (mul_nonneg b p.le)])]

variable {I : Type} [Fintype I]

/-- Sampled affine nuisance. -/
def affine (y : I → ℝ) : (ℂ × ℂ) →ₗ[ℂ] EuclideanSpace ℂ I where
  toFun a := WithLp.toLp 2 fun i => a.1+a.2*y i
  map_add' a b := by ext; simp; ring
  map_smul' c a := by ext; simp; ring

/-- Sampled quadratic column. -/
def quad (y : I → ℝ) : EuclideanSpace ℂ I := WithLp.toLp 2 fun i => (y i : ℂ)^2

/-- The placement objective is exactly the squared residual norm. -/
theorem residual (y : I → ℝ) :
    distanceSq y = ‖(affine y).rangeᗮ.starProjection (quad y)‖^2 := by
  let N := (affine y).range
  have e (a b : ℂ) : loss y a b = ‖quad y - affine y (a,b)‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  apply le_antisymm
  · obtain ⟨⟨a,b⟩,h⟩ := N.starProjection_apply_mem (quad y)
    rw [Submodule.starProjection_orthogonal_val]
    exact (candidate y a b).trans (by rw [e,h])
  apply le_ciInf; intro a
  apply le_ciInf; intro b
  have k := Nᗮ.norm_starProjection_apply_le (quad y - affine y (a,b))
  have m : affine y (a,b) ∈ (Nᗮ)ᗮ := by
    rw [Submodule.orthogonal_orthogonal]
    exact ⟨_,rfl⟩
  rw [map_sub,Nᗮ.starProjection_apply_eq_zero_iff.mpr m,sub_zero] at k
  rw [e]
  exact pow_le_pow_left₀ (norm_nonneg _) k _

/-- Arbitrary signed steps under a common cap cannot beat this signal energy
after allowing linear-in-step affine drift. -/
theorem signed_cap (y t : I → ℝ) (T : ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 2) (ht : ∀ i, |t i| ≤ T) :
    ∑ i, (t i * (y i^2 - (2*y i-1/2)))^2 ≤ Fintype.card I * T^2 / 4 := by
  have h (i : I) : (t i * (y i^2 - (2*y i-1/2)))^2 ≤ T^2/4 := by
    obtain ⟨a,b⟩ := hy i
    have k : |y i^2 - (2*y i-1/2)| ≤ 1/2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y i-1)]
    have u := mul_le_mul (ht i) k (abs_nonneg _) ((abs_nonneg _).trans (ht i))
    rw [← abs_mul] at u
    nlinarith [sq_abs (t i * (y i^2 - (2*y i-1/2))),
      mul_self_le_mul_self (abs_nonneg _) u]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans (by simp; linarith)

omit [FiniteDimensional ℂ E] in
/-- Adding a nuisance column does not change the class of guarantees. -/
theorem shift (N : Submodule ℂ E) (v w : E) (hw : w ∈ N)
    (R δ r : ℝ) (F : E → ℂ) :
    Safe N v R δ r F → Safe N (v+w) R δ r F := by
  intro h c b hb n hn y hy
  rw [smul_add,add_assoc] at hy
  exact h c b hb _ (N.add_mem (N.smul_mem _ hw) hn) y hy

/-- Raw one-sided experiment. The shift b in Safe is the curvature times
the step, hence its admissible radius is B times the step. -/
theorem one_sided (y : I → ℝ) {t B δ : ℝ} (p : 0 < t) (b : 0 ≤ B) (d : 0 ≤ δ)
    (h : 0 < distanceSq y) :
    IsLeast {r | ∃ F, Safe (affine y).range ((t : ℂ) • quad y) (B*t) δ r F}
      (B*t + δ/(t*Real.sqrt (distanceSq y))) := by
  let N := (affine y).range
  let v := (t : ℂ) • quad y
  let w := N.starProjection v
  have m : w ∈ N := N.starProjection_apply_mem _
  have e : ‖Nᗮ.starProjection v‖ = t*Real.sqrt (distanceSq y) := by
    simp only [v,map_smul,norm_smul,residual,Real.sqrt_sq (norm_nonneg _),
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,N]
  have k := minimax N _ (Nᗮ.starProjection_apply_mem v) (by rw [e]; positivity)
    (mul_nonneg b p.le) d
  rw [e,Submodule.starProjection_orthogonal_val] at k
  obtain ⟨⟨F,hF⟩,lo⟩ := k
  constructor
  · refine ⟨F,?_⟩
    simpa only [sub_add_cancel] using shift N (v-w) w m _ _ _ F hF
  · rintro r ⟨F,u⟩
    exact lo ⟨F,shift N v (-w) (N.neg_mem m) _ _ _ F u⟩

omit [FiniteDimensional ℂ E] in
/-- Zero distance makes even noiseless recovery impossible. -/
theorem invisible (N : Submodule ℂ E) (v : E) (h : v ∈ N) (F : E → ℂ)
    {R δ r : ℝ} (b : 0 ≤ R) (d : 0 ≤ δ) : ¬ Safe N v R δ r F := by
  intro k
  let c := F 0 + ((|r|+1 : ℝ) : ℂ)
  have e := k c 0 (by simpa using b) _ (N.neg_mem (N.smul_mem c h)) 0 (by simpa using d)
  rw [show F 0 - c = -((|r|+1 : ℝ) : ℂ) by unfold c; abel,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)] at e
  linarith [le_abs_self r]

/-- Odd signal and common even offset, with one joint noise ball. -/
def Joint (N : Submodule ℂ E) (v : E) (R δ r : ℝ) (F : E → E → ℂ) :=
  ∀ c b : ℂ, ‖b‖ ≤ R → ∀ n ∈ N, ∀ w x y : E,
    ‖x - (((c+b) • v + n) + w)‖^2 + ‖y - (w - ((c+b) • v + n))‖^2 ≤ δ^2 →
      ‖F x y - c‖ ≤ r

omit [FiniteDimensional ℂ E] in
/-- Taking the odd part contracts the joint ball by the square root of two. -/
theorem odd_upper (N : Submodule ℂ E) (v : E) (R δ r : ℝ) (F : E → ℂ)
    (d : 0 ≤ δ) (k : Safe N v R (δ/Real.sqrt 2) r F) :
    Joint N v R δ r (fun x y => F ((2 : ℂ)⁻¹ • (x-y))) := by
  intro c b hb n hn w x y h
  apply k c b hb n hn
  let u := (c+b) • v + n
  have e : (2 : ℂ)⁻¹ • (x-y) - u =
      (2 : ℂ)⁻¹ • ((x-(u+w)) - (y-(w-u))) := by module
  rw [e,norm_smul,norm_inv,show ‖(2:ℂ)‖ = 2 by simp]
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  have z := norm_sub_le (x-(u+w)) (y-(w-u))
  change ‖x-(u+w)‖^2 + ‖y-(w-u)‖^2 ≤ δ^2 at h
  nlinarith [sq_nonneg (‖x-(u+w)‖ - ‖y-(w-u)‖),
    mul_self_le_mul_self (norm_nonneg _) z]

omit [FiniteDimensional ℂ E] in
/-- Restricting to opposite readings proves sharpness already at zero even drift. -/
theorem odd_lower (N : Submodule ℂ E) (v : E) (R δ r : ℝ) (F : E → E → ℂ)
    (k : Joint N v R δ r F) :
    Safe N v R (δ/Real.sqrt 2) r (fun x => F x (-x)) := by
  intro c b hb n hn x h
  apply k c b hb n hn 0
  simp only [add_zero,zero_sub,← neg_sub',norm_neg]
  have e := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [div_pow,Real.sq_sqrt (by norm_num)] at e
  linarith

/-- With cubic coefficient bounded by C, the residual shift radius is C times
the squared step. Put C equal to zero for the exact quadratic protocol. -/
theorem centred (y : I → ℝ) {t C δ : ℝ} (p : 0 < t) (b : 0 ≤ C) (d : 0 ≤ δ)
    (h : 0 < distanceSq y) :
    IsLeast {r | ∃ F, Joint (affine y).range ((t : ℂ) • quad y) (C*t^2) δ r F}
      (C*t^2 + δ/Real.sqrt 2/(t*Real.sqrt (distanceSq y))) := by
  have k := one_sided y p (mul_nonneg b p.le)
    (show 0 ≤ δ/Real.sqrt 2 by positivity) h
  rw [mul_assoc,← sq] at k
  obtain ⟨⟨F,hF⟩,lo⟩ := k
  exact ⟨⟨_,odd_upper _ _ _ _ _ F d hF⟩,fun _ ⟨G,u⟩ => lo ⟨_,odd_lower _ _ _ _ _ G u⟩⟩

omit [FiniteDimensional ℂ E] in
/-- Closed Euclidean noise balls intersect exactly up to twice the radius. -/
theorem ambiguous (x y : E) (δ : ℝ) :
    (∃ z, ‖z-x‖ ≤ δ ∧ ‖z-y‖ ≤ δ) ↔ ‖x-y‖ ≤ 2*δ := by
  constructor
  · rintro ⟨z,a,b⟩
    rw [norm_sub_rev] at a
    linarith [norm_sub_le_norm_sub_add_norm_sub x z y]
  intro h
  refine ⟨(2 : ℂ)⁻¹ • (x+y),?_⟩
  rw [show (2 : ℂ)⁻¹ • (x+y) - x = (2 : ℂ)⁻¹ • (y-x) by module,
    show (2 : ℂ)⁻¹ • (x+y) - y = (2 : ℂ)⁻¹ • (x-y) by module,
    norm_smul,norm_smul,norm_inv,norm_sub_rev y,show ‖(2:ℂ)‖ = 2 by simp]
  constructor <;> linarith

end Incidence.Design
