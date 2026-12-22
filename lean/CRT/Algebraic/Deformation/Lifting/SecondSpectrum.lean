module

public import CRT.Algebraic.Deformation.Lifting.SecondRepair

/-!
# Variational singular values at quadratic contact

Index from the small end by the dimension of a trial space Z.
Use `second_minmax` for the norm quotient and `second_energy` for its
square. The identification with ordered eigenvalues by the classical
min–max principle is discussed separately in the repair guide.
-/

@[expose] public section
noncomputable section
namespace Incidence.Budget
open LinearMap Linearized Relative Filter
open scoped Topology InnerProductSpace
variable {X Y U : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (Z : Type) [AddCommGroup Z] [Module ℝ Z]

/-- Bounds achieved on an injectively parametrised trial subspace.
No inner product on the parameter space is needed. -/
def trials (D : X →ₗ[ℝ] Y) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ i : Z →ₗ[ℝ] X, Function.Injective i ∧ ∀ z, ‖D (i z)‖ ≤ r * ‖i z‖}

/-- For dimension k of Z between one and the input dimension, this
is the kth smallest singular value, counting null directions. -/
def minmax (D : X →ₗ[ℝ] Y) := sInf (trials Z D)

private theorem available [FiniteDimensional ℝ X] (D : X →ₗ[ℝ] Y)
    (i : Z →ₗ[ℝ] X) (hi : Function.Injective i) : (trials Z D).Nonempty :=
  ⟨‖D.toContinuousLinearMap‖,norm_nonneg _,i,hi,fun z => D.toContinuousLinearMap.le_opNorm (i z)⟩

private theorem move_trial (D : X →ₗ[ℝ] Y) (F : U →ₗ[ℝ] Y) (J : X →ₗ[ℝ] U)
    {r b : ℝ} (hr : r ∈ trials Z D) (hb : 0 ≤ b)
    (h : ∀ x : X, ‖x‖ = 1 → ‖D x‖ ≤ r → ‖F (J x)‖ < b * ‖J x‖) :
    minmax Z F ≤ b := by
  obtain ⟨_,i,hi,e⟩ := hr
  have step (z : Z) (hz : z ≠ 0) : ‖F (J (i z))‖ < b * ‖J (i z)‖ := by
    have p : 0 < ‖i z‖ := norm_pos_iff.mpr (fun m => hz (hi (m.trans (map_zero i).symm)))
    have u := h (‖i z‖⁻¹ • i z) (by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ p.ne']) (by
      rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ p,mul_comm]
      exact e z)
    rw [map_smul,map_smul,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
      mul_left_comm b] at u
    exact (mul_lt_mul_iff_right₀ (inv_pos.mpr p)).mp u
  apply csInf_le (show BddBelow (trials Z F) from ⟨0,fun _ m => m.1⟩)
  refine ⟨hb,J.comp i,?_,fun z => ?_⟩
  · apply ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro z hz
    by_contra ne
    have d : J (i z) = 0 := mem_ker.mp hz
    have := step z ne
    simp [d] at this
  · by_cases ne : z = 0
    · simp [ne]
    exact (step z ne).le

private theorem uniform {V : Type} [TopologicalSpace V] {K : Set V} (hk : IsCompact K)
    (p : ℝ → V → Prop)
    (h : ∀ v ∈ K, ∀ᶠ z in (𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 v, p z.1 z.2) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ v ∈ K, p t v := by
  simp only [← eventually_iSup,← hk.prod_nhdsSet_eq_biSup] at h
  exact h.curry.mono fun _ e => e.self_of_nhdsSet

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  (A B C : X →ₗ[ℝ] Y) (L : ℝ → X →L[ℝ] Y)

/-- Move every slow vector by the two active corrections simultaneously. -/
def trialLift (t : ℝ) : ker A →ₗ[ℝ] X :=
  ((LinearMap.id - t • (liftOld A).comp B) -
    (t^2) • (liftOld A).comp (corrected A B C)).comp (ker A).subtype

omit [FiniteDimensional ℝ Y] in
private theorem trial_apply (t : ℝ) (u : ker A) : trialLift A B C t u =
    u.val - t • liftOld A (B u.val) - t^2 • liftOld A (corrected A B C u.val) := rfl

omit [FiniteDimensional ℝ Y] in
private theorem lift_eq (h : ker A ≤ (range A).comap B) (t : ℝ) (u : ker A) :
    jet A B L t (trialLift A B C t u) = t^2 •
      (-(range A).starProjection (corrected A B C u.val) -
        B (liftOld A (B u.val) + t • liftOld A (corrected A B C u.val)) +
        L t (trialLift A B C t u)) := by
  have g : A (liftOld A (B u.val)) = B u.val :=
    (reconstruct_image A _).trans (Submodule.starProjection_eq_self_iff.mpr (h u.property))
  have d : A (liftOld A (corrected A B C u.val)) =
      (range A).starProjection (corrected A B C u.val) := reconstruct_image A _
  change A _ + t • B _ + (t^2) • L t _ = _
  simp only [trial_apply,
    map_sub,map_smul,mem_ker.mp u.property,g,d,map_add,smul_add,smul_sub,smul_neg,
    smul_smul,pow_two]
  module

private theorem up (h : ker A ≤ (range A).comap B)
    (hL : Tendsto L (𝓝[≠] 0) (𝓝 C.toContinuousLinearMap))
    {r b : ℝ} (lt : r < b) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ u : ker A, ‖u‖ = 1 →
      ‖velocity A (corrected A B C) u‖ ≤ r →
      ‖jet A B L t (trialLift A B C t u)‖ < t^2 * b * ‖trialLift A B C t u‖ := by
  let D := corrected A B C
  let W := velocity A D
  let J := trialLift A B C
  let G := liftOld A
  let P := (range A).starProjection
  simp only [← mem_sphere_zero_iff_norm]
  apply uniform (isCompact_sphere _ _)
  intro u hu
  rw [mem_sphere_zero_iff_norm] at hu
  let l := (𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 u
  have ht : Tendsto Prod.fst l (𝓝 (0 : ℝ)) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have hv : Tendsto (fun z : ℝ × ker A => z.2.val) l (𝓝 u.val) :=
    (continuous_subtype_val.tendsto _).comp tendsto_snd
  have tw := (W.continuous_of_finiteDimensional.tendsto u).comp (tendsto_snd (f := 𝓝[≠] (0 : ℝ)))
  by_cases le : ‖W u‖ ≤ r
  · have tb := (G.continuous_of_finiteDimensional.tendsto _).comp
      ((B.continuous_of_finiteDimensional.tendsto _).comp hv)
    have td := (D.continuous_of_finiteDimensional.tendsto _).comp hv
    have tg := (G.continuous_of_finiteDimensional.tendsto _).comp td
    have tj : Tendsto (fun z => J z.1 z.2) l (𝓝 u.val) := by
      simp only [J,trial_apply]
      simpa only [zero_smul,zero_pow (by decide : 2 ≠ 0),sub_zero] using!
        (hv.sub (ht.smul tb)).sub ((ht.pow 2).smul tg)
    have e := ((P.continuous.tendsto _).comp td).neg.sub
      ((B.continuous_of_finiteDimensional.tendsto _).comp (tb.add (ht.smul tg)))
    have a := e.add ((isBoundedBilinearMap_apply.continuous.tendsto _).comp
      ((hL.comp tendsto_fst).prodMk_nhds tj))
    have eq : -P (D u.val) - B (G (B u.val) + (0 : ℝ) • G (D u.val)) +
        C.toContinuousLinearMap u.val = W u := by
      change _ + C u.val = (range A)ᗮ.starProjection (C u.val - B (G (B u.val)))
      rw [Submodule.starProjection_orthogonal_val,zero_smul,add_zero]
      change -P (D u.val) - B (G (B u.val)) + C u.val = C u.val - B (G (B u.val)) - P (D u.val)
      abel
    have p := a.norm.eventually_lt (tj.norm.const_mul b)
      (by change ‖_ + C.toContinuousLinearMap u.val‖ < b * ‖u.val‖
          rw [eq,show ‖u.val‖ = 1 from hu,mul_one]; exact le.trans_lt lt)
    filter_upwards [p,tendsto_fst.eventually self_mem_nhdsWithin] with z hz ne _
    rw [lift_eq A B C L h,norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_assoc]
    exact mul_lt_mul_of_pos_left hz (sq_pos_of_ne_zero ne)
  · filter_upwards [tw.norm.eventually_const_lt (lt_of_not_ge le)] with z hz hz'
    exact False.elim (hz.not_ge hz')

omit [FiniteDimensional ℝ Y] in
private theorem scaled_normal (h : ker A ≤ (range A).comap B) (t : ℝ) (ne : t ≠ 0)
    (x : X) (y : Y) (e : jet A B L t x = t^2 • y) :
    (range A)ᗮ.starProjection y = (range A)ᗮ.starProjection
      (corrected A B C x + ((L t - C.toContinuousLinearMap) x +
        B (liftOld A (t • y - t • L t x)))) := by
  have q := normal_identity A B C L h t x
  dsimp only at q
  rw [e,map_smul,map_smul,map_smul,map_smul,smul_comm t (t^2),smul_comm t (t^2),
    ← smul_sub,map_smul,map_smul,← smul_add,← smul_add,map_smul] at q
  apply_fun (fun u => (t^2)⁻¹ • u) at q
  simpa only [inv_smul_smul₀ (pow_ne_zero 2 ne)] using q

private theorem down (h : ker A ≤ (range A).comap B)
    (hL : Tendsto L (𝓝[≠] 0) (𝓝 C.toContinuousLinearMap))
    {r b : ℝ} (lt : r < b) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ x : X, ‖x‖ = 1 →
      ‖jet A B L t x‖ ≤ t^2 * r →
      ‖velocity A (corrected A B C) ((ker A).orthogonalProjectionOnto x)‖ <
        b * ‖(ker A).orthogonalProjectionOnto x‖ := by
  let D := corrected A B C
  let W := velocity A D
  let G := liftOld A
  let P := (range A)ᗮ.starProjection
  let U := (ker A).orthogonalProjectionOnto
  have un : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ v ∈ (Metric.sphere (0 : X) 1 ×ˢ Metric.closedBall (0 : Y) r),
      jet A B L t v.1 = t^2 • v.2 → ‖W (U v.1)‖ < b * ‖U v.1‖ := by
    apply uniform ((isCompact_sphere _ _).prod (isCompact_closedBall _ _))
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have nx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have ny : ‖y‖ ≤ r := mem_closedBall_zero_iff.mp hy
    let l := (𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 (x,y)
    have ht : Tendsto Prod.fst l (𝓝 (0 : ℝ)) := tendsto_fst.mono_right nhdsWithin_le_nhds
    have tx : Tendsto (fun z : ℝ × X × Y => z.2.1) l (𝓝 x) := (continuous_fst.tendsto (x,y)).comp tendsto_snd
    have ty : Tendsto (fun z : ℝ × X × Y => z.2.2) l (𝓝 y) := (continuous_snd.tendsto (x,y)).comp tendsto_snd
    have tl := (isBoundedBilinearMap_apply.continuous.tendsto _).comp
      ((hL.comp tendsto_fst).prodMk_nhds tx)
    by_cases ax : A x = 0
    · have u : (U x).val = x := Submodule.starProjection_eq_self_iff.mpr (mem_ker.mpr ax)
      by_cases eq : P y = P (D x)
      · have tu := (U.continuous.tendsto _).comp tx
        have s := ((W.continuous_of_finiteDimensional.tendsto _).comp tu).norm.eventually_lt
          (tu.norm.const_mul b) (by
            change ‖P (D (U x).val)‖ < b * ‖(U x).val‖
            rw [u,← eq,nx,mul_one]
            exact (((range A)ᗮ.norm_starProjection_apply_le y).trans ny).trans_lt lt)
        exact s.mono fun _ e _ => e
      · have diff := (isBoundedBilinearMap_apply.continuous.tendsto _).comp
          (((hL.sub_const C.toContinuousLinearMap).comp tendsto_fst).prodMk_nhds tx)
        have g := ((B.comp G).continuous_of_finiteDimensional.tendsto _).comp
          ((ht.smul ty).sub (ht.smul tl))
        have d := (D.continuous_of_finiteDimensional.tendsto _).comp tx
        have lim := ((P.continuous.tendsto _).comp ty).sub
          ((P.continuous.tendsto _).comp (d.add (diff.add g)))
        have m := lim.eventually_ne (by
          simp only [sub_self,zero_apply,zero_smul,map_zero,add_zero]
          exact sub_ne_zero.mpr eq)
        filter_upwards [m,tendsto_fst.eventually self_mem_nhdsWithin] with z e ne j
        exact False.elim (e (sub_eq_zero.mpr (scaled_normal A B C L h _ ne _ _ j)))
    · have a := (A.continuous_of_finiteDimensional.tendsto _).comp tx
      have d := (B.continuous_of_finiteDimensional.tendsto _).comp tx
      have lim := ((a.add (ht.smul d)).add ((ht.pow 2).smul tl)).sub ((ht.pow 2).smul ty)
      have m := lim.eventually_ne (by simpa using ax)
      exact m.mono fun _ e j => False.elim (e (sub_eq_zero.mpr j))
  filter_upwards [un,self_mem_nhdsWithin] with t q (ne : t ≠ 0) x nx e
  apply q (x,(t^2)⁻¹ • jet A B L t x) ⟨mem_sphere_zero_iff_norm.mpr nx,?_⟩
  · exact (smul_inv_smul₀ (pow_ne_zero 2 ne) _).symm
  · apply mem_closedBall_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (sq_pos_of_ne_zero ne)]
    exact e

/-- Indexed variational spectral limit. Take Z of dimension k with
1 ≤ k ≤ dim ker A, witnessed by the supplied injection. This counts
from the small end, including all zero coefficients. -/
theorem second_minmax (h : ker A ≤ (range A).comap B)
    (hL : Tendsto L (𝓝[≠] 0) (𝓝 C.toContinuousLinearMap))
    (i : Z →ₗ[ℝ] ker A) (hi : Function.Injective i) :
    Tendsto (fun t => minmax Z (jet A B L t) / t^2) (𝓝[≠] 0)
      (𝓝 (minmax Z (velocity A (corrected A B C)))) := by
  let W := velocity A (corrected A B C)
  have w := available Z W i hi
  have trial (t : ℝ) := available Z (jet A B L t) ((ker A).subtype.comp i)
    (Subtype.val_injective.comp hi)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r,ar,rw'⟩ := exists_between ha
    obtain ⟨b,rb,bw⟩ := exists_between rw'
    filter_upwards [down A B C L h hL rb,self_mem_nhdsWithin] with t m (ne : t ≠ 0)
    apply ar.trans_le
    rw [le_div_iff₀ (sq_pos_of_ne_zero ne),mul_comm]
    apply le_csInf (trial t)
    intro s hs
    by_contra! lt
    have p := (mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero ne)).mp (hs.1.trans lt.le)
    exact bw.not_ge (move_trial Z _ W (ker A).orthogonalProjectionOnto.toLinearMap
      hs (p.trans rb.le) (fun x hx e => m x hx (e.trans lt.le)))
  · intro a ha
    obtain ⟨r,hr,ra⟩ := exists_lt_of_csInf_lt w ha
    obtain ⟨b,rb,ba⟩ := exists_between ra
    filter_upwards [up A B C L h hL rb,self_mem_nhdsWithin] with t m (ne : t ≠ 0)
    apply lt_of_le_of_lt _ ba
    rw [div_le_iff₀ (sq_pos_of_ne_zero ne),mul_comm]
    exact move_trial Z W _ (trialLift A B C t) hr
      (mul_nonneg (sq_nonneg _) (hr.1.trans rb.le)) m

/-- Rayleigh energies have fourth-order coefficients with the same indices. -/
theorem second_energy (h : ker A ≤ (range A).comap B)
    (hL : Tendsto L (𝓝[≠] 0) (𝓝 C.toContinuousLinearMap))
    (i : Z →ₗ[ℝ] ker A) (hi : Function.Injective i) :
    Tendsto (fun t => minmax Z (jet A B L t)^2 / t^4) (𝓝[≠] 0)
      (𝓝 (minmax Z (velocity A (corrected A B C))^2)) := by
  simpa only [div_pow,← pow_mul] using (second_minmax Z A B C L h hL i hi).pow 2

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
private theorem opposite (D : X →ₗ[ℝ] Y) : minmax Z (-D) = minmax Z D := by
  simp [minmax,trials]

/-- First-order companion for arbitrary normal derivative. Apply quadratic
contact to the two paths with parameters s² and −s² separately. -/
theorem first_minmax (hL : Tendsto L (𝓝[≠] 0) (𝓝 B.toContinuousLinearMap))
    (i : Z →ₗ[ℝ] ker A) (hi : Function.Injective i) :
    Tendsto (fun t => minmax Z (path A L t) / |t|) (𝓝[≠] 0)
      (𝓝 (minmax Z (velocity A B))) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hs : Tendsto (fun t : ℝ => t^2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.pow 2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ne : t ≠ 0)
    exact pow_ne_zero 2 ne
  have hn : Tendsto (fun t : ℝ => -(t^2)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (ht.pow 2).neg,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ne : t ≠ 0)
    exact neg_ne_zero.mpr (pow_ne_zero 2 ne)
  have hr : Tendsto (fun t : ℝ => Real.sqrt |t|) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.abs.sqrt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ne : t ≠ 0)
    exact Real.sqrt_ne_zero'.mpr (abs_pos.mpr ne)
  have h : ker A ≤ (range A).comap (0 : X →ₗ[ℝ] Y) := by simp
  have p := (second_minmax Z A 0 B (fun s => L (s^2)) h (hL.comp hs) i hi).comp hr
  have q := (second_minmax Z A 0 (-B) (fun s => -L (-(s^2))) h
    (hL.comp hn).neg i hi).comp hr
  have neg : velocity A (-B) = -velocity A B := by
    ext x
    change (range A)ᗮ.starProjection (-B x.val) = -(range A)ᗮ.starProjection (B x.val)
    rw [map_neg]
  simp only [corrected,zero_comp,sub_zero,neg,opposite] at p q
  intro s m
  change ∀ᶠ t in 𝓝[≠] (0 : ℝ), minmax Z (path A L t) / |t| ∈ s
  filter_upwards [p.eventually m,q.eventually m] with t a b
  rcases le_total 0 t with d|d
  · simpa [Function.comp_def,jet,path,Real.sq_sqrt (abs_nonneg t),abs_of_nonneg d,
      Real.sq_sqrt d] using a
  · have eq : jet A 0 (fun s => -L (-(s^2))) (Real.sqrt |t|) = path A L t := by
      ext x
      change A x + Real.sqrt |t| • (0 : Y) + Real.sqrt |t| ^ 2 •
        -L (-(Real.sqrt |t| ^ 2)) x = A x + t • L t x
      rw [Real.sq_sqrt (abs_nonneg t),abs_of_nonpos d,neg_neg,neg_smul,smul_neg,
        neg_neg,smul_zero,add_zero]
    simpa only [Function.comp_apply,eq,Real.sq_sqrt (abs_nonneg t)] using! b

end Incidence.Budget
