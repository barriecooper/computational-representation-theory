module

public import CRT.Algebraic.Deformation.Lifting.OperatorRelation
public import CRT.Algebraic.Geometry.Results.StableLaurent
public import CRT.Complexity.Escape

/-!
# Projection estimates for constrained graphs
Use correction_projection_bound for individual vectors and correction_operator_bound for a uniform rate.
-/

@[expose] public section

namespace Incidence.Linearized.OperatorRelation

open scoped RealInnerProductSpace
open Filter

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Position and force with the Euclidean product norm. -/
abbrev Phase (V : Type*) := WithLp 2 (V × V)

/-- The graph as a subspace of phase space. -/
def graphSubmodule (A : V →ₗ[ℝ] V) : Submodule ℝ (Phase V) :=
  ((WithLp.linearEquiv 2 ℝ (V × V)).symm.toLinearMap.comp (LinearMap.id.prod A)).range

omit [FiniteDimensional ℝ V] in
/-- Membership says that the second component is the image of the first. -/
theorem mem_graphSubmodule (A : V →ₗ[ℝ] V) (p : Phase V) :
    p ∈ graphSubmodule A ↔ p.snd = A p.fst := by
  constructor
  · rintro ⟨x,rfl⟩
    rfl
  · intro h
    exact ⟨p.fst, (WithLp.equiv 2 (V × V)).injective (Prod.ext rfl h.symm)⟩

/-- Identify orthogonal projection with the graph projection formula. -/
theorem graph_starProjection (A : V →ₗ[ℝ] V) (p : Phase V) :
    (graphSubmodule A).starProjection p = WithLp.toLp 2 (graphProjection A (p.fst,p.snd)) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (mem_graphSubmodule A _).mpr (projection_on_graph A _)
  · intro q hq
    have hq' := (mem_graphSubmodule A q).mp hq
    rw [WithLp.prod_inner_apply]
    change ⟪p.fst-(graphProjection A (p.fst,p.snd)).1,q.fst⟫ +
      ⟪p.snd-(graphProjection A (p.fst,p.snd)).2,q.snd⟫ = 0
    rw [hq']
    exact projection_orthogonal A _ _

/-- Pairs with admissible position and a reaction orthogonal to the constraint. -/
def constrainedGraph (K : Submodule ℝ V) (B : V →ₗ[ℝ] V) : Submodule ℝ (Phase V) where
  carrier := {p | p.fst ∈ K ∧ p.snd-B p.fst ∈ Kᗮ}
  zero_mem' := by simp
  add_mem' := by
    rintro p q ⟨hp,hr⟩ ⟨hq,hs⟩
    change p.fst+q.fst ∈ K ∧ p.snd+q.snd-B (p.fst+q.fst) ∈ Kᗮ
    rw [map_add, add_sub_add_comm]
    exact ⟨K.add_mem hp hq, Kᗮ.add_mem hr hs⟩
  smul_mem' := by
    rintro c p ⟨hp,hr⟩
    change c • p.fst ∈ K ∧ c • p.snd-B (c • p.fst) ∈ Kᗮ
    rw [map_smul, ← smul_sub]
    exact ⟨K.smul_mem c hp,Kᗮ.smul_mem c hr⟩

/-- Relate phase membership to attainment of the constrained relation. -/
theorem constrainedGraph_attains (K : Submodule ℝ V) (B : V →ₗ[ℝ] V) (p : Phase V) :
    p ∈ constrainedGraph K B ↔ (reactionSystem K B).Attains p.fst p.snd :=
  (reaction_attains K B p.fst p.snd).symm

/-- Exchange position and force and negate the old position. -/
def rotate (p : Phase V) : Phase V := WithLp.toLp 2 (p.snd,-p.fst)

/-- Inverse quarter turn on phase space. -/
def unrotate (p : Phase V) : Phase V := WithLp.toLp 2 (-p.snd,p.fst)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The quarter turn cancels the inverse turn. -/
theorem rotate_unrotate (p : Phase V) : rotate (unrotate p) = p := by
  apply (WithLp.equiv 2 (V × V)).injective
  exact Prod.ext rfl (neg_neg p.snd)

omit [FiniteDimensional ℝ V] in
/-- Symmetry sends rotated graph vectors into the normal space. -/
theorem rotate_graph_orthogonal (A : V →ₗ[ℝ] V)
    (hA : ∀ x y, ⟪x,A y⟫ = ⟪A x,y⟫) {p : Phase V} (hp : p ∈ graphSubmodule A) :
    rotate p ∈ (graphSubmodule A)ᗮ := by
  apply ((graphSubmodule A).mem_orthogonal _).mpr
  intro q hq
  rw [WithLp.prod_inner_apply]
  change ⟪q.fst,p.snd⟫ + ⟪q.snd,-p.fst⟫ = 0
  rw [(mem_graphSubmodule A p).mp hp, (mem_graphSubmodule A q).mp hq,
    inner_neg_right, hA, add_neg_cancel]

/-- Inverse rotation sends constrained normals to admissible pairs. -/
theorem unrotate_constrained_orthogonal (K : Submodule ℝ V) (B : V →ₗ[ℝ] V)
    (hB : ∀ x y, ⟪x,B y⟫ = ⟪B x,y⟫) {p : Phase V} (hp : p ∈ (constrainedGraph K B)ᗮ) :
    unrotate p ∈ constrainedGraph K B := by
  apply (constrainedGraph_attains K B _).mpr
  apply (reaction_lagrangian K B hB _).mpr
  intro q hq
  have hh := ((constrainedGraph K B).mem_orthogonal _).mp hp (WithLp.toLp 2 q)
    ((constrainedGraph_attains K B _).mpr hq)
  rw [WithLp.prod_inner_apply] at hh
  change ⟪q.1,p.fst⟫ + ⟪q.2,p.snd⟫ = 0 at hh
  change ⟪-p.snd,q.2⟫ - ⟪p.fst,q.1⟫ = 0
  rw [inner_neg_left, real_inner_comm q.2 p.snd, real_inner_comm q.1 p.fst]
  linarith

/-- Add a scaled projection onto the orthogonal complement of the constraint. -/
def penalty (K : Submodule ℝ V) (B : V →ₗ[ℝ] V) (t : ℝ) : V →ₗ[ℝ] V :=
  B + t • Kᗮ.starProjection.toLinearMap

/-- A symmetric background stays symmetric under a real projection penalty. -/
theorem penalty_symmetric (K : Submodule ℝ V) (B : V →ₗ[ℝ] V)
    (hB : ∀ x y, ⟪x,B y⟫ = ⟪B x,y⟫) (t : ℝ) (x y : V) :
    ⟪x,penalty K B t y⟫ = ⟪penalty K B t x,y⟫ := by
  change ⟪x,B y+t • Kᗮ.starProjection y⟫ = ⟪B x+t • Kᗮ.starProjection x,y⟫
  rw [inner_add_right, inner_add_left, hB, real_inner_smul_left, real_inner_smul_right,
    Submodule.inner_starProjection_left_eq_right]

/-- Displacement coefficient determined by the reaction and its background image. -/
def approximationError (B : V →ₗ[ℝ] V) (p : Phase V) : Phase V :=
  let r := p.snd-B p.fst
  WithLp.toLp 2 (r,B r)

/-- Correct a constrained pair onto the graph for any nonzero penalty. -/
theorem approximate_mem (K : Submodule ℝ V) (B : V →ₗ[ℝ] V)
    {p : Phase V} (hp : p ∈ constrainedGraph K B) {t : ℝ} (ht : t ≠ 0) :
    p + t⁻¹ • approximationError B p ∈ graphSubmodule (penalty K B t) := by
  have hx : p.fst ∈ K := hp.1
  have hr : p.snd-B p.fst ∈ Kᗮ := hp.2
  apply (mem_graphSubmodule _ _).mpr
  let r := p.snd-B p.fst
  have h₁ : Kᗮ.starProjection p.fst = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr (K.le_orthogonal_orthogonal hx)
  have h₂ : Kᗮ.starProjection r = r := Submodule.starProjection_eq_self_iff.mpr hr
  change p.snd + t⁻¹ • B r = B (p.fst + t⁻¹ • r) +
    t • Kᗮ.starProjection (p.fst + t⁻¹ • r)
  rw [map_add, map_smul, map_add, map_smul, h₁, h₂, zero_add, smul_smul, mul_inv_cancel₀ ht, one_smul]
  dsimp [r]
  abel

omit [FiniteDimensional ℝ V] in
/-- Rotation respects a scaled displacement. -/
theorem rotate_add_smul (p q : Phase V) (c : ℝ) :
    rotate (p+c • q) = rotate p+c • rotate q := by
  apply (WithLp.equiv 2 (V × V)).injective
  apply Prod.ext
  · rfl
  · change -(p.fst+c • q.fst) = -p.fst+c • (-q.fst)
    rw [neg_add, smul_neg]

/-- Bound projection error from an approximate primal and normal decomposition. -/
theorem projection_error {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (U : Submodule ℝ H) (z p a b : H)
    (c : ℝ) (hu : p+c • a ∈ U) (hv : z-p+c • b ∈ Uᗮ) :
    ‖U.starProjection z-p‖ ≤ (‖a+b‖+‖a‖) * ‖c‖ := by
  let u := p+c • a
  let v := z-p+c • b
  have hz : z-u-v = -(c • (a+b)) := by
    dsimp [u,v]
    rw [smul_add]
    abel
  have h₀ : U.starProjection (z-u-v) = U.starProjection z-u := by
    rw [map_sub, map_sub, Submodule.starProjection_eq_self_iff.mpr hu,
      (Submodule.starProjection_apply_eq_zero_iff _).mpr hv, sub_zero]
  have h₁ : U.starProjection z-p = U.starProjection (z-u-v) + c • a := by
    rw [h₀]
    dsimp [u]
    abel
  rw [h₁]
  calc
    _ ≤ ‖U.starProjection (z-u-v)‖ + ‖c • a‖ := norm_add_le _ _
    _ ≤ ‖z-u-v‖ + ‖c • a‖ := add_le_add_left (U.norm_starProjection_apply_le _) _
    _ = _ := by rw [hz, norm_neg, norm_smul, norm_smul, ← mul_add, mul_comm]

/-- Correct a point of the constrained relation by a displacement c • L.
The same correction on the inverse rotation of its normal controls the
other component. No linearity of L or nonzero scale is needed here. -/
theorem correction_projection_bound (K : Submodule ℝ V) (B A : V →ₗ[ℝ] V)
    (hB : ∀ x y, ⟪x,B y⟫ = ⟪B x,y⟫) (hA : ∀ x y, ⟪x,A y⟫ = ⟪A x,y⟫)
    (L : Phase V → Phase V) (c : ℝ)
    (lift : ∀ p ∈ constrainedGraph K B, p + c • L p ∈ graphSubmodule A) (z : Phase V) :
    let p := (constrainedGraph K B).starProjection z
    let a := L p
    let b := rotate (L (unrotate (z-p)))
    ‖(graphSubmodule A).starProjection z-p‖ ≤ (‖a+b‖+‖a‖) * ‖c‖ := by
  let R := constrainedGraph K B
  let p := R.starProjection z
  have hu := lift p (R.starProjection_apply_mem z)
  have hq := unrotate_constrained_orthogonal K B hB (R.sub_starProjection_mem_orthogonal z)
  have hv := rotate_graph_orthogonal A hA (lift _ hq)
  rw [rotate_add_smul, rotate_unrotate] at hv
  exact projection_error _ _ _ _ _ _ hu hv

/-- Quantitative pointwise convergence of graph projections for a symmetric
background which may couple the two subspaces. -/
theorem penalty_projection_bound (K : Submodule ℝ V) (B : V →ₗ[ℝ] V)
    (hB : ∀ x y, ⟪x,B y⟫ = ⟪B x,y⟫) (z : Phase V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≠ 0 →
      ‖(graphSubmodule (penalty K B t)).starProjection z -
        (constrainedGraph K B).starProjection z‖ ≤ C * ‖t⁻¹‖ := by
  let R := constrainedGraph K B
  let p := R.starProjection z
  let q := z-p
  let a := approximationError B p
  let b := rotate (approximationError B (unrotate q))
  refine ⟨‖a+b‖+‖a‖, add_nonneg (norm_nonneg _) (norm_nonneg _), fun t ht => ?_⟩
  exact correction_projection_bound K B _ hB (penalty_symmetric K B hB t)
    (approximationError B) t⁻¹ (fun _ hp => approximate_mem K B hp ht) z

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The Euclidean product norm is invariant under rotation. -/
theorem norm_rotate (p : Phase V) : ‖rotate p‖ = ‖p‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (‖p.snd‖^2+‖-p.fst‖^2) = Real.sqrt (‖p.fst‖^2+‖p.snd‖^2)
  rw [norm_neg, add_comm]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The inverse rotation is also isometric. -/
theorem norm_unrotate (p : Phase V) : ‖unrotate p‖ = ‖p‖ := by
  rw [← norm_rotate (unrotate p), rotate_unrotate]

/-- Bundle the reaction displacement as a linear map. -/
def approximationMap (B : V →ₗ[ℝ] V) : Phase V →ₗ[ℝ] Phase V where
  toFun := approximationError B
  map_add' p q := by
    apply (WithLp.equiv 2 (V × V)).injective
    apply Prod.ext
    · change p.snd+q.snd-B (p.fst+q.fst) = p.snd-B p.fst+(q.snd-B q.fst)
      rw [map_add, add_sub_add_comm]
    · change B (p.snd+q.snd-B (p.fst+q.fst)) = B (p.snd-B p.fst)+B (q.snd-B q.fst)
      rw [map_add B p.fst q.fst, add_sub_add_comm, map_add]
  map_smul' c p := by
    apply (WithLp.equiv 2 (V × V)).injective
    apply Prod.ext
    · change c • p.snd-B (c • p.fst) = c • (p.snd-B p.fst)
      rw [map_smul, smul_sub]
    · change B (c • p.snd-B (c • p.fst)) = c • B (p.snd-B p.fst)
      rw [map_smul B c p.fst, ← smul_sub, map_smul]

/-- A single continuous linear correction bounds the distance of the two
orthogonal projections in operator norm. The factor three comes from two
copies of the tangential error and one rotated normal error. -/
theorem correction_operator_bound (K : Submodule ℝ V) (B A : V →ₗ[ℝ] V)
    (hB : ∀ x y, ⟪x,B y⟫ = ⟪B x,y⟫) (hA : ∀ x y, ⟪x,A y⟫ = ⟪A x,y⟫)
    (L : Phase V →L[ℝ] Phase V) (c : ℝ)
    (lift : ∀ p ∈ constrainedGraph K B, p + c • L p ∈ graphSubmodule A) :
    ‖(graphSubmodule A).starProjection - (constrainedGraph K B).starProjection‖ ≤
      (3 * ‖L‖) * ‖c‖ := by
  let R := constrainedGraph K B
  let U := graphSubmodule A
  change ‖U.starProjection-R.starProjection‖ ≤ (3*‖L‖)*‖c‖
  have hnon : 0 ≤ (3*‖L‖)*‖c‖ := by positivity
  refine ContinuousLinearMap.opNorm_le_bound (U.starProjection-R.starProjection) hnon (fun z => ?_)
  let p := R.starProjection z
  let q := z-p
  let a := L p
  let b := rotate (L (unrotate q))
  have ha : ‖a‖ ≤ ‖L‖*‖z‖ := (L.le_opNorm p).trans
    (mul_le_mul_of_nonneg_left (R.norm_starProjection_apply_le z) (norm_nonneg _))
  have hqnorm : ‖q‖ ≤ ‖z‖ := by
    change ‖z-R.starProjection z‖ ≤ _
    rw [← Submodule.starProjection_orthogonal_val]
    exact Rᗮ.norm_starProjection_apply_le z
  have hb : ‖b‖ ≤ ‖L‖*‖z‖ := by
    dsimp only [b]
    rw [norm_rotate]
    refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_unrotate]
    exact hqnorm
  change ‖U.starProjection z-p‖ ≤ _
  refine (correction_projection_bound K B A hB hA L c lift z).trans ?_
  calc
    _ ≤ (3*(‖L‖*‖z‖))*‖c‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      linarith only [norm_add_le a b,ha,hb]
    _ = _ := by ring

/-- The reciprocal estimate is uniform on the unit ball. -/
theorem penalty_operator_bound (K : Submodule ℝ V) (B : V →ₗ[ℝ] V)
    (hB : ∀ x y, ⟪x,B y⟫ = ⟪B x,y⟫) (t : ℝ) (ht : t ≠ 0) :
    ‖(graphSubmodule (penalty K B t)).starProjection - (constrainedGraph K B).starProjection‖ ≤
      (3 * ‖(approximationMap B).toContinuousLinearMap‖) * ‖t⁻¹‖ := by
  exact correction_operator_bound K B _ hB (penalty_symmetric K B hB t)
    (approximationMap B).toContinuousLinearMap t⁻¹ (fun _ hp => approximate_mem K B hp ht)

/-- Graph projections converge in operator norm as the penalty grows. -/
theorem penalty_operator_limit (K : Submodule ℝ V) (B : V →ₗ[ℝ] V)
    (hB : ∀ x y, ⟪x,B y⟫ = ⟪B x,y⟫) :
    Tendsto (fun t : ℝ => (graphSubmodule (penalty K B t)).starProjection) atTop
      (nhds (constrainedGraph K B).starProjection) := by
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  let C := 3 * ‖(approximationMap B).toContinuousLinearMap‖
  refine squeeze_zero' (g := fun t : ℝ => C * ‖t⁻¹‖) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact penalty_operator_bound K B hB t ht.ne'
  · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).norm.const_mul C

/-- Evaluate convergence of graph projections at a fixed phase vector. -/
theorem penalty_projection_limit (K : Submodule ℝ V) (B : V →ₗ[ℝ] V)
    (hB : ∀ x y, ⟪x,B y⟫ = ⟪B x,y⟫) (z : Phase V) :
    Tendsto (fun t : ℝ => (graphSubmodule (penalty K B t)).starProjection z) atTop
      (nhds ((constrainedGraph K B).starProjection z)) := by
  obtain ⟨C,_,hC⟩ := penalty_projection_bound K B hB z
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  refine squeeze_zero' (g := fun t : ℝ => C * ‖t⁻¹‖) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact hC t ht.ne'
  · have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).norm.const_mul C
    simpa using h

/-- The whole projection is observed in the product topology of evaluation
at each state-force pair. The tail index is independent of operator cost. -/
theorem penalty_escape_locus (K : Submodule ℝ V) (B : V →ₗ[ℝ] V)
    (hB : ∀ x y, ⟪x,B y⟫ = ⟪B x,y⟫) :
    CRT.Escape.locus
      (fun n : ℕ => ((graphSubmodule (penalty K B (n : ℝ))).starProjection : Phase V → Phase V))
      id = {((constrainedGraph K B).starProjection : Phase V → Phase V)} := by
  let f := fun n : ℕ => ((graphSubmodule (penalty K B (n : ℝ))).starProjection : Phase V → Phase V)
  let p := ((constrainedGraph K B).starProjection : Phase V → Phase V)
  have hf : Tendsto f atTop (nhds p) := by
    apply tendsto_pi_nhds.mpr
    intro z
    exact (penalty_projection_limit K B hB z).comp tendsto_natCast_atTop_atTop
  ext q
  change q ∈ CRT.Escape.locus f id ↔ q ∈ ({p} : Set (Phase V → Phase V))
  rw [CRT.Escape.mem_locus_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hne
    obtain ⟨U,W,hU,hW,hq,hp,hd⟩ := t2_separation hne
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.eventually (hW.mem_nhds hp))
    obtain ⟨n,hn,hl⟩ := h U hU hq N
    exact Set.disjoint_left.mp hd hn (hN n (Nat.le_of_lt hl))
  · rintro rfl U hU hp n
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.eventually (hU.mem_nhds hp))
    exact ⟨max N (n+1),hN _ (le_max_left _ _),lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)⟩

/-- The force escapes along each nonzero normal direction. -/
theorem penalty_force_diverges (K : Submodule ℝ V) (B : V →ₗ[ℝ] V)
    (r : V) (hr : r ∈ Kᗮ) (h : r ≠ 0) :
    Tendsto (fun t : ℝ => ‖penalty K B t r‖) atTop atTop := by
  have he (t : ℝ) : penalty K B t r = B r + t • r := by
    change B r+t • Kᗮ.starProjection r = _
    rw [Submodule.starProjection_eq_self_iff.mpr hr]
  have hlow : Tendsto (fun t : ℝ => t*‖r‖ - ‖B r‖) atTop atTop := by
    exact tendsto_atTop_add_const_right atTop (-‖B r‖)
      ((tendsto_mul_const_atTop_of_pos (norm_pos_iff.mpr h)).2 tendsto_id)
  apply tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [he]
  have hn := norm_sub_le (B r+t • r) (B r)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hn
  linarith


end

end Incidence.Linearized.OperatorRelation
