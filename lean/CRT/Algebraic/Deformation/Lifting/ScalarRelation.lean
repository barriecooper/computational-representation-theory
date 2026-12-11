module

public import CRT.Algebraic.Deformation.Lifting.StableScalarCharts
public import CRT.Complexity.Escape
public import CRT.Algebraic.Affine.GraphEnergy

@[expose] public section

namespace Incidence.StableRepresentation

open Filter

noncomputable section

abbrev Plane := ℝ × ℝ
abbrev SymmetricCoefficients := ℝ × ℝ × ℝ

def applySymmetric (c : SymmetricCoefficients) (p : Plane) : Plane :=
  (c.1*p.1+c.2.1*p.2, c.2.1*p.1+c.2.2*p.2)

def slopeCoefficients (t : ℝ) : SymmetricCoefficients :=
  ((1+t^2)⁻¹, t/(1+t^2), t^2/(1+t^2))

def reverseCoefficients (a : ℝ) : SymmetricCoefficients :=
  (a^2/(1+a^2), a/(1+a^2), (1+a^2)⁻¹)

def graphProjection (t : ℝ) (p : Plane) : Plane :=
  let x := (p.1+t*p.2)/(1+t^2)
  (x,t*x)

theorem apply_slope (t : ℝ) (p : Plane) :
    applySymmetric (slopeCoefficients t) p = graphProjection t p := by
  apply Prod.ext <;>
    simp only [applySymmetric, slopeCoefficients, graphProjection, div_eq_mul_inv] <;> ring

theorem projection_on_graph (t : ℝ) (p : Plane) :
    (graphProjection t p).2 = t*(graphProjection t p).1 := rfl

theorem projection_fixes_graph (t : ℝ) (p : Plane) (h : p.2 = t*p.1) :
    graphProjection t p = p := by
  have hd : 1+t^2 ≠ 0 := by positivity
  have hx : (p.1+t*p.2)/(1+t^2) = p.1 := by
    rw [h]
    apply (div_eq_iff hd).mpr
    ring
  exact Prod.ext hx ((congrArg (t * ·) hx).trans h.symm)

theorem projection_idempotent (t : ℝ) (p : Plane) :
    graphProjection t (graphProjection t p) = graphProjection t p :=
  projection_fixes_graph t _ (projection_on_graph t p)

def dot (p q : Plane) : ℝ := p.1*q.1+p.2*q.2

theorem symmetric_pairing (c : SymmetricCoefficients) (p q : Plane) :
    dot (applySymmetric c p) q = dot p (applySymmetric c q) := by
  simp only [dot, applySymmetric]
  ring

def alternating (p q : Plane) : ℝ := p.1*q.2-p.2*q.1

theorem graph_lagrangian (t : ℝ) (p : Plane) :
    p.2 = t*p.1 ↔ ∀ q : Plane, q.2 = t*q.1 → alternating p q = 0 := by
  constructor
  · intro hp q hq
    rw [alternating, hp, hq]
    ring
  · intro h
    have he := h (1,t) (by simp)
    simp [alternating] at he
    linarith

theorem vertical_lagrangian (p : Plane) :
    p.1 = 0 ↔ ∀ q : Plane, q.1 = 0 → alternating p q = 0 := by
  constructor
  · intro hp q hq
    simp [alternating, hp, hq]
  · intro h
    simpa [alternating] using h (0,1) rfl

theorem reciprocal_coefficients (a : ℝ) (ha : a ≠ 0) :
    reverseCoefficients a = slopeCoefficients a⁻¹ := by
  unfold reverseCoefficients slopeCoefficients
  apply Prod.ext
  · dsimp
    have h₁ : 1+a^2 ≠ 0 := by positivity
    have h₂ : 1+a⁻¹^2 ≠ 0 := by positivity
    field_simp
    ring
  · apply Prod.ext <;> dsimp
    all_goals
      have h₁ : 1+a^2 ≠ 0 := by positivity
      have h₂ : 1+a⁻¹^2 ≠ 0 := by positivity
      field_simp
      ring

private theorem denominator_continuous : Continuous (fun a : ℝ => 1+a^2) := by
  fun_prop

private theorem denominator_ne (a : ℝ) : 1+a^2 ≠ 0 := by positivity

theorem reverse_continuous : Continuous reverseCoefficients :=
  ((continuous_id.pow 2).div₀ denominator_continuous denominator_ne).prodMk
    ((continuous_id.div₀ denominator_continuous denominator_ne).prodMk
      (denominator_continuous.inv₀ denominator_ne))

theorem horizontal_limit :
    Tendsto slopeCoefficients (nhds 0) (nhds (1,0,0)) := by
  have hc : Continuous slopeCoefficients :=
    (denominator_continuous.inv₀ denominator_ne).prodMk
      ((continuous_id.div₀ denominator_continuous denominator_ne).prodMk
        ((continuous_id.pow 2).div₀ denominator_continuous denominator_ne))
  exact hc.tendsto' _ _ (by norm_num [slopeCoefficients])

theorem vertical_limit_atTop :
    Tendsto slopeCoefficients atTop (nhds (0,0,1)) := by
  have h := (reverse_continuous.tendsto' 0 (0,0,1)
    (by norm_num [reverseCoefficients])).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  change reverseCoefficients t⁻¹ = slopeCoefficients t
  rw [reciprocal_coefficients _ (inv_ne_zero ht.ne'), inv_inv]

def indexedProjection (n : ℕ) : SymmetricCoefficients := reverseCoefficients (parameter n)

theorem indexed_is_graph (n : ℕ) :
    indexedProjection n = slopeCoefficients ((n : ℝ)+1) := by
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  rw [indexedProjection, parameter, reciprocal_coefficients _ (inv_ne_zero hn), inv_inv]

theorem vertical_limit :
    Tendsto indexedProjection atTop (nhds (0,0,1)) :=
  (reverse_continuous.tendsto' _ _ (by norm_num [reverseCoefficients])).comp parameter_tends_to_zero

theorem endpoint_projections (p : Plane) :
    applySymmetric (1,0,0) p = (p.1,0) ∧ applySymmetric (0,0,1) p = (0,p.2) := by
  simp [applySymmetric]

theorem lift_graph (t : ℝ) (p : Plane) :
    (∃ v : (scalarSystem t).Lift p.2, v.val = p.1) ↔ p.2 = t*p.1 := by
  constructor
  · rintro ⟨⟨x,hx⟩, rfl⟩
    exact hx.symm
  · intro h
    exact ⟨⟨p.1,h.symm⟩, rfl⟩

theorem lift_readout (t f : ℝ) (v : (scalarSystem t).Lift f) :
    (scalarSystem t).observe v.val + (scalarSystem t).direct f = f := by
  change t*v.val + 0 = f
  rw [add_zero]
  exact v.property

/-- The actual closed-tail locus in the common projection-coefficient space. -/
theorem projection_escape_locus :
    CRT.Escape.locus indexedProjection id = {(0,0,1)} := by
  ext q
  simp only [Set.mem_singleton_iff]
  rw [CRT.Escape.mem_locus_iff]
  constructor
  · intro hq
    by_contra hne
    obtain ⟨U,V,hU,hV,hqU,hpV,hd⟩ := t2_separation hne
    obtain ⟨N,hN⟩ := eventually_atTop.mp (vertical_limit.eventually (hV.mem_nhds hpV))
    obtain ⟨n,hn,hnN⟩ := hq U hU hqU N
    exact Set.disjoint_left.mp hd hn (hN n (Nat.le_of_lt hnN))
  · rintro rfl U hU hp k
    obtain ⟨N,hN⟩ := eventually_atTop.mp (vertical_limit.eventually (hU.mem_nhds hp))
    exact ⟨max N (k+1), hN _ (le_max_left _ _), lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)⟩

/-- Relative endpoint coordinates for the actual two-vertex Laplacian. -/
def relativeState (x : ℝ) : Bool → ℝ := fun b => if b then x else -x

theorem relative_graph (t : ℝ) (p : Plane) :
    AffineGraph.oneEdge.laplacian (fun _ => 1) (fun _ => t/2) (relativeState p.1) =
      relativeState p.2 ↔ p.2 = t*p.1 := by
  rw [AffineGraph.oneEdge_laplacian _ _ (by simp [relativeState])]
  have h : 2*(t/2) = t := by ring
  rw [h]
  constructor
  · intro he
    have he' := congrFun he true
    simpa [relativeState, mul_comm] using he'.symm
  · intro he
    rw [he]
    funext b
    cases b <;> simp [relativeState]

theorem constant_graph (t x : ℝ) :
    AffineGraph.oneEdge.laplacian (fun _ => 1) (fun _ => t/2) (fun _ => x) = 0 := by
  rw [AffineGraph.Graph.laplacian, show AffineGraph.oneEdge.deltaOver (fun _ => x) = 0 by
    funext i; exact sub_self x]
  funext b
  simp [AffineGraph.Graph.incidenceAdjoint]

theorem vertical_domain_and_fiber (x : ℝ) :
    (∃ f : ℝ, applySymmetric (0,0,1) (x,f) = (x,f)) ↔ x = 0 := by
  simp [applySymmetric, eq_comm]

end

end Incidence.StableRepresentation
