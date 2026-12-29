module

public import CRT.Algebraic.Observation.Transcript

/-! # Finite conditional risk for an actual transcript

Use `Law.project` to compute the conditional mean on the attained
fibres. `Projection.split` applies to every decoder, including nonlinear
and adaptive ones. All equalities are pointwise on a finite probability
space with strictly positive weights.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript
open Finset
variable {S T U : Type}

/-- The linear space of real functions constant on each observed fibre.
This depends only on the partition, without a probability law or a price. -/
def visible (o : S → T) : Submodule ℝ (S → ℝ) where
  carrier := {g | Determines o g}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro f g hf hg x y e
    exact congrArg₂ (· + ·) (hf x y e) (hg x y e)
  smul_mem' := by
    intro r f h x y e
    exact congrArg (r • ·) (h x y e)

/-- The attainable transcript image suffices for free readout. -/
theorem visible_iff (o : S → T) (g : S → ℝ) :
    g ∈ visible o ↔ ∃ d : Set.range o → ℝ, ∀ x, d ⟨o x,x,rfl⟩ = g x :=
  factor o g

/-- Partition refinement includes all old directions, without promising
that any specific implementation of a readout is affordable. -/
theorem visible_mono {o : S → T} {p : S → U} (h : Determines p o) :
    visible o ≤ visible p := by
  intro g m x y e
  exact (show Determines o g from m) x y (h x y e)

variable [Fintype S]

/-- A normalized finite law with no null states. -/
structure Law (S : Type) [Fintype S] where
  /-- Mass assigned to an individual state. -/
  mass : S → ℝ
  /-- Every state counts for pointwise recovery. -/
  pos : ∀ x, 0 < mass x
  /-- Total probability is one. -/
  total : ∑ x, mass x = 1

namespace Law
variable (μ : Law S)

/-- Expected squared error on the original states. -/
def risk (f g : S → ℝ) := ∑ x, μ.mass x * (f x - g x)^2

/-- Law-weighted pairing, used to express orthogonality. -/
def pairing (u v : S → ℝ) := ∑ x, μ.mass x * u x * v x

/-- Every legal or hypothetical estimate has nonnegative risk. -/
theorem nonneg (f g : S → ℝ) : 0 ≤ μ.risk f g :=
  sum_nonneg fun x _ => mul_nonneg (μ.pos x).le (sq_nonneg _)

/-- Full support turns zero risk into exact equality. -/
theorem zero_iff (f g : S → ℝ) : μ.risk f g = 0 ↔ f = g := by
  constructor
  · intro e
    funext x
    have h := (sum_eq_zero_iff_of_nonneg (s := univ)
      (f := fun y => μ.mass y * (f y - g y)^2)
      (fun y _ => mul_nonneg (μ.pos y).le (sq_nonneg _))).mp e x (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (μ.pos x).ne'))
  rintro rfl
  simp [risk]

open Classical in
/-- Weighted average within the observed cell containing the argument. -/
def mean (o : S → T) (f : S → ℝ) (x : S) :=
  (∑ y with o y = o x, μ.mass y * f y) / (∑ y with o y = o x, μ.mass y)

/-- A proposed conditional mean belongs to the observed space and
the remaining error is orthogonal to every observable test. -/
structure Projection (o : S → T) (f m : S → ℝ) : Prop where
  /-- Realizable with unrestricted postprocessing. -/
  seen : m ∈ visible o
  /-- Normal equations for the given law. -/
  normal : ∀ v ∈ visible o, μ.pairing (f-m) v = 0

/-- Compute the projection using only the nonempty cells. -/
theorem project (o : S → T) (f : S → ℝ) : μ.Projection o f (μ.mean o f) := by
  classical
  have seen : Determines o (μ.mean o f) := by
    intro x y e
    simp only [mean,e]
  refine ⟨seen,?_⟩
  intro v hv
  change Determines o v at hv
  unfold pairing
  rw [← sum_fiberwise_of_maps_to (g := o) (t := univ.image o)
    (fun x hx => mem_image_of_mem o hx)]
  apply sum_eq_zero
  intro z hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  let s := univ.filter fun y => o y = o x
  have pos : 0 < ∑ y ∈ s, μ.mass y :=
    sum_pos (fun y _ => μ.pos y) ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  calc
    _ = ∑ y ∈ s, (μ.mass y * f y - μ.mass y * μ.mean o f x) * v x := by
      refine sum_congr rfl ?_
      intro y hy
      have e := (mem_filter.mp hy).2
      rw [Pi.sub_apply,seen y x e,hv y x e,mul_sub]
    _ = 0 := by
      rw [← sum_mul,sum_sub_distrib,← sum_mul]
      change ((_ - (∑ y ∈ s, μ.mass y) * ((∑ y ∈ s, μ.mass y * f y) /
        (∑ y ∈ s, μ.mass y))) * v x) = 0
      rw [mul_div_cancel₀ _ pos.ne',sub_self,zero_mul]

variable {μ} {o : S → T} {p : S → U} {f m r : S → ℝ}

/-- Split the loss of any observed estimate into conditional variance
and the squared price of failing to implement the conditional mean. -/
theorem Projection.split (h : μ.Projection o f m) {g : S → ℝ} (hg : g ∈ visible o) :
    μ.risk f g = μ.risk f m + μ.risk m g := by
  have e := h.normal _ ((visible o).sub_mem h.seen hg)
  calc
    _ = μ.risk f m + μ.risk m g + 2 * μ.pairing (f-m) (m-g) := by
      simp only [risk,pairing,Pi.sub_apply,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [e,mul_zero,add_zero]

/-- Refinement exposes precisely the innovation. It is observable in the
larger space, orthogonal to the old space and accounts for the entire gain. -/
theorem innovation (h : Determines p o) (c : μ.Projection o f m)
    (d : μ.Projection p f r) :
    r-m ∈ visible p ∧ (∀ v ∈ visible o, μ.pairing (r-m) v = 0) ∧
    μ.risk f m = μ.risk f r + μ.risk r m := by
  refine ⟨(visible p).sub_mem d.seen (visible_mono h c.seen),?_,
    d.split (visible_mono h c.seen)⟩
  intro v hv
  calc
    _ = μ.pairing (f-m) v - μ.pairing (f-r) v := by
      simp only [pairing,Pi.sub_apply,← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      ring
    _ = 0 := by rw [c.normal _ hv,d.normal _ (visible_mono h hv),sub_self]

end Law
end Incidence.Transcript
