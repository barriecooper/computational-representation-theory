module

public import CRT.Analytic.EML.MatchedCircuits
public import CRT.Algebraic.Deformation.InterfaceMetric

/-! # Optimal constrained repair of analytic output jets -/

@[expose] public section
noncomputable section
namespace Incidence.GermCorrection
open LinearMap Linearized Gluing

variable {I U H W : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [FiniteDimensional ℂ U] [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (f h : I → ℂ → ℂ) (T : U →ₗ[ℂ] (I → ℂ)) (D : U →ₗ[ℂ] H)
  (C : (I → ℂ) →ₗ[ℂ] W)

/-- Encode the output metric after applying the matching policy. -/
def fit : OverlapComplex ℂ (ker D) W W where
  d₀ := C.comp (joint (response f h T) D)
  d₁ := 0
  square := by ext; simp

def errorVector (y : I → ℂ) : W :=
  let S := fit f h T D C
  let z : S.Z1 := ⟨C y,by simp [S,fit]⟩
  (S.harmonicEquiv ((range S.boundary).mkQ z)).val.val

variable (hh : ∀ i, AnalyticAt ℂ (h i) 0) (hf : ∀ i, AnalyticAt ℂ (f i) (h i 0))
  {n : ℕ} (hn : 0 < n)

include hh hf hn in
/-- An exact best fit over actual germs, computed entirely in the
polynomial response model. The error vector is independent of jet order
and of all lower terms except the input base points. -/
theorem best (y : I → ℂ) :
    (∃ u b, D u = 0 ∧ Realizes f h T n u b ∧ C (y-b) = errorVector f h T D C y) ∧
    ∀ u b, D u = 0 → Realizes f h T n u b →
      ‖C (y-b)‖^2 = ‖errorVector f h T D C y‖^2 +
        ‖C (y-b) - errorVector f h T D C y‖^2 := by
  let S := fit f h T D C
  let z : S.Z1 := ⟨C y,by simp [S,fit]⟩
  obtain ⟨u,e⟩ := (S.class_minimum z).1
  constructor
  · refine ⟨u.val,_,u.property,(realizes_iff f h T hh hf hn _ _).mpr rfl,?_⟩
    rw [map_sub]
    exact congrArg (fun a : S.Z1 => a.val) e
  intro v b d a
  rw [← (realizes_iff f h T hh hf hn _ _).mp a,map_sub]
  exact S.class_pythagoras z ⟨v,d⟩

include hh hf hn in
theorem zero_error (inj : Function.Injective C) (y : I → ℂ) (u : U)
    (a : Realizes f h T n u y) :
    errorVector f h T D C y = 0 ↔ obstruction (response f h T) D u = 0 := by
  rw [matched_iff f h T D hh hf hn u y a]
  obtain ⟨⟨v,b,d,r,e⟩,p⟩ := best f h T D C hh hf hn y
  constructor
  · intro z
    have eq := inj ((e.trans z).trans (map_zero C).symm)
    rw [sub_eq_zero.mp eq]
    exact ⟨v,d,r⟩
  rintro ⟨w,m,t⟩
  have eq := p w y m t
  rw [sub_self,map_zero,norm_zero,zero_sub,norm_neg] at eq
  exact norm_eq_zero.mp (by nlinarith)

include hh hf hn in
/-- Among exact local solutions first minimize interface error in a
specified metric, then minimize correction cost at that interface signal. -/
theorem two_prices (M : U →ₗ[ℂ] W) (P : U →ₗ[ℂ] W) (inj : Function.Injective P)
    (y : I → ℂ) (x : U) (a : Realizes f h T n x y) :
    ∃ u, Realizes f h T n u y ∧ M u = residual (response f h T) M x ∧
      ∀ v, Realizes f h T n v y →
        ‖M v‖^2 = ‖M u‖^2 + ‖M v - M u‖^2 ∧
        (‖M v‖^2 = ‖M u‖^2 → ‖P u‖^2 ≤ ‖P v‖^2) := by
  let A := response f h T
  have eq (v : U) : Realizes f h T n v y ↔ A v = A x := by
    rw [realizes_iff f h T hh hf hn]
    exact (congrArg (A v = ·) ((realizes_iff f h T hh hf hn x y).mp a).symm).to_iff
  obtain ⟨⟨b,hb,e⟩,p⟩ := least A M x
  obtain ⟨u,⟨hu,mu⟩,_⟩ := unique_price (A.prod M) b P inj
  have eu : M u = M b := congrArg Prod.snd hu
  refine ⟨u,(eq u).mpr ((show A u = A b from congrArg Prod.fst hu).trans hb),
    eu.trans e,fun v r => ?_⟩
  have t := p v ((eq v).mp r)
  rw [← e,← eu] at t
  refine ⟨t,fun hcost => mu v (Prod.ext (((eq v).mp r).trans hb.symm) ?_)⟩
  have ev : M v = M u := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  exact ev.trans eu

end Incidence.GermCorrection
