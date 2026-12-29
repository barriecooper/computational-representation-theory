module

public import CRT.Algebraic.Observation.KernelPhase
public import CRT.Algebraic.Observation.TurnedGuard

/-!
# Exact full-cone price with a free choice of isometric pins

The worst direction costs strictly more than the low band at a positive
cutoff. Start at `conePrice`. The lower test works at every saving budget,
even if the retained dimension is reduced.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Matrix Module
variable {n l k : ℕ} {A D J : Sq n} {a b τ r ε : ℝ}
open LinearMap ProjectiveProductPrograms

private theorem chord (ht : 0 ≤ τ) (u : τ^2 ≤ 2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ 0 ≤ z.re ∧ ‖z-1‖ = τ := by
  let c := 1-τ^2/2
  have h : 0 ≤ c := by unfold c; linarith
  have g : c ≤ 1 := by unfold c; nlinarith
  let s := Real.sqrt (1-c^2)
  have p : s^2 = 1-c^2 := Real.sq_sqrt (by nlinarith)
  refine ⟨⟨c,s⟩,?_,h,?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    change c*c+s*s = _
    nlinarith
  · apply (sq_eq_sq₀ (norm_nonneg _) ht).mp
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im]
    change (c-1)*(c-1)+(s-0)*(s-0) = _
    unfold c at *
    nlinarith

/-- Any actual saving forces a nonzero kernel, hence the entire
quadratic surcharge. No choice of unitary wiring avoids it. -/
theorem savingLower (t : Rotation J) (w : b ≤ a) (ht : 0 ≤ τ) (u : τ^2 ≤ 2)
    {p : TupleProgram (n+n) k Unit} {B : Sq n} (rigid : Rigid B) (saving : k < n)
    (eq : polar n p = block A B D) (c : Contract (polar n p) J l a b τ r) :
    2*b + (a-b)/2 * τ^2 ≤ r := by
  let K := ker (block A B D).mulVecLin
  have d : K ≠ ⊥ := by
    intro z
    have m := (block A B D).mulVecLin.finrank_range_add_finrank_ker
    change (block A B D).rank + finrank ℂ K = _ at m
    rw [z,finrank_bot,Module.finrank_pi,Fintype.card_sum,Fintype.card_fin] at m
    have := (ofProgram eq).2.2
    omega
  obtain ⟨v,h,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot d
  let x := v ∘ Sum.inl
  let y := v ∘ Sum.inr
  have e : Sum.elim x y = v := by funext i; cases i <;> rfl
  have g : 0 < energy x + energy y := by
    rw [← size_sq,size,e]
    have pos : 0 < amp v := norm_pos_iff.mpr (fun b => nz (congrArg WithLp.ofLp b))
    exact pow_pos pos _
  obtain ⟨z,a₁,a₂,a₃⟩ := chord ht u
  rw [eq] at c
  have f := phaseLower t rigid w a₁ a₂ a₃.le (x := x) (y := y)
    (by rw [e]; exact mem_ker.mp h) g c
  rwa [a₃] at f

/-- Least full-cone cap over isometric mixed tables and all programs
at the minimum budget, retaining a whole port. -/
theorem conePrice (t : Rotation J) (w : b ≤ a) (hn : 0 < n) (q : n = 2*k)
    (ht : 0 ≤ τ) (u : τ^2 ≤ 2) :
    IsLeast {r | ∃ (p : TupleProgram (n+n) k Unit) (A B D : Sq n), Rigid B ∧
      polar n p = block A B D ∧ Contract (polar n p) J n a b τ r}
      (2*b + (a-b)/2 * τ^2) := by
  constructor
  · have g : Rigid J := ⟨t.iso,fun x => by
      rw [t.skew,neg_mulVec]
      simpa [energy] using t.iso x⟩
    obtain ⟨p,e,s⟩ := turnedProgram (a := a) (b := b) (τ := τ)
      (r := 2*b + (a-b)/2 * τ^2) t w q ht (by simp)
    refine ⟨p,1,J,1,g,e,s _ ?_⟩
    intro x y
    simp [amp]
  · rintro r ⟨p,A,B,D,g,e,c⟩
    exact savingLower t w ht u g (by omega) e c

end Incidence.Pure.Monitor
