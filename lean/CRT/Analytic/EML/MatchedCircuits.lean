module

public import CRT.Analytic.EML.Interface

/-! # Safe EML banks and a common holomorphic input -/

@[expose] public section
noncomputable section
namespace Incidence.EMLCircuit
open GermCorrection Gluing Filter
open scoped Topology

variable {I U H : Type} {V S : I → Type} [∀ i, Fintype (V i)]
  (C : ∀ i, EMLCircuit (V i) (S i)) (s : ∀ i, S i → ℂ)

def bank (i : I) := (C i).value (s i) (C i).output

theorem bank_analytic (h : I → ℂ → ℂ)
    (safe : ∀ i, (C i).safe (s i) (C i).output (h i 0)) :
    ∀ i, AnalyticAt ℂ (bank C s i) (h i 0) :=
  fun i => (C i).analyticAt_value _ (safe i)

/-- One neighbourhood works simultaneously for every reachable gate.
Dead nodes impose no branch condition. -/
theorem safe_near [Finite I] (g : I → ℂ → ℂ) (hg : ∀ i, AnalyticAt ℂ (g i) 0)
    (safe : ∀ i, (C i).safe (s i) (C i).output (g i 0)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i, (C i).eval (s i) (g i t) = some (bank C s i (g i t)) := by
  apply eventually_all.mpr
  intro i
  have u := (hg i).continuousAt.preimage_mem_nhds
    ((C i).isOpen_defined (s i) |>.mem_nhds (safe i))
  filter_upwards [u] with t ht
  exact (C i).eval_eq_some_of_safe ht

/-- Unrestricted higher terms may differ. The policy ties exactly the
specified coefficient, and the constructive direction can use zero tail
increments at every component. -/
theorem bank_match [Finite I] [AddCommGroup U] [Module ℂ U] [AddCommGroup H] [Module ℂ H]
    (h : I → ℂ → ℂ) (hh : ∀ i, AnalyticAt ℂ (h i) 0)
    (safe : ∀ i, (C i).safe (s i) (C i).output (h i 0))
    (T : U →ₗ[ℂ] (I → ℂ)) (D : U →ₗ[ℂ] H) {n : ℕ} (hn : 0 < n)
    (u : U) (y : I → ℂ) (localLift : response (bank C s) h T u = y) :
    obstruction (response (bank C s) h T) D u = 0 ↔
      ∃ v, D v = 0 ∧ Realizes (bank C s) h T n v y ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i, (C i).eval (s i) (shift (h i) n (T v i) t) =
        some (bank C s i (shift (h i) n (T v i) t)) := by
  have a := bank_analytic C s h safe
  rw [matched_iff _ _ _ _ hh a hn u y ((realizes_iff _ _ _ hh a hn u y).mpr localLift)]
  refine ⟨fun ⟨v,d,r⟩ => ⟨v,d,r,?_⟩,fun ⟨v,d,r,_⟩ => ⟨v,d,r⟩⟩
  apply safe_near C s _ (fun i => shift_analytic (hh i) n (T v i))
  simpa [shift,zero_pow hn.ne'] using safe

/-- With a common baseline and diagonal policy there is literally one
input germ for the entire bank. -/
theorem shared (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0)
    (safe : ∀ i, (C i).safe (s i) (C i).output (h 0))
    {n : ℕ} (hn : 0 < n) (y : I → ℂ) :
    (∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ (∀ k < n, coeff g k = coeff h k) ∧
      ∀ i, coeff (bank C s i ∘ g) n - coeff (bank C s i ∘ h) n = y i) ↔
    ∃ a : ℂ, ∀ i, deriv (bank C s i) (h 0) * a = y i := by
  have hf := bank_analytic C s (fun _ => h) safe
  constructor
  · rintro ⟨g,hg,low,e⟩
    refine ⟨coeff g n - coeff h n,fun i => ?_⟩
    have u := triangular hg hh (hf i) hn low n le_rfl
    rw [ite_eq_left rfl,e] at u
    exact u.symm
  · rintro ⟨a,e⟩
    have low : ∀ j < n, coeff (shift h n a) j = coeff h j := fun j hj =>
      sub_eq_zero.mp ((shift_coeff hh n a j hj.le).trans (ite_eq_right hj.ne))
    refine ⟨_,shift_analytic hh n a,low,fun i => ?_⟩
    rw [triangular (shift_analytic hh n a) hh (hf i) hn low n le_rfl,
      shift_coeff hh n a n le_rfl,ite_eq_left rfl,ite_eq_left rfl]
    exact e i

end Incidence.EMLCircuit
