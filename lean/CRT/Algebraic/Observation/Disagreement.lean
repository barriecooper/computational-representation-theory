module

public import CRT.Algebraic.Observation.SensorRecoding

/-! # Choosing a law by penalizing disagreement

The same observation maps are used at every positive tilt. A single
edge of conductance one quarter distinguishes the two noise levels.
Pairing the levels computes the posterior before any output coding.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity
open Finset

/-- Relative weight of a disagreement, including counting at one. -/
structure Tilt where
  /-- Boltzmann factor for a unit of energy. -/
  q : ℝ
  /-- Every state remains possible. -/
  pos : 0 < q
  /-- Disagreement is never rewarded. -/
  cap : q ≤ 1

namespace Tilt
variable (a : Tilt) {n : ℕ}

/-- Mean error sign. -/
def rho := (1 - a.q) / (1 + a.q)

/-- The chosen tilt has nonnegative correlation. -/
theorem range_rho : 0 ≤ a.rho ∧ a.rho ≤ 1 := by
  have p := a.pos
  exact ⟨div_nonneg (sub_nonneg.mpr a.cap) (by positivity),
    (div_le_iff₀ (by positivity : 0 < 1 + a.q)).mpr (by linarith)⟩

/-- The squared edge difference measures precisely disagreement. -/
theorem energy (s : State n) :
    (target s - sign (coarse s))^2 / 4 = if s.2 then 1 else 0 := by
  rw [signal]
  cases h : s.2 <;> norm_num [sign]
  nlinarith [unit s]

/-- Counting reweighted by q to the disagreement energy. Summing
over the noise coordinate gives the same mass for every vector. -/
def dist (n : ℕ) : Law (State n) where
  mass s := (if s.2 then a.q else 1) / ((1+a.q) * (Fintype.card (Fin n → Bool) : ℝ))
  pos s := by
    have p := a.pos
    have h : 0 < (Fintype.card (Fin n → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
    split <;> positivity
  total := by
    have p := a.pos
    have h : 0 < (Fintype.card (Fin n → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,sum_const,
      card_univ,nsmul_eq_mul]
    field_simp
    ring

/-- At unit tilt every state has equal probability. -/
theorem counting (s : State n) :
    (dist ⟨1,by norm_num,le_rfl⟩ n).mass s = 1 / Fintype.card (State n) := by
  simp [dist,State,Fintype.card_prod]
  ring

/-- At one third recover the original sensor law pointwise. -/
theorem third (s : State n) :
    (dist ⟨1/3,by norm_num,by norm_num⟩ n).mass s = (law n).mass s := by
  simp only [dist,law]
  cases s.2 <;> norm_num <;> ring

/-- The noise bias follows directly from the independent factor. -/
theorem bias (n : ℕ) :
    ∑ s, (a.dist n).mass s * sign s.2 = a.rho := by
  have p := a.pos
  have h : 0 < (Fintype.card (Fin n → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type]
  simp only [dist,sign,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,sum_const,
    card_univ,nsmul_eq_mul,rho]
  field_simp
  ring

/-- Unquantized posterior after seeing the supplied bit. -/
def estimate (s : State n) := a.rho * sign (coarse s)

/-- Opposite target signs with identical readings have relative masses
one and q. Cancel their weighted residuals on every coarse cell. -/
theorem projection (hn : 0 < n) : (a.dist n).Projection coarse target a.estimate := by
  refine ⟨fun _ _ e => congrArg (fun b => a.rho * sign b) e,?_⟩
  intro v hv
  change Determines coarse v at hv
  let i : Fin n := ⟨0,hn⟩
  apply cancel i true
  intro s
  have same : coarse (flip i true s) = coarse s := by
    unfold coarse
    rw [opposite,show sign (flip i true s).2 = -sign s.2 by
      simp only [flip,ite_true]; cases s.2 <;> norm_num [sign],neg_mul_neg]
  simp only [Pi.sub_apply,estimate,same,hv _ _ same,signal,opposite]
  simp only [dist,flip,rho]
  have p := a.pos
  have h : 0 < (Fintype.card (Fin n → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  cases s.2 <;> norm_num [sign] <;> field_simp <;> ring

/-- The free zero action always has unit loss. -/
theorem blind (n : ℕ) : (a.dist n).risk target 0 = 1 := by
  simp only [Law.risk,Pi.zero_apply,sub_zero,unit,mul_one,(a.dist n).total]

/-- The irreducible loss before the representation charge. -/
theorem residual (hn : 0 < n) :
    (a.dist n).risk target a.estimate = 1 - a.rho^2 := by
  have t := (a.projection hn).split ((visible coarse).zero_mem)
  have e : (a.dist n).risk a.estimate 0 = a.rho^2 := by
    simp only [Law.risk,Pi.zero_apply,sub_zero,estimate,mul_pow,sign_sq,mul_one,← sum_mul,
      (a.dist n).total,one_mul]
  rw [a.blind,e] at t
  linarith

end Tilt
end Incidence.Transcript.Parity
