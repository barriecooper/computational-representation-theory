module

public import CRT.Algebraic.Observation.Stationary
public import CRT.Algebraic.Observation.EightSigns
public import CRT.Algebraic.Observation.SixQueries

/-!
# Exact prices for eight readings

The two normal equations give different signs of the count correction.
At positive curvature the signed exclusion can replace the odd branch.
-/

@[expose] public section
noncomputable section
namespace Incidence.ProductWitnessTangent.Experiment.IntegerRisk.Eight
open Capped

/-- Displacements at all steps include both product slots. -/
theorem physical {a l c b : ℂ} (ha : ‖a‖ ≤ A) (hl : ‖l‖ ≤ 4)
    (hc : ‖c‖ ≤ 2) (hb : ‖b‖ ≤ 1) (t : ℝ) (ht : |t| ≤ 1) :
    ‖a*t‖ ≤ 4 ∧ ‖l*t‖ ≤ 4 ∧ ‖pulse c b t‖ ≤ 4 ∧ ‖-pulse c b t‖ ≤ 4 :=
  Six.physical (ha.trans (by norm_num [A])) hl hc hb t ht

/-- Stationary data for two high readings. -/
def EvenMatch (v s z : ℝ) :=
  v ∈ Set.Icc (8673824701471/10000000000000:ℝ) (8673824701472/10000000000000) ∧
  s ∈ Set.Icc (1656068430/1000000000:ℝ) (1656068431/1000000000) ∧
  Stationary A 2 6 8 v s z (3/2*v)

/-- Stationary data for three high readings. -/
def OddMatch (v s z : ℝ) :=
  v ∈ Set.Icc (9225787572953/10000000000000:ℝ) (9225787572954/10000000000000) ∧
  s ∈ Set.Icc (1655993026/1000000000:ℝ) (1655993027/1000000000) ∧
  Stationary A 3 5 8 v s z (5/6*v)

/-- Certified paired bracket. -/
theorem evenRoot : ∃ v s z, EvenMatch v s z := by
  unfold EvenMatch
  apply isolate <;> norm_num [residual,denom,A]

/-- Certified odd bracket. -/
theorem oddRoot : ∃ v s z, OddMatch v s z := by
  unfold OddMatch
  apply isolate <;> norm_num [residual,denom,A]

private theorem bounds {v s z : ℝ} (a : 86/100 ≤ v) (b : v ≤ 93/100)
    (c : 165/100 ≤ s) (d : s ≤ 166/100) (e : z = s*v^2-A) :
    88/100 ≤ z ∧ z ≤ 113/100 := by
  have vp : 0 ≤ v := by linarith
  have sp : 0 ≤ s := by linarith
  have l : 165/100*(86/100:ℝ)^2 ≤ s*v^2 := by gcongr
  have u : s*v^2 ≤ 166/100*(93/100:ℝ)^2 := by gcongr
  unfold A at e
  constructor <;> linarith

private theorem branch {v s z q k m B r : ℝ} {Q : Fin 8 → Query}
    {D : (Fin 8 → ℂ) → ℂ} {i p j w : ℕ}
    (h : Stationary A k m 8 v s z q) (hs : splits Q (17/10) i p j w)
    (a : 86/100 ≤ v) (b : v ≤ 93/100) (c : 165/100 ≤ s) (d : s ≤ 166/100)
    (hq : 7/10 ≤ q) (hb : 0 ≤ B)
    (total : (i:ℝ)+j = k+m) (side : ((i:ℝ)-k)*(q^2-1) ≤ 0)
    (hd : Guarantees Q A 4 2 B 8 D r) : s ≤ r := by
  obtain ⟨zl,zu⟩ := bounds a b c d h.depth
  have vp : 0 ≤ v := by linarith
  have sp : 0 ≤ s := by linarith
  have zp : 0 ≤ z := by linarith
  have t : (7/10:ℝ)*(88/100) ≤ q*z := by gcongr
  have l : 165/100*(77/100:ℝ)^2 ≤ s*(17/10-v)^2 := by gcongr ; linarith
  have u : s*(17/10-v)^2 ≤ 166/100*(84/100:ℝ)^2 := by gcongr <;> linarith
  apply h.lower hs (by norm_num [A]) _ (by linarith) (by linarith) hb
    (by linarith) (by unfold A; linarith) (by linarith) (by linarith) (by linarith) total side hd
  rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*s*v)]
  nlinarith

/-- Every fixed list pays the odd price. At larger caps it pays the
paired price, with the same arbitrary-decoder quantifier. -/
theorem lower {v s z u t y B r : ℝ} (e : EvenMatch v s z) (o : OddMatch u t y)
    {Q : Fin 8 → Query} {D : (Fin 8 → ℂ) → ℂ}
    (hb : 0 ≤ B) (hd : Guarantees Q A 4 2 B 8 D r) :
    t ≤ r ∧ (742/1000000 ≤ B → s ≤ r) := by
  obtain ⟨i,p,j,w,hs,tot,hp,hw⟩ := patterns Q (17/10)
  rw [Fintype.card_fin] at tot
  have count : (i:ℝ)+j = 8 := by exact_mod_cast tot
  obtain ⟨⟨a,b⟩,⟨c,d⟩,h⟩ := e
  obtain ⟨⟨f,g⟩,⟨l,n⟩,m⟩ := o
  by_cases hi : i ≤ 2
  · have le : s ≤ r := by
      apply branch h hs (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) hb (by linarith) _ hd
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hi))
        (by nlinarith)
    exact ⟨by linarith,fun _ => le⟩
  have ii : 3 ≤ i := by omega
  constructor
  · apply branch m hs (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) hb (by linarith) _ hd
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast ii))
      (by nlinarith)
  · intro cap
    exact le_trans (by linarith) (exclude hs tot hp hw ii cap hd)

end Incidence.ProductWitnessTangent.Experiment.IntegerRisk.Eight
