module

public import CRT.Algebraic.Observation.BoundedStep

/-!
# Certificates for integer sampling on the mixed path

Use horizon one and no cubic. The noise budget is given **squared**.
A row identity and a hidden polynomial give opposite sides of a risk
interval. The lower certificate can depend on a count in the fixed design.
-/

@[expose] public section
noncomputable section
namespace Incidence.ProductWitnessTangent.Experiment.IntegerRisk
open Capped MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
variable {I : Type} [Fintype I]

/-- The affine readout and the compensated product, with baseline removed. -/
def signal (q : Query) (a l c b : ℂ) :=
  (q.t : ℂ) * (a + l*q.y) + raw q c b

/-- Realization holds simultaneously on the entire query domain. -/
theorem common (a l c b : ℂ) :
    ∃ f : PolynomialFamily 2 2 (Fin 2), f.BasedAt (binaryWitness true) ∧
      ∀ q : Query, read f q.t q.y = signal q a l c b := by
  obtain ⟨f,h,e⟩ := mixed a l c b 0
  exact ⟨f,h,fun q => by simp [e,signal,raw,pulse]⟩

/-- Separate coefficient discs and one raw noise vector. -/
def Guarantees (q : I → Query) (A L S B N : ℝ) (D : (I → ℂ) → ℂ) (r : ℝ) :=
  ∀ a l c b : ℂ, ‖a‖ ≤ A → ‖l‖ ≤ L → ‖c‖ ≤ S → ‖b‖ ≤ B →
    ∀ z : I → ℂ, ∑ i, ‖z i‖^2 ≤ N →
      ‖D (fun i => signal (q i) a l c b + z i) - c‖ ≤ r

/-- Hide one common raw signal by opposite noise vectors. -/
theorem hiddenRaw {q : I → Query} {A L S B N r a l c b : ℝ} {D : (I → ℂ) → ℂ}
    (ha : |a| ≤ A) (hl : |l| ≤ L) (hc : |c| ≤ S) (hb : |b| ≤ B)
    (h : ∑ i, ‖signal (q i) a l c b‖^2 ≤ N)
    (hd : Guarantees q A L S B N D r) : c ≤ r := by
  let z (i : I) := signal (q i) a l c b
  have hz : ∑ i, ‖z i‖^2 ≤ N := h
  have p := hd a l c b (by simpa) (by simpa) (by simpa) (by simpa)
    (fun i => -z i) (by simpa)
  have m := hd (-a) (-l) (-c) (-b) (by simpa) (by simpa) (by simpa) (by simpa) z hz
  have eq (i : I) : signal (q i) (-a) (-l) (-c) (-b) = -z i := by
    simp [z,signal,raw,pulse]; ring
  simp only [eq,neg_add_cancel] at m
  simp only [z,add_neg_cancel] at p
  have t := norm_sub_le (D (fun _ => 0) - -(c:ℂ)) (D (fun _ => 0) - (c:ℂ))
  rw [show D (fun _ => 0) - -(c:ℂ) - (D (fun _ => 0) - (c:ℂ)) = 2*(c:ℂ) by ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖ = 2 by simp] at t
  linarith [le_abs_self c]

/-- A polynomial hidden at maximal magnitude gives a lower bound even at
smaller steps of arbitrary signs. The decoder need not be linear. -/
theorem hidden {q : I → Query} {A L S B N r a l c : ℝ} {D : (I → ℂ) → ℂ}
    (ha : |a| ≤ A) (hl : |l| ≤ L) (hc : |c| ≤ S) (hb : 0 ≤ B)
    (h : ∑ i, (a + l*(q i).y + c*(q i).y^2)^2 ≤ N)
    (hd : Guarantees q A L S B N D r) : c ≤ r := by
  let z (i : I) := signal (q i) a l c 0
  have hz : ∑ i, ‖z i‖^2 ≤ N := by
    apply le_trans _ h
    apply Finset.sum_le_sum
    intro i _
    rw [show z i = (((q i).t * (a + l*(q i).y + c*(q i).y^2) : ℝ) : ℂ) by
      simp [z,signal,raw,pulse]; ring, Complex.norm_real,Real.norm_eq_abs,
      sq_abs,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (q i).step 2)
  exact hiddenRaw ha hl hc (b := 0) (by simpa) hz hd

/-- A row with only intercept bias left. The squared price test avoids
square roots and charges each duplicate separately. -/
theorem row {q : I → Query} {A L S B N d R : ℝ} {D : (I → ℂ) → ℂ}
    (w : I → ℝ) (hr : 0 ≤ R)
    (id : ∀ (a l c b : ℂ) (z : I → ℂ),
      D (fun i => signal (q i) a l c b + z i) - c =
        d*a + ∑ i, (w i : ℂ)*z i)
    (cost : (∑ i, |w i|^2)*N ≤ R^2) :
    Guarantees q A L S B N D (|d| *A + R) := by
  intro a l c b ha _ _ _ z hz
  rw [id]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have e := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |w i|) (fun i => ‖z i‖)
  exact le_of_sq_le_sq (e.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans cost)) hr

/-- Split an arbitrary list into two classes. Pointwise squared envelopes
turn a count inequality into a joint noise certificate. -/
theorem countBound (p : I → Prop) [DecidablePred p] (f : I → ℝ) (U V N : ℝ)
    (high : ∀ i, p i → f i ^ 2 ≤ U)
    (low : ∀ i, ¬p i → f i ^ 2 ≤ V)
    (cost : (∑ i, if p i then (1 : ℕ) else 0 : ℕ) * (U-V) + Fintype.card I * V ≤ N) :
    ∑ i, f i ^ 2 ≤ N := by
  calc
    _ ≤ ∑ i, (((if p i then 1 else 0 : ℕ) : ℝ) * (U-V) + V) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : p i
      · simpa [h] using high i h
      · simpa [h] using low i h
    _ ≤ N := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      simpa only [Nat.cast_sum] using cost

end Incidence.ProductWitnessTangent.Experiment.IntegerRisk
