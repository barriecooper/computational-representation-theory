module

public import CRT.Algebraic.Deformation.Lifting.RadiusChoice

/-!
# Inclusive accuracy and slot budgets
The height constraint refers to the separated program. The obstruction
allows even arbitrary functions of that program's sample vector.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open ProductWitnessTangent ProjectiveProductPrograms
variable {n M : ℕ} {H δ L x c : ℝ} {E : (Fin n → ℂ) → Prop}

/-- The height floor exists and exactly detects feasibility. -/
theorem floorExists (hn : 2 ≤ n) (hm : 1 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ n*(M:ℝ)^3*c^(n-1) = 1 ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 → (slotHeight (scheme n M r).program ≤ M ↔ c ≤ r) := by
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have mp : 1 ≤ (M:ℝ) := by exact_mod_cast hm
  have p : 1 ≤ (n:ℝ)*M^3 := one_le_mul_of_one_le_of_one_le np (one_le_pow₀ mp)
  have q := zero_lt_one.trans_le p
  obtain ⟨u,m,e⟩ := rootExists (show 0 < n-1 by omega) (one_div_pos.mpr q).le
  have eq : (n:ℝ)*M^3*u^(n-1) = 1 := by rw [e,mul_div_cancel₀ _ q.ne']
  have test (r : ℝ) (hr : 0 < r) : 1 ≤ n*(M:ℝ)^3*r^(n-1) ↔ u ≤ r := by
    rw [← eq,mul_le_mul_iff_right₀ q]
    exact ⟨fun s => le_of_not_gt fun t =>
      (pow_lt_pow_left₀ t hr.le (show n-1 ≠ 0 by omega)).not_ge s,
      fun s => pow_le_pow_left₀ m s _⟩
  refine ⟨u,m.lt_of_ne ?_,(test 1 one_pos).mp (by simpa using p),eq,
    fun r hr hu => (slots hn hm hr hu).trans (test r hr)⟩
  rintro rfl
  simp [zero_pow (show n-1 ≠ 0 by omega)] at eq

/-- A feasible design attaining the exact decision threshold, uniquely for positive data. -/
theorem design (hn : 2 ≤ n) (hm : 1 ≤ M) (hp : 0 < H) (hd : 0 < δ)
    (noise : Noise E δ) :
    ∃ a b c : ℝ, 0 ≤ a ∧ turn n H δ a = 0 ∧ b ∈ Set.Ioo (0:ℝ) 1 ∧
      balance n H δ b = 0 ∧ 0 < c ∧ n*(M:ℝ)^3*c^(n-1) = 1 ∧
      let y := choice a b c
      0 < y ∧ y ≤ 1 ∧ slotHeight (scheme n M y).program ≤ M ∧
      ∀ L : ℝ, (∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ slotHeight (scheme n M r).program ≤ M ∧
        Possible (grid r) H E L) ↔ envelope n H δ y ≤ L := by
  obtain ⟨a,ha,ea⟩ := turning hn hp hd.le
  obtain ⟨b,hb,eb⟩ := crossing hn hp hd
  obtain ⟨c,hc,cu,ec,test⟩ := floorExists hn hm
  let y := choice a b c
  have cy : c ≤ y := le_max_left _ _
  have hy := hc.trans_le cy
  have yu : y ≤ 1 := max_le cu (min_le_left _ _)
  have sy := (test y hy yu).mpr cy
  refine ⟨a,b,c,ha,ea,hb,eb,hc,ec,hy,yu,sy,fun L => ⟨?_,fun l =>
    ⟨y,hy,yu,sy,(minimax hn hy yu hd.le hp.le noise).mpr l⟩⟩⟩
  rintro ⟨r,hr,ru,s,t⟩
  have w := (minimax hn hr ru hd.le hp.le noise).mp t
  by_cases h : r = y
  · rw [h] at w;exact w
  exact (strictChoice hn hp hd ha ea hb.1 eb hc ((test r hr ru).mp s) ru h).le.trans w

/-- With exact samples the only term is wrap. -/
theorem exactLoss (n : ℕ) (hp : 0 ≤ H) (hx : 0 < x) :
    envelope n H 0 x = H*x^n := by simp [envelope,max_eq_left (show 0 ≤ H*x^n by positivity)]

/-- With no tail the final coordinate controls all radii. -/
theorem noTail (hn : 2 ≤ n) (hd : 0 ≤ δ) (hx : 0 < x) (xu : x ≤ 1) :
    envelope n 0 δ x = δ/x^(n-1) := by
  rw [envelope,zero_mul,zero_add,max_eq_right]
  exact div_le_div_of_nonneg_left hd (by positivity)
    (pow_le_pow_of_le_one hx.le xu (by omega))

end Incidence.BilinearTensor.Noisy
