module

public import CRT.Algebraic.Observation.EightPrices

/-!
# Buying eight readings

Use the less expensive odd row for known zero curvature. The paired row
is globally optimal above a sufficient cap. Both prices include bias.
-/

@[expose] public section
noncomputable section
namespace Incidence.ProductWitnessTangent.Experiment.IntegerRisk.Eight
open Capped

variable {v s z : ℝ}

/-- Buy a pair at 2 and three pairs at v. -/
def paired (h : EvenMatch v s z) : Fin 8 → Query :=
  let u : Query := ⟨1,v,by norm_num,by norm_num,by linarith [h.1.1],by linarith [h.1.2]⟩
  let w : Query := ⟨-1,v,by norm_num,by norm_num,by linarith [h.1.1],by linarith [h.1.2]⟩
  ![plus,minus,u,w,u,w,u,w]

/-- Signed contrast of the two paired means. -/
def balanced (v : ℝ) (x : Fin 8 → ℂ) :=
  (3/2*v*(x 0-x 1)-(x 2-x 3+x 4-x 5+x 6-x 7)) / ((6*v*(2-v):ℝ):ℂ)

/-- Three and five, with sign sums one and three. -/
def odd (h : OddMatch v s z) : Fin 8 → Query :=
  let u : Query := ⟨1,v,by norm_num,by norm_num,by linarith [h.1.1],by linarith [h.1.2]⟩
  let w : Query := ⟨-1,v,by norm_num,by norm_num,by linarith [h.1.1],by linarith [h.1.2]⟩
  ![plus,minus,plus,u,w,u,u,u]

/-- Odd contrast, retaining a small response to curvature. -/
def contrast (v : ℝ) (x : Fin 8 → ℂ) :=
  (5/6*v*(x 0-x 1+x 2)-(x 3-x 4+x 5+x 6+x 7)) / ((5*v*(2-v):ℝ):ℂ)

/-- Achievable price for the paired purchase at any curvature cap. -/
theorem pairedUpper (h : EvenMatch v s z) (B : ℝ) :
    Guarantees (paired h) A 4 2 B 8 (balanced v) s := by
  let d := 6*v*(2-v)
  let q := 3/2*v
  let w : Fin 8 → ℝ := ![q/d,-q/d,-1/d,1/d,-1/d,1/d,-1/d,1/d]
  obtain ⟨a,b⟩ := h.1
  have vp : 0 < v := by linarith
  have lt : v < 2 := by linarith
  have dp : 0 < d := by unfold d; exact mul_pos (by positivity) (by linarith)
  have zp : 0 ≤ z := by
    have l : (1:ℝ)*(8/10)^2 ≤ s*v^2 := by gcongr <;> linarith [h.2.1.1]
    rw [h.2.2.depth]
    unfold A
    linarith
  suffices Guarantees (paired h) A 4 2 B 8 (balanced v) (s + |(0:ℝ)| * B) by simpa
  apply h.2.2.upper (d := d) w rfl dp (by norm_num) (by norm_num) zp (by linarith)
  · intro a l c b u
    have dn : (d : ℂ) ≠ 0 := by exact_mod_cast dp.ne'
    simp [Fin.sum_univ_succ,paired,signal,raw,pulse,plus,minus,balanced,w,q,
      ← show d = 6*v*(2-v) from rfl]
    field_simp
    unfold d
    push_cast
    ring
  · simp [Fin.sum_univ_succ,w,q,div_pow]
    ring

/-- Achievable price for the odd purchase at any curvature cap. -/
theorem oddUpper (h : OddMatch v s z) (B : ℝ) :
    Guarantees (odd h) A 4 2 B 8 (contrast v) (s + |(4*(5/6*v)-3*v^2)/(5*v*(2-v))| * B) := by
  let d := 5*v*(2-v)
  let q := 5/6*v
  let w : Fin 8 → ℝ := ![q/d,-q/d,q/d,-1/d,1/d,-1/d,-1/d,-1/d]
  obtain ⟨a,b⟩ := h.1
  have vp : 0 < v := by linarith
  have lt : v < 2 := by linarith
  have dp : 0 < d := by unfold d; exact mul_pos (by positivity) (by linarith)
  have zp : 0 ≤ z := by
    have l : (1:ℝ)*(8/10)^2 ≤ s*v^2 := by gcongr <;> linarith [h.2.1.1]
    rw [h.2.2.depth]
    unfold A
    linarith

  apply h.2.2.upper (d := d) w rfl dp (by norm_num) (by norm_num) zp (by linarith)
  · intro a l c b u
    have dn : (d : ℂ) ≠ 0 := by exact_mod_cast dp.ne'
    simp [Fin.sum_univ_succ,odd,signal,raw,pulse,plus,minus,contrast,w,q,
      ← show d = 5*v*(2-v) from rfl]
    field_simp
    unfold d
    push_cast
    ring
  · simp [Fin.sum_univ_succ,w,q,div_pow]
    ring


/-- Achievable risks over all lists and decoders at the given cap. -/
def risks (B : ℝ) : Set ℝ :=
  {r | ∃ Q : Fin 8 → Query, ∃ D, Guarantees Q A 4 2 B 8 D r}

/-- The odd row remains strictly cheaper than pairing on a positive interval. -/
theorem smallCap {u t y B : ℝ} (e : EvenMatch v s z) (o : OddMatch u t y)
    (hb : 0 ≤ B) (cap : B ≤ 718/1000000) :
    ∃ r < s, Guarantees (odd o) A 4 2 B 8 (contrast u) r := by
  refine ⟨_,?_,oddUpper o B⟩
  obtain ⟨a,b⟩ := o.1
  have dp : 0 < 5*u*(2-u) := mul_pos (by linarith) (by linarith)
  have le : |(4*(5/6*u)-3*u^2)/(5*u*(2-u))| ≤ 105/1000 := by
    rw [abs_div,abs_of_pos dp,div_le_iff₀ dp,abs_le]
    constructor <;> nlinarith
  linarith [mul_le_mul_of_nonneg_right le hb,o.2.1.2,e.2.1.1]

/-- Exact minimax comparison, including a rational enclosure of the cost
of unknown curvature. Both purchases are exhibited by the upper lemmas. -/
theorem comparison :
    ∃ v s z u t y, EvenMatch v s z ∧ OddMatch u t y ∧
      IsLeast (risks 0) t ∧ (∀ B, 742/1000000 ≤ B → IsLeast (risks B) s) ∧
      s-t ∈ Set.Icc (75403/1000000000:ℝ) (75405/1000000000) := by
  obtain ⟨v,s,z,e⟩ := evenRoot
  obtain ⟨u,t,y,o⟩ := oddRoot
  refine ⟨v,s,z,u,t,y,e,o,⟨⟨odd o,contrast u,by simpa using oddUpper o 0⟩,?_⟩,?_,?_⟩
  · rintro r ⟨Q,D,hd⟩
    exact (lower e o le_rfl hd).1
  · intro B cap
    refine ⟨⟨paired e,balanced v,pairedUpper e B⟩,?_⟩
    rintro r ⟨Q,D,hd⟩
    exact (lower e o (by linarith) hd).2 cap
  · constructor <;> linarith [e.2.1.1,e.2.1.2,o.2.1.1,o.2.1.2]

end Incidence.ProductWitnessTangent.Experiment.IntegerRisk.Eight
