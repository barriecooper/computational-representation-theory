module

public import CRT.Algebraic.Observation.DrawPrice

/-!
# A lazy one-sixth purchase

The live remainder evolves as 1,2,4,2,4,… . At every comparison
only one outcome continues. Truncation emits zero on that live prefix.
The controller uses no random primitive except the recorded coin steps.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity.Paid
open Finset

open Fair
variable {d n : ℕ} {I : Type}

open Filter Topology

/-- Embed a deterministic reader without spending any remaining bits. -/
def fixed (d : ℕ) : Tree I → Plan I Quote d
  | .leaf q => .stop q
  | .ask i l r => .ask i (fixed d l) (fixed d r)

private theorem pureTree (t : Tree I) (u : Tape d) : tree (fixed d t) u = t := by
  induction t with
  | leaf => rfl
  | ask _ _ _ l r => simp only [fixed,tree,l,r]

private theorem free (a : Tilt) (o : State n → I → Bool) (t : Tree I) :
    draws a o (fixed d t) = 0 := by
  have h (u : Tape d) (x : I → Bool) :
      (((fixed d t).log u x).map fun e => if e.1.isSome then (0:ℝ) else 1).sum = 0 := by
    induction t with
    | leaf => rfl
    | ask i l r L R =>
      cases e : x i <;> simp [fixed,Plan.log,e,L,R]
  simp [draws,Plan.bill,Plan.sample,h,Law.avg,mean]

/-- Cut off the comparison after d bits. Scan on strict success only.
A false bit is the lower half of the current interval. -/
def lazyScan (t : Tree I) : (d : ℕ) → ℕ → Plan I Quote d
  | 0, _ => .stop .zero
  | d+1, r => if 6 ≤ 2*r then .draw (lazyScan t d (2*r-6)) (fixed d t)
      else .draw (fixed d (.leaf .zero)) (lazyScan t d (2*r))

/-- Acceptance probability computed from the live branch. -/
def rate : ℕ → ℕ → ℝ
  | 0, _ => 0
  | d+1, r => if 6 ≤ 2*r then (rate d (2*r-6)+1)/2 else rate d (2*r)/2

/-- Every statistic vanishing on the zero emission scales by the same probability. -/
theorem scaled (t : Tree I) (f : Tree I → ℝ) (z : f (.leaf .zero) = 0) (d r : ℕ) :
    mean (fun u => f (tree (lazyScan t d r) u)) = rate d r * f t := by
  induction d generalizing r with
  | zero => simp only [lazyScan,tree,z,flat,rate,zero_mul]
  | succ d ih =>
    rw [fork,lazyScan,rate]
    split <;> simp only [tree,pushBit,Fin.cons_zero,Fin.tail_cons,ite_true,
      Bool.false_eq_true,ite_false,pureTree,z,flat,ih] <;> ring

/-- Exact expected draw price of each truncation, including abandoned prefixes. -/
theorem truncation (a : Tilt) (o : State n → I → Bool) (t : Tree I) (d r : ℕ) :
    draws a o (lazyScan t d r) = 2 - 2*(1/2:ℝ)^d := by
  induction d generalizing r with
  | zero => simpa [fixed,lazyScan] using (free (d := 0) a o (.leaf .zero))
  | succ d ih =>
    rw [lazyScan]
    split <;> rw [toss,free,ih,pow_succ] <;> ring

/-- Finite guaranteed error in success probability. -/
theorem error (d r : ℕ) (h : r < 6) :
    (r:ℝ)/6 - (1/2)^d ≤ rate d r ∧ rate d r ≤ (r:ℝ)/6 := by
  induction d generalizing r with
  | zero =>
    have : (r:ℝ) < 6 := by exact_mod_cast h
    rw [rate,pow_zero]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) r]
  | succ d ih =>
    rw [rate,pow_succ]
    split
    · next e =>
      have u := ih (2*r-6) (by omega)
      rw [Nat.cast_sub e,Nat.cast_mul] at u
      push_cast at u
      constructor <;> linarith
    · have u := ih (2*r) (by omega)
      push_cast at u
      constructor <;> linarith

/-- Limit certificates for the actual finite programs. The probability of a
still unresolved comparison is exactly the geometric tail in the guide. -/
theorem limits (a : Tilt) :
    ∃ t : Reader 6,
      Tendsto (fun d => benefit a (lazyScan t d 1)) atTop (𝓝 (1/6)) ∧
      Tendsto (fun d => spend a (lazyScan t d 1)) atTop (𝓝 1) ∧
      Tendsto (fun d => draws a fine (lazyScan t d 1)) atTop (𝓝 2) := by
  obtain ⟨t,c,g⟩ := gate a (n := 6) 0 (by decide)
  norm_num at c g
  have pay := t.gainBound a (by decide)
  rw [g] at pay
  norm_num at pay
  have e : expense a fine t = 6 := by linarith
  have z : Tendsto (fun d : ℕ => (1/2:ℝ)^d) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have q : Tendsto (fun d => rate d 1) atTop (𝓝 (1/6)) := by
    have low := (tendsto_const_nhds (x := (1:ℝ)/6) (f := atTop)).sub z
    rw [sub_zero] at low
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
      (fun d => by simpa using (error d 1 (by decide)).1)
      (fun d => by simpa using (error d 1 (by decide)).2)
  refine ⟨t,?_,?_,?_⟩
  · have h (d : ℕ) : benefit a (lazyScan t d 1) = rate d 1 := by
      have w : loss a (@fine 6) (.leaf .zero) = 1 := a.blind 6
      have eq := scaled t (fun u => 1 - loss a fine u) (by simp [w]) d 1
      simp only [g,sub_zero,mul_one] at eq
      exact eq
    simp_rw [h]
    exact q
  · have h (d : ℕ) : spend a (lazyScan t d 1) = rate d 1 * 6 := by
      have eq := scaled t (expense a fine)
        (by simp [expense,Law.avg,Tree.count,Tree.logbook]) d 1
      rw [e] at eq
      exact eq
    simp_rw [h]
    simpa using q.mul_const 6
  · simp_rw [truncation]
    simpa using (tendsto_const_nhds (x := (2:ℝ)) (f := atTop)).sub (z.const_mul 2)

/-- With the one-read cap retained independently, every positive price per draw
gives the same sharp allowance formula. Even arbitrary convergent finite plans
cannot do better than the compatible lazy controller. -/
theorem allowance (a : Tilt) (fee : ℝ) (pos : 0 < fee) :
    IsLeast {v : ℝ | ∃ (P : ∀ d, Plan (Option (Fin 6)) Quote d) (c b : ℝ),
      Tendsto (fun d => benefit a (P d)) atTop (𝓝 (1/6)) ∧
      Tendsto (fun d => spend a (P d)) atTop (𝓝 c) ∧
      Tendsto (fun d => draws a fine (P d)) atTop (𝓝 b) ∧
      c ≤ 1 ∧ 4 + c + fee*b ≤ v} (5 + 2*fee) := by
  obtain ⟨t,g,c,b⟩ := limits a
  refine ⟨⟨fun d => lazyScan t d 1,1,2,g,c,b,le_rfl,by linarith⟩,?_⟩
  rintro v ⟨P,x,y,h,k,q,r,j⟩
  obtain ⟨e,_,w⟩ := necessity a P h k q r
  linarith [mul_le_mul_of_nonneg_left w pos.le]

end Incidence.Transcript.Parity.Paid
