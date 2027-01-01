module

public import CRT.Algebraic.Observation.FairTape
public import CRT.Algebraic.Observation.TiltDecision

/-!
# Stopped accounting on a capped tape

Condition on one independent tape to reuse the existing stopped innovation
calculation. Only the operational log, and never the padded length, gives
the expected cost of executing the random instructions.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity.Paid
open Finset

open Fair
variable {d n : ℕ} {I : Type}

/-- The old deterministic tree, after selecting all draw branches. -/
def tree : {d : ℕ} → Plan I Quote d → Tape d → Tree I
  | _, .stop a, _ => .leaf a
  | _, .ask i l r, u => .ask i (tree l u) (tree r u)
  | _, .draw l r, u => if u 0 then tree l (Fin.tail u) else tree r (Fin.tail u)

/-- Inject the frozen query log into the mixed-event alphabet. -/
def tag (p : I × Bool) : Option I × Bool := (some p.1,p.2)

/-- Conditioning keeps every state-dependent query, and gives the original
terminal code value on each state, before any averaging. -/
theorem path (P : Plan I Quote d) (u : Tape d) (x : I → Bool) :
    ((tree P u).logbook x).map tag = Plan.reads (P.log u x) ∧
    (tree P u).run x = (P.answer u x).value := by
  induction P with
  | stop => exact ⟨rfl,rfl⟩
  | ask i l r hl hr =>
    cases h : x i <;> simp [tree,Plan.log,Plan.answer,Plan.reads,h,Tree.run,Tree.logbook,tag,hl,hr]
  | draw l r hl hr =>
    cases h : u 0 <;> simp [tree,Plan.log,Plan.answer,Plan.reads,h,hl,hr]

/-- Embedding a fixed reader consumes no draws. -/
def loadTree : Tree I → Plan I Quote 0
  | .leaf q => .stop q
  | .ask i l r => .ask i (loadTree l) (loadTree r)

/-- Execute any family in the full operational model. -/
theorem realize (f : Tape d → Tree I) : ∃ P : Plan I Quote d, tree P = f := by
  refine ⟨Plan.select (loadTree ∘ f),?_⟩
  funext u
  have erase (P : Plan I Quote d) (w : Tape d) :
      tree (P.freeze w) (fun _ => false) = tree P w := by
    clear f u
    induction P with
    | stop => rfl
    | ask _ _ _ l r => simp only [Plan.freeze,tree,l,r]
    | draw _ _ l r => cases h : w 0 <;> simp [Plan.freeze,tree,h,l,r]
  rw [← erase,Plan.implement,Function.comp_apply]
  generalize f u = t
  induction t with
  | leaf => rfl
  | ask _ _ _ l r => simp only [loadTree,tree,l,r]

/-- Start is decided without any state access. -/
def active : Tree I → Bool
  | .leaf _ => false
  | .ask _ _ _ => true

/-- The parity application permits all addresses, including the error. -/
abbrev Reader (n : ℕ) := Tree (Option (Fin n))

variable (a : Tilt)

/-- The exact terminal coding deficit from the stopped posterior. -/
def deficit (t : Reader n) :=
  (a.dist n).risk ((t.process a).M t.depth) (t.run ∘ fine)

/-- Per-tape price and gain. The price includes the first read even on failure. -/
theorem one (hn : 2 ≤ n) (t : Reader n) :
    1 - loss a fine t + deficit a t = t.finish a ∧
    t.finish a ≤ (if active t then (1:ℝ) else 0) ∧
    (if active t then (1:ℝ) else 0) + (n-1:ℝ) * t.finish a ≤ expense a fine t := by
  refine ⟨by unfold deficit; linarith [t.accounting a (by omega)],?_⟩
  have base (s : State n) : (if active t then (1:ℕ) else 0) ≤ t.count (fine s) := by
    cases t <;> simp [active,Tree.count,Tree.logbook]
  have hit (s : State n) (h : t.complete t.depth s) : active t = true := by
    have b := (t.necessary _ _ h).1
    cases t <;> simp [active,Tree.count,Tree.logbook] at b ⊢
    omega
  let z : ℝ := if active t then 1 else 0
  have e : z = ∑ s, (a.dist n).mass s * z := by rw [← sum_mul,(a.dist n).total,one_mul]
  change t.finish a ≤ z ∧ z + _ ≤ _
  rw [e]
  unfold Tree.finish expense Law.avg
  rw [mul_sum,← sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro s _
    dsimp only
    rw [t.indicator]
    apply mul_le_mul_of_nonneg_left _ ((a.dist n).pos s).le
    split
    · next h => simp [z,hit s h]
    · unfold z; split <;> norm_num
  · apply sum_le_sum
    intro s _
    dsimp only
    rw [t.indicator,mul_left_comm ((n:ℝ)-1),← mul_add]
    apply mul_le_mul_of_nonneg_left _ ((a.dist n).pos s).le
    split
    · next h =>
      rw [show z = 1 by simp [z,hit s h],mul_one,add_sub_cancel]
      exact_mod_cast (t.necessary _ _ h).1
    · rw [mul_zero,add_zero]
      have b := base s
      unfold z
      split <;> rename_i h <;> simp [h] at b ⊢
      exact_mod_cast b

/-- Sum over tapes before normalising by their common count. -/
def cost (o : State n → I → Bool) (f : Tape d → Tree I) :=
  ∑ u, expense a o (f u)

/-- Additive gain numerator. Divide by the tape count for actual gain. -/
def reward (o : State n → I → Bool) (f : Tape d → Tree I) :=
  ∑ u, (1 - loss a o (f u))

/-- Tapes starting any paid query. -/
def starts (f : Tape d → Tree I) := univ.filter fun u => active (f u)

/-- The mixed stopped identity includes the exact coding deficit. -/
theorem stopped (hn : 2 ≤ n) (f : Tape d → Reader n) :
    reward a fine f + ∑ u, deficit a (f u) = ∑ u, (f u).finish a := by
  unfold reward
  rw [← sum_add_distrib]
  exact sum_congr rfl fun u _ => (one a hn (f u)).1

/-- The two constraints on completions, before dividing by the number of tapes. -/
theorem band (hn : 2 ≤ n) (f : Tape d → Reader n) :
    reward a fine f ≤ ∑ u, (f u).finish a ∧
    (∑ u, (f u).finish a) ≤ (starts f).card ∧
    ((starts f).card : ℝ) + (n-1:ℝ) * (∑ u, (f u).finish a) ≤ cost a fine f := by
  have z : 0 ≤ ∑ u, deficit a (f u) :=
    sum_nonneg fun _ _ => (a.dist n).nonneg _ _
  have k : ((starts f).card : ℝ) =
      ∑ u, (if active (f u) then (1:ℝ) else 0) := by simp [starts]
  rw [k,mul_sum,← sum_add_distrib]
  exact ⟨by linarith [stopped a hn f],sum_le_sum fun u _ => (one a hn (f u)).2.1,
    sum_le_sum fun u _ => (one a hn (f u)).2.2⟩

/-- A completion mechanism alone forces equality in all three inequalities.
Here g,p,s,c are gain, success, start and expense in common units of mass m. -/
theorem rigid {N m g p s c : ℝ} (hn : 2 ≤ N) (gp : g ≤ p) (ps : p ≤ s)
    (pay : s + (N-1)*p ≤ c) (budget : c ≤ m) (matchFree : m ≤ N*g) :
    g = p ∧ p = s ∧ N*s = m ∧ c = m := by
  have h := mul_le_mul_of_nonneg_left gp (show 0 ≤ N-1 by linarith)
  have e : g = p := by linarith
  exact ⟨e,by linarith,by rw [← show p = s by linarith]; linarith,by linarith⟩

/-- A uniform strict gap, including a bound on the supremum. Divide the
numerator by n(n-1) times the number of tapes to read it in gain units. -/
theorem gap (hn : 2 ≤ n) (f : Tape d → Reader n) (budget : cost a fine f ≤ 2^d)
    (miss : ¬ n ∣ 2^d) :
    1 ≤ ((n:ℝ)-1) * (2^d - n * reward a fine f) := by
  obtain ⟨g,p,c⟩ := band a hn f
  have N : (2:ℝ) ≤ n := by exact_mod_cast hn
  have M : (0:ℝ) ≤ n := by positivity
  have ne : n * (starts f).card ≠ 2^d := fun e => miss ⟨_,e.symm⟩
  rcases lt_or_gt_of_ne ne with h | h
  · have h' : (n:ℝ) * (starts f).card + 1 ≤ 2^d := by exact_mod_cast h
    have low : 1 ≤ (2:ℝ)^d - n * reward a fine f := by
      linarith [mul_le_mul_of_nonneg_left (g.trans p) M]
    exact one_le_mul_of_one_le_of_one_le (by linarith) low
  · have h' : (2:ℝ)^d + 1 ≤ n * (starts f).card := by exact_mod_cast h
    have q := mul_le_mul_of_nonneg_left g (show 0 ≤ (n:ℝ)-1 by linarith)
    have v : ((starts f).card : ℝ) + (n-1:ℝ)*reward a fine f ≤ 2^d := by linarith
    linarith [mul_le_mul_of_nonneg_left v M]

end Incidence.Transcript.Parity.Paid
