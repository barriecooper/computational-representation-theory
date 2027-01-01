module

public import CRT.Algebraic.Observation.ReadHistory

/-!
# Fair bits on a stopped history

The controller sees only the selected answer or next unused bit. A tape
is an implementation of the independent probability space. Its full length
is not billed. Use `sample` for any statistic of the actual trace and
`implement` for the converse with all bits read up front.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Fair
open Finset

/-- The padded independent seed. -/
abbrev Tape (d : ℕ) := Fin d → Bool

variable {d : ℕ} {I A S : Type}

/-- Number of equally likely atoms before seeing the state. -/
theorem size (d : ℕ) : Fintype.card (Tape d) = 2^d := by
  simp [Tape]

/-- The uniform average of a tape statistic. -/
def mean (f : Tape d → ℝ) := (∑ u, f u) / 2^d

/-- A constant statistic is unaffected by the cap. -/
theorem flat (x : ℝ) : mean (fun _ : Tape d => x) = x := by
  simp [mean]

/-- Prepend a bit to the remaining tape. -/
def pushBit (b : Bool) (u : Tape d) : Tape (d+1) := Fin.cons b u

/-- Freshness, including independence of the uninspected suffix. -/
theorem fork (f : Tape (d+1) → ℝ) :
    mean f = (mean (fun u : Tape d => f (pushBit true u)) +
      mean (fun u : Tape d => f (pushBit false u))) / 2 := by
  unfold mean
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type,Fintype.sum_bool,pow_succ]
  rw [← add_div,div_div]
  rfl

/-- A finite adaptive controller. Only a draw spends a unit of the hard bit cap. -/
inductive Plan (I A : Type) : ℕ → Type
  /-- Emit an allowed answer. -/
  | stop {d : ℕ} (a : A) : Plan I A d
  /-- Pay for the address, then branch on its actual value. -/
  | ask {d : ℕ} (i : I) (yes no : Plan I A d) : Plan I A d
  /-- Execute one fresh coin request, even if both arms agree. -/
  | draw {d : ℕ} (yes no : Plan I A d) : Plan I A (d+1)

namespace Plan

/-- Ordered address/answer pairs with none reserved for a fresh draw. -/
def log : {d : ℕ} → Plan I A d → Tape d → (I → Bool) → List (Option I × Bool)
  | _, .stop _, _, _ => []
  | _, .ask i l r, u, x => (some i,x i) :: (if x i then l.log u x else r.log u x)
  | _, .draw l r, u, x => (none,u 0) ::
      (if u 0 then l.log (Fin.tail u) x else r.log (Fin.tail u) x)

/-- Output on this very execution. -/
def answer : {d : ℕ} → Plan I A d → Tape d → (I → Bool) → A
  | _, .stop a, _, _ => a
  | _, .ask i l r, u, x => if x i then l.answer u x else r.answer u x
  | _, .draw l r, u, x => if u 0 then l.answer (Fin.tail u) x else r.answer (Fin.tail u) x

/-- Replace every random choice by its tape branch. Preserve paid questions. -/
def freeze : {d : ℕ} → Plan I A d → Tape d → Plan I A 0
  | _, .stop a, _ => .stop a
  | _, .ask i l r, u => .ask i (l.freeze u) (r.freeze u)
  | _, .draw l r, u => if u 0 then l.freeze (Fin.tail u) else r.freeze (Fin.tail u)

/-- Keep exactly the queries in a mixed trace, including repetitions. -/
def reads (h : List (Option I × Bool)) := h.filter fun e => e.1.isSome

/-- Pointwise preservation implies the same joint law of reads and outputs.
In particular any function of state, ordered queries and answer has the same mean. -/
theorem replay (P : Plan I A d) (u : Tape d) (x : I → Bool) (v : Tape 0) :
    (P.freeze u).log v x = reads (P.log u x) ∧
    (P.freeze u).answer v x = P.answer u x := by
  induction P with
  | stop => exact ⟨rfl,rfl⟩
  | ask i l r hl hr =>
    cases h : x i <;> simp [freeze,log,answer,reads,h,hl,hr]
  | draw l r hl hr =>
    cases h : u 0 <;> simp [freeze,log,answer,reads,h,hl,hr]

/-- Dispatch an arbitrary indexed family of deterministic policies. -/
def select : {d : ℕ} → (Tape d → Plan I A 0) → Plan I A d
  | 0, f => f (fun _ => false)
  | _+1, f => .draw (select fun u => f (pushBit true u)) (select fun u => f (pushBit false u))

/-- At zero budget freezing changes nothing. -/
theorem fixed (P : Plan I A d) (h : d = 0) (u : Tape d) :
    P.freeze u = h ▸ P := by
  induction P with
  | stop => subst h; rfl
  | ask i l r hl hr =>
    subst h
    rw [freeze,hl rfl,hr rfl]
  | draw => contradiction

/-- Exact converse. A finite menu is realised by assigning one legal member to
each tape, equivalently by integer multiplicities totalling the tape count. -/
theorem implement (f : Tape d → Plan I A 0) (u : Tape d) :
    (select f).freeze u = f u := by
  induction d with
  | zero =>
    rw [select,fixed _ rfl]
    exact congrArg f (Subsingleton.elim _ _)
  | succ d ih =>
    rw [select,freeze]
    cases h : u 0 <;> simp only [Bool.false_eq_true,ite_false,ite_true,ih] <;>
      exact congrArg f (by unfold pushBit; rw [← h,Fin.cons_self_tail])

/-- One physical state law for both branches and all tapes. -/
def sample [Fintype S] (μ : Law S) (o : S → I → Bool) (P : Plan I A d)
    (g : S → List (Option I × Bool) → A → ℝ) :=
  mean fun u => μ.avg fun s => g s (P.log u (o s)) (P.answer u (o s))

/-- Price every executed instruction by summing its tariff on the realised log. -/
def bill [Fintype S] (μ : Law S) (o : S → I → Bool) (P : Plan I A d)
    (c : Option I → ℝ) :=
  sample μ o P fun _ h _ => (h.map fun e => c e.1).sum

/-- Even equal arms incur the coin fee once. Subsequent bills are conditional. -/
theorem drawPrice [Fintype S] (μ : Law S) (o : S → I → Bool)
    (l r : Plan I A d) (c : Option I → ℝ) :
    bill μ o (.draw l r) c = c none + (bill μ o l c + bill μ o r c)/2 := by
  unfold bill sample
  rw [fork]
  simp only [log,pushBit,Fin.cons_zero,Fin.tail_cons,ite_true,Bool.false_eq_true,
    ite_false,List.map_cons,List.sum_cons,Law.avg,mul_add,sum_add_distrib,← sum_mul,μ.total,
    one_mul,mean,sum_const,card_univ,size,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  ring

/-- Exact attainable tuples of arbitrary deterministic-tree statistics.
For a finite menu this assigns one slot per tape, with repetition permitted. -/
theorem menu {J K : Type} (items : J → Plan I A 0) (score : Plan I A 0 → K → ℝ)
    (v : K → ℝ) :
    (∃ P : Plan I A d, (∀ u, P.freeze u ∈ Set.range items) ∧
      ∀ k, mean (fun u => score (P.freeze u) k) = v k) ↔
    ∃ f : Tape d → J, ∀ k, mean (fun u => score (items (f u)) k) = v k := by
  constructor
  · rintro ⟨P,h,e⟩
    choose f hf using h
    refine ⟨f,?_⟩
    simp only [hf]
    exact e
  · rintro ⟨f,h⟩
    refine ⟨select (items ∘ f),fun u => ⟨f u,(implement (items ∘ f) u).symm⟩,?_⟩
    simp only [implement,Function.comp_apply]
    exact h

end Plan

/-- A reached history has unnormalised state masses w. Taking either fresh
outcome multiplies all masses by one half, even if w depends on earlier draws.
The identity includes the zero-mass convention. -/
theorem innovation [Fintype S] (w f : S → ℝ) :
    (∑ s, w s / 2 * f s) / (∑ s, w s / 2) = (∑ s, w s * f s) / (∑ s, w s) := by
  simp only [div_mul_eq_mul_div,← sum_div]
  exact div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0) _ _

end Incidence.Transcript.Fair
