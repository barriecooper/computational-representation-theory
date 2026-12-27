module

public import CRT.Representations.Feedback.TariffStage

/-!
# Amortising measured scan counts

Use batch for a fixed setup and a list of tariff queries. The selected
unit prices must be specified externally. Variable charges can include
readback and routing, which are not assumed invariant. A missing stage
performs no pair tests, not a zero-price purchase.
-/

@[expose] public section
namespace Incidence.ChargedRunner
open Cache
variable {I S T L O C : Type}

/-- Count every comparison made by the strict owner readback fold. -/
def readMeter [DecidableEq T] (M : Market I S T) (a : Row S) (t : T) :=
  a.2.foldr (fun u z => (if M.project u = t then u else z.1,z.2+1)) (a.1,(0 : ℕ))

/-- Output lookup charges the full list even on an early match. -/
theorem readMeter_eq [DecidableEq T] (M : Market I S T) (a : Row S) (t : T) :
    readMeter M a t = (get M a t,a.2.length) := by
  obtain ⟨x,xs⟩ := a
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    simp only [readMeter,Cache.get,List.foldr_cons,List.length_cons] at *
    rw [ih]

/-- Force all outputs, counting concrete list cells separately from trace routing. -/
def consume [DecidableEq T] (M : Market I S T) (x : I → Row S) :
    List T → List S × ℕ
  | [] => ([],0)
  | t::ts =>
    let z := readMeter M (x (M.owner t)) t
    let tail := consume M x ts
    (z.1::tail.1,z.2+tail.2)

/-- Exact representative list and total owner lookup comparisons. -/
theorem consumed [DecidableEq T] (M : Market I S T) (x : I → Row S) (ts : List T) :
    consume M x ts = (ts.map (readback M x),(ts.map fun t => (x (M.owner t)).2.length).sum) := by
  induction ts <;> simp_all [consume,readMeter_eq,readback]

/-- Actual scan count for a single query on a retained stage. -/
def scans (z : Option (Stage I S T)) (w : S → ℕ) :=
  ((answer z w).map Prod.snd).getD 0

/-- Setup once, plus pair work and any separately priced variable work. -/
def batch (z : Option (Stage I S T)) (setup unit : ℕ)
    (extra : (S → ℕ) → ℕ) (ws : List (S → ℕ)) :=
  setup + (ws.map fun w => unit * scans z w + extra w).sum

section
variable [DecidableEq I] [Fintype I] [Fintype S] [DecidableEq S] [Fintype L]
  [Fintype T] [DecidableEq T] [AddMonoid C]
  {P : ChargedRunner S L O C} {Q : ChargedRunner T L O C}
  {M : Market I S T} {ids : List I} {ts : List T}

/-- One scan observation suffices for the entire fixed-market workload. -/
theorem amortise (a : Ready P Q M ids ts) (route : Route) (setup unit : ℕ)
    (extra : (S → ℕ) → ℕ) (ws : List (S → ℕ)) :
    let z := prepareStage P Q M ids ts route
    batch z setup unit extra ws =
      setup + ws.length * (unit * scans z M.weight) + (ws.map extra).sum := by
  intro z
  have eq (w) : scans z w = scans z M.weight :=
    congrArg (fun q => q.getD 0) (sameScans w a route)
  induction ws with
  | nil => simp [batch]
  | cons w ws ih =>
    simp only [batch,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    rw [eq w]
    omega

end

/-- Signed cumulative savings versus signed setup premium. Handles
cheaper setup, ties and negative savings without truncated subtraction. -/
theorem cumulative (b c : Option (Stage I S T)) (B C unit : ℕ)
    (f g : (S → ℕ) → ℕ) (ws : List (S → ℕ)) :
    batch c C unit g ws < batch b B unit f ws ↔
    (C : ℤ) - B < (ws.map fun w =>
      ((unit * scans b w + f w : ℕ) : ℤ) - (unit * scans c w + g w : ℕ)).sum := by
  have h : (ws.map fun w =>
      ((unit * scans b w + f w : ℕ) : ℤ) - (unit * scans c w + g w : ℕ)).sum =
      (((ws.map fun w => unit * scans b w + f w).sum : ℕ) : ℤ) -
        (ws.map fun w => unit * scans c w + g w).sum := by
    induction ws <;> simp_all; omega
  rw [h]
  unfold batch
  omega

/-- With a nonnegative premium and positive saving, equality at the
break-even point is excluded. Restrict q to any proposed horizon. -/
theorem threshold (base premium per saving q : ℕ) (pos : 0 < saving) :
    base + premium + q * per < base + q * (per + saving) ↔
      premium / saving + 1 ≤ q := by
  rw [Nat.mul_add,← Nat.lt_iff_add_one_le,Nat.div_lt_iff_lt_mul pos]
  omega

end Incidence.ChargedRunner
