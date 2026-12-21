module

public import CRT.Execution.Observers.EventErasureCost

/-!
# Countdown packets

Compare retained tags and payloads on a decreasing counter. Snapshot width
controls producer work independently of the number of successful steps.
-/

@[expose] public section

namespace Incidence.Instrumentation.EventErasure.Examples

/-- Deferred list payload starting at the successor. -/
@[noinline] def snapshot (start width : Nat) : List Nat :=
  List.range' start width

/-- Stop at zero and otherwise consume one unit. -/
def countdown : Nat → Option Nat
  | 0 => none
  | n + 1 => some n

/-- Both kinds use a scalar and a list, with the snapshot deferred to emission. -/
def exampleProgram (width : Nat) : Program Nat (fun _ : Fin 2 => Nat) (fun _ => List Nat) where
  next := countdown
  kind := fun _ t => Fin.ofNat 2 t
  first := fun _ s _ => s
  second := fun _ _ t => snapshot t width

/-- A tagged optional scalar and optional snapshot. -/
abbrev ExamplePacket := Packet (fun _ : Fin 2 => Nat) (fun _ => List Nat)

/-- Retain every tag but neither payload. -/
def occurrences : Support 2 := fun _ => ⟨true, false, false⟩
/-- Retain the tag and source counter. -/
def scalar : Support 2 := fun _ => ⟨true, true, false⟩
/-- Retain the counter only for kind zero. -/
def evenScalar : Support 2 := fun k => ⟨k == 0, true, false⟩

/-- Count received packets. -/
abbrev count : EventObserver ExamplePacket := ⟨Nat, 0, fun x _ => x + 1⟩

/-- Accumulate retained source counters, treating absent fields as zero. -/
abbrev sumScalar : EventObserver ExamplePacket :=
  ⟨Nat, 0, fun x e => x + e.first.getD 0⟩

/-- Charge one unit for a scalar and the declared width for a snapshot. -/
def weights (width : Nat) : Weights Nat 2 :=
  ⟨fun _ _ _ => 1, fun _ _ _ => width⟩

/-- Six cost components of the complete countdown. -/
theorem full_profile (width n : Nat) :
    (exampleProgram width).fullCost (weights width) n n =
      ⟨n, n, n, n * (1 + width), n, n⟩ := by
  induction n with
  | zero => simp [Program.fullCost, Program.executionCost]
  | succ n ih =>
    simp [Program.fullCost, Program.executionCost, exampleProgram, countdown, weights,
      Cost.add, Program.fullCost, exampleProgram, weights] at ih ⊢
    rw [ih]
    simp [Nat.succ_mul, Nat.add_comm]

/-- Component counts when only tags are needed. -/
theorem occurrence_profile (width n : Nat) :
    (exampleProgram width).specialisedCost occurrences (weights width) n n =
      ⟨n, n, 6 * n, 0, n, n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [Program.specialisedCost, Program.executionCost, exampleProgram, countdown,
      occurrences, Mask.charge, Mask.payload] at ih ⊢
    rw [ih]
    simp [Cost.add, Nat.mul_succ, Nat.add_comm]

/-- Total full-construction tariff for a complete countdown. -/
theorem full_total (width n : Nat) :
    ((exampleProgram width).fullCost (weights width) n n).total = n * (width + 6) := by
  rw [full_profile]
  simp [Cost.total, Nat.mul_add]
  omega

/-- Tag-only cost independent of snapshot width. -/
theorem occurrence_total (width n : Nat) :
    ((exampleProgram width).specialisedCost occurrences (weights width) n n).total = 10 * n := by
  rw [occurrence_profile]
  simp [Cost.total]
  omega

/-- At width n the declared full path costs n(n+6), versus 10n for occurrences. -/
theorem occurrence_improves (width n : Nat) (hw : 4 < width) (hn : 0 < n) :
    ((exampleProgram width).specialisedCost occurrences (weights width) n n).total <
      ((exampleProgram width).fullCost (weights width) n n).total := by
  rw [full_total, occurrence_total, Nat.mul_comm 10 n]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hn

/-- With the same counter and incoming state, the operational compiled run
agrees with full construction followed by projection, at the linear tariff. -/
theorem compiled_occurrence_profile (width n incoming : Nat) :
    (exampleProgram width).compileCosted occurrences (weights width) count n n incoming =
      (runObserved (exampleProgram width).full.step (count.project (Packet.project occurrences))
        n n incoming, ⟨n, n, 6 * n, 0, n, n⟩) := by
  rw [Program.compileCosted_eq, Program.compile_correct, Program.run_correct,
    Program.compiledCost_nonempty _ _ _ (by decide), occurrence_profile]

/-- The compiled tag counter incurs the stated total. -/
theorem compiled_occurrence_total (width n incoming : Nat) :
    ((exampleProgram width).compileCosted occurrences (weights width) count n n incoming).2.total =
      10 * n := by
  rw [Program.compileCosted_eq, Program.compiledCost_nonempty _ _ _ (by decide)]
  exact occurrence_total width n

example :
    (exampleProgram 2).compileCosted Support.empty (weights 2) count 5 4 7 =
      ((0, 7), ⟨5, 4, 0, 0, 0, 0⟩) := by decide

example :
    (exampleProgram 2).productCosted Support.empty Support.empty (weights 2) count count 5 4 7 10 =
      ((0, 7, 10), ⟨5, 4, 0, 0, 0, 0⟩) := by decide

example :
    (exampleProgram 2).productCosted evenScalar scalar (weights 2) sumScalar sumScalar 5 4 7 10 =
      ((0, 11, 20), ⟨5, 4, 60, 4, 10, 10⟩) := by decide

example : (exampleProgram 2).run evenScalar sumScalar 0 4 7 = (4, 7) := by decide
example : (exampleProgram 2).run evenScalar sumScalar 4 0 7 = (0, 7) := by decide
example : (exampleProgram 2).run evenScalar sumScalar 5 4 7 = (0, 11) := by decide
example : (exampleProgram 2).run occurrences count 5 4 7 = (0, 11) := by decide
example : (exampleProgram 2).run Support.empty count 5 4 7 = (0, 7) := by decide
example : (exampleProgram 2).compile Support.empty count 5 4 7 = (0, 7) := by decide
example : (exampleProgram 2).runProduct evenScalar scalar sumScalar sumScalar 5 4 7 10 =
    (0, 11, 20) := by decide

example :
    let trace := EventObserver.trace ExamplePacket
    let seen := ((exampleProgram 2).run Support.full trace 5 4 []).2.reverse
    seen.map (fun p => (p.kind.val, p.first, p.second)) =
      [(1, some 4, some [3, 4]), (0, some 3, some [2, 3]),
       (1, some 2, some [1, 2]), (0, some 1, some [0, 1])] := by decide

example :
    let trace := EventObserver.trace ExamplePacket
    let seen := ((exampleProgram 2).run evenScalar trace 5 4 []).2.reverse
    seen.map (fun p => (p.kind.val, p.first, p.second)) =
      [(0, some 3, none), (0, some 1, none)] := by decide

example :
    ((exampleProgram 2).specialisedCost evenScalar (weights 2) 5 4).tests = 5 := by decide

end Incidence.Instrumentation.EventErasure.Examples
