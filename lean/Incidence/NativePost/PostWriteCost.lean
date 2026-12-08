module

public import Incidence.NativePost.PostReduction
public import Incidence.Execution.Observers.EventObserver

@[expose] public section

namespace NativePost.WriteCost

open Incidence.Instrumentation Std.Sat

/-- Events of the serializer itself, in execution order. The suffix is built
first so writing a new bit only allocates one list cell. -/
inductive Event
  | header (zeros : Nat)
  | word (width : Nat)
  | clause
  | literal
  | digit
  | write
  deriving Repr

/-- Word/record tariff. Setup includes the header's unary list or the word's
position list. A digit covers one addressed read of a prepared BitVec. -/
def Event.charge : Event → Nat
  | .header k | .word k => k + 1
  | _ => 1

abbrev counter : EventObserver Event where
  State := Nat
  initial := 0
  observe n e := n + e.charge

abbrev Output (o : EventObserver Event) := List Bool × o.State

def mark (o : EventObserver Event) (event : Event) (s : Output o) : Output o :=
  (s.1, o.observe s.2 event)

def put (o : EventObserver Event) (bit : Bool) (s : Output o) : Output o :=
  (bit :: s.1, o.observe s.2 .write)

def putList (o : EventObserver Event) (bits : List Bool) (s : Output o) : Output o :=
  bits.foldr (put o) s

def putDigits (o : EventObserver Event) (word : BitVec w)
    (positions : List (Fin w)) (s : Output o) : Output o :=
  positions.foldr (fun i next => put o (word.getMsbD i.val) (mark o .digit next)) s

def putWord (o : EventObserver Event) (w a : Nat) (s : Output o) : Output o :=
  let prep := mark o (.word w) s
  let word := BitVec.ofNat w a
  putDigits o word (List.finRange w) prep

def putLiteral (o : EventObserver Event) (l : Literal (Fin v)) (s : Output o) : Output o :=
  put o l.2 (putWord o (Bits.indexWidth v) l.1.val (mark o .literal s))

def putClause (o : EventObserver Event) (c : CNF.Clause (Fin v)) (s : Output o) : Output o :=
  putList o (Bits.tag c.size) (c.literals.foldr (putLiteral o) (mark o .clause s))

def putHeader (o : EventObserver Event) (v : Nat) (s : Output o) : Output o :=
  let k := (v + 1).log2
  putList o (List.replicate k false)
    (put o true (putWord o k (v + 1) (mark o (.header k) s)))

def runClauses (o : EventObserver Event) (cs : List (CNF.Clause (Fin v))) : Output o :=
  putHeader o v (cs.foldr (putClause o) (putList o [false, false] ([], o.initial)))

def run (o : EventObserver Event) (f : CNF (Fin v)) : Output o :=
  runClauses o f.clauses.toList

@[simp] theorem putList_bits (o : EventObserver Event) (bits : List Bool) (s : Output o) :
    (putList o bits s).1 = bits ++ s.1 := by
  induction bits <;> simp_all [putList, put]

@[simp] theorem putDigits_bits (o : EventObserver Event) (word : BitVec w)
    (positions : List (Fin w)) (s : Output o) :
    (putDigits o word positions s).1 = positions.map (fun i => word.getMsbD i.val) ++ s.1 := by
  induction positions <;> simp_all [putDigits, put, mark]

@[simp] theorem putWord_bits (o : EventObserver Event) (w a : Nat) (s : Output o) :
    (putWord o w a s).1 = Bits.binary w a ++ s.1 := by
  simp [putWord, Bits.binary, List.finRange, mark, Function.comp_def]

@[simp] theorem putLiteral_bits (o : EventObserver Event) (l : Literal (Fin v)) (s : Output o) :
    (putLiteral o l s).1 = Bits.literal l ++ s.1 := by
  simp [putLiteral, Bits.literal, put, mark]

theorem literals_bits (o : EventObserver Event) (ls : List (Literal (Fin v))) (s : Output o) :
    (ls.foldr (putLiteral o) s).1 = ls.flatMap Bits.literal ++ s.1 := by
  induction ls <;> simp_all [List.append_assoc]

@[simp] theorem putClause_bits (o : EventObserver Event) (c : CNF.Clause (Fin v)) (s : Output o) :
    (putClause o c s).1 = Bits.clause c ++ s.1 := by
  simp [putClause, Bits.clause, literals_bits, mark, List.append_assoc]

theorem clauses_bits (o : EventObserver Event) (cs : List (CNF.Clause (Fin v))) (s : Output o) :
    (cs.foldr (putClause o) s).1 = cs.flatMap Bits.clause ++ s.1 := by
  induction cs <;> simp_all [List.append_assoc]

theorem erasure (o : EventObserver Event) (f : CNF (Fin v)) :
    (run o f).1 = Bits.write f := by
  simp only [run, runClauses, putHeader, Bits.write, Bits.header, Bits.payload, putList_bits,
    putWord_bits, clauses_bits, put, mark, List.nil_append, List.cons_append, List.append_assoc]

@[simp] theorem mark_charge (e : Event) (s : Output counter) :
    (mark counter e s).2 = s.2 + e.charge := rfl

@[simp] theorem put_charge (b : Bool) (s : Output counter) :
    (put counter b s).2 = s.2 + 1 := rfl

@[simp] theorem putList_charge (bits : List Bool) (s : Output counter) :
    (putList counter bits s).2 = s.2 + bits.length := by
  induction bits <;> simp_all [putList, Nat.add_assoc]

@[simp] theorem putDigits_charge (word : BitVec w) (positions : List (Fin w))
    (s : Output counter) :
    (putDigits counter word positions s).2 = s.2 + 2 * positions.length := by
  induction positions with
  | nil => simp [putDigits]
  | cons i tail ih =>
    change (put counter (word.getMsbD i.val)
      (mark counter .digit (putDigits counter word tail s))).2 = _
    simp only [put_charge, mark_charge, Event.charge, ih, List.length_cons]
    omega

@[simp] theorem putWord_charge (w a : Nat) (s : Output counter) :
    (putWord counter w a s).2 = s.2 + (3 * w + 1) := by
  simp only [putWord, putDigits_charge, mark_charge, Event.charge, List.length_finRange]
  omega

@[simp] theorem putLiteral_charge (l : Literal (Fin v)) (s : Output counter) :
    (putLiteral counter l s).2 = s.2 + (3 * Bits.indexWidth v + 3) := by
  simp only [putLiteral, put_charge, putWord_charge, mark_charge, Event.charge]
  omega

theorem literals_charge (ls : List (Literal (Fin v))) (s : Output counter) :
    (ls.foldr (putLiteral counter) s).2 = s.2 + ls.length * (3 * Bits.indexWidth v + 3) := by
  induction ls with
  | nil => simp
  | cons l tail ih => simp [ih, Nat.succ_mul]; omega

@[simp] theorem putClause_charge (c : CNF.Clause (Fin v)) (s : Output counter) :
    (putClause counter c s).2 = s.2 + 3 + c.size * (3 * Bits.indexWidth v + 3) := by
  simp only [putClause, putList_charge, literals_charge, mark_charge, Event.charge,
    Bits.tag, List.length_cons, List.length_nil, CNF.Clause.length_literals]
  omega

theorem clauses_charge (cs : List (CNF.Clause (Fin v))) (s : Output counter) :
    (cs.foldr (putClause counter) s).2 =
      s.2 + 3 * cs.length + (cs.map CNF.Clause.size).sum * (3 * Bits.indexWidth v + 3) := by
  induction cs with
  | nil => simp
  | cons c tail ih => simp [ih, Nat.add_mul, Nat.mul_succ]; omega

theorem charge_exact (f : CNF (Fin v)) :
    (run counter f).2 = 5 * (v + 1).log2 + 5 + 3 * f.clauses.size +
      (f.clauses.toList.map CNF.Clause.size).sum * (3 * Bits.indexWidth v + 3) := by
  simp only [run, runClauses, putHeader, putList_charge, putWord_charge, put_charge,
    mark_charge, Event.charge, clauses_charge, List.length_replicate, Array.length_toList,
    List.length_cons, List.length_nil]
  change (0 + 2 + 3 * f.clauses.size +
    (f.clauses.toList.map CNF.Clause.size).sum * (3 * Bits.indexWidth v + 3)) +
      ((v + 1).log2 + 1) + (3 * (v + 1).log2 + 1) + 1 + (v + 1).log2 = _
  omega

theorem charge_le_bits (f : CNF (Fin v)) :
    (run counter f).2 ≤ 3 * (Bits.write f).length := by
  rw [charge_exact, Bits.write_length]
  have h (l w : Nat) : l * (3 * w + 3) = 3 * (l * (1 + w)) := by
    rw [show 3 * w + 3 = 3 * (1 + w) by omega]
    ac_rfl
  rw [h]
  let tail := (f.clauses.toList.map CNF.Clause.size).sum * (1 + Bits.indexWidth v)
  change 5 * (v + 1).log2 + 5 + 3 * f.clauses.size + 3 * tail ≤
    3 * (2 * (v + 1).log2 + 1 + 2 * (f.clauses.size + 1) + tail)
  omega

#print axioms runClauses
#print axioms erasure
#print axioms charge_exact

end NativePost.WriteCost
