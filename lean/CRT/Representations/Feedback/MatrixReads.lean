module

public import CRT.Representations.Feedback.PlanWork

/-!
# Counting every matrix cell examined during selection

The implementation uses a strict right fold even on a first-key hit.
Instrument both reads of each strict argmax comparison and the final
tally. These are source operations, not timings or machine instructions.
-/

@[expose] public section
namespace Incidence.Prim
open Join
variable {I : Type} [DecidableEq I]

/-- Matrix association list, in the production enumeration order. -/
abbrev Matrix (I : Type) := List ((I × I) × Value)

variable (m : Matrix I)

/-- Value and pair-key comparisons, including those after a hit. -/
def readCount (p : I × I) :=
  m.foldr (fun a z => (if a.1 = p then a.2 else z.1,z.2+1)) ((0 : Value),(0 : ℕ))

/-- Every read traverses the entire list. -/
theorem read_eq (p : I × I) : readCount m p = (query m p,m.length) := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    simp only [readCount,query,List.foldr_cons,List.length_cons] at *
    rw [ih]

/-- Scan a cut in order, counting strict comparisons and matrix probes.
The initial candidate requires no lookup. -/
def rank : List (I × I) → Option (I × I) → Option (I × I) × ℕ × ℕ
  | [],a => (a,0,0)
  | p::ps,none => rank ps (some p)
  | p::ps,some q =>
    let x := readCount m q
    let y := readCount m p
    let z := rank ps (if key x.1 < key y.1 then some p else some q)
    (z.1,z.2.1+1,z.2.2+x.2+y.2)

private theorem tail_eq (ps : List (I × I)) (p : I × I) :
    rank m ps (some p) =
      (ps.foldl (List.argAux fun a b => key (query m b) < key (query m a)) (some p),
        ps.length,ps.length * (m.length+m.length)) := by
  induction ps generalizing p with
  | nil => simp [rank]
  | cons x xs ih =>
    rw [rank,read_eq,read_eq,List.foldl_cons,List.length_cons,Nat.succ_mul]
    simp only [List.argAux]
    split <;> simp [ih,Nat.add_assoc]

/-- The first maximum and exact work on any cut, including an empty cut. -/
theorem rank_eq (ps : List (I × I)) :
    rank m ps none = (ps.argmax (key ∘ query m),ps.length-1,
      (ps.length-1) * (m.length+m.length)) := by
  cases ps with
  | nil => simp [rank]
  | cons p ps => exact tail_eq m ps p

/-- Production cut order and direction. -/
def crossing (ids : List I) (J : Finset I) :=
  (ids ×ˢ ids).filter fun p => decide (p.1 ∈ J ∧ p.2 ∉ J)

/-- Count only strict value comparisons and matrix pair-key probes.
Use measured for square-filter entries and grafts. -/
def rankedGrow (ids : List I) : ℕ → Finset I → Shape I → Shape I × ℕ × ℕ
  | 0,_,s => (s,0,0)
  | k+1,J,s =>
    let a := rank m (crossing ids J) none
    match a.1 with
    | none => (s,a.2)
    | some (i,j) =>
      let z := rankedGrow ids k (insert j J) (Ears.graft i j s)
      (z.1,a.2.1+z.2.1,a.2.2+z.2.2)

/-- Refinement with a comparison bound and exact probe multiplier. -/
theorem ranked_eq (ids : List I) (k : ℕ) (J : Finset I) (s : Shape I) :
    let z := rankedGrow m ids k J s
    z.1 = grow ids (query m) k J s ∧ z.2.1 ≤ k*(ids.length*ids.length) ∧
      z.2.2 = z.2.1 * (m.length+m.length) := by
  induction k generalizing J s with
  | zero => simp [rankedGrow,grow]
  | succ k ih =>
    have le : (crossing ids J).length ≤ ids.length*ids.length :=
      (List.length_filter_le _ (ids ×ˢ ids)).trans (by rw [List.length_product])
    simp only [rankedGrow,rank_eq,grow,Nat.succ_mul]
    rw [show (crossing ids J).argmax (key ∘ query m) = pick ids (query m) J from rfl]
    cases h : pick ids (query m) J with
    | none => simp; omega
    | some p =>
      obtain ⟨i,j⟩ := p
      obtain ⟨a,b,c⟩ := ih (insert j J) (Ears.graft i j s)
      exact ⟨a,by dsimp; omega,by dsimp; rw [Nat.add_mul,c]⟩

/-- Count the matrix reads in the final target test separately. -/
def rankedTally : Shape I → Value × ℕ
  | .tip _ => (0,0)
  | .join l r =>
    let x := readCount m (root l,root r)
    let a := rankedTally l
    let b := rankedTally r
    (x.1+(a.1+b.1),a.2+b.2+x.2)

/-- One further full matrix lookup per tree link. -/
theorem rankedTally_eq (s : Shape I) :
    rankedTally m s = (tally (query m) s,Bags.links s * m.length) := by
  induction s <;> simp_all [rankedTally,read_eq,tally,Bags.links,Nat.succ_mul,Nat.add_mul]

/-- Counts before evaluation. The matrix is constructed once per setup. -/
structure Ledger where
  /-- Values constructed, including diagonal padding. -/
  entries : ℕ
  /-- Strict pair comparisons after filtering each outward cut. -/
  comparisons : ℕ
  /-- Association-list cells inspected during growth. -/
  cutCells : ℕ
  /-- Association-list cells inspected only by final tally. -/
  tallyCells : ℕ

variable [Fintype I] {T L O C A : Type} [Fintype T] [DecidableEq T] [Fintype L]
  (Q : ChargedRunner T L O C) (r : I → T) (ids : List I) (d : Input I A)

/-- Counted mirror of select. Use for diagnostics outside timed trials. -/
def audit :=
  let data := (regions Q r ids).1
  let a := matrix ids (values data d)
  match ids.head? with
  | none => (none,Ledger.mk a.2 0 0 0)
  | some x =>
    let z := rankedGrow a.1 ids (Fintype.card I - 1) {x} (.tip x)
    let t := rankedTally a.1 z.1
    (if t.1.1 = goal data then some z.1 else none,Ledger.mk a.2 z.2.1 z.2.2 t.2)

/-- The same decision, even on failure, and the exact cost of cut reads. -/
theorem audit_eq :
    (audit Q r ids d).1 = select Q r ids d ∧
    (audit Q r ids d).2.entries = ids.length*ids.length ∧
    (audit Q r ids d).2.cutCells =
      (audit Q r ids d).2.comparisons * (ids.length*ids.length + ids.length*ids.length) := by
  let a := matrix ids (values (regions Q r ids).1 d)
  have len : a.1.length = ids.length*ids.length ∧ a.2 = ids.length*ids.length := by
    simp [a,matrix,ChargedRunner.counted_eq,List.length_product]
  unfold audit select
  cases h : ids.head? with
  | none => exact ⟨rfl,len.2,by simp⟩
  | some x =>
    obtain ⟨b,_,c⟩ := ranked_eq a.1 ids (Fintype.card I - 1) {x} (.tip x)
    rw [len.1] at c
    refine ⟨?_,len.2,c⟩
    simp only [rankedTally_eq,Option.bind_some,plan]
    unfold a at b
    rw [b]; rfl

end Incidence.Prim
