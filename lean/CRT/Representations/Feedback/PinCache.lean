module

public import CRT.Representations.Feedback.BagSolve
public import CRT.Representations.Feedback.SectionSolve

/-!
# Materialising pinned regions

Compute one finite orbit for each listed candidate occurrence. Filter
the concrete enumeration once to obtain a representative list in lookup
order. Later comparisons and decoding need no transition exploration.
-/

@[expose] public section
namespace Incidence.ChargedRunner.Cache
open Bags
variable {I S T L O C : Type} [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype L] [DecidableEq T] (P : ChargedRunner S L O C) (M : Market I S T)

/-- A pin and the reachable entries of the concrete enumeration. -/
abbrev Row (S : Type) := S × List S

/-- Build the endpoint list once. The list may contain duplicate entries. -/
def prepare (x : S) : Row S :=
  let a := P.reach x
  (x,M.states.filter fun z => decide (z ∈ a))

/-- Equal projections must have equal representatives, including within one row. -/
def agree (a b : Row S) : Bool :=
  a.2.all fun u => b.2.all fun z => decide (M.project u = M.project z → u = z)

/-- Lookup in the stored list. The default is never needed on a valid owned state. -/
def get (a : Row S) (t : T) : S :=
  a.2.foldr (fun u z => if M.project u = t then u else z) a.1

/-- Filter starting candidates before any bag product. -/
def localRows (i : I) :=
  ((M.candidates i).map (prepare P M)).filter fun a =>
    decide (M.project a.1 = M.roots i) && a.2.all M.eligible && agree M a a

/-- Build one association list rather than recomputing domains on each bag. -/
def bank (ids : List I) := ids.map fun i => (i,localRows P M i)

/-- Linear root lookup, returning no candidates for an omitted root. -/
def fetch (data : List (I × List (Row S))) (i : I) : List (Row S) :=
  data.foldr (fun e z => if e.1 = i then e.2 else z) []

/-- Lookup uses exactly the prepared candidates at each listed root. -/
theorem fetch_bank (ids : List I) (i : I) (m : i ∈ ids) :
    fetch (bank P M ids) i = localRows P M i := by
  induction ids with
  | nil => simp at m
  | cons j ids ih =>
    by_cases e : j = i
    · subst j; simp [fetch,bank]
    simp only [fetch,bank,List.map_cons,List.foldr_cons,ite_eq_right e]
    exact ih ((List.mem_cons.mp m).resolve_left (Ne.symm e))

omit [DecidableEq I] in
/-- Filtering before the fold preserves the old lookup, including misses. -/
theorem get_prepare (x : S) (t : T) :
    get M (prepare P M x) t = P.lookup M.project M.states x t := by
  unfold get prepare lookup
  dsimp only
  generalize M.states = xs
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    by_cases h : u ∈ P.reach x <;> simp [List.filter,h,ih]

variable [AddMonoid C]

omit [DecidableEq I] [DecidableEq T] in
/-- The cached list records precisely successful endpoints. -/
theorem present (full : ∀ u, u ∈ M.states) (x u : S) :
    u ∈ (prepare P M x).2 ↔ u ∈ P.orbit x := by
  simp [prepare,full,reach_iff]

omit [DecidableEq I] in
/-- Cached overlap tests decide the same word condition as fresh exploration. -/
theorem agreement (full : ∀ u, u ∈ M.states) (x y : S) :
    agree M (prepare P M x) (prepare P M y) = true ↔ P.CompatibleStarts M.project x y := by
  simp only [agree,List.all_eq_true,decide_eq_true_eq,present P M full,CompatibleStarts]

omit [DecidableEq I] in
/-- The local filter rejects exactly the unlisted and invalid pins. -/
theorem local_iff (full : ∀ u, u ∈ M.states) (i : I) (a : Row S) :
    a ∈ localRows P M i ↔ a = prepare P M a.1 ∧ a.1 ∈ M.candidates i ∧
      P.LocalPin M.project (fun u => M.eligible u = true) (M.roots i) a.1 := by
  simp only [localRows,List.mem_filter,List.mem_map,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true]
  constructor
  · rintro ⟨⟨x,m,rfl⟩,⟨p,e⟩,h⟩
    exact ⟨rfl,m,p,fun u z => e u ((present P M full _ _).mpr z),
      (agreement P M full _ _).mp h⟩
  rintro ⟨b,m,p,e,h⟩
  refine ⟨⟨_,m,b.symm⟩,⟨p,?_⟩,?_⟩
  · intro u z
    rw [b] at z
    exact e u ((present P M full _ _).mp z)
  rw [b]
  exact (agreement P M full _ _).mpr h

variable [Fintype T]

/-- Compile the cached data into unary domains, binary obligations and
owner tariffs. No preparation call occurs inside a row test. -/
def problem (ids : List I) (links : I → I → Bool) : Problem I (Row S) :=
  let data := bank P M ids
  { domain := fetch data
    active := links
    check := fun _ _ => agree M
    fee := fun i a => ∑ t : T, if M.owner t = i then M.weight (get M a t) else 0 }

/-- Recover the concrete representative at its owning root. -/
def readback (x : I → Row S) (t : T) := get M (x (M.owner t)) t

end Incidence.ChargedRunner.Cache
