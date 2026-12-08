module

public import CRT.Algebraic.Affine.Partition

@[expose] public section

namespace Incidence.AffineSummary

/-- Compact summary. Representative slots point to themselves with zero offset. -/
structure Summary (k : Nat) where
  rows : Vector (Slot k) k
  normalized : ∀ i : Fin k,
    let r := rows[i.val].root
    rows[r.val].root = r ∧ rows[r.val].offset = false

def Summary.member (s : Summary k) (x : Fin k → Bool) : Prop :=
  ∀ i : Fin k, (x s.rows[i.val].root ^^ x i) = s.rows[i.val].offset

private def queryRows (p : A → Bool) : List A → Bool × Nat
  | [] => (true, 0)
  | i :: is =>
    if p i then
      let rest := queryRows p is
      (rest.1, rest.2 + 1)
    else (false, 1)

private theorem queryRows_eq (p : A → Bool) (is : List A) :
    (queryRows p is).1 = is.all p := by
  induction is with
  | nil => rfl
  | cons i is ih => cases h : p i <;> simp [queryRows, h, ih]

private theorem queryRows_le (p : A → Bool) (is : List A) :
    (queryRows p is).2 ≤ is.length := by
  induction is with
  | nil => simp [queryRows]
  | cons i is ih => cases h : p i <;> simp [queryRows, h, ih]

/-- Return membership and the number of rows actually checked up to a mismatch. -/
@[no_expose] def Summary.query (s : Summary k) (x : Fin k → Bool) : Bool × Nat :=
  queryRows (fun i => (x s.rows[i.val].root ^^ x i) == s.rows[i.val].offset) (List.finRange k)

def Summary.test (s : Summary k) (x : Fin k → Bool) : Bool := (s.query x).1

theorem Summary.test_correct (s : Summary k) (x : Fin k → Bool) :
    s.test x = true ↔ s.member x := by
  rw [Summary.test, Summary.query, queryRows_eq]
  simp [Summary.member, List.all_eq_true]

theorem Summary.query_rows_le (s : Summary k) (x : Fin k → Bool) : (s.query x).2 ≤ k := by
  simpa only [Summary.query, List.length_finRange] using
    queryRows_le (fun i => (x s.rows[i.val].root ^^ x i) == s.rows[i.val].offset) (List.finRange k)

def Member (s : Option (Summary k)) (x : Fin k → Bool) : Prop :=
  ∃ t, s = some t ∧ t.member x

def test (s : Option (Summary k)) (x : Fin k → Bool) : Bool :=
  s.elim false (fun t => t.test x)

theorem test_correct (s : Option (Summary k)) (x : Fin k → Bool) :
    test s x = true ↔ Member s x := by
  cases s <;> simp [test, Member, Summary.test_correct]

private def searchRows (p : A → Bool) : List A → Option A × Nat
  | [] => (none, 0)
  | i :: is =>
    if p i then (some i, 1) else
      let rest := searchRows p is
      (rest.1, rest.2 + 1)

private theorem searchRows_eq (p : A → Bool) (is : List A) :
    (searchRows p is).1 = is.find? p := by
  induction is with
  | nil => rfl
  | cons i is ih => cases h : p i <;> simp [searchRows, h, ih]

private theorem searchRows_le (p : A → Bool) (is : List A) :
    (searchRows p is).2 ≤ is.length := by
  induction is with
  | nil => simp [searchRows]
  | cons i is ih => cases h : p i <;> simp [searchRows, h, ih]

/-- Search in slot order and count the comparisons. -/
@[no_expose] def searchSlot (p : Fin k → Slot n) (r : Fin n) : Option (Fin k) × Nat :=
  searchRows (fun i => (p i).root == r) (List.finRange k)

theorem searchSlot_le (p : Fin k → Slot n) (r : Fin n) : (searchSlot p r).2 ≤ k := by
  simpa only [searchSlot, List.length_finRange] using
    searchRows_le (fun i => (p i).root == r) (List.finRange k)

/-- Find the first slot with the given old root. -/
def findSlot (p : Fin k → Slot n) (r : Fin n) : Option (Fin k) :=
  (searchSlot p r).1

theorem findSlot_eq (p : Fin k → Slot n) (r : Fin n) :
    findSlot p r = (List.finRange k).find? (fun i => (p i).root == r) :=
  searchRows_eq _ _

def representative (p : Fin k → Slot n) (i : Fin k) : Fin k :=
  (findSlot p (p i).root).getD i

theorem findSlot_exists (p : Fin k → Slot n) (i : Fin k) :
    ∃ j, findSlot p (p i).root = some j := by
  cases h : findSlot p (p i).root with
  | some j => exact ⟨j, rfl⟩
  | none =>
    rw [findSlot_eq] at h
    have hn := List.find?_eq_none.mp h
    exact False.elim (hn i (by simp) (by simp))

theorem representative_root (p : Fin k → Slot n) (i : Fin k) :
    (p (representative p i)).root = (p i).root := by
  obtain ⟨j, hj⟩ := findSlot_exists p i
  have h := hj
  rw [findSlot_eq] at h
  simpa [representative, hj] using List.find?_some h

theorem representative_same (p : Fin k → Slot n) (i j : Fin k)
    (h : (p i).root = (p j).root) : representative p i = representative p j := by
  obtain ⟨v, hv⟩ := findSlot_exists p i
  simp [representative, ← h, hv]

def normalizeRows (p : Fin k → Slot n) : Vector (Slot k) k :=
  Vector.ofFn fun i =>
    let r := representative p i
    ⟨r, (p r).offset ^^ (p i).offset⟩

def normalize (p : Fin k → Slot n) : Summary k where
  rows := normalizeRows p
  normalized i := by
    have h := representative_same p (representative p i) i (representative_root p i)
    simp [normalizeRows, h]

def seedFor (p : Fin k → Slot n) (x : Fin k → Bool) (r : Fin n) : Bool :=
  (findSlot p r).elim false (fun i => x i ^^ (p i).offset)

theorem seedFor_apply (p : Fin k → Slot n) (x : Fin k → Bool) (i : Fin k) :
    seedFor p x (p i).root = (x (representative p i) ^^ (p (representative p i)).offset) := by
  obtain ⟨j, hj⟩ := findSlot_exists p i
  simp [seedFor, representative, hj]

private theorem relative_eq (xr xi a b : Bool) :
    (xr ^^ xi) = (a ^^ b) ↔ xi = ((xr ^^ a) ^^ b) := by
  cases xr <;> cases xi <;> cases a <;> cases b <;> decide

theorem normalize_member (p : Fin k → Slot n) (x : Fin k → Bool) :
    (normalize p).member x ↔ Fits p x := by
  simp only [Summary.member, normalize, normalizeRows, Vector.getElem_ofFn]
  constructor
  · intro h
    refine ⟨seedFor p x, fun i => ?_⟩
    rw [seedFor_apply]
    exact (relative_eq _ _ _ _).mp (h i)
  · rintro ⟨seed, h⟩ i
    rw [h (representative p i), h i, representative_root p i]
    generalize seed (p i).root = b
    cases b <;> cases (p (representative p i)).offset <;> cases (p i).offset <;> decide

private theorem xor_solve (a b c : Bool) : (a ^^ b) = c ↔ b = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem Summary.member_iff_fits (s : Summary k) (x : Fin k → Bool) :
    s.member x ↔ Fits (fun i => s.rows[i.val]) x := by
  constructor
  · exact fun h => ⟨x, fun i => (xor_solve _ _ _).mp (h i)⟩
  · rintro ⟨seed, h⟩ i
    let r := s.rows[i.val].root
    have hn : s.rows[r.val].root = r ∧ s.rows[r.val].offset = false := s.normalized i
    have hr := h r
    change x r = (seed s.rows[r.val].root ^^ s.rows[r.val].offset) at hr
    rw [hn.1, hn.2, Bool.xor_false] at hr
    exact (xor_solve _ _ _).mpr ((h i).trans (congrArg (fun b => b ^^ s.rows[i.val].offset) hr.symm))

abbrev Summary.Representative (s : Summary k) := {i : Fin k // s.rows[i.val].root = i}

def Summary.representativeSeed (s : Summary k) (bits : s.Representative → Bool) (i : Fin k) : Bool :=
  if h : s.rows[i.val].root = i then bits ⟨i, h⟩ else false

/-- Exactly one free bit per represented component. -/
def Summary.memberEquiv (s : Summary k) :
    {x : Fin k → Bool // s.member x} ≃ (s.Representative → Bool) where
  toFun x i := x.val i.val
  invFun bits :=
    let seed := s.representativeSeed bits
    ⟨fun i => seed s.rows[i.val].root ^^ s.rows[i.val].offset,
      (s.member_iff_fits _).mpr ⟨seed, fun _ => rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change (s.representativeSeed (fun r => x.val r.val) s.rows[i.val].root ^^
      s.rows[i.val].offset) = x.val i
    rw [Summary.representativeSeed, dite_eq_left (s.normalized i).1]
    exact ((xor_solve _ _ _).mp (x.property i)).symm
  right_inv bits := by
    funext i
    let r := i.val
    have hr : s.rows[r.val].root = r := i.property
    have hz : s.rows[r.val].offset = false := by
      have h : (fun v : Fin k => s.rows[v.val].offset = false) s.rows[r.val].root :=
        (s.normalized r).2
      exact Eq.mp (congrArg (fun v : Fin k => s.rows[v.val].offset = false) hr) h
    change (s.representativeSeed bits s.rows[r.val].root ^^ s.rows[r.val].offset) = bits i
    rw [hr, hz, Bool.xor_false, Summary.representativeSeed, dite_eq_left i.property]

theorem Summary.card_members (s : Summary k) :
    Nat.card {x : Fin k → Bool // s.member x} = 2 ^ Nat.card s.Representative := by
  rw [Nat.card_congr s.memberEquiv, Nat.card_fun]
  simp

/-- Extend any accepted boundary row using the retained full partition. -/
def reconstruct (s : State n) (boundary : Fin k → Fin n) (x : Fin k → Bool) : Fin n → Bool :=
  fun v => seedFor (fun i => s[(boundary i).val]) x s[v.val].root ^^ s[v.val].offset

theorem reconstruct_spec (s : State n) (boundary : Fin k → Fin n) (x : Fin k → Bool)
    (h : (normalize (fun i => s[(boundary i).val])).member x) :
    Fits (fun v => s[v.val]) (reconstruct s boundary x) ∧ reconstruct s boundary x ∘ boundary = x := by
  refine ⟨⟨seedFor (fun i => s[(boundary i).val]) x, fun _ => rfl⟩, ?_⟩
  funext i
  have hr := h i
  change (x _ ^^ x i) = _ at hr
  simp only [normalize, normalizeRows, Vector.getElem_ofFn] at hr
  change (seedFor (fun i => s[(boundary i).val]) x s[(boundary i).val].root ^^ _) = _
  rw [seedFor_apply]
  exact ((relative_eq _ _ _ _).mp hr).symm

def summarize (edges : List (Edge n)) (boundary : Fin k → Fin n) : Option (Summary k) :=
  (solve edges).1.map fun s => normalize (fun i => s[(boundary i).val])

theorem summarize_correct (edges : List (Edge n)) (boundary : Fin k → Fin n) (x : Fin k → Bool) :
    Member (summarize edges boundary) x ↔
      ∃ z : Fin n → Bool, (∀ e ∈ edges, Holds e z) ∧ z ∘ boundary = x := by
  constructor
  · rintro ⟨t, ht, hx⟩
    cases hs : (solve edges).1 with
    | none => simp [summarize, hs] at ht
    | some s =>
      have eq : normalize (fun i => s[(boundary i).val]) = t := by
        simpa [summarize, hs] using ht
      subst t
      obtain ⟨hf, hz⟩ := reconstruct_spec s boundary x hx
      exact ⟨_, (solve_spec edges _).mp ⟨s, hs, hf⟩, hz⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨s, hs, seed, hf⟩ := (solve_spec edges z).mpr hz
    exact ⟨_, by simp [summarize, hs], (normalize_member _ _).mpr ⟨seed, fun i => hf (boundary i)⟩⟩

theorem summarize_perm_member {es fs : List (Edge n)} (h : es.Perm fs)
    (boundary : Fin k → Fin n) (x : Fin k → Bool) :
    Member (summarize es boundary) x ↔ Member (summarize fs boundary) x := by
  rw [summarize_correct, summarize_correct]
  exact exists_congr (fun z => and_congr_left' (forall_congr' fun e =>
    imp_congr (h.mem_iff : e ∈ es ↔ e ∈ fs) Iff.rfl))

#print axioms summarize_correct
#print axioms reconstruct_spec
#print axioms Summary.card_members
#print axioms Summary.query_rows_le
#print axioms searchSlot_le

end Incidence.AffineSummary
