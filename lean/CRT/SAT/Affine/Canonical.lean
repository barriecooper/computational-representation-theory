module

public import CRT.SAT.Affine.Summaries.Encoding
public import CRT.SAT.Affine.Summaries.Composition

@[expose] public section

namespace Incidence.AffineSummary

abbrev Summary.root (s : Summary k) (i : Fin k) := s.rows[i.val].root
abbrev Summary.offset (s : Summary k) (i : Fin k) := s.rows[i.val].offset

theorem Summary.seed_member (s : Summary k) (seed : Fin k → Bool) :
    s.member (fun i => seed (s.root i) ^^ s.offset i) :=
  (s.member_iff_fits _).mpr ⟨seed, fun _ => rfl⟩

theorem Summary.nonempty_member (s : Summary k) : ∃ x, s.member x :=
  ⟨_, s.seed_member (fun _ => false)⟩

private theorem xor_cancel_common (a b seed : Bool) :
    ((seed ^^ a) ^^ (seed ^^ b)) = (a ^^ b) := by
  cases a <;> cases b <;> cases seed <;> decide

theorem Summary.pair_value (s : Summary k) {i j : Fin k} (h : s.root i = s.root j)
    {x : Fin k → Bool} (hx : s.member x) :
    (x i ^^ x j) = (s.offset i ^^ s.offset j) := by
  obtain ⟨seed, hy⟩ := (s.member_iff_fits x).mp hx
  rw [hy i, hy j]
  change ((seed (s.root i) ^^ s.offset i) ^^ (seed (s.root j) ^^ s.offset j)) = _
  rw [h, xor_cancel_common]

theorem Summary.pair_witness (s : Summary k) {i j : Fin k} (h : s.root i ≠ s.root j)
    (b : Bool) : ∃ x, s.member x ∧ (x i ^^ x j) = b := by
  let seed (r : Fin k) := if r = s.root i then (s.offset i ^^ s.offset j) ^^ b else false
  refine ⟨_, s.seed_member seed, ?_⟩
  have hi : seed (s.root i) = ((s.offset i ^^ s.offset j) ^^ b) := by simp [seed]
  have hj : seed (s.root j) = false := by simp [seed, Ne.symm h]
  rw [hi, hj]
  cases s.offset i <;> cases s.offset j <;> cases b <;> decide

theorem Summary.same_root_iff (s : Summary k) (i j : Fin k) :
    s.root i = s.root j ↔ ∃ b : Bool, ∀ x, s.member x → (x i ^^ x j) = b := by
  constructor
  · exact fun h => ⟨_, fun _ hx => s.pair_value h hx⟩
  · rintro ⟨b, hb⟩
    by_contra h
    obtain ⟨x, hx, hp⟩ := s.pair_witness h (!b)
    have eq := hp.symm.trans (hb x hx)
    cases b <;> contradiction

def Summary.Canonical (s : Summary k) : Prop := ∀ i : Fin k, s.root i ≤ i

theorem representative_le (p : Fin k → Slot n) (i : Fin k) : representative p i ≤ i := by
  obtain ⟨j, hj⟩ := findSlot_exists p i
  have hf := hj
  rw [findSlot_eq] at hf
  obtain ⟨_, pre, post, hp, hpre⟩ := List.find?_eq_some_iff_append.mp hf
  have ordered := List.pairwise_lt_finRange k
  rw [hp, List.pairwise_append, List.pairwise_cons] at ordered
  have hmem : i ∈ List.finRange k := by simp
  rw [hp, List.mem_append] at hmem
  have hji : j ≤ i := by
    rcases hmem with hi | hi
    · have hn := hpre i hi
      simp at hn
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact le_rfl
      · exact le_of_lt (ordered.2.1.1 i hi)
  simpa only [representative, hj, Option.getD_some] using hji

theorem normalize_canonical (p : Fin k → Slot n) : (normalize p).Canonical := by
  intro i
  change (normalizeRows p)[i.val].root ≤ i
  simpa only [normalizeRows, Vector.getElem_ofFn] using representative_le p i

def canonicalize (s : Summary k) : Summary k := normalize (fun i => s.rows[i.val])

theorem canonicalize_preserves (s : Summary k) (x : Fin k → Bool) :
    (canonicalize s).member x ↔ s.member x :=
  (normalize_member _ _).trans (s.member_iff_fits x).symm

theorem canonicalize_canonical (s : Summary k) : (canonicalize s).Canonical :=
  normalize_canonical _

theorem Summary.eq_of_rows {s t : Summary k} (h : s.rows = t.rows) : s = t := by
  cases s
  cases t
  cases h
  rfl

theorem canonical_unique {s t : Summary k} (hs : s.Canonical) (ht : t.Canonical)
    (h : ∀ x, s.member x ↔ t.member x) : s = t := by
  have same (i j : Fin k) : s.root i = s.root j ↔ t.root i = t.root j := by
    rw [s.same_root_iff, t.same_root_iff]
    exact exists_congr fun b => forall_congr' fun x => imp_congr (h x) Iff.rfl
  have root (i : Fin k) : s.root i = t.root i := by
    apply le_antisymm
    · have h₁ := (same i (t.root i)).mpr (t.normalized i).1.symm
      exact h₁ ▸ hs (t.root i)
    · have h₁ := (same i (s.root i)).mp (s.normalized i).1.symm
      exact h₁ ▸ ht (s.root i)
  obtain ⟨x, hx⟩ := s.nonempty_member
  apply Summary.eq_of_rows
  apply Vector.ext
  intro i hi
  let j : Fin k := ⟨i, hi⟩
  have hv := hx j
  have hw := (h x).mp hx j
  change (x (s.root j) ^^ x j) = s.offset j at hv
  change (x (t.root j) ^^ x j) = t.offset j at hw
  rw [root j] at hv
  change s.rows[j.val] = t.rows[j.val]
  calc
    s.rows[j.val] = ⟨s.root j, s.offset j⟩ := rfl
    _ = ⟨t.root j, t.offset j⟩ := by rw [root j, hv.symm.trans hw]
    _ = t.rows[j.val] := rfl

theorem canonicalize_fix (s : Summary k) (h : s.Canonical) : canonicalize s = s :=
  canonical_unique (canonicalize_canonical s) h (canonicalize_preserves s)

theorem canonicalize_idempotent (s : Summary k) : canonicalize (canonicalize s) = canonicalize s :=
  canonicalize_fix _ (canonicalize_canonical _)

def CanonicalOption (s : Option (Summary k)) : Prop :=
  ∀ t, s = some t → t.Canonical

theorem canonical_option_unique {s t : Option (Summary k)} (hs : CanonicalOption s)
    (ht : CanonicalOption t) (h : ∀ x, Member s x ↔ Member t x) : s = t := by
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some t =>
      obtain ⟨x, hx⟩ := t.nonempty_member
      have hn := (h x).mpr ⟨t, rfl, hx⟩
      simp [Member] at hn
  | some s =>
    cases t with
    | none =>
      obtain ⟨x, hx⟩ := s.nonempty_member
      have hn := (h x).mp ⟨s, rfl, hx⟩
      simp [Member] at hn
    | some t =>
      congr 1
      exact canonical_unique (hs _ rfl) (ht _ rfl) (fun x => by simpa [Member] using h x)

theorem summarize_canonical (es : List (Edge n)) (boundary : Fin k → Fin n) :
    CanonicalOption (summarize es boundary) := by
  intro s hs
  cases h : (solve es).1 with
  | none => simp [summarize, h] at hs
  | some t =>
    have eq : normalize (fun i => t[(boundary i).val]) = s := by
      simpa [summarize, h] using hs
    rw [← eq]
    exact normalize_canonical _

theorem summarize_perm_eq {es fs : List (Edge n)} (h : es.Perm fs) (boundary : Fin k → Fin n) :
    summarize es boundary = summarize fs boundary :=
  canonical_option_unique (summarize_canonical es boundary) (summarize_canonical fs boundary)
    (summarize_perm_member h boundary)

theorem canonical_realized (s : Summary k) (hc : s.Canonical) :
    summarize (s.constraints id) id = some s := by
  apply canonical_option_unique (summarize_canonical _ _) (fun t h => (Option.some.inj h).symm ▸ hc)
  intro x
  rw [summarize_correct]
  simp [Summary.constraints_correct, Member]

#print axioms Summary.same_root_iff
#print axioms canonical_option_unique
#print axioms summarize_perm_eq
#print axioms canonical_realized

end Incidence.AffineSummary
