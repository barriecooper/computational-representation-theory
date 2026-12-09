module

public import CRT.Algebraic.Affine.Boundary

@[expose] public section

namespace Incidence.AffineSummary

def Summary.edgeAt (s : Summary k) (place : Fin k → Fin n) (i : Fin k) : Option (Edge n) :=
  let p := s.rows[i.val]
  if p.root = i then none else some ⟨place p.root, place i, p.offset⟩

/-- One constraint for each nonrepresentative slot, with none for singletons. -/
def Summary.constraints (s : Summary k) (place : Fin k → Fin n) : List (Edge n) :=
  (List.finRange k).filterMap (s.edgeAt place)

theorem Summary.constraints_correct (s : Summary k) (place : Fin k → Fin n) (z : Fin n → Bool) :
    (∀ e ∈ s.constraints place, Holds e z) ↔ s.member (z ∘ place) := by
  constructor
  · intro h i
    let p := s.rows[i.val]
    change (z (place p.root) ^^ z (place i)) = p.offset
    by_cases hi : p.root = i
    · have hroot : (fun j : Fin k => s.rows[j.val].offset = false) p.root := (s.normalized i).2
      have hz : (fun j : Fin k => s.rows[j.val].offset = false) i := hi ▸ hroot
      change p.offset = false at hz
      simp [hi, hz]
    · let e : Edge n := ⟨place p.root, place i, p.offset⟩
      have hm : e ∈ s.constraints place := by
        apply List.mem_filterMap.mpr
        exact ⟨i, by simp, by simp [Summary.edgeAt, e, p, hi]⟩
      exact h e hm
  · intro h e he
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp he
    unfold Summary.edgeAt at hi
    dsimp only at hi
    split at hi
    · cases hi
    · cases Option.some.inj hi
      exact h i

theorem Summary.constraints_length (s : Summary k) (place : Fin k → Fin n) :
    (s.constraints place).length ≤ k := by
  simpa [Summary.constraints] using
    (List.length_filterMap_le (f := s.edgeAt place) (l := List.finRange k))

theorem composition_record_bound (s : Summary k) (t : Summary l)
    (left : Fin k → Fin n) (right : Fin l → Fin n) :
    (solve (s.constraints left ++ t.constraints right)).2.records n ≤ n + n * (k + l) := by
  apply (solve_record_bound _).trans
  rw [List.length_append]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left n
    (Nat.add_le_add (s.constraints_length left) (t.constraints_length right))) n

/-- The maps supply explicit identifications. Private slots can use disjoint
indices while shared slots use the same indices. Repeated maps impose equality. -/
def compose (a : Option (Summary k)) (b : Option (Summary l))
    (left : Fin k → Fin n) (right : Fin l → Fin n) (retain : Fin q → Fin n) :
    Option (Summary q) :=
  match a, b with
  | some s, some t => summarize (s.constraints left ++ t.constraints right) retain
  | _, _ => none

theorem compose_correct (a : Option (Summary k)) (b : Option (Summary l))
    (left : Fin k → Fin n) (right : Fin l → Fin n) (retain : Fin q → Fin n)
    (x : Fin q → Bool) :
    Member (compose a b left right retain) x ↔
      ∃ z : Fin n → Bool, Member a (z ∘ left) ∧ Member b (z ∘ right) ∧ z ∘ retain = x := by
  cases a with
  | none => simp [compose, Member]
  | some s =>
    cases b with
    | none => simp [compose, Member]
    | some t =>
      rw [compose, summarize_correct]
      simp only [List.forall_mem_append, Summary.constraints_correct, and_assoc]
      simp [Member]

/-- Rebase the selected slots directly. The old representative need not survive. -/
def project (s : Option (Summary k)) (retain : Fin q → Fin k) : Option (Summary q) :=
  s.map fun t => normalize (fun i => t.rows[(retain i).val])

theorem project_correct (s : Option (Summary k)) (retain : Fin q → Fin k) (x : Fin q → Bool) :
    Member (project s retain) x ↔
      ∃ z : Fin k → Bool, Member s z ∧ z ∘ retain = x := by
  cases s with
  | none => simp [project, Member]
  | some s =>
    have hm {a : Nat} (t : Summary a) (row : Fin a → Bool) :
        Member (some t) row ↔ t.member row := by simp [Member]
    rw [project, Option.map_some, hm, normalize_member]
    simp only [hm, Summary.member_iff_fits]
    constructor
    · rintro ⟨seed, h⟩
      exact ⟨fun i => seed s.rows[i.val].root ^^ s.rows[i.val].offset,
        ⟨seed, fun _ => rfl⟩, funext fun i => (h i).symm⟩
    · rintro ⟨z, ⟨seed, h⟩, rfl⟩
      exact ⟨seed, fun i => h (retain i)⟩

#print axioms compose_correct
#print axioms project_correct

end Incidence.AffineSummary
