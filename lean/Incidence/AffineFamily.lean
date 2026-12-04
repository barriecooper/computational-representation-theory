module

public import Incidence.AffineCanonical
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

namespace Incidence.AffineSummary

/-- Idempotent least-representative maps are precisely partitions in slot order. -/
abbrev RootMap (k : Nat) := {r : Fin k → Fin k // (∀ i, r (r i) = r i) ∧ ∀ i, r i ≤ i}
abbrev Nonroot (r : RootMap k) := {i : Fin k // r.val i ≠ i}
abbrev CanonicalTable (k : Nat) := {s : Summary k // s.Canonical}
abbrev Parameters (k : Nat) := Σ r : RootMap k, Nonroot r → Bool

def fromParameters (p : Parameters k) : CanonicalTable k :=
  let r := p.1
  let b (i : Fin k) := if h : r.val i ≠ i then p.2 ⟨i, h⟩ else false
  let rows := Vector.ofFn fun i => (⟨r.val i, b i⟩ : Slot k)
  ⟨⟨rows, fun i => by simp [rows, b, r.property.1 i]⟩,
    fun i => by simpa only [Summary.root, rows, Vector.getElem_ofFn] using r.property.2 i⟩

@[simp] theorem fromParameters_root (p : Parameters k) (i : Fin k) :
    (fromParameters p).val.root i = p.1.val i := by
  simp [Summary.root, fromParameters]

@[simp] theorem fromParameters_offset (p : Parameters k) (i : Nonroot p.1) :
    (fromParameters p).val.offset i.val = p.2 i := by
  simp [Summary.offset, fromParameters, i.property]

theorem fromParameters_injective (k : Nat) : Function.Injective (fromParameters (k := k)) := by
  rintro ⟨r, b⟩ ⟨t, c⟩ he
  have eq : r = t := by
    apply Subtype.ext
    funext i
    have h := congrArg (fun s : CanonicalTable k => s.val.root i) he
    simpa only [fromParameters_root] using h
  subst t
  congr 1
  funext i
  have h := congrArg (fun s : CanonicalTable k => s.val.offset i.val) he
  simpa only [fromParameters_offset] using h

theorem fromParameters_surjective (k : Nat) : Function.Surjective (fromParameters (k := k)) := by
  intro s
  let r : RootMap k :=
    ⟨s.val.root, ⟨fun i => (s.val.normalized i).1, s.property⟩⟩
  let b : Nonroot r → Bool := fun i => s.val.offset i.val
  refine ⟨⟨r, b⟩, Subtype.ext (Summary.eq_of_rows ?_)⟩
  apply Vector.ext
  intro i hi
  let v : Fin k := ⟨i, hi⟩
  change (fromParameters ⟨r, b⟩).val.rows[v.val] = s.val.rows[v.val]
  by_cases h : r.val v ≠ v
  · have eq := fromParameters_offset ⟨r, b⟩ (⟨v, h⟩ : Nonroot r)
    change (fromParameters ⟨r, b⟩).val.offset v = s.val.offset v at eq
    calc
      (fromParameters ⟨r, b⟩).val.rows[v.val] =
          ⟨(fromParameters ⟨r, b⟩).val.root v, (fromParameters ⟨r, b⟩).val.offset v⟩ := rfl
      _ = s.val.rows[v.val] := by rw [fromParameters_root, eq]
  · have hr : s.val.root v = v := of_not_not h
    have hz := (s.val.normalized v).2
    change s.val.offset (s.val.root v) = false at hz
    rw [hr] at hz
    calc
      (fromParameters ⟨r, b⟩).val.rows[v.val] =
          ⟨r.val v, false⟩ := by simp [fromParameters, h]
      _ = ⟨s.val.root v, s.val.offset v⟩ := by rw [hz]
      _ = s.val.rows[v.val] := rfl

noncomputable def parametersEquiv (k : Nat) : Parameters k ≃ CanonicalTable k :=
  Equiv.ofBijective _ ⟨fromParameters_injective k, fromParameters_surjective k⟩

/-- Distinct relations range over all finite graphs and boundary maps, including hidden vertices. -/
def GraphRelation (k : Nat) := {p : (Fin k → Bool) → Prop //
  ∃ (n : Nat) (es : List (Edge n)) (boundary : Fin k → Fin n),
    ∀ x, p x ↔ ∃ z : Fin n → Bool, (∀ e ∈ es, Holds e z) ∧ z ∘ boundary = x}

def tableOption (s : Option (CanonicalTable k)) : Option (Summary k) :=
  s.map Subtype.val

theorem tableOption_canonical (s : Option (CanonicalTable k)) : CanonicalOption (tableOption s) := by
  intro t h
  cases s with
  | none => simp [tableOption] at h
  | some s =>
    have h' : s.val = t := Option.some.inj h
    exact h' ▸ s.property

theorem tableOption_injective (k : Nat) : Function.Injective (tableOption (k := k)) := by
  intro s t h
  cases s <;> cases t <;> simp [tableOption] at h ⊢
  exact Subtype.ext h

theorem none_realized (k : Nat) (x : Fin k → Bool) :
    ¬ ∃ z : Fin 1 → Bool, (∀ e ∈ ([⟨0, 0, true⟩] : List (Edge 1)), Holds e z) ∧ z ∘ (fun _ => 0) = x := by
  rintro ⟨z, h, _⟩
  have he := h ⟨0, 0, true⟩ (by simp)
  simp [Holds] at he

def relationOfTable (s : Option (CanonicalTable k)) : GraphRelation k :=
  ⟨Member (tableOption s), by
    cases s with
    | none =>
      refine ⟨1, [⟨0, 0, true⟩], fun _ => 0, fun x => ?_⟩
      constructor
      · rintro ⟨_, h, _⟩
        cases h
      · exact fun hx => False.elim (none_realized k x hx)
    | some s =>
      refine ⟨k, s.val.constraints id, id, fun x => ?_⟩
      rw [← summarize_correct, canonical_realized s.val s.property]
      rfl⟩

theorem relationOfTable_injective (k : Nat) : Function.Injective (relationOfTable (k := k)) := by
  intro s t h
  apply tableOption_injective k
  apply canonical_option_unique (tableOption_canonical s) (tableOption_canonical t)
  intro x
  exact Iff.of_eq (congrArg (fun r : GraphRelation k => r.val x) h)

theorem relationOfTable_surjective (k : Nat) : Function.Surjective (relationOfTable (k := k)) := by
  intro r
  obtain ⟨n, es, boundary, hr⟩ := r.property
  let s := summarize es boundary
  let t : Option (CanonicalTable k) := s.pmap
    (fun v hv => ⟨v, summarize_canonical es boundary v hv⟩)
    (fun v hv => hv)
  have eq : tableOption t = s := by
    cases h : s with
    | none => simp [tableOption, t, h]
    | some v => simp [tableOption, t, h]
  refine ⟨t, Subtype.ext (funext fun x => propext ?_)⟩
  change Member (tableOption t) x ↔ r.val x
  rw [eq]
  exact (summarize_correct es boundary x).trans (hr x).symm

noncomputable def relationEquiv (k : Nat) : Option (CanonicalTable k) ≃ GraphRelation k :=
  Equiv.ofBijective _ ⟨relationOfTable_injective k, relationOfTable_surjective k⟩

theorem relation_count (k : Nat) [Fintype (RootMap k)] :
    Nat.card (GraphRelation k) = 1 + ∑ r : RootMap k, 2 ^ Nat.card (Nonroot r) := by
  classical
  have fin : Finite (CanonicalTable k) := Finite.of_equiv _ (parametersEquiv k)
  let := fin
  rw [← Nat.card_congr (relationEquiv k), Finite.card_option, ← Nat.card_congr (parametersEquiv k)]
  rw [Nat.card_sigma, Nat.add_comm]
  apply congrArg (fun n : Nat => 1 + n)
  apply Finset.sum_congr rfl
  intro r _
  simp

/-- A fixed-length exact membership code must distinguish all relations in the family. -/
theorem fixed_code_bound (k b : Nat) (code : GraphRelation k → (Fin b → Bool))
    (query : (Fin b → Bool) → (Fin k → Bool) → Bool)
    (exactQuery : ∀ r x, query (code r) x = true ↔ r.val x) :
    Nat.card (GraphRelation k) ≤ 2 ^ b := by
  have inj : Function.Injective code := by
    intro r s h
    apply Subtype.ext
    funext x
    exact propext ((exactQuery r x).symm.trans (h ▸ exactQuery s x))
  simpa [Nat.card_fun] using (Nat.card_le_card_of_injective code inj)

/-- Pair each right slot with an arbitrary left slot, leaving left slots as roots. -/
def halfRoots (f : Fin m → Fin m) : RootMap (m + m) :=
  let r := Fin.addCases (Fin.castAdd m) (Fin.castAdd m ∘ f)
  ⟨r, ⟨fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [r]
    · simp only [r, Fin.addCases_right, Function.comp_apply, Fin.addCases_left]
    , fun i => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [r]
      · simp only [r, Fin.addCases_right, Function.comp_apply]
        exact Fin.le_iff_val_le_val.mpr (Nat.le_trans (f j).isLt.le (Nat.le_add_right m j.val))⟩⟩

theorem halfRoots_right (f : Fin m → Fin m) (i : Fin m) :
    (halfRoots f).val (Fin.natAdd m i) = Fin.castAdd m (f i) :=
  by simp only [halfRoots, Fin.addCases_right, Function.comp_apply]

theorem halfRoots_injective (m : Nat) : Function.Injective (halfRoots (m := m)) := by
  intro f g h
  funext i
  have eq := congrArg (fun r : RootMap (m+m) => r.val (Fin.natAdd m i)) h
  rw [halfRoots_right, halfRoots_right] at eq
  exact Fin.ext (congrArg (fun z : Fin (m+m) => z.val) eq)

def halfFamily (f : Fin m → Fin m) : GraphRelation (m+m) :=
  relationOfTable (some (fromParameters ⟨halfRoots f, fun _ => false⟩))

theorem halfFamily_injective (m : Nat) : Function.Injective (halfFamily (m := m)) := by
  intro f g h
  have hs := Option.some.inj (relationOfTable_injective (m+m) h)
  have hp := fromParameters_injective (m+m) hs
  exact halfRoots_injective m (congrArg Sigma.fst hp)

theorem half_family_bound (m b : Nat) (code : GraphRelation (m+m) → (Fin b → Bool))
    (query : (Fin b → Bool) → (Fin (m+m) → Bool) → Bool)
    (exactQuery : ∀ r x, query (code r) x = true ↔ r.val x) : m ^ m ≤ 2 ^ b := by
  let : Finite (CanonicalTable (m+m)) := Finite.of_equiv _ (parametersEquiv (m+m))
  let : Finite (GraphRelation (m+m)) := Finite.of_equiv _ (relationEquiv (m+m))
  have h := Nat.card_le_card_of_injective halfFamily (halfFamily_injective m)
  exact (by simpa [Nat.card_fun] using h : m ^ m ≤ _).trans
    (fixed_code_bound _ _ code query exactQuery)

#print axioms relationEquiv
#print axioms relation_count
#print axioms fixed_code_bound
#print axioms half_family_bound

end Incidence.AffineSummary
