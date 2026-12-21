module

public import CRT.Representations.Feedback.Branch

/-!
# Critical fees for replicated execution

An attainable resource table may be indexed by infinitely many witnesses.
Use `Envelope.value` for minimum base plus fee times extra copies. The
zero-copy comparator must exist. `critical` locates the first tie with
the best replica-free price, while `exclude` tests strictly higher fees.
For the two-chart fork see `Branch.first`.
-/

@[expose] public section

namespace Incidence

open scoped Classical

/-- Feasible alternatives with natural resources and a genuine single-copy option. -/
structure Envelope (A : Type) where
  base : A → ℕ
  copies : A → ℕ
  free : ∃ a, copies a = 0

namespace Envelope

variable {A : Type} (E : Envelope A)

/-- Affine tariff at a nonnegative integral fee. -/
def bill (p : ℕ) (a : A) := E.base a + p * E.copies a

/-- Some resource pair offers a finite bill at every price. -/
theorem possible (p : ℕ) : ∃ n, ∃ a, E.bill p a = n :=
  ⟨_,E.free.choose,rfl⟩

/-- The restricted set of charges is nonempty. -/
theorem possibleFree : ∃ n, ∃ a, E.copies a = 0 ∧ E.base a = n :=
  ⟨_,E.free.choose,E.free.choose_spec,rfl⟩

/-- The least realised tariff. No finiteness assumption on ranks is needed. -/
noncomputable def value (p : ℕ) := Nat.find (E.possible p)

/-- Minimum among zero-copy alternatives. -/
noncomputable def single := Nat.find E.possibleFree

/-- Every fee has a minimiser. -/
theorem attain (p : ℕ) : ∃ a, E.bill p a = E.value p := Nat.find_spec (E.possible p)

/-- A zero-copy minimiser of the restricted problem exists. -/
theorem witness : ∃ a, E.copies a = 0 ∧ E.base a = E.single := Nat.find_spec E.possibleFree

/-- Compare against any available alternative. -/
theorem le (p : ℕ) (a : A) : E.value p ≤ E.bill p a :=
  Nat.find_min' (E.possible p) ⟨a,rfl⟩

/-- Every zero-copy alternative bounds the restricted minimum. -/
theorem restricted (a : A) (h : E.copies a = 0) : E.single ≤ E.base a :=
  Nat.find_min' E.possibleFree ⟨a,h,rfl⟩

/-- Permitting copies never increases the optimum. -/
theorem cap (p : ℕ) : E.value p ≤ E.single := by
  obtain ⟨a,h,g⟩ := E.witness
  simpa [bill,h,g] using E.le p a

/-- Higher fees cannot decrease the minimum. -/
theorem mono {p q : ℕ} (h : p ≤ q) : E.value p ≤ E.value q := by
  obtain ⟨a,e⟩ := E.attain q
  rw [← e]
  exact (E.le p a).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

/-- Across distinct fees even arbitrary tie choices order the copy counts. -/
theorem order {p q : ℕ} (h : p < q) {a b : A}
    (ha : E.bill p a = E.value p) (hb : E.bill q b = E.value q) :
    E.copies b ≤ E.copies a := by
  have r := E.le p b
  have s := E.le q a
  unfold bill at *
  by_contra! lt
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_lt h
  rw [hd, Nat.add_mul, Nat.add_mul] at hb s
  have t := Nat.mul_le_mul_left d (Nat.le_of_lt lt)
  omega

/-- The middle optimiser bounds both neighbours, giving discrete concavity. -/
theorem concave (p : ℕ) : E.value p + E.value (p+2) ≤ 2 * E.value (p+1) := by
  obtain ⟨a,h⟩ := E.attain (p+1)
  have l := E.le p a
  have r := E.le (p+2) a
  simp only [bill,Nat.add_mul,one_mul] at l r h
  omega

/-- Equality means every positive-copy challenger pays at least the single price. -/
theorem test (p : ℕ) : E.value p = E.single ↔
    ∀ a, 0 < E.copies a → E.single ≤ E.bill p a := by
  constructor
  · intro h a _
    rw [← h]
    exact E.le p a
  intro h
  obtain ⟨a,e⟩ := E.attain p
  apply (E.cap p).antisymm
  rw [← e]
  by_cases z : E.copies a = 0
  · simpa [bill,z] using E.restricted a z
  · exact h a (by omega)

/-- Charging the entire single price per copy always suffices. -/
theorem eventually : ∃ p, E.value p = E.single := by
  refine ⟨E.single,(E.test _).mpr fun a ha => ?_⟩
  exact le_trans (by simpa using Nat.mul_le_mul_left E.single ha :
    E.single ≤ E.single * E.copies a) (Nat.le_add_left _ _)

/-- Least natural fee admitting a zero-copy optimum. -/
noncomputable def cutoff := Nat.find E.eventually

/-- At and above the threshold the restricted witness attains the optimum. -/
theorem critical (p : ℕ) : E.cutoff ≤ p ↔ E.value p = E.single := by
  constructor
  · intro h
    have e : E.value E.cutoff = E.single := Nat.find_spec E.eventually
    exact (E.cap p).antisymm (e ▸ E.mono h)
  · exact fun h => Nat.find_min' E.eventually h

/-- A positive-copy tie can survive at the threshold but never strictly above. -/
theorem exclude {p : ℕ} (h : E.cutoff < p) (a : A) (ha : E.bill p a = E.value p) :
    E.copies a = 0 := by
  obtain ⟨b,hb,g⟩ := E.witness
  have e : E.bill E.cutoff b = E.value E.cutoff := by
    rw [(E.critical _).mp le_rfl,bill,hb,g,mul_zero,add_zero]
  exact Nat.eq_zero_of_le_zero (hb ▸ E.order h e ha)

/-- Advantage is nonnegative by cap. -/
noncomputable def advantage (p : ℕ) := E.single - E.value p

/-- No loss is hidden by natural subtraction. -/
theorem advantage_eq (p : ℕ) : E.value p + E.advantage p = E.single :=
  Nat.add_sub_of_le (E.cap p)

end Envelope

namespace Replica

open Finset

variable {X I : Type} {d : X → X} [Fintype X] [Fintype I] (P : Replica d I)

/-- Zero measured extras means that every active site is its chart's output. -/
theorem single_of_zero (e : P.extras = 0) : P.Single := by
  intro i x hx
  by_contra ne
  have t : P.Multiple x := ⟨i,hx,ne⟩
  have pos : 0 < (univ.filter P.Multiple).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,t⟩⟩
  exact (Nat.ne_of_gt (pos.trans_le P.multiple_bound)) e

/-- All feasible plans on the same footprints. A supplied plan certifies
feasibility and its owner-only restriction supplies a zero-copy competitor. -/
noncomputable def fixed : Envelope {Q : Replica d I // Q.footprint = P.footprint} where
  base q := q.val.cost 0
  copies q := q.val.extras
  free := ⟨⟨P.thin P.owner P.runs,rfl⟩,zero _ (P.unique P.owner P.runs)⟩

/-- The resource-pair bill agrees exactly with the original protocol. -/
theorem agrees (p : ℕ) (q : {Q : Replica d I // Q.footprint = P.footprint}) :
    P.fixed.bill p q = q.val.cost p := by
  change q.val.cost 0 + p * q.val.extras = _
  rw [tariff,tariff,zero_mul,add_zero]

/-- The restricted price is attained by actual single execution. -/
theorem unreplicated :
    ∃ Q : Replica d I, Q.footprint = P.footprint ∧ Q.Single ∧ Q.cost 0 = P.fixed.single := by
  obtain ⟨q,e,g⟩ := P.fixed.witness
  exact ⟨q.val,q.property,q.val.single_of_zero e,g⟩

/-- Excess fan-out bounds the first sufficient fee. -/
theorem cutoff_bound (D : ℕ) (deg : ∀ x, (children d x).card ≤ D+1) :
    P.fixed.cutoff ≤ D := by
  apply (P.fixed.critical D).mpr
  apply (P.fixed.test D).mpr
  intro q _
  obtain ⟨Q,e,s,h⟩ := q.val.eliminate D deg
  rw [agrees]
  exact (P.fixed.restricted ⟨Q,e.trans q.property⟩ (Q.zero s)).trans h

/-- Bound the value of replication using the copy count of any optimiser.
Above the structural bound the advantage vanishes. -/
theorem saving (D p : ℕ) (deg : ∀ x, (children d x).card ≤ D+1)
    (q : {Q : Replica d I // Q.footprint = P.footprint})
    (opt : q.val.cost p = P.fixed.value p) :
    P.fixed.advantage p ≤ (D-p) * q.val.extras := by
  have e := P.fixed.advantage_eq p
  have u := (P.fixed.critical D).mp (P.cutoff_bound D deg)
  have t := P.fixed.le D q
  rw [agrees,tariff] at t
  rw [tariff] at opt
  have le := Nat.mul_le_mul_right q.val.extras (show D ≤ p + (D-p) by omega)
  rw [Nat.add_mul] at le
  omega

end Replica

namespace Branch

/-- Exact single-execution minimum over all ranks and both owner choices. -/
theorem single (m : ℕ) : (plan m false).fixed.single = m+3 := by
  obtain ⟨Q,e,s,h⟩ := (plan m false).unreplicated
  obtain ⟨a,b⟩ := profile Q e
  rw [Q.zero s] at b
  by_cases t : none ∈ Q.active false ∧ none ∈ Q.active true
  · simp [t] at b
  · rw [← h]; simpa [t] using a

/-- Full natural fee envelope, with both candidates available at a tie. -/
theorem value (m p : ℕ) : (plan m false).fixed.value p = min (m+3) (4+p) := by
  let P := plan m false
  have upper (b : Bool) :
      P.fixed.value p ≤ (plan m b).cost 0 + p * (plan m b).extras :=
    P.fixed.le p ⟨plan m b,rfl⟩
  have a := upper false
  have b := upper true
  rw [(examples m false).1,(examples m false).2] at a
  rw [(examples m true).1,(examples m true).2] at b
  obtain ⟨q,h⟩ := P.fixed.attain p
  change q.val.cost 0 + p * q.val.extras = P.fixed.value p at h
  obtain ⟨u,v⟩ := profile q.val q.property
  rw [u,v] at h
  change P.fixed.value p = _
  simp at a b
  split at h <;> simp at h <;> omega

/-- The first sufficient fee is m−1 for positive m. For one leaf per
side duplication can tie already at zero. -/
theorem first (m : ℕ) (pos : 1 ≤ m) : (plan m false).fixed.cutoff = m-1 := by
  have test (p : ℕ) := (plan m false).fixed.critical p
  simp only [value,single] at test
  have h := test (m-1)
  have g := test (plan m false).fixed.cutoff
  omega

end Branch
end Incidence
