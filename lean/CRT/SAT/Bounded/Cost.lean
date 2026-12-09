module

public import CRT.SAT.Bounded.Core

@[expose] public section

namespace Incidence.BoundedSAT.Tree

open Std.Sat

def nodes : Tree n → Nat
  | .leaf _ _ => 1
  | .fork _ _ l r => 1 + l.nodes + r.nodes

def edges : Tree n → Nat
  | .leaf _ _ => 0
  | .fork _ _ l r => 2 + l.edges + r.edges

theorem edges_eq (t : Tree n) : t.edges + 1 = t.nodes := by
  induction t with
  | leaf => rfl
  | fork _ _ _ _ ihl ihr =>
    simp only [edges, nodes] at *
    omega

def literals (cs : List (CNF.Clause (Fin n))) : Nat := (cs.map CNF.Clause.size).sum

theorem literals_append (cs ds : List (CNF.Clause (Fin n))) :
    literals (cs ++ ds) = literals cs + literals ds := by
  simp [literals, List.sum_append]

structure Work where
  candidates : Nat
  literalInspections : Nat
  pairTests : Nat
  bitComparisons : Nat
  deriving Repr

def Work.add (a b : Work) : Work :=
  ⟨a.candidates + b.candidates, a.literalInspections + b.literalInspections,
   a.pairTests + b.pairTests, a.bitComparisons + b.bitComparisons⟩

/-- Charge loop capacities, including the suffixes skipped by short-circuiting.
The join capacities use the lengths of the actual accepted child tables. -/
def charge (b : Bag n) (cs : List (CNF.Clause (Fin n))) : Work :=
  ⟨(rows b).length, literals cs * (rows b).length, 0, 0⟩

def joinCharge (b : Bag n) (child : Tree n) : Work :=
  let pairs := (rows b).length * child.table.length
  ⟨0, 0, pairs, (shared b child.bag).length * pairs⟩

/-- The accounting follows the same node and edge operands as the solver. -/
def work : Tree n → Work
  | .leaf b cs => charge b cs
  | .fork b cs l r =>
    (charge b cs).add ((joinCharge b l).add (joinCharge b r)) |>.add (l.work.add r.work)

theorem bag_length_le_width (t : Tree n) : t.bag.length ≤ t.width := by
  cases t with
  | leaf => exact Nat.le_refl _
  | fork => exact Nat.le_max_left _ _

theorem table_length (t : Tree n) : t.table.length ≤ (rows t.bag).length := by
  cases t with
  | leaf => exact List.length_filter_le ..
  | fork => exact List.length_filter_le ..

private theorem band {a k : Nat} (h : a ≤ k) : 2 ^ a ≤ 2 ^ k :=
  Nat.pow_le_pow_right (by decide) h

private theorem join_bound (b : Bag n) (child : Tree n) (k : Nat)
    (hb : b.length ≤ k) (hc : child.width ≤ k) :
    (joinCharge b child).pairTests ≤ 4 ^ k ∧
    (joinCharge b child).bitComparisons ≤ k * 4 ^ k := by
  have ht : child.table.length ≤ 2 ^ k := by
    calc
      _ ≤ (rows child.bag).length := table_length child
      _ = 2 ^ child.bag.length := rows_length _
      _ ≤ _ := band ((bag_length_le_width child).trans hc)
  have hp : (rows b).length * child.table.length ≤ 4 ^ k := by
    rw [show (4 : Nat) = 2 * 2 by decide, Nat.mul_pow, rows_length]
    exact Nat.mul_le_mul (band hb) ht
  have hs : (shared b child.bag).length ≤ k := (List.length_filter_le ..).trans hb
  exact ⟨hp, Nat.mul_le_mul hs hp⟩

theorem work_bounds (t : Tree n) (k : Nat) (h : t.width ≤ k) :
    t.work.candidates ≤ t.nodes * 2 ^ k ∧
    t.work.literalInspections ≤ literals t.clauses * 2 ^ k ∧
    t.work.pairTests ≤ t.edges * 4 ^ k ∧
    t.work.bitComparisons ≤ t.edges * (k * 4 ^ k) := by
  induction t with
  | leaf b cs =>
    simp only [width] at h
    simp only [work, charge, nodes, clauses, edges, rows_length, Nat.one_mul, Nat.zero_mul, le_refl,
      and_true]
    exact ⟨band h, Nat.mul_le_mul_left _ (band h)⟩
  | fork b cs l r ihl ihr =>
    obtain ⟨hb, hl, hr⟩ : b.length ≤ k ∧ l.width ≤ k ∧ r.width ≤ k := by
      simpa only [width, Nat.max_le] using h
    obtain ⟨hln, hll, hlp, hlb⟩ := ihl hl
    obtain ⟨hrn, hrl, hrp, hrb⟩ := ihr hr
    obtain ⟨hpl, hbl⟩ := join_bound b l k hb hl
    obtain ⟨hpr, hbr⟩ := join_bound b r k hb hr
    have hn := band hb
    have hLit := Nat.mul_le_mul_left (literals cs) hn
    simp only [work, Work.add, charge, clauses, literals_append, nodes, edges, rows_length,
      joinCharge, Nat.zero_add, Nat.add_zero, Nat.add_mul, Nat.one_mul]
    simp only [joinCharge, rows_length] at hpl hpr hbl hbr
    rw [show 2 * 4 ^ k = 4 ^ k + 4 ^ k by omega,
        show 2 * (k * 4 ^ k) = k * 4 ^ k + k * 4 ^ k by omega]
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- Finite polynomial bounds on the charged operations at logarithmic width. -/
theorem logarithmic_width_bounds (t : Tree n) (size c : Nat) (hs : size ≠ 0)
    (h : t.width ≤ c * size.log2) :
    t.work.candidates ≤ t.nodes * size ^ c ∧
    t.work.literalInspections ≤ literals t.clauses * size ^ c ∧
    t.work.pairTests ≤ t.edges * size ^ (c + c) ∧
    t.work.bitComparisons ≤ t.edges * (t.width * size ^ (c + c)) := by
  have hb : 2 ^ t.width ≤ size ^ c := calc
    _ ≤ 2 ^ (c * size.log2) := band h
    _ = (2 ^ size.log2) ^ c := Nat.pow_mul' ..
    _ ≤ _ := Nat.pow_le_pow_left ((Nat.le_log2 hs).mp (Nat.le_refl _)) _
  have hp : 4 ^ t.width ≤ size ^ (c + c) := by
    rw [show (4 : Nat) = 2 * 2 by decide, Nat.mul_pow, Nat.pow_add]
    exact Nat.mul_le_mul hb hb
  obtain ⟨hRows, hLit, hPairs, hBits⟩ := t.work_bounds t.width (Nat.le_refl _)
  exact ⟨hRows.trans (Nat.mul_le_mul_left _ hb), hLit.trans (Nat.mul_le_mul_left _ hb),
    hPairs.trans (Nat.mul_le_mul_left _ hp),
    hBits.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp))⟩

end Incidence.BoundedSAT.Tree
