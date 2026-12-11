module

public import CRT.Complexity.Escape
public import CRT.Algebraic.Deformation.Lifting.ExactImage
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section

namespace CRT.Escape.Examples

open Set
open Incidence.ProductWitnessTangent Incidence.ProjectiveProductPrograms
open Incidence.MELMultivariateArithmetic Incidence.MELMultivariateFiltration

theorem unbounded_nat : ∀ k : ℕ, ∃ n : ℕ, k < n := fun k => ⟨k + 1, Nat.lt_succ_self k⟩

theorem empty_domain {X F : Type*} [IsEmpty X] [TopologicalSpace F]
    (i : X → F) (r : X → ℕ) :
    locus i r = ∅ :=
  locus_eq_empty_of_bounded i ⟨0, fun x => isEmptyElim x⟩

theorem singleton_escape : locus (fun _ : ℕ => ()) id = {()} := by
  have h := (locus_nonempty_iff (fun _ : ℕ => ()) id).mpr unbounded_nat
  obtain ⟨p, hp⟩ := h
  cases p
  ext p
  cases p
  simp [hp]

theorem singleton_no_escape : locus (fun _ : ℕ => ()) (fun _ => 0) = ∅ :=
  locus_eq_empty_of_bounded _ ⟨0, fun _ => le_rfl⟩

/-- The same observation preserves escape with its original rank and loses
it when every observed object is charged zero. -/
theorem singleton_rank_forgetting :
    ¬ Controls (id : ℕ → ℕ) (fun _ : Unit => 0) (fun _ => ()) := by
  intro h
  obtain ⟨l, hl⟩ := h 0
  exact (Nat.lt_irrefl 0) (hl (l + 1) (Nat.lt_succ_self l))

/-- The same unbounded rank has no escape in the discrete ambient space. -/
theorem nat_discrete_no_escape : locus (id : ℕ → ℕ) id = ∅ := by
  apply (locus_eq_empty_iff_locally_bounded _ _).mpr
  intro n
  exact ⟨{n}, n, isOpen_discrete _, rfl, fun x hx => le_of_eq hx⟩

theorem nat_onePoint_escape :
    locus (fun n : ℕ => (n : OnePoint ℕ)) id = {OnePoint.infty} := by
  have h := (locus_nonempty_iff (fun n : ℕ => (n : OnePoint ℕ)) id).mpr unbounded_nat
  have hn (n : ℕ) : (n : OnePoint ℕ) ∉ locus (fun n : ℕ => (n : OnePoint ℕ)) id := by
    intro hn
    let V : Set (OnePoint ℕ) := (fun m : ℕ => (m : OnePoint ℕ)) '' {n}
    have ho : IsOpen V := OnePoint.isOpen_image_coe.mpr (isOpen_discrete _)
    have hm : (n : OnePoint ℕ) ∈ V := mem_image_of_mem _ rfl
    obtain ⟨x, hx, hr⟩ := (mem_locus_iff _ _ _).mp hn V ho hm n
    obtain ⟨m, hm, he⟩ := hx
    have hmn : m = n := hm
    have hmx : m = x := OnePoint.coe_injective he
    exact (Nat.lt_irrefl n) (by simpa only [← hmx, hmn, id_eq] using hr)
  have hs : locus (fun n : ℕ => (n : OnePoint ℕ)) id ⊆ {OnePoint.infty} := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => rfl
    | coe n => exact (hn n hp).elim
  obtain ⟨p, hp⟩ := h
  have he : p = OnePoint.infty := hs hp
  subst p
  exact Subset.antisymm hs (singleton_subset_iff.mpr hp)

/-- A constant observation can carry the escape point if its witness rank
is retained along the comparison. The map itself is continuous and many-to-one. -/
theorem collapse_preserves_escape_with_rank :
    (fun _ : OnePoint ℕ => ()) '' locus (fun n : ℕ => (n : OnePoint ℕ)) id =
      locus (fun _ : ℕ => ()) id :=
  image_locus_eq continuous_const (fun _ => rfl) Function.surjective_id
    (Controls.id _) (Controls.id _)

theorem collapse_fails_with_zero_rank :
    ¬ ((fun _ : OnePoint ℕ => ()) '' locus (fun n : ℕ => (n : OnePoint ℕ)) id ⊆
      locus (id : Unit → Unit) (fun _ => 0)) := by
  intro h
  have hp : OnePoint.infty ∈ locus (fun n : ℕ => (n : OnePoint ℕ)) id := by
    rw [nat_onePoint_escape]
    rfl
  have hu := h (mem_image_of_mem (fun _ => ()) hp)
  rw [locus_eq_empty_of_bounded _ ⟨0, fun _ => le_rfl⟩] at hu
  exact hu

/-- Pack the product count with the actual indexed witness. -/
abbrev CountedProgram := Σ n : ℕ, TupleProgram 1 n Unit

def paddedZero : (n : ℕ) → TupleProgram 1 n Unit
  | 0 => ⟨.empty, fun _ => 0⟩
  | n + 1 => padProgram (paddedZero n)

theorem paddedZero_output (n : ℕ) : (paddedZero n).output = 0 := by
  induction n with
  | zero =>
    funext u
    simp [paddedZero, TupleProgram.output, Program.output, AffineForm.eval]
  | succ n ih =>
    change (padProgram (paddedZero n)).output = _
    rw [padProgram_output, ih]

/-- The domain contains actual stored witnesses for one fixed observable. -/
def ZeroWitness := {p : CountedProgram // p.2.output = 0}

def storedProducts (p : ZeroWitness) : ℕ := p.val.1

theorem zeroWitness_rank_surjective : Function.Surjective storedProducts :=
  fun n => ⟨⟨⟨n, paddedZero n⟩, paddedZero_output n⟩, rfl⟩

/-- The image admits exactly one observable, represented in its singleton
type. Rank is still the stored product count of each preimage witness. -/
theorem zeroWitness_escape : locus (fun _ : ZeroWitness => ()) storedProducts = {()} := by
  have h := (locus_nonempty_iff (fun _ : ZeroWitness => ()) storedProducts).mpr fun k => by
    obtain ⟨p, hp⟩ := zeroWitness_rank_surjective (k + 1)
    exact ⟨p, by rw [hp]; exact Nat.lt_succ_self k⟩
  obtain ⟨p, hp⟩ := h
  cases p
  ext p
  cases p
  simp [hp]

/-- Zero products already suffice in the existing exact output filtration.
Since budgets are natural, zero is the intrinsic minimum for this output. -/
theorem zero_output_least_budget : IsLeast {k | (0 : Unit → Polynomials 1) ∈ ExactOutput 1 k Unit} 0 :=
  ⟨⟨paddedZero 0, paddedZero_output 0⟩, fun _ _ => Nat.zero_le _⟩

theorem zeroWitness_no_escape_at_intrinsic_budget :
    locus (fun _ : ZeroWitness => ()) (fun _ => 0) = ∅ :=
  locus_eq_empty_of_bounded _ ⟨0, fun _ => le_rfl⟩

end CRT.Escape.Examples
