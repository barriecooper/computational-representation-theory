module

public import CRT.Complexity.QuantitativeEscape
public import CRT.Algebraic.Deformation.Lifting.ExactImage
public import CRT.Algebraic.Deformation.Replay

/-!
# Padding without changing the answer

Adding unused products raises the stored count without changing the output tuple. This gives
a control for interpreting escape loci. A large marked implementation can have an observable
with a cheap alternative.
-/

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open CRT.Escape

abbrev CountedTuple (r : ℕ) (ι : Type) := Σ k : ℕ, TupleProgram r k ι

def CountedTuple.products (p : CountedTuple r ι) : ℕ := p.1

noncomputable def CountedTuple.observe (p : CountedTuple r ι) : ι → Polynomials r := p.2.output

def padBy : (k : ℕ) → TupleProgram r t ι → TupleProgram r (t + k) ι
  | 0, p => p
  | k + 1, p => padProgram (padBy k p)

/-- Iterate unused product insertion while transporting all readout indices. Every output
polynomial is preserved, regardless of how many slots are appended. -/
theorem padBy_output (k : ℕ) (p : TupleProgram r t ι) : (padBy k p).output = p.output := by
  induction k with
  | zero => rfl
  | succ k ih => exact (padProgram_output (padBy k p)).trans ih

def CountedTuple.pad (k : ℕ) (p : CountedTuple r ι) : CountedTuple r ι :=
  ⟨p.products + k, padBy k p.2⟩

def CountedTuple.replay (source : Program s k) (T : Fin r → AffineForm s k)
    (p : CountedTuple r ι) : CountedTuple s ι :=
  ⟨k + p.products, replayTuple source T p.2⟩

def CountedTuple.pull (T : AffineCoordinates r s ℂ) (p : CountedTuple r ι) :
    CountedTuple s ι := ⟨p.products, T.pullTuple p.2⟩

def CountedTuple.mixBy [Fintype ι] (A : Matrix κ ι ℂ) (p : CountedTuple r ι) :
    CountedTuple r κ := ⟨p.products, mixReadouts p.2 A⟩

@[simp] theorem CountedTuple.pad_products (k : ℕ) (p : CountedTuple r ι) :
    (p.pad k).products = p.products + k := rfl

@[simp] theorem CountedTuple.replay_products (source : Program s k) (T : Fin r → AffineForm s k)
    (p : CountedTuple r ι) :
    (p.replay source T).products = k + p.products := rfl

@[simp] theorem CountedTuple.pull_products (T : AffineCoordinates r s ℂ) (p : CountedTuple r ι) :
    (p.pull T).products = p.products := rfl

@[simp] theorem CountedTuple.mixBy_products [Fintype ι] (A : Matrix κ ι ℂ)
    (p : CountedTuple r ι) : (p.mixBy A).products = p.products := rfl

theorem CountedTuple.pad_observe (k : ℕ) (p : CountedTuple r ι) :
    (p.pad k).observe = p.observe := padBy_output k p.2

theorem CountedTuple.replay_observe (source : Program s k) (T : Fin r → AffineForm s k)
    (p : CountedTuple r ι) :
    (p.replay source T).observe = fun i => replaySubstitution source T (p.observe i) :=
  funext (replay_output source T p.2)

theorem CountedTuple.pull_observe (T : AffineCoordinates r s ℂ) (p : CountedTuple r ι) :
    (p.pull T).observe = fun i => T.substitution (p.observe i) := funext (T.output_pull p.2)

theorem CountedTuple.mixBy_observe [Fintype ι] (A : Matrix κ ι ℂ) (p : CountedTuple r ι) :
    (p.mixBy A).observe = mix A p.observe := mixReadouts_output p.2 A

/-- The comparison uses identity on a common space of observations.
Padding translates the closed tails on the family of padded witnesses. -/
theorem CountedTuple.pad_closedTail {F : Type*} [TopologicalSpace F]
    (observe : (ι → Polynomials r) → F) (k n : ℕ) :
    closedTail (observe ∘ CountedTuple.observe ∘ CountedTuple.pad k)
      (CountedTuple.products ∘ CountedTuple.pad k) (n + k) =
    closedTail (observe ∘ CountedTuple.observe) CountedTuple.products n := by
  have he : observe ∘ CountedTuple.observe ∘ CountedTuple.pad k =
      observe ∘ CountedTuple.observe :=
    funext fun p => congrArg observe (CountedTuple.pad_observe k p)
  rw [he]
  exact closedTail_rank_add _ _ _ _

theorem CountedTuple.pad_controls (r k : ℕ) (ι : Type) :
    Controls (products (r := r) (ι := ι)) products (pad k) ∧
      Controls (products ∘ pad (r := r) (ι := ι) k) products id :=
  controls_of_exact_add k (fun _ => rfl)

theorem CountedTuple.replay_controls (source : Program s k) (T : Fin r → AffineForm s k) :
    Controls (products (ι := ι)) products (replay source T) ∧
      Controls (products ∘ replay (ι := ι) source T) products id :=
  controls_of_exact_add k (fun _ => Nat.add_comm _ _)

theorem CountedTuple.pull_controls (T : AffineCoordinates r s ℂ) :
    Controls (products (ι := ι)) products (pull T) ∧
      Controls (products ∘ pull (ι := ι) T) products id :=
  controls_of_exact_add 0 (fun _ => rfl)

theorem CountedTuple.mixBy_controls (r : ℕ) [Fintype ι] (A : Matrix κ ι ℂ) :
    Controls products products (mixBy (r := r) A) ∧
      Controls (products ∘ mixBy (r := r) A) products id :=
  controls_of_exact_add 0 (fun _ => rfl)

theorem CountedTuple.products_surjective :
    Function.Surjective (products (r := r) (ι := ι)) := by
  intro n
  let empty : TupleProgram r 0 ι := ⟨.empty, fun _ => 0⟩
  exact ⟨⟨0 + n, padBy n empty⟩, Nat.zero_add n⟩

theorem CountedTuple.pad_majorants (r c : ℕ) (ι : Type) (k : ℕ) :
    (pad_controls r c ι).1.majorant k = k - c ∧
      (pad_controls r c ι).2.majorant k = k + c :=
  majorants_of_exact_add (s := products) (f := pad (r := r) (ι := ι) c) c
    (fun _ => rfl) products_surjective k

theorem CountedTuple.replay_majorants (source : Program s c)
    (T : Fin r → AffineForm s c) (ι : Type) (k : ℕ) :
    (replay_controls (ι := ι) source T).1.majorant k = k - c ∧
      (replay_controls (ι := ι) source T).2.majorant k = k + c :=
  majorants_of_exact_add c (fun _ => Nat.add_comm _ _) products_surjective k

def AttainableOutput (r : ℕ) (ι : Type) :=
  {v : ι → Polynomials r // ∃ k, v ∈ ExactOutput r k ι}

/-- The least budget of an attainable output. The subtype carries the
existence proof needed to take a natural-valued minimum. -/
noncomputable def AttainableOutput.minimum (v : AttainableOutput r ι) : ℕ := by
  classical
  exact Nat.find v.property

theorem AttainableOutput.minimum_mem (v : AttainableOutput r ι) :
    v.val ∈ ExactOutput r v.minimum ι := by
  classical
  exact Nat.find_spec v.property

theorem AttainableOutput.minimum_le_iff (v : AttainableOutput r ι) (k : ℕ) :
    v.minimum ≤ k ↔ v.val ∈ ExactOutput r k ι := by
  classical
  exact ⟨fun h => exactOutput_mono r ι h v.minimum_mem, Nat.find_min' v.property⟩

noncomputable def AttainableOutput.pull (T : AffineCoordinates r s ℂ) (v : AttainableOutput r ι) :
    AttainableOutput s ι :=
  ⟨fun i => T.substitution (v.val i), ⟨v.minimum, exactOutput_substitution T v.minimum_mem⟩⟩

theorem AttainableOutput.minimum_pull_le (T : AffineCoordinates r s ℂ)
    (v : AttainableOutput r ι) : (v.pull T).minimum ≤ v.minimum :=
  ((v.pull T).minimum_le_iff _).mpr (exactOutput_substitution T v.minimum_mem)

noncomputable def AttainableOutput.mixBy [Fintype ι] (A : Matrix κ ι ℂ)
    (v : AttainableOutput r ι) : AttainableOutput r κ :=
  ⟨mix A v.val, ⟨v.minimum, exactOutput_mix A v.minimum_mem⟩⟩

theorem AttainableOutput.minimum_mixBy_le [Fintype ι] (A : Matrix κ ι ℂ)
    (v : AttainableOutput r ι) : (v.mixBy A).minimum ≤ v.minimum :=
  ((v.mixBy A).minimum_le_iff _).mpr (exactOutput_mix A v.minimum_mem)

theorem AttainableOutput.minimum_mixBy_eq [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) (h : B * A = 1) (v : AttainableOutput r ι) :
    (v.mixBy A).minimum = v.minimum := by
  apply le_antisymm (minimum_mixBy_le A v)
  have he : (v.mixBy A).mixBy B = v := by
    apply Subtype.ext
    change mix B (mix A v.val) = v.val
    rw [← mix_mul, h, mix_one]
  simpa only [he] using minimum_mixBy_le B (v.mixBy A)

theorem AttainableOutput.minimum_pull_eq (T : AffineCoordinates r s ℂ)
    (S : AffineCoordinates s r ℂ) (v : AttainableOutput r ι)
    (h : ∀ i, S.substitution (T.substitution (v.val i)) = v.val i) :
    (v.pull T).minimum = v.minimum := by
  apply le_antisymm (minimum_pull_le T v)
  have he : (v.pull T).pull S = v := Subtype.ext (funext h)
  simpa only [he] using minimum_pull_le S (v.pull T)

theorem exactOutput_replay (source : Program s k) (T : Fin r → AffineForm s k)
    {v : ι → Polynomials r} (h : v ∈ ExactOutput r t ι) :
    (fun j => replaySubstitution source T (v j)) ∈ ExactOutput s (k + t) ι := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨replayTuple source T p, funext (replay_output source T p)⟩

noncomputable def AttainableOutput.replay (source : Program s k) (T : Fin r → AffineForm s k)
    (v : AttainableOutput r ι) : AttainableOutput s ι :=
  ⟨fun j => replaySubstitution source T (v.val j),
    ⟨k + v.minimum, exactOutput_replay source T v.minimum_mem⟩⟩

theorem AttainableOutput.minimum_replay_le (source : Program s k)
    (T : Fin r → AffineForm s k) (v : AttainableOutput r ι) :
    (v.replay source T).minimum ≤ k + v.minimum :=
  ((v.replay source T).minimum_le_iff _).mpr (exactOutput_replay source T v.minimum_mem)

noncomputable def CountedTuple.attained (p : CountedTuple r ι) : AttainableOutput r ι :=
  ⟨p.observe, ⟨p.products, p.2, rfl⟩⟩

theorem CountedTuple.minimum_le_products (p : CountedTuple r ι) :
    p.attained.minimum ≤ p.products :=
  (p.attained.minimum_le_iff _).mpr ⟨p.2, rfl⟩

/-- Every attainable observable has representatives at all budgets above
its minimum. All these representatives are actual padded programs. -/
theorem AttainableOutput.exists_counted_iff (v : AttainableOutput r ι) (k : ℕ) :
    (∃ p : CountedTuple r ι, p.attained = v ∧ p.products = k) ↔ v.minimum ≤ k := by
  rw [v.minimum_le_iff]
  constructor
  · rintro ⟨⟨n, p⟩, h, hk⟩
    change n = k at hk
    subst n
    exact ⟨p, congrArg Subtype.val h⟩
  · rintro ⟨p, hp⟩
    exact ⟨⟨k, p⟩, Subtype.ext hp, rfl⟩

theorem AttainableOutput.fibre_unbounded (v : AttainableOutput r ι) (l : ℕ) :
    ∃ p : CountedTuple r ι, p.attained = v ∧ l < p.products := by
  obtain ⟨p, hp, hk⟩ := (v.exists_counted_iff (max v.minimum (l + 1))).mpr (le_max_left _ _)
  exact ⟨p, hp, hk.symm ▸ (Nat.lt_succ_self l).trans_le (le_max_right _ _)⟩

theorem AttainableOutput.no_rank_reflection (v : AttainableOutput r ι) :
    ¬ Controls CountedTuple.products AttainableOutput.minimum (CountedTuple.attained (r := r) (ι := ι)) := by
  intro h
  obtain ⟨l, hl⟩ := h v.minimum
  obtain ⟨p, hp, hr⟩ := v.fibre_unbounded l
  exact (Nat.lt_irrefl _) (hp ▸ hl p hr)

end Incidence.ProductWitnessTangent
