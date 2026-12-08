module

public import CRT.Analytic.MEL.Circuit
public import CRT.Analytic.Sections
public import CRT.Analytic.Sections.Log

@[expose] public section

namespace Incidence
open Set Complex Polynomial
open scoped ENat Topology

namespace MELCircuit

/-- A chain with one input and one gate per step. Both multiplication ports
select the preceding vertex, so each multiplication squares a shared value. -/
def chain {n : ℕ} (op : Fin n → MELGate) (s : Fin n → ℂˣ) : MELCircuit (Fin (n + 1)) where
  dag :=
    { rankBound := n + 1
      rank := id
      node := Fin.cases (.input ()) (fun i => .gate (op i) (op i).arity)
      operand := fun v _ => Fin.cases 0 Fin.castSucc v
      operand_lt := by
        intro v i
        refine Fin.cases ?_ (fun j => ?_) v i
        · exact fun j => j.elim0
        · intro _
          exact Nat.lt_succ_self j.val
      outputCount := 1
      output := fun _ => Fin.last n }
  arity_eq := by
    intro v op' k
    refine Fin.cases ?_ (fun i => ?_) v
    · simp
    · simp only [Fin.cases_succ, OperandNode.gate.injEq]
      rintro ⟨rfl, rfl⟩
      rfl
  singleOutput := rfl
  scale := fun v _ => Fin.cases 1 s v
  outputScale := 1

theorem chain_cost {n : ℕ} (op : Fin n → MELGate) (s : Fin n → ℂˣ) :
    (chain op s).dag.storedGateCount = n := by
  let e : Fin n ≃ (chain op s).dag.Gate :=
    { toFun := fun i => ⟨i.succ, by simp [chain, OperandNode.isGate]⟩
      invFun := fun g => g.val.pred (by
        intro h
        have hg := g.property
        rw [h] at hg
        simp [chain, OperandNode.isGate] at hg)
      left_inv := by intro i; simp
      right_inv := by intro g; apply Subtype.ext; simp }
  rw [OperandDAG.storedGateCount, ← Nat.card_congr e, Nat.card_fin]

def ChainStep (op : MELGate) (w z : ℂ) : Prop :=
  match op with
  | .mul => z = w * w
  | .exp => z = exp w
  | .log => exp z = w

def chain_assignment {n : ℕ} {U : Set ℂ} {f : ℂ → ℂ}
    (op : Fin n → MELGate) (s : Fin n → ℂˣ) (a : Fin (n + 1) → ℂ → ℂ)
    (hh : ∀ v, DifferentiableOn ℂ (a v) U)
    (hinput : EqOn (a 0) id U)
    (hstep : ∀ i x, x ∈ U → ChainStep (op i) ((s i : ℂ) * a i.castSucc x) (a i.succ x))
    (hout : EqOn (a (Fin.last n)) f U) : (chain op s).Assignment U f := by
  refine ⟨a, fun v _ => hh v, ?_, ?_⟩
  · intro v _ x hx
    refine Fin.cases ?_ (fun i => ?_) v
    · have hi : a 0 x = x := hinput hx
      constructor <;> simp [chain, hi]
    · have hs := hstep i x hx
      cases ho : op i <;> simp [ChainStep, ho] at hs <;>
        constructor <;> simp [chain, arg, ho, hs]
  · intro x hx
    simpa [output, chain] using hout hx

theorem chain_within {n : ℕ} {U : Set ℂ} {f : ℂ → ℂ}
    (op : Fin n → MELGate) (s : Fin n → ℂˣ) (a : Fin (n + 1) → ℂ → ℂ)
    (hh : ∀ v, DifferentiableOn ℂ (a v) U)
    (hinput : EqOn (a 0) id U)
    (hstep : ∀ i x, x ∈ U → ChainStep (op i) ((s i : ℂ) * a i.castSucc x) (a i.succ x))
    (hout : EqOn (a (Fin.last n)) f U) : melClass.Within U f n :=
  ⟨⟨_, chain op s⟩, ⟨chain_assignment op s a hh hinput hstep hout⟩, (chain_cost op s).le⟩

end MELCircuit

/-- The fixed log-exp circuit for a positive power. -/
noncomputable def melLogPowerCircuit {m : ℕ} (hm : m ≠ 0) : MELCircuit (Fin 3) :=
  MELCircuit.chain ![.log, .exp] ![1, Units.mk0 (m : ℂ) (by exact_mod_cast hm)]

/-- An actual assignment of the fixed circuit with the supplied logarithm on wire one. -/
noncomputable def melLogPowerAssignment {m : ℕ} (hm : m ≠ 0) {U : Set ℂ} {l : ℂ → ℂ}
    (hl : IsHolomorphicSection exp U l) :
    (melLogPowerCircuit hm).Assignment U (fun z => z ^ m) := by
  let a : Fin 3 → ℂ → ℂ := ![id, l, fun z => z ^ m]
  unfold melLogPowerCircuit
  apply MELCircuit.chain_assignment _ _ a
  · intro v
    fin_cases v
    · exact differentiableOn_id
    · exact hl.1
    · exact differentiableOn_id.pow _
  · exact fun _ _ => rfl
  · intro i z hz
    fin_cases i
    · simpa [MELCircuit.ChainStep, a] using hl.2 hz
    · change z ^ m = exp ((m : ℂ) * l z)
      rw [exp_nat_mul, show exp (l z) = z from hl.2 hz]
  · exact fun _ _ => rfl

theorem mel_power_within_two_of_log {m : ℕ} (hm : m ≠ 0) {U : Set ℂ}
    (h : HasLogSection U) : melClass.Within U (fun z => z ^ m) 2 := by
  obtain ⟨l, hl, he⟩ := h
  exact ⟨⟨_, melLogPowerCircuit hm⟩, ⟨melLogPowerAssignment hm ⟨hl, he⟩⟩,
    (MELCircuit.chain_cost _ _).le⟩

theorem melLogPowerAssignment_value {m : ℕ} (hm : m ≠ 0) {U : Set ℂ} {l : ℂ → ℂ}
    (hl : IsHolomorphicSection exp U l) :
    (melLogPowerAssignment hm hl).value = ![id, l, fun z => z ^ m] := rfl

theorem mel_power_local_upper {m : ℕ} (hm : m ≠ 0) {x : ℂ} (hx : x ∈ punctured) :
    melClass.LocallyWithin punctured (fun z => z ^ m) x 2 := by
  obtain ⟨U, ho, hxU, hsub, h⟩ := local_log_section hx
  exact ⟨⟨U, ho, hxU, hsub⟩, mel_power_within_two_of_log hm h⟩

theorem mel_identity_cost (U : Set ℂ) : melClass.intrinsic U id = 0 := by
  apply le_antisymm _ bot_le
  apply (melClass.intrinsic_le_iff (n := 0)).mpr
  exact MELCircuit.chain_within (n := 0) Fin.elim0 Fin.elim0 (fun _ => id)
    (fun _ => differentiableOn_id) (fun _ _ => rfl) (fun i => i.elim0) (fun _ _ => rfl)

end Incidence
