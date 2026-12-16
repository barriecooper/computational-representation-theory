module

public import CRT.Foundations.DAG.Intrinsic
public import Mathlib.Data.Finset.Max

/-! # Local finiteness of the output unfolding -/

@[expose] public section

namespace Incidence.RootedPorts

open Relation
variable {V : Type*} {P : RootedPorts V}

def Path.length {v : V} : P.Path v → Nat
  | .root _ => 0
  | .step p _ => p.length + 1

/-- Positive dependency paths extend an output walk strictly in reverse. -/
theorem longer {a b : V} (e : TransGen P.toOperandPorts.Depends a b)
    (p : P.Path b) : ∃ q : P.Path a, p.length < q.length := by
  induction e with
  | single e =>
    obtain ⟨i,h⟩ := e
    exact ⟨.step p ⟨i,h⟩,Nat.lt_succ_self _⟩
  | tail _ e ih =>
    obtain ⟨i,h⟩ := e
    obtain ⟨q,k⟩ := ih (.step p ⟨i,h⟩)
    exact ⟨q,lt_trans (Nat.lt_succ_self _) k⟩

/-- Pumping a reachable cycle contradicts a longest path, even on infinite V. -/
theorem no_cycle {v : V} (a : P.Reachable v) [Finite (P.Path v)] :
    ¬ TransGen P.toOperandPorts.Depends v v := by
  intro e
  let := Fintype.ofFinite (P.Path v)
  obtain ⟨p⟩ := a
  obtain ⟨q,_,maximal⟩ := Finset.exists_max_image Finset.univ Path.length
    ⟨p,Finset.mem_univ p⟩
  obtain ⟨s,k⟩ := longer e q
  exact (Nat.not_lt_of_le (maximal s (Finset.mem_univ _))) k

/-- Count only reachable strict consumers. Unreachable cyclic components
contribute no paths and require no recursion. -/
theorem finite_iff [Finite V] :
    (∀ v, Finite (P.Path v)) ↔
      ∀ v, P.Reachable v → ¬ TransGen P.toOperandPorts.Depends v v := by
  classical
  refine ⟨fun h v a => no_cycle a, ?_⟩
  intro h
  let := Fintype.ofFinite V
  let above (v : V) := Finset.univ.filter fun w =>
    P.Reachable w ∧ TransGen P.toOperandPorts.Depends v w
  intro v
  induction v using (measure fun u => (above u).card).wf.induction with
  | h v ih =>
    let Port (w : V) := {i // P.operand w i = v}
    have parts (w : V) : Finite (Port w × P.Path w) := by
      by_cases a : P.Reachable w
      · by_cases e : Nonempty (Port w)
        · obtain ⟨i⟩ := e
          have edge : P.toOperandPorts.Depends v w := ⟨i.val,i.property⟩
          have lt : above w ⊂ above v := by
            constructor
            · intro u m
              obtain ⟨_,b,path⟩ := Finset.mem_filter.mp m
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,path.head edge⟩
            · intro sub
              have m : w ∈ above v :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,.single edge⟩
              exact h w a (Finset.mem_filter.mp (sub m)).2.2
          have := ih w (Finset.card_lt_card lt)
          unfold Port
          infer_instance
        · have : IsEmpty (Port w) := not_nonempty_iff.mp e
          exact Finite.of_injective Prod.fst (fun x => isEmptyElim x.1)
      · have : IsEmpty (P.Path w) := not_nonempty_iff.mp a
        exact Finite.of_injective Prod.snd (fun x => isEmptyElim x.2)
    let build : {j // P.output j = v} ⊕ (Σ w, Port w × P.Path w) → P.Path v
      | .inl j => .root j
      | .inr ⟨_,i,p⟩ => .step p i
    apply Finite.of_surjective build
    intro p
    cases p with
    | root j => exact ⟨.inl j,rfl⟩
    | step p i => exact ⟨.inr ⟨_,i,p⟩,rfl⟩

end Incidence.RootedPorts
