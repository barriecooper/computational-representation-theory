module

public import CRT.Examples.Representations.Unfolding.NestedSquare
import Mathlib.Tactic.FinCases

/-! # Executable numbering of the full multiplication forest -/

@[expose] public section

namespace Incidence.NestedSquare
open RootedPorts RootedPorts.Replay

def ports : Fin 10 → List (Fin 10)
  | 0 => [4,5]
  | 1 => [2,3]
  | 2 => [6,7]
  | 3 => [8,9]
  | _ => []

def expanded : RootedPorts (Fin 10) where
  arity v := (ports v).length
  operand v := (ports v).get
  outputCount := 2
  output j := j.castLE (by decide)

def left : tower.Path 1 := .step (.root ⟨(1 : Fin 2),rfl⟩) ⟨(0 : Fin 2),rfl⟩
def right : tower.Path 1 := .step (.root ⟨(1 : Fin 2),rfl⟩) ⟨(1 : Fin 2),rfl⟩
def singlePath : tower.Path 1 := .root ⟨(0 : Fin 2),rfl⟩

def decode : Fin 10 → Tree
  | 0 => ⟨1,singlePath⟩
  | 1 => ⟨2,.root ⟨(1 : Fin 2),rfl⟩⟩
  | 2 => ⟨1,left⟩
  | 3 => ⟨1,right⟩
  | 4 => ⟨0,tower.extendPath (v := 1) (0 : Fin 2) singlePath⟩
  | 5 => ⟨0,tower.extendPath (v := 1) (1 : Fin 2) singlePath⟩
  | 6 => ⟨0,tower.extendPath (v := 1) (0 : Fin 2) left⟩
  | 7 => ⟨0,tower.extendPath (v := 1) (1 : Fin 2) left⟩
  | 8 => ⟨0,tower.extendPath (v := 1) (0 : Fin 2) right⟩
  | 9 => ⟨0,tower.extendPath (v := 1) (1 : Fin 2) right⟩

def tag {v} : tower.Path v → ℕ
  | .root j => j.1.val
  | .step p i => (match tag p with | 0 => 4 | 1 => 2 | 2 => 6 | _ => 8) + i.1.val

def numbering : expanded.Substitution tower.fullPorts where
  vertex := decode
  arity v := by fin_cases v <;> rfl
  operand v i := by
    fin_cases v <;> change Fin _ at i
    all_goals first
      | exact Fin.elim0 i
      | change Fin 2 at i; fin_cases i <;> rfl
  count := rfl
  output j := by change Fin 2 at j; fin_cases j <;> rfl

theorem all_paths {V I S L W : Type} [Fintype V] (D : OperandDAG V I S L)
    {P : RootedPorts W} (f : P.Substitution D.fullPorts) : Function.Surjective f.vertex := by
  rintro ⟨v,p⟩
  induction p with
  | @root v j =>
    obtain ⟨j,h⟩ := j
    subst v
    obtain ⟨i,rfl⟩ := (finCongr f.count).surjective j
    exact ⟨_,(f.output i).symm⟩
  | @step w v p i ih =>
    obtain ⟨i,h⟩ := i
    subst v
    have next (y : Σ v, D.Path v) (hy : y ∈ Set.range f.vertex)
        (i : Fin (D.fullPorts.arity y)) : D.fullPorts.operand y i ∈ Set.range f.vertex := by
      obtain ⟨u,rfl⟩ := hy
      obtain ⟨j,rfl⟩ := (finCongr (f.arity u)).surjective i
      exact ⟨_,(f.operand u j).symm⟩
    exact next ⟨w,p⟩ ih i

theorem bijective : Function.Bijective numbering.vertex := by
  refine ⟨?_,all_paths tower numbering⟩
  have inv (i : Fin 10) : tag (numbering.vertex i).2 = i.val := by fin_cases i <;> rfl
  intro i j h
  apply Fin.ext
  rw [← inv,← inv,h]

def folded : expanded.Substitution tower.ports where
  vertex v := (decode v).1
  arity v := numbering.arity v
  operand v i := congrArg Sigma.fst (numbering.operand v i)
  count := rfl
  output j := congrArg Sigma.fst (numbering.output j)

def fullPlan : Plan (Fin 10) :=
  [(6,{6}),(7,{6,7}),(2,{2}),(8,{2,8}),(9,{2,8,9}),(3,{2,3}),(1,{1}),
    (4,{1,4}),(5,{1,4,5}),(0,{0,1})]

def sharedPlan : Plan (Fin 3) := [(0,{0}),(1,{1}),(2,{1,2})]

theorem plans :
    valid expanded Finset.univ ∅ fullPlan (Finset.univ.image expanded.output) = true ∧
    high ∅ fullPlan = 4 ∧ fullPlan.length = 10 ∧
    valid tower.ports Finset.univ ∅ sharedPlan (Finset.univ.image tower.ports.output) = true ∧
    high ∅ sharedPlan = 2 ∧ sharedPlan.length = 3 := by decide

open Replay in
theorem loses_output : ¬ Retains folded ∅ fullPlan := by
  simp only [fullPlan,Retains]
  decide

/-- Retain the first inner result and one leaf until the last join.
All later input and inner copies then have live coarse images. -/
def retained : Plan (Fin 10) :=
  [(4,{4}),(5,{4,5}),(0,{0,4}),(6,{0,4,6}),(7,{0,4,6,7}),(2,{0,4,2}),
    (8,{0,4,2,8}),(9,{0,4,2,8,9}),(3,{0,4,2,3}),(1,{0,1})]

theorem retained_valid : valid expanded Finset.univ ∅ retained {0,1} = true ∧
    high ∅ retained = 6 ∧ Retains folded ∅ retained := by
  simp only [retained,Retains]
  decide

theorem projection :
    ∃ k ≤ retained.length, Run tower.ports Finset.univ 6 ∅ {1,2} k := by
  have h := skip folded retained_valid.1 retained_valid.2.1.le retained_valid.2.2
  rw [show Finset.univ.image folded.vertex = Finset.univ by decide,
    Finset.image_empty,show ({0,1} : Finset (Fin 10)).image folded.vertex = {1,2} by decide] at h
  exact h

end Incidence.NestedSquare

namespace Incidence.RootedPorts.Replay
variable {V : Type} [DecidableEq V] {P : RootedPorts V} {s a t : Finset V} {k b : ℕ}

/-- The paid footprint is dependency closed, relative to any initial values. -/
theorem footprint (h : Run P s b a t k) :
    ∃ d, t ⊆ d ∧ d.card ≤ a.card+k ∧ ∀ v ∈ d, v ∉ a → ∀ i, P.operand v i ∈ d := by
  induction h with
  | start => exact ⟨_,Finset.Subset.refl _,le_rfl,fun _ hv hn => (hn hv).elim⟩
  | drop _ sub _ ih =>
    obtain ⟨d,l,c,e⟩ := ih
    exact ⟨d,sub.trans l,c,e⟩
  | @compute c k v _ _ _ inputs _ ih =>
    obtain ⟨d,l,g,e⟩ := ih
    refine ⟨insert v d,Finset.insert_subset_insert _ l,
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right g _),?_⟩
    intro w hw hn i
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_insert.mp hw with rfl|m
    · exact l (inputs i)
    exact e w m hn i

theorem work_lower [Fintype V] (h : Run P s b ∅ (Finset.univ.image P.output) k)
    (all : ∀ d, P.Closed d → d = Finset.univ) : Fintype.card V ≤ k := by
  obtain ⟨d,l,c,e⟩ := footprint h
  have eq := all d ⟨fun j => l (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
    fun v hv => e v hv (Finset.notMem_empty _)⟩
  simpa [eq] using c

end Incidence.RootedPorts.Replay

namespace Incidence.NestedSquare
open RootedPorts RootedPorts.Replay

theorem full_needed (d : Finset (Fin 10)) (h : expanded.Closed d) : d = Finset.univ := by
  have a : 0 ∈ d := h.1 (0 : Fin 2)
  have b : 1 ∈ d := h.1 (1 : Fin 2)
  have c : 2 ∈ d := h.2 _ b (0 : Fin 2)
  have e : 3 ∈ d := h.2 _ b (1 : Fin 2)
  have f : 4 ∈ d := h.2 _ a (0 : Fin 2)
  have g : 5 ∈ d := h.2 _ a (1 : Fin 2)
  have i : 6 ∈ d := h.2 _ c (0 : Fin 2)
  have j : 7 ∈ d := h.2 _ c (1 : Fin 2)
  have k : 8 ∈ d := h.2 _ e (0 : Fin 2)
  have l : 9 ∈ d := h.2 _ e (1 : Fin 2)
  exact Finset.eq_univ_of_forall (by intro v; fin_cases v <;> assumption)

theorem shared_needed (d : Finset (Fin 3)) (h : tower.ports.Closed d) : d = Finset.univ := by
  have a : 1 ∈ d := h.1 (0 : Fin 2)
  have b : 2 ∈ d := h.1 (1 : Fin 2)
  have c : 0 ∈ d := h.2 _ a (0 : Fin 2)
  exact Finset.eq_univ_of_forall (by intro v; fin_cases v <;> assumption)

theorem small {t : Finset (Fin 10)} {k : ℕ}
    (h : Run expanded Finset.univ 3 ∅ t k) :
    1 ∉ t ∧ ¬ (2 ∈ t ∧ 3 ∈ t) := by
  induction h with
  | start => simp
  | drop _ sub _ ih => exact ⟨fun e => ih.1 (sub e),fun e => ih.2 ⟨sub e.1,sub e.2⟩⟩
  | @compute c k v _ _ _ inputs bound ih =>
    constructor
    · intro m
      rcases Finset.mem_insert.mp m with rfl|e
      · exact ih.2 ⟨inputs (0 : Fin 2),inputs (1 : Fin 2)⟩
      exact ih.1 e
    rintro ⟨a,b⟩
    rcases Finset.mem_insert.mp a with rfl|ma
    · have e : 3 ∈ c := (Finset.mem_insert.mp b).resolve_left (by decide)
      have sub : ({3,6,7} : Finset (Fin 10)) ⊆ c := by
        intro i hi
        simp at hi
        rcases hi with rfl|rfl|rfl
        · exact e
        · exact inputs (0 : Fin 2)
        · exact inputs (1 : Fin 2)
      have := Finset.card_le_card sub
      rw [show ({3,6,7} : Finset (Fin 10)).card = 3 by decide] at this
      omega
    rcases Finset.mem_insert.mp b with rfl|mb
    · have sub : ({2,8,9} : Finset (Fin 10)) ⊆ c := by
        intro i hi
        simp at hi
        rcases hi with rfl|rfl|rfl
        · exact ma
        · exact inputs (0 : Fin 2)
        · exact inputs (1 : Fin 2)
      have := Finset.card_le_card sub
      rw [show ({2,8,9} : Finset (Fin 10)).card = 3 by decide] at this
      omega
    exact ih.2 ⟨ma,mb⟩

theorem optimum_full (u : Plan (Fin 10))
    (h : valid expanded Finset.univ ∅ u (Finset.univ.image expanded.output) = true) :
    10 ≤ u.length ∧ 4 ≤ high ∅ u := by
  constructor
  · simpa using work_lower (separate h le_rfl) full_needed
  by_contra! k
  exact (small (separate h (by omega))).1 (by decide)

theorem optimum_shared (u : Plan (Fin 3))
    (h : valid tower.ports Finset.univ ∅ u (Finset.univ.image tower.ports.output) = true) :
    3 ≤ u.length ∧ 2 ≤ high ∅ u := by
  constructor
  · simpa using work_lower (separate h le_rfl) shared_needed
  have e := (volume h).2
  rw [show (Finset.univ.image tower.ports.output).card = 2 by decide,Finset.card_empty] at e
  omega

end Incidence.NestedSquare
