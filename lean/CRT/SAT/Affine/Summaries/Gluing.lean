module

public import CRT.SAT.Affine.Summaries.Composition
public import CRT.SAT.Affine.Summaries.Semantics
public import CRT.Algebraic.Affine.Incidence

@[expose] public section

namespace Incidence.AffineSummary
open AffineGraph

def piece (es : List (Edge n)) (vertices : Fin n ≃ V) : Graph V (Fin es.length) where
  source i := vertices ((graph es).source i)
  target i := vertices ((graph es).target i)

def pieceEquiv (es : List (Edge n)) (v : Fin n ≃ V) :
    (graph es).Solution (labels es) ≃ (piece es v).Solution (labels es) where
  toFun x := ⟨x.val ∘ v.symm, by
    funext i
    change x.val (v.symm (v ((graph es).target i))) -
      x.val (v.symm (v ((graph es).source i))) = labels es i
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact congrFun x.property i⟩
  invFun x := ⟨x.val ∘ v, funext fun i => congrFun x.property i⟩
  left_inv x := Subtype.ext (funext fun i => by simp [Function.comp_apply])
  right_inv x := Subtype.ext (funext fun i => by simp [Function.comp_apply])

def sharedBoundary (v : Fin n ≃ I ⊕ P) (slots : Fin k ≃ I) : Fin k → Fin n :=
  v.symm ∘ Sum.inl ∘ slots

theorem summarize_piece (es : List (Edge n)) (v : Fin n ≃ I ⊕ P) (slots : Fin k ≃ I)
    (x : Fin k → Bool) :
    Member (summarize es (sharedBoundary v slots)) x ↔
      ∃ z : (piece es v).Solution (labels es),
        ∀ i : Fin k, z.val (.inl (slots i)) = bitEquiv (x i) := by
  rw [summarize_graph]
  constructor
  · rintro ⟨z, h⟩
    exact ⟨pieceEquiv es v z, fun i => congrFun h i⟩
  · rintro ⟨z, h⟩
    refine ⟨(pieceEquiv es v).symm z, funext fun i => ?_⟩
    change z.val (v (v.symm (.inl (slots i)))) = bitEquiv (x i)
    simpa only [Equiv.apply_symm_apply] using h i

/-- Summarize actual pieces on every common vertex, then keep the requested common slots. -/
def sharedSummary (es : List (Edge n)) (fs : List (Edge m))
    (vl : Fin n ≃ I ⊕ L) (vr : Fin m ≃ I ⊕ R) (slots : Fin k ≃ I) (retain : Fin q → Fin k) :
    Option (Summary q) :=
  compose (summarize es (sharedBoundary vl slots)) (summarize fs (sharedBoundary vr slots))
    id id retain

theorem sharedSummary_correct (es : List (Edge n)) (fs : List (Edge m))
    (vl : Fin n ≃ I ⊕ L) (vr : Fin m ≃ I ⊕ R) (slots : Fin k ≃ I)
    (retain : Fin q → Fin k) (x : Fin q → Bool) :
    Member (sharedSummary es fs vl vr slots retain) x ↔
      ∃ z : (join (piece es vl) (piece fs vr)).Solution (Sum.elim (labels es) (labels fs)),
        ∀ i : Fin q, z.val (.inl (slots (retain i))) = bitEquiv (x i) := by
  rw [sharedSummary, compose_correct]
  simp only [Function.comp_id]
  let rel := joinSolutionEquiv (piece es vl) (piece fs vr) (labels es) (labels fs)
  constructor
  · rintro ⟨bits, hL, hR, rfl⟩
    obtain ⟨l, hl⟩ := (summarize_piece es vl slots bits).mp hL
    obtain ⟨r, hr⟩ := (summarize_piece fs vr slots bits).mp hR
    have h : mismatch l.val r.val = 0 := by
      funext i
      obtain ⟨j, rfl⟩ := slots.surjective i
      change l.val (.inl (slots j)) - r.val (.inl (slots j)) = 0
      rw [hl j, hr j, sub_self]
    exact ⟨rel.symm ⟨(l, r), h⟩, fun i => hl (retain i)⟩
  · rintro ⟨z, hz⟩
    let p := rel z
    let bits : Fin k → Bool := fun i => bitEquiv.symm (z.val (.inl (slots i)))
    have bit (i : Fin k) : bitEquiv (bits i) = z.val (.inl (slots i)) :=
      bitEquiv.apply_symm_apply _
    refine ⟨bits, (summarize_piece es vl slots bits).mpr ⟨p.val.1, fun i => (bit i).symm⟩,
      (summarize_piece fs vr slots bits).mpr ⟨p.val.2, fun i => (bit i).symm⟩, ?_⟩
    funext i
    apply bitEquiv.injective
    exact (bit (retain i)).trans (hz i)

theorem sharedSummary_incidence [Finite I] [Finite L] [Finite R]
    (es : List (Edge n)) (fs : List (Edge m))
    (vl : Fin n ≃ I ⊕ L) (vr : Fin m ≃ I ⊕ R) (slots : Fin k ≃ I)
    (retain : Fin q → Fin k) (x : Fin q → Bool) :
    Member (sharedSummary es fs vl vr slots retain) x ↔
      ∃ a : Assignment ((join (piece es vl) (piece fs vr)).presentation
          (Sum.elim (labels es) (labels fs))) model,
        ∀ i : Fin q, a.vertex () (.inl (slots (retain i))) = bitEquiv (x i) := by
  rw [sharedSummary_correct]
  let e := (join (piece es vl) (piece fs vr)).solutionEquivAssignment
    (Sum.elim (labels es) (labels fs))
  exact ⟨fun ⟨z, h⟩ => ⟨e z, h⟩, fun ⟨a, h⟩ => ⟨e.symm a, h⟩⟩

theorem sharedSummary_obstruction (es : List (Edge n)) (fs : List (Edge m))
    (vl : Fin n ≃ I ⊕ L) (vr : Fin m ≃ I ⊕ R) (slots : Fin k ≃ I)
    (x : (piece es vl).Solution (labels es)) (y : (piece fs vr).Solution (labels fs)) :
    test (sharedSummary es fs vl vr slots (Fin.elim0 : Fin 0 → Fin k)) Fin.elim0 = true ↔
      obstruction (piece es vl) (piece fs vr) x y = 0 := by
  rw [test_correct, sharedSummary_correct, obstruction_zero_iff_global, Graph.class_eq_zero_iff]
  exact ⟨fun ⟨z, _⟩ => ⟨z⟩, fun ⟨z⟩ => ⟨z, fun i => i.elim0⟩⟩

#print axioms sharedSummary_correct
#print axioms sharedSummary_incidence
#print axioms sharedSummary_obstruction

end Incidence.AffineSummary
