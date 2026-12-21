module

public import CRT.Representations.Summands.Multiplicity

/-! # Krull–Schmidt uniqueness including change of the ambient coordinates

Rank counts are intrinsic although the chosen subspaces need not be. Passing to a multiset
forgets ordering while retaining repetitions of isomorphic blocks.
-/

@[expose] public section
noncomputable section
namespace Incidence.Summands
open LinearMap Module
variable {I : Type} {W X Y : Rep I}

def isoTypes (I : Type) : Setoid (Rep I) where
  r X Y := Nonempty (Iso X Y)
  iseqv := by
    constructor
    · intro X
      exact ⟨1,1,one_map _,one_map _,fun _ => rfl,fun _ => rfl⟩
    · rintro X Y ⟨e⟩
      exact ⟨e.back,e.fwd,e.bw,e.fw,e.right,e.left⟩
    · rintro X Y Z ⟨e⟩ ⟨f⟩
      exact ⟨_,_,chain f.fw e.fw,chain e.bw f.bw,
        by intro x; simp [f.left,e.left],by intro z; simp [e.right,f.right]⟩

variable {J K : Type} [Fintype J] [Fintype K] (A : Blocks X J)
open scoped Classical

def types : Multiset (Quotient (isoTypes I)) :=
  Finset.univ.val.map (fun j => Quotient.mk (isoTypes I) (A.obj j))

theorem occurrences (h : Indecomp W) (a : ∀ j, Indecomp (A.obj j)) :
    (types A).count (Quotient.mk (isoTypes I) W) = mult W X := by
  rw [count A h a,types,Multiset.count_map,← Finset.filter_val]
  change (Finset.univ.filter fun j =>
    Quotient.mk (isoTypes I) W = Quotient.mk (isoTypes I) (A.obj j)).card = _
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl J) fun _ => Quotient.eq)

/-- Two splittings of the same object into indecomposables have equal multisets of isomorphism
types. This does not identify their inclusion maps. -/
theorem uniqueness (B : Blocks X K) (a : ∀ j, Indecomp (A.obj j)) (b : ∀ k, Indecomp (B.obj k)) :
    types A = types B := by
  apply Multiset.ext.mpr
  intro q
  by_cases m : q ∈ types A
  · obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp m
    exact (occurrences A (a j) a).trans (occurrences B (a j) b).symm
  by_cases n : q ∈ types B
  · obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp n
    exact (occurrences A (b k) a).trans (occurrences B (b k) b).symm
  exact (Multiset.count_eq_zero_of_notMem m).trans (Multiset.count_eq_zero_of_notMem n).symm

def move (e : Iso X Y) : Blocks Y J where
  obj := A.obj
  inc j := e.fwd.comp (A.inc j)
  out j := (A.out j).comp e.back
  into j := chain e.fw (A.into j)
  onto j := chain (A.onto j) e.bw
  diag := by intro j x; simp [e.left,A.diag]
  off := by intro j k n x; simp [e.left,A.off j k n]
  total := by intro x; simp only [comp_apply,← map_sum,A.total,e.right]

/-- An isomorphism of the ambient representations transports the decomposition and hence
preserves the number of copies of a given indecomposable. -/
theorem invariant (h : Indecomp W) (e : Iso X Y) : mult W X = mult W Y := by
  obtain ⟨J,t,A,a⟩ := decompose X
  exact (occurrences A h a).symm.trans (occurrences (move A e) h a)

end Incidence.Summands
