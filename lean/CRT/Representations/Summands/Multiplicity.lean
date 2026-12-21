module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import CRT.Representations.Summands.Residue

/-! # Counting and extracting all copies of a supplied candidate

A multiplicity counts copies up to isomorphism. To extract them together, their retractions
must also vanish on the other copies. The pairing from `Residue` computes the count using
only compositions. The decomposition theorem supplies compatible maps.
-/

@[expose] public section
noncomputable section
namespace Incidence.Summands
open LinearMap Module
variable {I : Type} {W X Y : Rep I}

structure Iso (W X : Rep I) where
  fwd : W.V →ₗ[ℂ] X.V
  back : X.V →ₗ[ℂ] W.V
  fw : fwd ∈ Hom W X
  bw : back ∈ Hom X W
  left : ∀ x, back (fwd x) = x
  right : ∀ x, fwd (back x) = x

/-- A nonzero residue through another indecomposable forces isomorphism. -/
theorem through (h : Indecomp W) (k : Indecomp X)
    {f : W.V →ₗ[ℂ] X.V} {g : X.V →ₗ[ℂ] W.V} (a : f ∈ Hom W X) (b : g ∈ Hom X W)
    (n : res W (g.comp f) ≠ 0) : Nonempty (Iso W X) := by
  obtain ⟨t,m,u⟩ := inverse_map (chain b a) (by
    by_contra e
    exact n (singular h (chain b a) e))
  let r := t.comp g
  have l : ∀ x, r (f x) = x := u
  have e : IsIdempotentElem (f.comp r) := by
    apply LinearMap.ext
    intro x
    change f (r (f (r x))) = f (r x)
    rw [l]
  rcases (idempotents k.1).mp k _ (chain a (chain m b)) e with z|o
  · have := h.1
    obtain ⟨x,hx⟩ := exists_ne (0 : W.V)
    have y := DFunLike.congr_fun z (f x)
    rw [comp_apply,l,LinearMap.zero_apply] at y
    exact (hx ((l x).symm.trans (by rw [y,map_zero]))).elim
  · exact ⟨f,r,a,chain m b,l,fun x => DFunLike.congr_fun o x⟩

/-- Inclusions and retractions with identity on the diagonal and zero off it. These certify
simultaneous independent copies. Further summands of X may remain. -/
structure Copies (W X : Rep I) (J : Type) where
  ins : J → Hom W X
  get : J → Hom X W
  diag : ∀ j x, (get j).val ((ins j).val x) = x
  off : ∀ j k, j ≠ k → ∀ x, (get j).val ((ins k).val x) = 0

variable {J : Type} [Fintype J] (A : Blocks X J) (W : Rep I)

abbrev Blocks.Matches := {j // Nonempty (Iso W (A.obj j))}

def Blocks.matchIso (j : A.Matches W) := Classical.choice j.property

def Blocks.copies : Copies W X (A.Matches W) where
  ins j := ⟨_,chain (A.into j.val) (A.matchIso W j).fw⟩
  get j := ⟨_,chain (A.matchIso W j).bw (A.onto j.val)⟩
  diag j x := by simp [A.diag,(A.matchIso W j).left]
  off j k h x := by
    simp [A.off _ _ (show j.val ≠ k.val from fun e => h (Subtype.ext e))]

open scoped Classical
variable {W}
def coords (C : Copies W X J) : Hom W X →ₗ[ℂ] (J → ℂ) :=
  LinearMap.pi fun j => (LinearMap.applyₗ (C.get j)).comp (pairing W X)

theorem coords_onto (C : Copies W X J) (h : Indecomp W) : Function.Surjective (coords C) := by
  classical
  intro v
  refine ⟨∑ j, v j • C.ins j,?_⟩
  rw [map_sum]
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · rw [map_smul,Pi.smul_apply]
    change v j * res W ((C.get j).val.comp (C.ins j).val) = _
    rw [show (C.get j).val.comp (C.ins j).val = 1 from LinearMap.ext (C.diag j),
      res_one h,mul_one]
  · intro k _ e
    rw [map_smul,Pi.smul_apply]
    change v k * res W ((C.get j).val.comp (C.ins k).val) = _
    rw [show (C.get j).val.comp (C.ins k).val = 0 from LinearMap.ext (C.off j k e.symm),
      map_zero,mul_zero]
  · simp

theorem coord_kernel (h : Indecomp W) (k : ∀ j, Indecomp (A.obj j)) :
    ker (coords (A.copies W)) = ker (pairing W X) := by
  ext f
  rw [mem_ker,mem_ker]
  constructor
  · intro z
    apply LinearMap.ext
    intro g
    change res W (g.val.comp f.val) = 0
    have split : g.val.comp f.val =
        ∑ j, (g.val.comp (A.inc j)).comp ((A.out j).comp f.val) := by
      ext x
      simp only [LinearMap.sum_apply,comp_apply,← map_sum,A.total]
    rw [split,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_contra n
    let t : A.Matches W := ⟨j,through h (k j) (chain (A.onto j) f.property)
      (chain g.property (A.into j)) n⟩
    let e := A.matchIso W t
    have a := congrFun z t
    change res W ((e.back.comp (A.out j)).comp f.val) = 0 at a
    have eq : (g.val.comp (A.inc j)).comp ((A.out j).comp f.val) =
        ((g.val.comp (A.inc j)).comp e.fwd) * ((e.back.comp (A.out j)).comp f.val) := by
      ext x
      simp only [mul_apply_eq_comp,comp_apply,e.right]
    apply n
    rw [eq,res_mul h (chain (chain g.property (A.into j)) e.fw)
      (chain (chain e.bw (A.onto j)) f.property),a,mul_zero]
  · intro z
    funext j
    exact DFunLike.congr_fun z ((A.copies W).get j)

open scoped Classical in
/-- Multiplicity spaces recover the number of matching summands when the candidate and each block
are indecomposable. Counting matches with an unsplit block would miss copies inside it. -/
theorem count (h : Indecomp W) (k : ∀ j, Indecomp (A.obj j)) :
    mult W X = Fintype.card (A.Matches W) := by
  let C := A.copies W
  have e := (coords C).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (coords_onto C h),finrank_top,finrank_pi,coord_kernel A h k] at e
  exact Nat.add_right_cancel ((pairing W X).finrank_range_add_finrank_ker.trans e.symm)

/-- Turn the intrinsic rank into a family of split copies with mutually separating projections.
Existence does not select canonical coordinates among repeated isomorphic summands. -/
theorem extract (h : Indecomp W) (X : Rep I) :
    ∃ (J : Type) (_ : Fintype J), Fintype.card J = mult W X ∧ Nonempty (Copies W X J) := by
  classical
  obtain ⟨J,t,A,k⟩ := decompose X
  exact ⟨_,inferInstance,(count A h k).symm,⟨A.copies W⟩⟩

/-- The multiplicity space quotients incoming maps by those undetectable to every return test.
Its dimension is the rank even before interpreting that rank as a count. -/
theorem quotient_dim : finrank ℂ (Hom W X ⧸ ker (pairing W X)) = mult W X :=
  (pairing W X).quotKerEquivRange.finrank_eq

/-- For computation, choose bases of the two intertwiner spaces and tabulate residues of return
compositions. The resulting matrix rank is independent of these bases. -/
theorem matrix_rank {K : Type} [Fintype K] [DecidableEq J]
    (u : Basis J ℂ (Hom W X)) (v : Basis K ℂ (Hom X W)) :
    Matrix.rank (fun i j => res W ((v i).val.comp (u j).val) : Matrix K J ℂ) =
      mult W X := by
  have e : (fun i j => res W ((v i).val.comp (u j).val) : Matrix K J ℂ) =
      LinearMap.toMatrix u v.dualBasis (pairing W X) := by
    ext i j
    rw [LinearMap.toMatrix_apply,Module.Basis.dualBasis_repr]
    rfl
  rw [e,Matrix.rank_eq_finrank_range_toLin _ v.dualBasis u,Matrix.toLin_toMatrix]
  rfl

end Incidence.Summands
