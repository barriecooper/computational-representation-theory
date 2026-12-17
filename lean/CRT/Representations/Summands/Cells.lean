module

public import CRT.Representations.Summands.Blocks

/-! # Rectangular coordinates for arbitrary linear corrections -/

@[expose] public section
noncomputable section
namespace Incidence.Summands
open LinearMap Module
variable {I : Type} {W X Y : Rep I}

variable {J K : Type} [Fintype J] [Fintype K] (A : Blocks X J) (B : Blocks Y K)

abbrev Cell (p : J × K) := (B.obj p.2).V →ₗ[ℂ] (A.obj p.1).V

def cut (p : J × K) : (Y.V →ₗ[ℂ] X.V) →ₗ[ℂ] Cell A B p where
  toFun h := (A.out p.1).comp (h.comp (B.inc p.2))
  map_add' := by intro f g; ext; simp
  map_smul' := by intro a f; ext; simp

def rebuild (u : ∀ p, Cell A B p) : Y.V →ₗ[ℂ] X.V :=
  ∑ j, ∑ k, (A.inc j).comp ((u (j,k)).comp (B.out k))

theorem rebuild_cut (h : Y.V →ₗ[ℂ] X.V) :
    rebuild A B (fun p => cut A B p h) = h := by
  ext x
  simp only [rebuild,LinearMap.sum_apply,comp_apply,cut,coe_mk,AddHom.coe_mk]
  have r (j : J) : (∑ k, A.inc j (A.out j (h (B.inc k (B.out k x))))) =
      A.inc j (A.out j (h x)) := by rw [← map_sum,← map_sum,← map_sum,B.total]
  simp only [r,A.total]

theorem cut_rebuild (u : ∀ p, Cell A B p) (p : J × K) :
    cut A B p (rebuild A B u) = u p := by
  obtain ⟨j,k⟩ := p
  apply LinearMap.ext
  intro x
  change A.out j (rebuild A B u (B.inc k x)) = _
  rw [rebuild,LinearMap.sum_apply,map_sum,Finset.sum_eq_single j]
  · rw [LinearMap.sum_apply,map_sum,Finset.sum_eq_single k]
    · simp [B.diag,A.diag]
    · intro l _ n
      simp [B.off l k n]
    · simp
  · intro l _ n
    rw [LinearMap.sum_apply,map_sum]
    apply Finset.sum_eq_zero
    intro m _
    exact A.off j l n.symm _
  · simp

def coordinates : (Y.V →ₗ[ℂ] X.V) ≃ₗ[ℂ] (∀ p, Cell A B p) :=
  LinearEquiv.ofBijective (LinearMap.pi (cut A B)) (by
    exact ⟨Function.LeftInverse.injective (g := rebuild A B) (rebuild_cut A B),
      fun u => ⟨rebuild A B u,funext (cut_rebuild A B u)⟩⟩)

def differential (X Y : Rep I) : (Y.V →ₗ[ℂ] X.V) →ₗ[ℂ] (I → Y.V →ₗ[ℂ] X.V) where
  toFun h i := (X.act i).comp h - h.comp (Y.act i)
  map_add' := by intro f g; ext; simp; abel
  map_smul' := by intro a f; ext; simp [smul_sub]

def rows (p : J × K) : (I → Y.V →ₗ[ℂ] X.V) →ₗ[ℂ] (I → Cell A B p) :=
  LinearMap.pi fun i => (cut A B p).comp (LinearMap.proj i)

theorem separate (p : J × K) (h : Y.V →ₗ[ℂ] X.V) :
    rows A B p (differential X Y h) =
      differential (A.obj p.1) (B.obj p.2) (cut A B p h) := by
  ext i x
  change A.out p.1 (X.act i (h (B.inc p.2 x)) - h (Y.act i (B.inc p.2 x))) =
    (A.obj p.1).act i (A.out p.1 (h (B.inc p.2 x))) -
      A.out p.1 (h (B.inc p.2 ((B.obj p.2).act i x)))
  rw [map_sub,A.onto p.1 i,B.into p.2 i]

theorem row_ext {u v : I → Y.V →ₗ[ℂ] X.V} (e : ∀ p, rows A B p u = rows A B p v) :
    u = v := by
  funext i
  exact (coordinates A B).injective (funext fun p => congrFun (e p) i)

theorem range_iff (d : I → Y.V →ₗ[ℂ] X.V) :
    d ∈ range (differential X Y) ↔
      ∀ p, rows A B p d ∈ range (differential (A.obj p.1) (B.obj p.2)) := by
  constructor
  · rintro ⟨h,rfl⟩ p
    exact ⟨_,(separate A B p h).symm⟩
  · intro e
    choose h m using e
    refine ⟨rebuild A B h,row_ext A B fun p => ?_⟩
    rw [separate,cut_rebuild,m]

abbrev Errors (X Y : Rep I) := (I → Y.V →ₗ[ℂ] X.V) ⧸ range (differential X Y)

def classes : (I → Y.V →ₗ[ℂ] X.V) →ₗ[ℂ] (∀ p : J × K, Errors (A.obj p.1) (B.obj p.2)) :=
  LinearMap.pi fun p => (range (differential (A.obj p.1) (B.obj p.2))).mkQ.comp (rows A B p)

theorem classes_ker : ker (classes A B) = range (differential X Y) := by
  ext d
  rw [mem_ker,range_iff A B,funext_iff]
  exact forall_congr' fun _ => Submodule.Quotient.mk_eq_zero _

theorem classes_onto : Function.Surjective (classes A B) := by
  intro c
  choose d e using fun p : J × K =>
    (range (differential (A.obj p.1) (B.obj p.2))).mkQ_surjective (c p)
  refine ⟨fun i => rebuild A B (fun p => d p i),?_⟩
  funext p
  refine Eq.trans ?_ (e p)
  apply congrArg (range (differential (A.obj p.1) (B.obj p.2))).mkQ
  exact funext fun i => cut_rebuild A B (fun q => d q i) p

def classEquiv : Errors X Y ≃ₗ[ℂ] (∀ p : J × K, Errors (A.obj p.1) (B.obj p.2)) :=
  (Submodule.quotEquivOfEq _ _ (classes_ker A B).symm).trans
    ((classes A B).quotKerEquivOfSurjective (classes_onto A B))

theorem classEquiv_apply (d : I → Y.V →ₗ[ℂ] X.V) :
    classEquiv A B ((range (differential X Y)).mkQ d) = classes A B d := rfl

end Incidence.Summands
