module

public import CRT.Algebraic.Deformation.Lifting.BranchCuts
public import CRT.Algebraic.Deformation.Lifting.PrimarySeparation

/-!
# Ordered cubic tests on doubled radicals
Evaluate one two-by-two determinant in the first copy times one entry
in the second. Star supports vanish for all ordered picks.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Branch
open Matrix Module RegularShear
variable {t m k : ℕ}

open Graded
variable (G : Diagram t m)

/-- Coefficient vector on the radical hyperplane. -/
def point (x : Fin m → ℂ) : Fin (m+1) → ℂ := Fin.cons 0 x

/-- The radical contraction is precisely two copies of the weighted arrows. -/
theorem pointEval (x : Fin m → ℂ) :
    mixedContraction (twice G).slices (point x) = dup (arrows G x) := by
  rw [RadicalAction.evaluate,repeatAct,RadicalAction.formula]
  change dup ((0:ℂ) • (1 : Sq t) + arrows G (edges (point x))) = _
  rw [zero_smul,zero_add,show edges (point x) = x by funext i;simp [edges,point]]

private theorem rowBound (M : Sq t) (a : Fin t) (h : ∀ i j, i ≠ a → M i j = 0) :
    (dup M).rank ≤ 2 := by
  apply Parity.two_rows _ (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv.injective.ne (by simp))
  intro i j u v
  obtain ⟨i,rfl⟩ := (@finSumFinEquiv t t).surjective i
  obtain ⟨j,rfl⟩ := (@finSumFinEquiv t t).surjective j
  cases i <;> cases j <;> simp [dup,twins,-finSumFinEquiv_apply_left,-finSumFinEquiv_apply_right] at *
  · exact h _ _ u
  exact h _ _ v

/-- A common source or sink bounds the doubled rank by two. -/
theorem starRank {x : Fin m → ℂ} (s : Star G (fun e => x e ≠ 0)) :
    (mixedContraction (twice G).slices (point x)).rank ≤ 2 := by
  rw [pointEval]
  by_cases w : ∀ i, x i = 0
  · simp [show x = 0 from funext w]
  push Not at w
  obtain ⟨e,a⟩ := w
  rcases s with h|h
  · have d : (dup (arrows G x))ᵀ = dup (arrows G x)ᵀ := by
      ext i j
      obtain ⟨i,rfl⟩ := (@finSumFinEquiv t t).surjective i
      obtain ⟨j,rfl⟩ := (@finSumFinEquiv t t).surjective j
      cases i <;> cases j <;> simp [dup,twins,-finSumFinEquiv_apply_left,-finSumFinEquiv_apply_right]
    rw [← rank_transpose,d]
    apply rowBound _ (G.src e)
    intro i j ne
    rw [transpose_apply]
    by_contra p
    obtain ⟨b,_,rfl,v⟩ := locate G p
    exact ne (h b e v a)
  apply rowBound _ (G.dst e)
  intro i j ne
  by_contra p
  obtain ⟨b,rfl,_,v⟩ := locate G p
  exact ne (h b e v a)

/-- Vertex index in the first compiler block. -/
def first (i : Fin t) := (@finSumFinEquiv t t) (Sum.inl i)
/-- Vertex index in the second compiler block. -/
def second (i : Fin t) := (@finSumFinEquiv t t) (Sum.inr i)

/-- Ordered test for the matching e,f with a freely chosen third factor g. -/
def pick (e f g : Fin m) : Pick (t+t) :=
  (![first (G.dst e),first (G.dst f),second (G.dst g)],
    ![first (G.src e),first (G.src f),second (G.src g)])

/-- The second matching contributes with opposite sign. -/
theorem pickValue (e f g : Fin m) (x : Fin m → ℂ) :
    minor (twice G).slices (pick G e f g) (point x) =
      (x e*x f - arrows G x (G.dst e) (G.src f)*arrows G x (G.dst f) (G.src e))*x g := by
  rw [minor_apply,pointEval,det_fin_three]
  simp [pick,first,second,dup,twins,readEdge,-finSumFinEquiv_apply_left,-finSumFinEquiv_apply_right]
  ring

/-- In a square-free diagram, disjoint edges yield every cubic multiple of their product. -/
theorem disjointValue (sq : NoSquare G) {e f : Fin m} (ne : ¬ Touch G e f)
    (g : Fin m) (x : Fin m → ℂ) :
    minor (twice G).slices (pick G e f g) (point x) = x e*x f*x g := by
  have w : arrows G x (G.dst e) (G.src f)*arrows G x (G.dst f) (G.src e) = 0 := by
    by_contra h
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h
    obtain ⟨i,u,v,_⟩ := locate G a
    obtain ⟨j,l,r,_⟩ := locate G b
    exact sq e f i j ne u v l r
  rw [pickValue,w,sub_zero]

/-- All ordered cubic tests vanish exactly on star supports in square-free diagrams. -/
theorem locus (sq : NoSquare G) (x : Fin m → ℂ) :
    (∀ p, minor (twice G).slices p (point x) = 0) ↔ Star G (fun e => x e ≠ 0) := by
  refine ⟨fun h => (starIff G _).mpr ?_,fun h => vanish (starRank G h)⟩
  intro e f a b
  by_contra ne
  have w := h (pick G e f e)
  rw [disjointValue G sq ne] at w
  exact mul_ne_zero (mul_ne_zero a b) a w

/-- A marked coordinate subspace is contained in the cubic zero set. -/
def Flat (S : Fin m → Prop) :=
  ∀ x : Fin m → ℂ, (∀ i, x i ≠ 0 → S i) → ∀ p, minor (twice G).slices p (point x) = 0

/-- Whole coordinate subspaces detect incidence even if other supports cancel.
In particular the maximal coordinate flats are the inclusion-maximal stars. -/
theorem flatIff (S : Fin m → Prop) : Flat G S ↔ Star G S := by
  classical
  rw [starIff]
  constructor
  · intro h e f se sf
    by_contra ne
    let x : Fin m → ℂ := fun i => if i = e ∨ i = f then 1 else 0
    have active (i) (a : x i ≠ 0) : i = e ∨ i = f := by
      by_contra t
      simp [x,t] at a
    have z : arrows G x (G.dst e) (G.src f) = 0 := by
      by_contra a
      obtain ⟨i,d,s,w⟩ := locate G a
      rcases active i w with rfl|rfl
      · exact ne (Or.inl s)
      exact ne (Or.inr d.symm)
    have t := h x (fun i a => (active i a).elim (fun q => q.symm ▸ se)
      (fun q => q.symm ▸ sf)) (pick G e f e)
    rw [pickValue,z] at t
    simp [x] at t
  intro h x b
  exact vanish (starRank G ((starIff G _).mpr (fun i j a c => h i j (b i a) (b j c))))

/-- Test a projective coordinate line, or a single point if the labels agree. -/
theorem lineIff (e f : Fin m) :
    Flat G (fun i => i = e ∨ i = f) ↔ Touch G e f := by
  rw [flatIff,starIff]
  refine ⟨fun h => h e f (Or.inl rfl) (Or.inr rfl),?_⟩
  rintro h i j (rfl|rfl) (rfl|rfl) <;> unfold Touch at * <;> grind

end Incidence.BilinearTensor.Branch
