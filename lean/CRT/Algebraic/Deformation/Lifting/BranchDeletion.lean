module

public import CRT.Algebraic.Deformation.Lifting.BranchFold

/-! # Deletion and restoration on a fixed set of vertices

Keep the scalar and all output slots in a residual presentation. Each
restored arrow uses one pair for its two identical copies. Also record
why an ordinary source fold cannot help on a fully active target.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Branch
open Matrix Module RegularShear

variable {t m n k r b : ℕ}

/-- A fully active target forces every source retraction to be trivial. -/
theorem Fold.active {F G : Diagram t m} (c : Fold F G)
    (h : ∀ x, ∃ e, G.src e = x ∨ G.dst e = x) : F = G := by
  have a (x) : c.φ x = x := by
    obtain ⟨e,rfl|rfl⟩ := h x
    · rw [c.src,c.idem]
    rw [c.dst]
    exact (c.sink _ e).mpr rfl
  have s : G.src = F.src := funext fun e => (c.src e).trans (a _)
  have d : G.dst = F.dst := funext c.dst
  cases F; cases G; congr
  · exact s.symm
  exact d.symm

/-- Even overlapping outputs use only one mixed product per doubled unit. -/
theorem units (u v : Fin r → Fin t) (w : Fin k → Fin r → ℂ) :
    (fun l => dup (∑ e, single (v e) (u e) (w l e))) ∈ budget true (t+t) k r := by
  let col := fun (x : Fin t) (e : Fin r) => if v e = x then (1 : ℂ) else 0
  let row := fun (e : Fin r) (y : Fin t) => if u e = y then (1 : ℂ) else 0
  have a := compile_pairs (fun l => dup (∑ e, single (v e) (u e) (w l e)))
    (fun x => Sum.elim col (fun _ => 0) (finSumFinEquiv.symm x))
    (fun x => Sum.elim (fun _ => 0) col (finSumFinEquiv.symm x))
    (fun e y => Sum.elim (row e) (fun _ => 0) (finSumFinEquiv.symm y))
    (fun e y => Sum.elim (fun _ => 0) (row e) (finSumFinEquiv.symm y)) w
  rw [Fintype.card_fin] at a
  apply subset_closure
  apply a
  intro l x y
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective y
  simp only [dup,LinearMap.coe_mk,AddHom.coe_mk,submatrix_apply,Equiv.symm_apply_apply]
  cases x <;> cases y <;>
    simp [twins,Matrix.sum_apply,col,row,single_apply,ite_and,ite_mul,mul_ite] <;>
    apply Finset.sum_congr rfl <;> intros <;> split_ifs <;> simp_all

/-- Restore r omitted arrows to any residual border construction on the
same vertices, including one obtained by a fold or a moving chart. -/
theorem restore (T A : Fin k → Sq t) (u v : Fin r → Fin t) (w : Fin k → Fin r → ℂ)
    (base : (fun l => dup (A l)) ∈ budget true (t+t) k b)
    (split : ∀ l, T l = A l + ∑ e, single (v e) (u e) (w l e)) :
    (fun l => dup (T l)) ∈ budget true (t+t) k (b+r) := by
  let B := fun l => dup (∑ e, single (v e) (u e) (w l e))
  have a := sum_budget (fun i : Bool => if i then B else fun l => dup (A l))
    (fun i => if i then r else b) (limit := true)
    (by intro i; cases i; exact base; exact units u v w)
  simpa only [Fintype.sum_bool,B,ite_true,Bool.false_eq_true,ite_false,
     split,map_add,add_comm] using a

/-- A forest residual with the original scalar gives the deletion bound.
The maps u,v enumerate omitted endpoints, w gives their output weights. -/
theorem deletion (G : Diagram t m) (F : Diagram t n) (forest : Forest F)
    (x : Fin k → Fin (m+1) → ℂ) (y : Fin k → Fin (n+1) → ℂ)
    (u v : Fin r → Fin t) (w : Fin k → Fin r → ℂ)
    (scalar : ∀ l, x l 0 = y l 0)
    (split : ∀ l, arrows G (edges (x l)) = arrows F (edges (y l)) +
      ∑ e, single (v e) (u e) (w l e)) :
    (fun l => (twice G).act (x l)) ∈ budget true (t+t) k (t+r) := by
  have p := forestBudget F forest y
  simp only [repeatAct] at p ⊢
  apply restore _ _ u v w p
  intro l
  change x l 0 • (1 : Sq t) + arrows G (edges (x l)) =
    y l 0 • (1 : Sq t) + arrows F (edges (y l)) + _
  rw [scalar,split,add_assoc]

/-- Keep the left summand of an arbitrary partition of the edge labels.
No vertex is removed, even if it becomes isolated. -/
def retain (G : Diagram t m) (e : (Fin n ⊕ Fin r) ≃ Fin m) : Diagram t n where
  src i := G.src (e (.inl i))
  dst i := G.dst (e (.inl i))
  apart _ _ := G.apart _ _
  simple _ _ a d := Sum.inl.inj (e.injective (G.simple _ _ a d))

/-- Delete the right summand and integrate the remaining forest. No output
restriction or hand-supplied matrix decomposition is required. -/
theorem forestDeletion (G : Diagram t m) (e : (Fin n ⊕ Fin r) ≃ Fin m)
    (h : Forest (retain G e)) (x : Fin k → Fin (m+1) → ℂ) :
    (fun l => (twice G).act (x l)) ∈ budget true (t+t) k (t+r) := by
  let y : Fin k → Fin (n+1) → ℂ := fun l =>
    Fin.cons (α := fun _ => ℂ) (x l 0) (fun i => edges (x l) (e (.inl i)))
  apply deletion G (retain G e) h x y (fun i => G.src (e (.inr i)))
    (fun i => G.dst (e (.inr i))) (fun l i => edges (x l) (e (.inr i))) (fun _ => rfl)
  intro l
  let f := fun i => single (G.dst i) (G.src i) (edges (x l) i)
  change (∑ i, f i) = _
  rw [← Equiv.sum_comp e f,Fintype.sum_sum_type]
  simp [f,arrows,retain,edges,y]

end Incidence.BilinearTensor.Branch
