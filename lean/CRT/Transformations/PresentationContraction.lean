module

public import Mathlib.Data.Matrix.Block

/-!
# Forgetting and restoring an auxiliary block

Projection drops coordinates and inclusion restores them. The small presentation is recovered
exactly in one order. In the larger presentation the difference from the identity is
controlled by the supplied homotopy. The append calculation gives a concrete test on columns.
-/

public section

namespace Incidence.PresentationContraction

open Matrix

variable {R S : Type*} [CommRing R] [CommRing S]
variable {a b c d e f g k : Type*}
variable [Fintype a] [Fintype b] [Fintype c] [Fintype d]
variable [Fintype e] [Fintype f] [Fintype g] [Fintype k]
variable [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq d]
variable [DecidableEq e] [DecidableEq f] [DecidableEq g] [DecidableEq k]

/-- A split contraction from the differential X onto the differential Y.
Matrices act on columns, with the row index specifying the codomain. -/
structure Contraction (X : Matrix b a R) (Y : Matrix d c R) where
  p₀ : Matrix c a R
  p₁ : Matrix d b R
  i₀ : Matrix a c R
  i₁ : Matrix b d R
  h : Matrix a b R
  p_chain : p₁ * X = Y * p₀
  i_chain : X * i₀ = i₁ * Y
  split₀ : p₀ * i₀ = 1
  split₁ : p₁ * i₁ = 1
  hom₀ : i₀ * p₀ + h * X = 1
  hom₁ : i₁ * p₁ + X * h = 1

namespace Contraction

variable {X : Matrix b a R} {Y : Matrix d c R}
variable {Z : Matrix f e R} {W : Matrix k g R}

def refl (X : Matrix b a R) : Contraction X X where
  p₀ := 1
  p₁ := 1
  i₀ := 1
  i₁ := 1
  h := 0
  p_chain := by simp
  i_chain := by simp
  split₀ := by simp
  split₁ := by simp
  hom₀ := by simp
  hom₁ := by simp

def trans (u : Contraction X Y) (v : Contraction Y Z) : Contraction X Z where
  p₀ := v.p₀ * u.p₀
  p₁ := v.p₁ * u.p₁
  i₀ := u.i₀ * v.i₀
  i₁ := u.i₁ * v.i₁
  h := u.h + u.i₀ * v.h * u.p₁
  p_chain := by rw [Matrix.mul_assoc, u.p_chain, ← Matrix.mul_assoc, v.p_chain, Matrix.mul_assoc]
  i_chain := by rw [← Matrix.mul_assoc, u.i_chain, Matrix.mul_assoc, v.i_chain, ← Matrix.mul_assoc]
  split₀ := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc u.p₀, u.split₀, Matrix.one_mul, v.split₀]
  split₁ := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc u.p₁, u.split₁, Matrix.one_mul, v.split₁]
  hom₀ := by
    have step : u.i₀ * (v.i₀ * v.p₀ + v.h * Y) * u.p₀ + u.h * X = 1 := by
      rw [v.hom₀, Matrix.mul_one, u.hom₀]
    rw [Matrix.mul_add, Matrix.add_mul] at step
    rw [Matrix.add_mul, Matrix.mul_assoc (_ * _) u.p₁ X, u.p_chain]
    simpa only [Matrix.mul_assoc, add_assoc, add_left_comm, add_comm] using step
  hom₁ := by
    have step : u.i₁ * (v.i₁ * v.p₁ + Y * v.h) * u.p₁ + X * u.h = 1 := by
      rw [v.hom₁, Matrix.mul_one, u.hom₁]
    rw [Matrix.mul_add, Matrix.add_mul] at step
    rw [Matrix.mul_add, ← Matrix.mul_assoc X, ← Matrix.mul_assoc X, u.i_chain]
    simpa only [Matrix.mul_assoc, add_assoc, add_left_comm, add_comm] using step

@[ext] theorem ext_data {u v : Contraction X Y}
    (hp₀ : u.p₀ = v.p₀) (hp₁ : u.p₁ = v.p₁)
    (hi₀ : u.i₀ = v.i₀) (hi₁ : u.i₁ = v.i₁) (hh : u.h = v.h) : u = v := by
  cases u
  cases v
  simp_all

theorem refl_trans (u : Contraction X Y) : (refl X).trans u = u := by
  apply ext_data <;> simp [refl, trans]

theorem trans_refl (u : Contraction X Y) : u.trans (refl Y) = u := by
  apply ext_data <;> simp [refl, trans]

/-- Composing three contractions in either order gives the same recorded contraction. This
compares the supplied maps, without minimizing the cost of any sequence of eliminations. -/
theorem trans_assoc (u : Contraction X Y) (v : Contraction Y Z)
    (w : Contraction Z W) : (u.trans v).trans w = u.trans (v.trans w) := by
  apply ext_data <;> simp [trans, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, add_assoc]

/-- With fixed finite bases, extension of scalars is entrywise. -/
def map (u : Contraction X Y) (φ : R →+* S) :
    Contraction (X.map φ) (Y.map φ) where
  p₀ := u.p₀.map φ
  p₁ := u.p₁.map φ
  i₀ := u.i₀.map φ
  i₁ := u.i₁.map φ
  h := u.h.map φ
  p_chain := by simpa only [Matrix.map_mul] using congrArg (fun M => M.map φ) u.p_chain
  i_chain := by simpa only [Matrix.map_mul] using congrArg (fun M => M.map φ) u.i_chain
  split₀ := by
    simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero φ) (map_one φ)] using
      congrArg (fun M => M.map φ) u.split₀
  split₁ := by
    simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero φ) (map_one φ)] using
      congrArg (fun M => M.map φ) u.split₁
  hom₀ := by
    simpa only [Matrix.map_add φ (map_add φ), Matrix.map_mul,
      Matrix.map_one _ (map_zero φ) (map_one φ)] using
      congrArg (fun M => M.map φ) u.hom₀
  hom₁ := by
    simpa only [Matrix.map_add φ (map_add φ), Matrix.map_mul,
      Matrix.map_one _ (map_zero φ) (map_one φ)] using
      congrArg (fun M => M.map φ) u.hom₁

/-- Change coefficients before or after composing contractions. The comparison transports
existing witnesses, so it requires no new choice of pivot after specialization. -/
theorem map_trans (u : Contraction X Y) (v : Contraction Y Z) (φ : R →+* S) :
    (u.trans v).map φ = (u.map φ).trans (v.map φ) := by
  apply ext_data <;> simp only [map, trans, Matrix.map_mul, Matrix.map_add φ (map_add φ)]

theorem map_refl (X : Matrix b a R) (φ : R →+* S) :
    (refl X).map φ = refl (X.map φ) := by
  apply ext_data <;> simp [map, refl, Matrix.map_one _ (map_zero φ) (map_one φ)]

/-- A row isomorphism with a supplied two-sided inverse. -/
def rowChange (X : Matrix b a R) (U : Matrix d b R) (V : Matrix b d R)
    (vu : V * U = 1) (uv : U * V = 1) : Contraction (U * X) X where
  p₀ := 1
  p₁ := V
  i₀ := 1
  i₁ := U
  h := 0
  p_chain := by rw [← Matrix.mul_assoc, vu, Matrix.one_mul, Matrix.mul_one]
  i_chain := by simp
  split₀ := by simp
  split₁ := vu
  hom₀ := by simp
  hom₁ := by simp [uv]

theorem rowChange_trans_i₀ (X : Matrix b a R) (Y : Matrix f e R)
    (U : Matrix d b R) (V : Matrix b d R) (vu : V * U = 1) (uv : U * V = 1)
    (t : Contraction X Y) : ((rowChange X U V vu uv).trans t).i₀ = t.i₀ := by
  simp [trans, rowChange]

theorem rowChange_trans_p₀ (X : Matrix b a R) (Y : Matrix f e R)
    (U : Matrix d b R) (V : Matrix b d R) (vu : V * U = 1) (uv : U * V = 1)
    (t : Contraction X Y) : ((rowChange X U V vu uv).trans t).p₀ = t.p₀ := by
  simp [trans, rowChange]

section BlockMultiplication

omit [Fintype a] [Fintype b] [Fintype c] [Fintype d] [Fintype e] [Fintype f]
  [Fintype g] [Fintype k] [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq d]
  [DecidableEq e] [DecidableEq f] [DecidableEq g] [DecidableEq k]

private def blockCol (A : Matrix a c R) (B : Matrix e c R) : Matrix (a ⊕ e) c R :=
  fun i j => Sum.elim (fun k => A k j) (fun k => B k j) i

private def blockRow (A : Matrix c a R) (B : Matrix c e R) : Matrix c (a ⊕ e) R :=
  fun i j => Sum.elim (A i) (B i) j

private theorem row_col [Fintype a] [Fintype e] (A : Matrix c a R) (B : Matrix c e R)
    (C : Matrix a g R) (D : Matrix e g R) :
    blockRow A B * blockCol C D = A * C + B * D := by
  ext i j
  simp [blockRow, blockCol, Matrix.mul_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

private theorem col_row [Fintype c] (A : Matrix a c R) (B : Matrix e c R)
    (C : Matrix c g R) (D : Matrix c k R) :
    blockCol A B * blockRow C D = fromBlocks (A * C) (A * D) (B * C) (B * D) := by
  ext (i | i) (j | j) <;> rfl

private theorem blocks_col [Fintype c] [Fintype e] (A : Matrix a c R) (B : Matrix a e R)
    (C : Matrix b c R) (D : Matrix b e R) (E : Matrix c g R) (F : Matrix e g R) :
    fromBlocks A B C D * blockCol E F = blockCol (A * E + B * F) (C * E + D * F) := by
  ext (i | i) j <;> simp [blockCol, Matrix.mul_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

private theorem row_blocks [Fintype c] [Fintype e] (A : Matrix a c R) (B : Matrix a e R)
    (C : Matrix c g R) (D : Matrix c k R) (E : Matrix e g R) (F : Matrix e k R) :
    blockRow A B * fromBlocks C D E F = blockRow (A * C + B * E) (A * D + B * F) := by
  ext i (j | j) <;> simp [blockRow, Matrix.mul_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

private theorem col_mul [Fintype c] (A : Matrix a c R) (B : Matrix b c R) (X : Matrix c g R) :
    blockCol A B * X = blockCol (A * X) (B * X) := by
  ext (i | i) j <;> rfl

private theorem mul_row [Fintype c] (X : Matrix g c R) (A : Matrix c a R) (B : Matrix c b R) :
    X * blockRow A B = blockRow (X * A) (X * B) := by
  ext i (j | j) <;> rfl

end BlockMultiplication

/-- Cancel a Schur block using a supplied two-sided inverse of its pivot. -/
def schur (A : Matrix b a R) (M : Matrix b e R) (N : Matrix e a R)
    (L K : Matrix e e R) (kl : K * L = 1) (lk : L * K = 1) :
    Contraction (fromBlocks A M N L) (A - M * (K * N)) where
  p₀ := blockRow 1 0
  p₁ := blockRow 1 (-(M * K))
  i₀ := blockCol 1 (-(K * N))
  i₁ := blockCol 1 0
  h := fromBlocks 0 0 0 K
  p_chain := by simp [row_blocks, mul_row, Matrix.mul_assoc, kl, sub_eq_add_neg]
  i_chain := by simp [blocks_col, col_mul, ← Matrix.mul_assoc L K, lk, sub_eq_add_neg]
  split₀ := by simp [row_col]
  split₁ := by simp [row_col]
  hom₀ := by simp [col_row, fromBlocks_multiply, fromBlocks_add, kl]
  hom₁ := by simp [col_row, fromBlocks_multiply, fromBlocks_add, lk]

/-- Append the graph equation with derivative blocks `(-D, 1)`. -/
def append (X : Matrix b a R) (D : Matrix e a R) :
    Contraction (fromBlocks X (0 : Matrix b e R) (-D) (1 : Matrix e e R)) X where
  p₀ := blockRow 1 0
  p₁ := blockRow 1 0
  i₀ := blockCol 1 D
  i₁ := blockCol 1 0
  h := fromBlocks 0 0 0 1
  p_chain := by simp [row_blocks, mul_row]
  i_chain := by simp [blocks_col, col_mul]
  split₀ := by simp [row_col]
  split₁ := by simp [row_col]
  hom₀ := by simp [col_row, fromBlocks_multiply, fromBlocks_add]
  hom₁ := by simp [col_row, fromBlocks_multiply, fromBlocks_add]

/-- On input w the lift keeps the old coordinates and computes the extra block as D applied to w.
This states the reconstruction rule hidden by projection. -/
theorem append_i₀_mulVec (X : Matrix b a R) (D : Matrix e a R) (w : a → R) :
    (append X D).i₀ *ᵥ w = Sum.elim w (D *ᵥ w) := by
  ext (i | i) <;> simp [append, blockCol, Matrix.mulVec, dotProduct, Matrix.one_apply, ite_mul]

/-- Forgetting the appended coordinate returns the original block. Recovering the entire large
vector requires the appended equation to hold. -/
theorem append_p₀_mulVec (X : Matrix b a R) (D : Matrix e a R) (z : a ⊕ e → R) :
    (append X D).p₀ *ᵥ z = z ∘ Sum.inl := by
  ext i
  simp [append, blockRow, Matrix.mulVec, dotProduct, Matrix.one_apply, ite_mul, Fintype.sum_sum_type]

theorem rowChange_append_p₁_mulVec (X : Matrix b a R) (D : Matrix e a R)
    (L Q : Matrix e e R)
    (hQL : fromBlocks (1 : Matrix b b R) 0 0 Q * fromBlocks 1 0 0 L = 1)
    (hLQ : fromBlocks (1 : Matrix b b R) 0 0 L * fromBlocks 1 0 0 Q = 1)
    (z : b ⊕ e → R) :
    ((rowChange (fromBlocks X 0 (-D) 1) (fromBlocks 1 0 0 L) (fromBlocks 1 0 0 Q)
      hQL hLQ).trans (append X D)).p₁ *ᵥ z = z ∘ Sum.inl := by
  ext i
  simp [trans, rowChange, append, row_blocks, blockRow, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Matrix.one_apply, ite_mul]

theorem rowChange_append_i₁_mulVec (X : Matrix b a R) (D : Matrix e a R)
    (L Q : Matrix e e R)
    (hQL : fromBlocks (1 : Matrix b b R) 0 0 Q * fromBlocks 1 0 0 L = 1)
    (hLQ : fromBlocks (1 : Matrix b b R) 0 0 L * fromBlocks 1 0 0 Q = 1)
    (z : b → R) :
    ((rowChange (fromBlocks X 0 (-D) 1) (fromBlocks 1 0 0 L) (fromBlocks 1 0 0 Q)
      hQL hLQ).trans (append X D)).i₁ *ᵥ z = Sum.elim z 0 := by
  ext (i | i) <;> simp [trans, rowChange, append, blocks_col, blockCol, Matrix.mulVec,
    dotProduct, Matrix.one_apply, ite_mul]

theorem rowChange_append_h (X : Matrix b a R) (D : Matrix e a R)
    (L Q : Matrix e e R)
    (hQL : fromBlocks (1 : Matrix b b R) 0 0 Q * fromBlocks 1 0 0 L = 1)
    (hLQ : fromBlocks (1 : Matrix b b R) 0 0 L * fromBlocks 1 0 0 Q = 1) :
    ((rowChange (fromBlocks X 0 (-D) 1) (fromBlocks 1 0 0 L) (fromBlocks 1 0 0 Q)
      hQL hLQ).trans (append X D)).h = fromBlocks 0 0 0 Q := by
  simp [trans, rowChange, append, fromBlocks_multiply]

end Contraction
/-- Appending a block increases the slot count by its size in each degree.
The reverse difference is the signed change for elimination. -/
theorem block_slot_changes (old block : Type*) [Fintype old] [Fintype block] :
    (Fintype.card (old ⊕ block) : ℤ) - (Fintype.card old : ℤ) = Fintype.card block ∧
    (Fintype.card old : ℤ) - (Fintype.card (old ⊕ block) : ℤ) =
      -(Fintype.card block : ℤ) := by
  simp only [Fintype.card_sum, Nat.cast_add]
  omega

/-- A charged instruction in a supplied schedule. Free instructions are erased,
and the validity of operands and inverses is assumed before counting. -/
inductive ChargedOperation
  | add
  | mul
  | div
  deriving DecidableEq

namespace ChargedOperation

@[expose] def counts (schedule : List ChargedOperation) : ℕ × ℕ × ℕ :=
  (schedule.count .add, schedule.count .mul, schedule.count .div)

theorem counts_nil : counts [] = (0, 0, 0) := by decide

theorem counts_single_mul : counts [.mul] = (0, 1, 0) := by decide

theorem counts_single_div : counts [.div] = (0, 0, 1) := by decide

/-- Concatenating schedules adds the number of instructions of each kind. -/
theorem counts_append (xs ys : List ChargedOperation) :
    counts (xs ++ ys) =
      ((counts xs).1 + (counts ys).1,
        (counts xs).2.1 + (counts ys).2.1,
        (counts xs).2.2 + (counts ys).2.2) := by
  simp [counts, List.count_append]

/-- A coordinatewise sum adds one charged addition per output slot. -/
theorem counts_output_sum (xs : List ChargedOperation) (slots : ℕ) :
    counts (xs ++ List.replicate slots .add) =
      ((counts xs).1 + slots, (counts xs).2.1, (counts xs).2.2) := by
  simp [counts, List.count_append, List.count_replicate]

end ChargedOperation
end Incidence.PresentationContraction
