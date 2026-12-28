module

public import CRT.Algebraic.Observation.SeparatorRank
public import CRT.Algebraic.Observation.FilteredChange

/-!
# A null central chart and arbitrary private probes

The missing entries in the probe table are independent offline choices.
A symmetric completion may also choose private pairings, but these
cannot improve the product budget.
-/

@[expose] public section
noncomputable section
namespace Incidence.Radial
open Module Submodule
variable {n k : ℕ}

/-- Symmetrization at most doubles the row rank. -/
theorem doubleRank (B : Matrix (Fin n) (Fin n) ℂ) :
    (B + B.transpose).rank ≤ 2 * B.rank := by
  let U := span ℂ (Set.range B.row)
  let V := span ℂ (Set.range B.transpose.row)
  have sub : span ℂ (Set.range (B + B.transpose).row) ≤ U ⊔ V := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_sup.mpr ⟨B.row i, subset_span ⟨i,rfl⟩,
      B.transpose.row i, subset_span ⟨i,rfl⟩,rfl⟩
  rw [Matrix.rank_eq_finrank_span_row]
  apply (Submodule.finrank_mono sub).trans
  have e := finrank_sup_add_finrank_inf_eq U V
  have a : finrank ℂ U = B.rank := B.rank_eq_finrank_span_row.symm
  have c : finrank ℂ V = B.rank := by
    exact B.transpose.rank_eq_finrank_span_row.symm.trans B.rank_transpose
  omega

/-- Observe every pair inside the hub and a selected subset per probe. -/
def hubPairs (S : Fin n → Prop) (mask : Fin n → Fin n → Prop) (i j : Fin n) :=
  S i ∧ (S j ∨ mask i j)

/-- A rectangular probe table padded with zero columns on the hub. -/
def ProbeTable (S : Fin n → Prop) (mask : Fin n → Fin n → Prop)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :=
  ∃ D : Matrix {i // S i} (Fin n) ℂ, (∀ (i : {i // S i}) j, S j ∨ mask i j → D i j = A i j) ∧
    D.rank ≤ k

/-- For a null hub and null private axes, minimum rectangular completion
rank is exactly the shared product price, for every pattern of overlaps. -/
theorem hubPrice (S : Fin n → Prop) (mask : Fin n → Fin n → Prop)
    (A : Matrix (Fin n) (Fin n) ℂ) (diag : ∀ i, A i i = 0)
    (null : ∀ i j, S i → S j → A i j = 0) :
    Scalar (direction (hubPairs S mask)) (values (hubPairs S mask) A) k ↔
      ProbeTable S mask A k := by
  classical
  let b : {i // S i} → Fin n := Subtype.val
  rw [completion]
  constructor
  · rintro ⟨M,h,_,e,r⟩
    refine ⟨M.submatrix b id, fun i j p => e _ _ ⟨i.property,p⟩, ?_⟩
    have z : M.submatrix b b = 0 := Matrix.ext fun i j =>
      (e _ _ ⟨i.property,Or.inl j.property⟩).trans (null _ _ i.property j.property)
    have bound := separatorRank h b id
    rw [Function.comp_id,z,Matrix.rank_zero] at bound
    omega
  · rintro ⟨D,e,r⟩
    let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
      if h : S i then D ⟨i,h⟩ j else 0
    have col (i j) (p : S j) : B i j = 0 := by
      by_cases h : S i
      · simp [B,h,e ⟨i,h⟩ j (.inl p),null i j h p]
      simp [B,h]
    refine ⟨B + B.transpose, ?_, ?_, ?_, (doubleRank B).trans ?_⟩
    · exact Matrix.ext fun i j => add_comm (B j i) (B i j)
    · intro i
      by_cases p : S i
      · simp [col i i p,diag]
      simp [B,p,diag]
    · rintro i j ⟨p,q⟩
      rw [Matrix.add_apply,Matrix.transpose_apply,col j i p,add_zero]
      simpa [B,p] using e ⟨i,p⟩ j q
    · apply Nat.mul_le_mul_left
      apply le_trans _ r
      rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row]
      apply Submodule.finrank_mono
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases p : S i
      · have a : B.row i = D.row ⟨i,p⟩ := by ext j; simp [Matrix.row,B,p]
        rw [a]
        exact subset_span ⟨_,rfl⟩
      have a : B.row i = 0 := by ext j; simp [Matrix.row,B,p]
      rw [a]
      exact zero_mem _

/-- With every probe visible the budget is a single ordinary rank test. -/
theorem fullHub (S : Fin n → Prop) (A : Matrix (Fin n) (Fin n) ℂ)
    (diag : ∀ i, A i i = 0) (null : ∀ i j, S i → S j → A i j = 0) :
    let E := hubPairs S (fun _ _ => True)
    Scalar (direction E) (values E A) k ↔
      (A.submatrix (Subtype.val : {i // S i} → Fin n) id).rank ≤ k := by
  dsimp only
  rw [hubPrice S _ A diag null]
  constructor
  · rintro ⟨D,e,r⟩
    have eq : D = A.submatrix (Subtype.val : {i // S i} → Fin n) id :=
      Matrix.ext fun i j => e i j (.inr trivial)
    rwa [eq] at r
  exact fun r => ⟨_, fun _ _ _ => rfl,r⟩

/-- The same simultaneous price for a scalar normal observation with
fixed derivative, whenever the residual supplies the hub readings. -/
theorem normalHub {m : ℕ} (S : Fin n → Prop) (mask : Fin n → Fin n → Prop)
    (A : Matrix (Fin n) (Fin n) ℂ) (diag : ∀ i, A i i = 0)
    (null : ∀ i j, S i → S j → A i j = 0)
    (w : Tests (hubPairs S mask) → Fin n → ℂ)
    (L : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (P : (Fin m → ℂ) →ₗ[ℂ] (Fin 1 → ℂ))
    (y : Tests (hubPairs S mask) → Fin m → ℂ)
    (res : ∀ i j, P (y j - L (w j)) i = values (hubPairs S mask) A j) :
    Changes (direction (hubPairs S mask)) w L P y k ↔ ProbeTable S mask A k := by
  rw [normalPrice, ← hubPrice S mask A diag null]
  simp only [Scalar,res]

/-- A shared space of responses is a separator certificate. Once it is
chosen, different leaves can test membership independently. -/
theorem hubSpace (S : Fin n → Prop) (mask : Fin n → Fin n → Prop)
    (A : Matrix (Fin n) (Fin n) ℂ) (diag : ∀ i, A i i = 0)
    (null : ∀ i j, S i → S j → A i j = 0) :
    Scalar (direction (hubPairs S mask)) (values (hubPairs S mask) A) k ↔
      ∃ W : Submodule ℂ ({i // S i} → ℂ), finrank ℂ W ≤ k ∧
        ∀ j, ∃ v ∈ W, ∀ i : {i // S i}, S j ∨ mask i j → v i = A i j := by
  rw [hubPrice S mask A diag null]
  constructor
  · rintro ⟨D,e,r⟩
    rw [Matrix.rank_eq_finrank_span_cols] at r
    exact ⟨_,r,fun j => ⟨D.col j,subset_span ⟨j,rfl⟩,fun i => e i j⟩⟩
  rintro ⟨W,r,h⟩
  choose v hv e using h
  refine ⟨Matrix.of (fun i j => v j i),fun i j => e j i,?_⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  apply le_trans _ r
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact hv j

/-- A single private probe always fits one product even with all
other axes still present. -/
theorem oneProbe (S : Fin n → Prop) (a : Fin n)
    (A : Matrix (Fin n) (Fin n) ℂ) (diag : ∀ i, A i i = 0)
    (null : ∀ i j, S i → S j → A i j = 0) :
    let E := hubPairs S (fun _ j => j = a)
    Scalar (direction E) (values E A) 1 := by
  classical
  apply (hubSpace S _ A diag null).mpr
  let v : {i // S i} → ℂ := fun i => A i a
  refine ⟨span ℂ {v}, ?_, fun j => ?_⟩
  · simpa using (finrank_span_le_card (R := ℂ) ({v} : Set ({i // S i} → ℂ)))
  by_cases h : j = a
  · subst j
    exact ⟨v,subset_span (Set.mem_singleton v), fun _ _ => rfl⟩
  exact ⟨0,zero_mem _,fun i p => (null i j i.property (p.resolve_right h)).symm⟩

end Incidence.Radial
