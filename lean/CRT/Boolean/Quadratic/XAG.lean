module

public import CRT.Boolean.Quadratic.Polarization

/-! # Ordered XOR–AND circuits
Inline free XORs. Each AND adds a shared wire named none, shifting old names by some.
Only ANDs cost one. Start with `exact_iff` for the translation in both directions.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic.XAG

open Submodule

/-- A binary XOR tree over inputs, one and previously stored products. -/
inductive Expr (I W : Type) where
  | input (i : I)
  | one
  | wire (w : W)
  | xor (a b : Expr I W)

variable {I W O : Type}

/-- Pointwise evaluation with the supplied wire values. -/
def Expr.eval (v : W → (I → F) → F) : Expr I W → (I → F) → F
  | .input i => fun x => x i
  | .one => fun _ => 1
  | .wire w => v w
  | .xor a b => a.eval v + b.eval v

/-- Maximum path weight, retaining both branches even for identical operands. -/
def Expr.depth (d : W → ℕ) : Expr I W → ℕ
  | .input _ | .one => 0
  | .wire w => d w
  | .xor a b => max (a.depth d) (b.depth d)

/-- Topological order with a type of available names at each prefix. -/
inductive Gates (I : Type) : Type → Type 1 where
  | nil : Gates I Empty
  | gate {W : Type} (p : Gates I W) (a b : Expr I W) : Gates I (Option W)

/-- Stored truth functions, newest first. -/
def Gates.values : {W : Type} → Gates I W → W → (I → F) → F
  | _, .nil => Empty.elim
  | _, .gate p a b => fun w => Option.casesOn w (a.eval p.values * b.eval p.values) p.values

/-- AND depth of each stored wire. -/
def Gates.depths : {W : Type} → Gates I W → W → ℕ
  | _, .nil => Empty.elim
  | _, .gate p a b => fun w =>
    Option.casesOn w (max (a.depth p.depths) (b.depth p.depths) + 1) p.depths

/-- Count each AND once including unused ones. -/
def Gates.count : {W : Type} → Gates I W → ℕ
  | _, .nil => 0
  | _, .gate p _ _ => p.count + 1

/-- Simultaneous exact realization. In parallel mode only output paths are bounded. -/
def Realizes (flat : Bool) (q : O → (I → F) → F) (n : ℕ) :=
  ∃ W : Type, ∃ p : Gates I W, p.count = n ∧
    ∀ i, ∃ e : Expr I W, e.eval p.values = q i ∧ (flat = true → e.depth p.depths ≤ 1)

variable {S : Space (I → F)} {t : Bool} {n : ℕ}

private theorem free_mem (p : Gates I W) (e : Expr I W) (k : ℕ)
    (h : ∀ w, (t = true → p.depths w ≤ k) → pol (p.values w) ∈ S)
    (d : t = true → e.depth p.depths ≤ k) : pol (e.eval p.values) ∈ S := by
  induction e with
  | input i => rw [show Expr.eval p.values (.input i) = ⇑(LinearMap.proj i : Module.Dual F (I → F)) from rfl,
      affine_of_linear]; exact zero_mem _
  | one => rw [Expr.eval, const_pol]; exact zero_mem _
  | wire w => exact h w d
  | xor a b ha hb =>
    rw [Expr.eval, map_add]
    exact add_mem (ha fun ht => (max_le_iff.mp (d ht)).1) (hb fun ht => (max_le_iff.mp (d ht)).2)

private theorem zero_depth (p : Gates I W) (e : Expr I W) (d : e.depth p.depths = 0) :
    pol (e.eval p.values) = 0 := by
  apply (Submodule.mem_bot F).mp
  refine free_mem (t := true) p e 0 ?_ (by simp [d])
  intro w h
  specialize h rfl
  clear e d
  induction p with
  | nil => cases w
  | gate p a b ih =>
    cases w with
    | none => simp [Gates.depths] at h
    | some w => exact ih w h

/-- Each relevant wire is in the span of chronological products modulo affine
functions. A deeper wire in parallel mode consumes a dummy slot. -/
theorem compile (p : Gates I W) :
    ∃ S, Trace t p.count S ∧ ∀ w, (t = true → p.depths w ≤ 1) → pol (p.values w) ∈ S := by
  induction p with
  | nil => exact ⟨_, .nil, fun w => nomatch w⟩
  | gate p a b ih =>
    obtain ⟨S,h,m⟩ := ih
    by_cases d : t = true → max (a.depth p.depths) (b.depth p.depths) + 1 ≤ 1
    · have da (ht : t = true) : a.depth p.depths = 0 := by specialize d ht; omega
      have db (ht : t = true) : b.depth p.depths = 0 := by specialize d ht; omega
      refine ⟨_, h.gate _ _ (free_mem p a 1 m (fun ht => by rw [da ht]; decide))
        (free_mem p b 1 m (fun ht => by rw [db ht]; decide))
        (fun ht => ⟨zero_depth p a (da ht), zero_depth p b (db ht)⟩), ?_⟩
      rintro (_ | w) hw
      · exact (le_sup_right : span F {_} ≤ push S (a.eval p.values * b.eval p.values))
          (subset_span (Set.mem_singleton _))
      · exact (show S ≤ push S _ from le_sup_left) (m w hw)
    · refine ⟨_, h.gate 0 0 (by simp) (by simp) (by simp), ?_⟩
      rintro (_ | w) hw
      · exact (d hw).elim
      · exact (show S ≤ push S _ from le_sup_left) (m w hw)

private def Can (p : Gates I W) (f : (I → F) → F) (k : ℕ) :=
  ∃ e : Expr I W, e.eval p.values = f ∧ e.depth p.depths ≤ k

private theorem plus {p : Gates I W} {f g : (I → F) → F} {k : ℕ}
    (a : Can p f k) (b : Can p g k) : Can p (f+g) k := by
  obtain ⟨a,rfl,h⟩ := a
  obtain ⟨b,rfl,j⟩ := b
  exact ⟨.xor a b,rfl,max_le h j⟩

private theorem constant (p : Gates I W) (c : F) (k : ℕ) : Can p (fun _ => c) k := by
  rcases (show c = 0 ∨ c = 1 by decide +revert) with rfl | rfl
  · exact ⟨.xor .one .one, by funext; exact CharTwo.add_self_eq_zero (1 : F), Nat.zero_le _⟩
  · exact ⟨.one,rfl,Nat.zero_le _⟩

variable [Fintype I]

private theorem affine (p : Gates I W) {f : (I → F) → F} (h : pol f = 0) (k : ℕ) :
    Can p f k := by
  classical
  obtain ⟨l,c,e⟩ := (modulo_affine f 0).mp (by simpa using h)
  let term (i : I) : (I → F) → F := fun x => x i * l (Pi.single i 1)
  have sum (s : Finset I) : Can p (∑ i ∈ s, term i) k := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact constant p 0 k
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply plus _ ih
      have bit (z : F) : z = 0 ∨ z = 1 := by decide +revert
      rcases bit (l (Pi.single i 1)) with b | b
      · simp only [term,b,mul_zero]; exact constant p 0 k
      · simp only [term,b,mul_one]; exact ⟨.input i,rfl,Nat.zero_le _⟩
  have eq : f = (∑ i, term i) + fun _ => c := by
    funext x
    have ex : ∑ i, x i • (Pi.single i 1 : I → F) = x := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have el := congrArg l ex
    rw [map_sum] at el
    simp only [map_smul, smul_eq_mul] at el
    simpa [Finset.sum_apply,term,el] using e x
  rw [eq]
  exact plus (sum _) (constant p c k)

private def shift : Expr I W → Expr I (Option W)
  | .input i => .input i
  | .one => .one
  | .wire w => .wire (some w)
  | .xor a b => .xor (shift a) (shift b)

omit [Fintype I] in
private theorem liftExpr (p : Gates I W) (a b e : Expr I W) :
    (shift e).eval (p.gate a b).values = e.eval p.values ∧
    (shift e).depth (p.gate a b).depths = e.depth p.depths := by
  induction e with
  | xor u v hu hv => simp only [shift, Expr.eval, Expr.depth, hu.1, hu.2, hv.1, hv.2, and_self]
  | _ => exact ⟨rfl,rfl⟩

/-- Synthesize a common prefix, with every available function readable for free.
In parallel mode even unused products have depth one. -/
theorem synthesize (h : Trace t n S) :
    ∃ W : Type, ∃ p : Gates I W, p.count = n ∧ (t = true → ∀ w, p.depths w ≤ 1) ∧
      ∀ f, pol f ∈ S → ∃ e : Expr I W, e.eval p.values = f ∧ (t = true → e.depth p.depths ≤ 1) := by
  induction h with
  | nil =>
    refine ⟨_,.nil,rfl,(fun _ w => nomatch w),fun f hf => ?_⟩
    obtain ⟨e,r,d⟩ := affine (Gates.nil : Gates I Empty) ((mem_bot F).mp hf) 1
    exact ⟨e,r,fun _ => d⟩
  | @gate n S _ f g hf hg flat ih =>
    obtain ⟨W,p,rfl,d,m⟩ := ih
    have operand (u : (I → F) → F) (hu : pol u ∈ S) (z : t = true → pol u = 0) :
        ∃ e : Expr I W, e.eval p.values = u ∧ (t = true → e.depth p.depths ≤ 0) := by
      by_cases ht : t = true
      · obtain ⟨e,r,k⟩ := affine p (z ht) 0
        exact ⟨e,r,fun _ => k⟩
      obtain ⟨e,r,_⟩ := m u hu
      exact ⟨e,r,fun h => (ht h).elim⟩
    obtain ⟨a,rfl,da⟩ := operand f hf (fun h => (flat h).1)
    obtain ⟨b,rfl,db⟩ := operand g hg (fun h => (flat h).2)
    have depth (ht : t = true) : ∀ w, (p.gate a b).depths w ≤ 1
      | none => Nat.succ_le_succ (max_le (da ht) (db ht))
      | some w => d ht w
    refine ⟨_,p.gate a b,rfl,depth,fun u hu => ?_⟩
    obtain ⟨v,hv,c,rfl⟩ := (readout _ _ _).mp hu
    obtain ⟨e,rfl,de⟩ := m v hv
    obtain ⟨ev,ed⟩ := liftExpr p a b e
    have bit (z : F) : z = 0 ∨ z = 1 := by decide +revert
    rcases bit c with rfl | rfl
    · rw [zero_smul,add_zero]
      exact ⟨shift e,ev,fun ht => ed.le.trans (de ht)⟩
    · rw [one_smul]
      exact ⟨.xor (shift e) (.wire none), by rw [Expr.eval,ev]; rfl,
        fun ht => max_le (ed.le.trans (de ht)) (depth ht none)⟩

/-- Exact AND count correspondence for unrestricted and output-depth-one circuits. -/
theorem exact_iff {q : O → (I → F) → F} : Realizes t q n ↔ Computes t q n := by
  constructor
  · rintro ⟨W,p,rfl,m⟩
    obtain ⟨S,h,w⟩ := compile (t := t) p
    refine ⟨S,h,span_le.mpr ?_⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨e,r,d⟩ := m i
    change pol (q i) ∈ S
    rw [← r]
    exact free_mem p e 1 w d
  · rintro ⟨S,h,m⟩
    obtain ⟨W,p,r,_,k⟩ := synthesize h
    exact ⟨W,p,r,fun i => k _ (m (subset_span (Set.mem_range_self i)))⟩

/-- Unused zero products fill any spare slots without adding a dependency. -/
theorem budget_iff {q : O → (I → F) → F} :
    (∃ k ≤ n, Realizes t q k) ↔ Computes t q n := by
  refine ⟨?_,fun h => ⟨n,le_rfl,exact_iff.mpr h⟩⟩
  rintro ⟨k,h,r⟩
  obtain ⟨S,a,m⟩ := exact_iff.mp r
  refine ⟨S,?_,m⟩
  clear r
  induction h with
  | refl => exact a
  | step _ ih => simpa [push] using ih.gate 0 0 (by simp) (by simp) (by simp)

/-- Transfer either optimum, including its attaining witness. -/
theorem least_iff {q : O → (I → F) → F} :
    IsLeast {k | Realizes t q k} n ↔ IsLeast {k | Computes t q k} n := by
  simp only [exact_iff]

end Incidence.BooleanQuadratic.XAG
