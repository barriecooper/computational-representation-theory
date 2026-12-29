module

public import CRT.Boolean.Quadratic.PairFrontier

/-! # Sums of binary four-bit multiplication blocks

All three nonzero combinations have full polar rank. The common product
bank attains the perimeter bound. See `bounds` for the elementary estimates and `BlockDecision` for the exact unrestricted price.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic.Pairs.Blocks

open Module Submodule

/-- Four rows a,b,c,d with j independent columns. -/
abbrev Input (j : ℕ) := Fin 4 → Fin j → F

variable {j : ℕ}

/-- A row of input projections. -/
def row (k : Fin 4) (i : Fin j) : Dual F (Input j) :=
  (LinearMap.proj i : Dual F (Fin j → F)).comp (LinearMap.proj k : Input j →ₗ[F] (Fin j → F))

/-- Sum one product per column. -/
def bank (u v : Fin j → Dual F (Input j)) : Input j → F := ∑ i, ⇑(u i) * ⇑(v i)

private theorem bank_price (u v : Fin j → Dual F (Input j)) :
    Quad (bank u v) ∧ cost (bank u v) ≤ j := by
  suffices ∀ s : Finset (Fin j), Quad (∑ i ∈ s, ⇑(u i) * ⇑(v i)) ∧
      cost (∑ i ∈ s, ⇑(u i) * ⇑(v i)) ≤ s.card by simpa [bank] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have z : Quad (0 : Input j → F) := by rw [quad_iff]; simp
    exact ⟨z,covered z .nil (by simp)⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    have a := quad_mul (u i) (v i)
    have d := a.add ih.1
    have k : cost (⇑(u i) * ⇑(v i)) ≤ 1 := by
      apply covered a (Wedges.cons .nil (u i) (v i))
      rw [pol_mul]
      exact mem_sup_right (mem_span_singleton_self _)
    exact ⟨d,(triangle a ih.1 d (map_add _ _ _)).trans (by omega)⟩

/-- The ac products shared by both outputs. -/
def common (j : ℕ) : Input j → F := bank (row 0) (row 2)

/-- The bd products. -/
def left (j : ℕ) : Input j → F := bank (row 1) (row 3)

/-- The products (a+b)(c+d). -/
def right (j : ℕ) : Input j → F := bank (row 0 + row 1) (row 2 + row 3)

/-- First output, the sum of ac+bd. -/
def first (j : ℕ) := common j + left j

/-- Second output, the sum of ad+bc+bd after cancelling ac. -/
def second (j : ℕ) := common j + right j

/-- Both outputs have degree at most two, including the empty sum. -/
theorem quadratic (j : ℕ) : Quad (first j) ∧ Quad (second j) :=
  ⟨(bank_price _ _).1.add (bank_price _ _).1,(bank_price _ _).1.add (bank_price _ _).1⟩

/-- The three banks give simultaneous readout at three ANDs per column. -/
theorem upper (j : ℕ) : Computes true (pair (first j) (second j)) (3*j) := by
  apply (budget (quadratic j).1 (quadratic j).2 _).mpr
  have a : Quad (common j) ∧ cost (common j) ≤ j := bank_price _ _
  have b : cost (left j) ≤ j := (bank_price _ _).2
  have c : cost (right j) ≤ j := (bank_price _ _).2
  refine ⟨_,a.1,?_⟩
  rw [first,second,add_right_comm (common j),twice,zero_add,add_right_comm (common j),twice,zero_add]
  omega

private theorem table (u v : Fin j → Dual F (Input j)) (x y : Input j) :
    pol (bank u v) x y = ∑ i, (u i x * v i y + u i y * v i x) := by
  simp only [bank,map_sum,pol_mul,Finset.sum_apply,wedge]

private theorem probe (x : Input j) (i : Fin j) (z : Fin 4 → F) :
    let y : Input j := fun k => Pi.single i (z k)
    pol (first j) x y = x 0 i*z 2 + z 0*x 2 i + (x 1 i*z 3 + z 1*x 3 i) ∧
    pol (second j) x y = x 0 i*z 2 + z 0*x 2 i +
      ((x 0 i+x 1 i)*(z 2+z 3)+(z 0+z 1)*(x 2 i+x 3 i)) := by
  dsimp only
  simp only [first,second,common,left,right,map_add,Pi.add_apply,table,
    LinearMap.add_apply,row,LinearMap.comp_apply,LinearMap.proj_apply]
  rw [Finset.sum_eq_single i,Finset.sum_eq_single i,Finset.sum_eq_single i] <;>
    simp_all

private theorem test (a b c d u v : F) (ne : u = 1 ∨ v = 1)
    (p : u*c + v*(c+(c+d)) = 0) (q : u*d + v*(c+d) = 0)
    (r : u*a + v*(a+(a+b)) = 0) (s : u*b + v*(a+b) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by decide +revert

private theorem full {q : Input j → F} (h : Quad q) (u v : F) (ne : u = 1 ∨ v = 1)
    (e : ∀ x y, pol q x y = u * pol (first j) x y + v * pol (second j) x y) :
    cost q = 2*j := by
  have ker : (form h).ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have z (i : Fin j) (w : Fin 4 → F) := by
      have t : pol q x (fun k => Pi.single i (w k)) = 0 :=
        DFunLike.congr_fun (LinearMap.mem_ker.mp hx) _
      rw [e,(probe x i w).1,(probe x i w).2] at t
      exact t
    change x = 0
    funext k i
    have part := test (x 0 i) (x 1 i) (x 2 i) (x 3 i) u v ne
      (by simpa using z i ![1,0,0,0]) (by simpa using z i ![0,1,0,0])
      (by simpa using z i ![0,0,1,0]) (by simpa using z i ![0,0,0,1])
    fin_cases k <;> simp [part]
  have dim := (form h).finrank_range_add_finrank_ker
  rw [ker,finrank_bot,add_zero,finrank_pi_fintype] at dim
  have rank := (scalar h).1
  unfold polarRank at rank
  simp at dim
  omega

/-- All three prices are half the full input dimension. -/
theorem prices (j : ℕ) :
    cost (first j) = 2*j ∧ cost (second j) = 2*j ∧ cost (first j + second j) = 2*j := by
  obtain ⟨a,b⟩ := quadratic j
  exact ⟨full a 1 0 (.inl rfl) (by simp),full b 0 1 (.inr rfl) (by simp),
    full (a.add b) 1 1 (.inl rfl) (by simp)⟩

/-- The optimum for every locally replaceable circuit is exactly three per
column. Unrestricted cost is at least the smaller of 3j and 2j+2. -/
theorem bounds (j : ℕ) :
    IsLeast {s | Computes true (pair (first j) (second j)) s} (3*j) ∧
    IsLeast {s | ∃ S, LocalTrace s S ∧ required (pair (first j) (second j)) ≤ S} (3*j) ∧
    ∀ s, Computes false (pair (first j) (second j)) s → min (3*j) (2*j+2) ≤ s := by
  obtain ⟨a,b⟩ := quadratic j
  obtain ⟨i,k,l⟩ := prices j
  have low (s) (p : Computes true (pair (first j) (second j)) s) : 3*j ≤ s := by
    have := perimeter a b p
    omega
  obtain ⟨A,t,m⟩ := upper j
  refine ⟨⟨upper j,fun s p => low s p⟩,⟨⟨A,of_parallel t,m⟩,?_⟩,?_⟩
  · rintro s ⟨S,p,r⟩
    have := local_bound p a b (reads.mp r).1 (reads.mp r).2
    omega
  intro s p
  by_cases h : s ≤ 2*j+1
  · exact min_le_of_left_le (low s (last_gate a b (by omega) (by omega) (by omega) p))
  omega

end Incidence.BooleanQuadratic.Pairs.Blocks
