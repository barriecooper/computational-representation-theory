module

public import CRT.Representations.Feedback.DiagonalShift
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Sharp partition prices for the diagonal shift

These bounds use the original disjoint ownership tariff, with external
reads and idle setups. `cyclic_optimal` pairs complementary paths by
subtraction modulo the side. For rectangular ownership, count both
leading sides of each fibre and pay for their common corner by setup.
`tile_optimal` attains this bound on a square side by quotient tiles.
-/

@[expose] public section

namespace Incidence.DiagonalShift

open OwnerCost Finset
open scoped Classical

variable {n : ℕ} {I : Type}

/-- The first occupied row and column, with their common corner once. -/
def rim (a b : Finset (Fin n)) (u v : Fin n) :=
  ({u} ×ˢ b) ∪ (a ×ˢ {v})

/-- Adding a setup balances exactly the double count of the corner. -/
theorem rim_card {a b : Finset (Fin n)} {u v : Fin n} (hu : u ∈ a) (hv : v ∈ b) :
    (rim a b u v).card + 1 = a.card + b.card := by
  have e : (({u} : Finset _) ×ˢ b) ∩ (a ×ˢ {v}) = {(u,v)} := by
    ext x
    simp only [mem_inter,mem_product,mem_singleton,Prod.ext_iff]
    constructor
    · exact fun h => ⟨h.1.1,h.2.2⟩
    · rintro ⟨h,g⟩
      exact ⟨⟨h,g.symm ▸ hv⟩,h.symm ▸ hu,g⟩
  unfold rim
  have h := card_union_add_card_inter (({u} : Finset _) ×ˢ b) (a ×ˢ {v})
  rw [e,card_singleton,card_product,card_product,card_singleton,card_singleton,
    one_mul,mul_one] at h
  omega

private theorem total (o : Site n → I) [Fintype I] (s : Finset (Site n)) :
    s.card = ∑ i, (s.filter fun x => o x = i).card :=
  card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)

/-- Area forces at least one side length of provisioned labels. -/
theorem setups [Fintype I] (pos : 0 < n) (o : Site n → I) (cap : Fits o) :
    n ≤ Fintype.card I := by
  have h := sum_le_sum (s := univ) (fun i _ => cap i)
  unfold cells at h
  rw [← total,card_univ,Fintype.card_prod,Fintype.card_fin,sum_const,card_univ] at h
  exact Nat.le_of_mul_le_mul_right h pos

/-- External words occupy two complete sides sharing their initial corner. -/
theorem boundary_count (pos : 0 < n) : (starts prev (@path n)).card + 1 = 2*n := by
  let z : Fin n := ⟨0,pos⟩
  have e : starts prev (@path n) = rim univ univ z z := by
    ext x
    simp only [mem_starts,same,ne_eq,not_true_eq_false,or_false,rim,mem_union,
      mem_product,mem_singleton,mem_univ,and_true,true_and,Fin.ext_iff,z]
    unfold prev
    split
    · simp [*]
    · simp only [Prod.ext_iff,Fin.ext_iff]
      omega
  rw [e,rim_card (mem_univ _) (mem_univ _),card_univ,Fintype.card_fin,two_mul]

/-- Every owner map, including one with idle labels, pays the area and
external boundary lower bounds simultaneously. -/
theorem unrestricted_lower [Fintype I] (pos : 0 < n) (o : Site n → I) (cap : Fits o) :
    3*n - 1 ≤ price prev o := by
  have sub : starts prev (@path n) ⊆ starts prev o := by
    intro x hx
    exact (mem_starts _ _ _).mpr (.inl (((mem_starts _ _ _).mp hx).resolve_right
      (not_not.mpr (same x))))
  have := card_le_card sub
  have := setups pos o cap
  have := boundary_count pos
  unfold price
  omega

/-- Reduce the signed diagonal difference modulo n, leaving edges open. -/
def cyclic (x : Site n) : Fin n := x.1 - x.2

/-- Every label is used on the time-zero boundary. -/
theorem cyclic_onto (pos : 0 < n) : Function.Surjective (@cyclic n) := by
  let : NeZero n := ⟨pos.ne'⟩
  intro i
  exact ⟨(i,0),sub_zero i⟩

/-- Each cyclic owner has at most one site at any time. -/
theorem cyclic_fits (pos : 0 < n) : Fits (@cyclic n) := by
  let : NeZero n := ⟨pos.ne'⟩
  intro i
  apply le_trans (b := (univ : Finset (Fin n)).card) _ (by simp)
  apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
  intro x hx y hy e
  have eq := ((owned _ _ _).mp hx).trans ((owned _ _ _).mp hy).symm
  unfold cyclic at eq
  rw [e] at eq
  exact Prod.ext (sub_left_inj.mp eq) e

/-- The modular pairing does not introduce cuts or wraparound dependencies. -/
theorem cyclic_same (x : Site n) : cyclic (prev x) = cyclic x := by
  apply Fin.ext
  unfold cyclic
  rw [Fin.val_sub,Fin.val_sub]
  congr 1
  unfold prev
  split
  · rfl
  · simp only
    omega

/-- Exact unrestricted partition optimum at every positive side. -/
theorem cyclic_optimal (pos : 0 < n) :
    Fits (@cyclic n) ∧ price prev (@cyclic n) = 3*n - 1 := by
  have eq : starts prev (@cyclic n) = starts prev (@path n) := by
    ext x
    simp [mem_starts,cyclic_same,same]
  refine ⟨cyclic_fits pos,?_⟩
  rw [price,eq,Fintype.card_fin]
  have := boundary_count pos
  omega

-- For a small perimeter use the square of the difference. For a large
-- perimeter use capacity directly.
private theorem area (a b k : ℕ) (cap : a*b ≤ k*k) : 2*(a*b) ≤ k*(a+b) := by
  rcases le_total (a+b) (2*k) with h|h
  · have t := Nat.mul_le_mul_right (a+b) h
    rcases le_total a b with ab|ba
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ab
      nlinarith [Nat.zero_le (j*j)]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ba
      nlinarith [Nat.zero_le (j*j)]
  · have t := Nat.mul_le_mul_left k h
    nlinarith

-- A predecessor in the same fibre would be strictly smaller in both
-- coordinates. This uses only minimality and works for factors with gaps.
private theorem leading (o : Site n → I) (i : I) (a b : Finset (Fin n))
    (ab : cells o i = a ×ˢ b) (ha : a.Nonempty) (hb : b.Nonempty) :
    rim a b (a.min' ha) (b.min' hb) ⊆ (starts prev o).filter fun x => o x = i := by
  intro x hx
  simp only [rim,mem_union,mem_product,mem_singleton] at hx
  have hi : o x = i := by
    rw [← owned, ab, mem_product]
    rcases hx with ⟨e,h⟩|⟨h,e⟩
    · exact ⟨e.symm ▸ min'_mem _ ha,h⟩
    · exact ⟨h,e.symm ▸ min'_mem _ hb⟩
  refine mem_filter.mpr ⟨(mem_starts _ _ _).mpr ?_, hi⟩
  by_cases eq : o (prev x) = o x
  · have hy := (owned o i (prev x)).mpr (eq.trans hi)
    rw [ab, mem_product] at hy
    have l : x.1 ≤ (prev x).1 ∨ x.2 ≤ (prev x).2 := by
      rcases hx with ⟨e,_⟩|⟨_,e⟩
      · exact Or.inl (e.le.trans (min'_le _ _ hy.1))
      · exact Or.inr (e.le.trans (min'_le _ _ hy.2))
    left
    unfold prev at *
    split
    · rfl
    · simp [*,Fin.le_def] at l; omega
  · exact Or.inr eq

/-- Only this owner's complete fibre must be rectangular. Other charts
can follow a different coordinate system, even along the two leading sides. -/
theorem fibre_bound (o : Site n → I) (cap : Fits o)
    (k : ℕ) (size : n = k*k) (i : I)
    (r : ∃ a b : Finset (Fin n), cells o i = a ×ˢ b) :
    2*(cells o i).card ≤ k * (((starts prev o).filter fun x => o x = i).card + 1) := by
  obtain ⟨a,b,ab⟩ := r
  by_cases ha : a.Nonempty
  · by_cases hb : b.Nonempty
    · have lo := Nat.add_le_add_right (card_le_card (leading o i a b ab ha hb)) 1
      rw [rim_card (min'_mem _ ha) (min'_mem _ hb)] at lo
      rw [ab,card_product]
      exact (area _ _ k (by rw [← card_product, ← ab, ← size]; exact cap i)).trans
        (Nat.mul_le_mul_left k lo)
    · simp [ab,not_nonempty_iff_eq_empty.mp hb]
  · simp [ab,not_nonempty_iff_eq_empty.mp ha]

/-- Every rectangular partition pays at least twice the cube of the
tile side, including setups of unused labels, with no contiguity condition. -/
theorem rectangular_lower [Fintype I] (o : Site n → I) (r : Rectangles o) (cap : Fits o)
    (k : ℕ) (pos : 0 < k) (size : n = k*k) : 2*k*n ≤ price prev o := by
  have h := sum_le_sum (s := univ) (fun i _ => fibre_bound o cap k size i (r i))
  unfold cells at h
  rw [← mul_sum,← mul_sum, sum_add_distrib, ← total, ← total,card_univ,
    Fintype.card_prod,Fintype.card_fin,sum_const,card_univ] at h
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [price, Nat.add_comm (Fintype.card I)]
  have e : k * (2*k*n) = 2*(n*n) := by rw [size]; ring
  rw [e]
  simpa using h

variable {k : ℕ}

/-- Quotient by the tile side along one axis. -/
def block (pos : 0 < k) (x : Fin (k*k)) : Fin k :=
  ⟨x.val / k,(Nat.div_lt_iff_lt_mul pos).mpr x.isLt⟩

/-- Independent quotient coordinates give contiguous square tiles. -/
def tile (pos : 0 < k) (x : Site (k*k)) : Site k := (block pos x.1,block pos x.2)

/-- A block contains at most k indices, distinguished by remainder. -/
theorem block_size (pos : 0 < k) (j : Fin k) :
    (univ.filter fun x => block pos x = j).card ≤ k := by
  apply le_trans (b := (univ : Finset (Fin k)).card) _ (by simp)
  apply card_le_card_of_injOn (fun x => (⟨x.val % k,Nat.mod_lt _ pos⟩ : Fin k))
    (fun _ _ => mem_univ _)
  intro x hx y hy e
  have eq : x.val / k = y.val / k :=
    congrArg Fin.val ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have r : x.val % k = y.val % k := congrArg Fin.val e
  have t := Nat.div_add_mod x.val k
  rw [eq,r,Nat.div_add_mod] at t
  exact Fin.ext t.symm

/-- The tile construction obeys the original shape and capacity tests. -/
theorem tile_fits (pos : 0 < k) : Rectangles (tile pos) ∧ Fits (tile pos) := by
  have eq (i : Site k) : cells (tile pos) i =
      (univ.filter fun x => block pos x = i.1) ×ˢ (univ.filter fun y => block pos y = i.2) := by
    ext x
    simp [owned,tile,Prod.ext_iff]
  refine ⟨fun i => ⟨_,_,eq i⟩,?_⟩
  intro i
  rw [eq,card_product]
  exact Nat.mul_le_mul (block_size pos _) (block_size pos _)

/-- The first address of a block. -/
def base (pos : 0 < k) (j : Fin k) : Fin (k*k) :=
  ⟨j.val*k,Nat.mul_lt_mul_of_pos_right j.isLt pos⟩

/-- Every provisioned block has a first address. -/
theorem block_base (pos : 0 < k) (j : Fin k) : block pos (base pos j) = j :=
  Fin.ext (Nat.mul_div_cancel _ pos)

/-- The pair of first addresses belongs to the specified tile. -/
theorem tile_onto (pos : 0 < k) : Function.Surjective (tile pos) := by
  intro i
  exact ⟨(base pos i.1,base pos i.2),Prod.ext (block_base pos _) (block_base pos _)⟩

/-- Except at a block base the preceding index stays in the same block. -/
theorem before (pos : 0 < k) (x : Fin (k*k))
    (hx : x ∉ univ.image (base pos)) :
    0 < x.val ∧ (x.val - 1) / k = x.val / k := by
  have ne : x.val / k * k ≠ x.val := fun e =>
    hx (mem_image.mpr ⟨block pos x,mem_univ _,Fin.ext e⟩)
  have lo := Nat.div_mul_le_self x.val k
  have hi := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (x.val / k))
  exact ⟨by omega,Nat.div_eq_of_lt_le (by omega) ((Nat.sub_le _ _).trans_lt hi)⟩

-- All paid sites lie in the union of the first rows and first columns.
-- Their intersection is the k by k set of tile corners.
private theorem tile_upper (pos : 0 < k) : price prev (tile pos) ≤ 2*k*(k*k) := by
  let t := univ.image (base pos)
  have ct : t.card = k := by
    unfold t
    rw [card_image_of_injective _ (Function.LeftInverse.injective
      (show Function.LeftInverse (block pos) (base pos) from block_base pos)),card_univ,
      Fintype.card_fin]
  have sub : starts prev (tile pos) ⊆ (t ×ˢ univ) ∪ (univ ×ˢ t) := by
    intro x hx
    simp only [mem_union,mem_product,mem_univ,and_true,true_and]
    by_contra! h
    obtain ⟨hx₁,e₁⟩ := before pos x.1 h.1
    obtain ⟨hx₂,e₂⟩ := before pos x.2 h.2
    have neq : prev x ≠ x := by
      intro a
      have b := congrArg (fun z : Site (k*k) => z.1.val) a
      simp [prev,hx₁.ne',hx₂.ne'] at b
      omega
    have cut := ((mem_starts _ _ _).mp hx).resolve_left neq
    apply cut
    apply Prod.ext <;> apply Fin.ext <;> simp [tile,block,prev,hx₁.ne',hx₂.ne',e₁,e₂]
  have inter : (t ×ˢ univ) ∩ (univ ×ˢ t) = t ×ˢ t := by ext; simp
  have u := card_union_add_card_inter (t ×ˢ univ) (univ ×ˢ t)
  rw [inter,card_product,card_product,card_product,ct,card_univ,Fintype.card_fin] at u
  rw [price,Fintype.card_prod,Fintype.card_fin,Nat.add_comm]
  apply (Nat.add_le_add_right (card_le_card sub) (k*k)).trans
  rw [u]
  exact le_of_eq (by ring)

/-- Square tiles attain the sharp partition bound. No equality for
overlapping replica plans is asserted here. -/
theorem tile_optimal (pos : 0 < k) : price prev (tile pos) = 2*k*(k*k) :=
  le_antisymm (tile_upper pos)
    (rectangular_lower _ (tile_fits pos).1 (tile_fits pos).2 k pos rfl)

end Incidence.DiagonalShift
