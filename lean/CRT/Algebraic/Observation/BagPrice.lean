module

public import CRT.Algebraic.Observation.BagSynthesis

/-!
# Ordered measurements on coordinate bags

Transfer the sharp dimension test to one hidden-label product bank.
-/

@[expose] public section
noncomputable section
namespace Incidence.Realization
open Module LinearMap Submodule Radial
open scoped Matrix
variable {n m k : ℕ}

/-- Complex dot pairing without conjugation. -/
def plane (d : ℕ) : LinearMap.BilinForm ℂ (Fin d → ℂ) := dotProductBilin ℂ ℂ

private theorem sym (d : ℕ) : (plane d).IsSymm :=
  ⟨fun x y => dotProduct_comm x y⟩

private theorem regular (d : ℕ) : (plane d).Nondegenerate := by
  constructor
  · intro x h
    funext i
    have a : x ⬝ᵥ Pi.single i 1 = 0 := h _
    simpa using a
  · intro x h
    funext i
    have a : Pi.single i 1 ⬝ᵥ x = 0 := h _
    simpa using a

/-- Gram factorization with any sufficient number of rows. -/
theorem factor {M : Matrix (Fin n) (Fin n) ℂ} (s : M.IsSymm) (r : M.rank ≤ m) :
    ∃ F : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ), ∀ x y, F x ⬝ᵥ F y = M.toBilin' x y := by
  have a := Matrix.isSymm_toBilin'_iff_isSymm.mpr s
  have l : ker M.mulVecLin ≤ ker M.toBilin' := by
    intro x hx
    apply mem_ker.mpr
    apply LinearMap.ext
    intro v
    have e : M *ᵥ x = 0 := hx
    rw [a.eq,Matrix.toBilin'_apply]
    simp only [mul_assoc,← Finset.mul_sum]
    change v ⬝ᵥ (M *ᵥ x) = 0
    rw [e,dotProduct_zero]
  have size : finrank ℂ (Fin n → ℂ) + finrank ℂ (ker M.toBilin') ≤
      finrank ℂ (Fin m → ℂ) + 2 * finrank ℂ (ker M.toBilin') := by
    have e := M.mulVecLin.finrank_range_add_finrank_ker
    have b := Submodule.finrank_mono l
    change finrank ℂ (LinearMap.range M.mulVecLin) ≤ m at r
    rw [Module.finrank_pi,Fintype.card_fin] at e
    simp only [Module.finrank_pi,Fintype.card_fin]
    omega
  obtain ⟨F,f,_⟩ := grow a (sym m) (regular m) le_rfl size
    (show Fits _ _ _ ⊥ 0 by simp [Fits])
  exact ⟨F,fun x y => f.1 x trivial y trivial⟩

variable {C : ℕ → Bag (Fin n → ℂ)} {E : Fin n → Fin n → Prop}
  {D : Matrix (Fin n) (Fin n) ℂ}

/-- All axes appear. Exactly the ordered within-bag pairs are specified. -/
structure Readings (C : ℕ → Bag (Fin n → ℂ)) (m : ℕ) (E : Fin n → Fin n → Prop)
    (D : Matrix (Fin n) (Fin n) ℂ) where
  /-- Coordinate sets. -/
  axes : ℕ → Set (Fin n)
  /-- The bag is their span. -/
  basis : ∀ i < m, (C i).U = span ℂ ((fun j => Pi.single j (1 : ℂ)) '' axes i)
  /-- No unpriced diagonal. -/
  cover : ∀ j, E j j
  /-- Mask agreement. -/
  mask : ∀ j l, E j l ↔ ∃ i < m, j ∈ axes i ∧ l ∈ axes i
  /-- Both orientations use the supplied data. -/
  value : ∀ i < m, ∀ j ∈ axes i, ∀ l ∈ axes i,
    (C i).A (Pi.single j 1) (Pi.single l 1) = D j l

/-- Exact transfer between program purchase and common vectors. -/
theorem bank (h : Readings C m E D) :
    Scalar (direction E) (values E D) k ↔ Together C m (plane (2*k)) := by
  rw [completion]
  constructor
  · rintro ⟨M,s,_,e,r⟩
    obtain ⟨F,f⟩ := factor s r
    refine ⟨F,fun i hi => ?_⟩
    rw [h.basis i hi]
    intro x hx y hy
    change F x ⬝ᵥ F y = _
    rw [f]
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y a b =>
      obtain ⟨j,hj,rfl⟩ := a
      obtain ⟨l,hl,rfl⟩ := b
      rw [Matrix.toBilin'_single,e j l ((h.mask j l).mpr ⟨i,hi,hj,hl⟩),h.value i hi j hj l hl]
    | _ => simp_all only [map_zero,LinearMap.zero_apply,map_add,LinearMap.add_apply,
        map_smul,LinearMap.smul_apply]
  rintro ⟨F,f⟩
  let L : Matrix (Fin (2*k)) (Fin n) ℂ := Matrix.of fun i j => F (Pi.single j 1) i
  have a (j l) (p : E j l) : (L.transpose * L) j l = D j l := by
    obtain ⟨i,hi,hj,hl⟩ := (h.mask j l).mp p
    have b (u) (hu : u ∈ h.axes i) : Pi.single u (1 : ℂ) ∈ (C i).U := by
      rw [h.basis i hi]
      exact subset_span ⟨u,hu,rfl⟩
    exact (f i hi _ (b j hj) _ (b l hl)).trans (h.value i hi j hj l hl)
  refine ⟨_,by rw [Matrix.IsSymm,Matrix.transpose_mul,Matrix.transpose_transpose],
    fun j => a j j (h.cover j),a,(Matrix.rank_mul_le_right _ _).trans ?_⟩
  simpa using L.rank_le_card_height

/-- Rounded local price plus the number of lost separator relations. -/
theorem starPrice {S : Submodule ℂ (Fin n → ℂ)} (h : Readings C m E D)
    (star : Star C m S) :
    Scalar (direction E) (values E D) k ↔ ∀ i < m,
      (finrank ℂ (LinearMap.range (C i).A) + 1) / 2 + seen C m S ≤
        k + finrank ℂ (S.map (C i).A) := by
  rw [bank h,starDimension (sym _) (regular _) star,Module.finrank_pi,Fintype.card_fin]
  exact forall_congr' fun i => forall_congr' fun _ => by omega

end Incidence.Realization
