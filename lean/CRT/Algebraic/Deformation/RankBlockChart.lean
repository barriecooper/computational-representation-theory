module

public import CRT.Algebraic.Deformation.PoweredChartMetric

@[expose] public section

namespace Incidence.Linearized.RankBlock

noncomputable section

variable {K X N Y Q : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup N] [Module K N]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Q] [Module K Q]

def assemble (A : X →ₗ[K] Y) (B : N →ₗ[K] Y) (C : X →ₗ[K] Q) (D : N →ₗ[K] Q) :
    X × N →ₗ[K] Y × Q := (A.coprod B).prod (C.coprod D)

def remainder (A : X ≃ₗ[K] Y) (B : N →ₗ[K] Y) (C : X →ₗ[K] Q) (D : N →ₗ[K] Q) :
    N →ₗ[K] Q := D - C.comp (A.symm.toLinearMap.comp B)

/-- The input kernel is the graph of the pivot correction over the
kernel of the remaining block. -/
def kernelEquiv (A : X ≃ₗ[K] Y) (B : N →ₗ[K] Y) (C : X →ₗ[K] Q) (D : N →ₗ[K] Q) :
    (remainder A B C D).ker ≃ₗ[K] (assemble A.toLinearMap B C D).ker where
  toFun n := ⟨(-A.symm (B n.val), n.val), by
    apply LinearMap.mem_ker.mpr
    apply Prod.ext
    · change A (-A.symm (B n.val)) + B n.val = 0
      rw [map_neg,LinearEquiv.apply_symm_apply,neg_add_cancel]
    · change C (-A.symm (B n.val)) + D n.val = 0
      rw [map_neg,neg_add_eq_sub]
      exact LinearMap.mem_ker.mp n.property⟩
  invFun v := ⟨v.val.2, by
    apply LinearMap.mem_ker.mpr
    have h := LinearMap.mem_ker.mp v.property
    have h₀ : A v.val.1 + B v.val.2 = 0 := congrArg Prod.fst h
    have h₁ : C v.val.1 + D v.val.2 = 0 := congrArg Prod.snd h
    have h₂ : v.val.1 = -A.symm (B v.val.2) := by
      apply A.injective
      rw [map_neg,LinearEquiv.apply_symm_apply]
      exact eq_neg_iff_add_eq_zero.mpr h₀
    rw [h₂,map_neg,neg_add_eq_sub] at h₁
    exact h₁⟩
  left_inv _ := rfl
  right_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · have h : A v.val.1 + B v.val.2 = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp v.property)
      apply A.injective
      change A (-A.symm (B v.val.2)) = A v.val.1
      rw [map_neg,LinearEquiv.apply_symm_apply]
      exact (eq_neg_iff_add_eq_zero.mpr h).symm
    · rfl
  map_add' v w := by apply Subtype.ext; apply Prod.ext <;> simp [add_comm]
  map_smul' c v := by apply Subtype.ext; apply Prod.ext <;> simp

theorem block_rank [FiniteDimensional K X] [FiniteDimensional K N]
    (A : X ≃ₗ[K] Y) (B : N →ₗ[K] Y) (C : X →ₗ[K] Q) (D : N →ₗ[K] Q) :
    Module.finrank K (assemble A.toLinearMap B C D).range =
      Module.finrank K X + Module.finrank K (remainder A B C D).range := by
  have h := (assemble A.toLinearMap B C D).finrank_range_add_finrank_ker
  have h' := (remainder A B C D).finrank_range_add_finrank_ker
  have he := (kernelEquiv A B C D).finrank_eq
  rw [Module.finrank_prod] at h
  omega

theorem pivot_rank_iff [FiniteDimensional K X] [FiniteDimensional K N]
    (A : X ≃ₗ[K] Y) (B : N →ₗ[K] Y) (C : X →ₗ[K] Q) (D : N →ₗ[K] Q) :
    Module.finrank K (assemble A.toLinearMap B C D).range = Module.finrank K X ↔
      D = C.comp (A.symm.toLinearMap.comp B) := by
  rw [block_rank]
  have h : Module.finrank K (remainder A B C D).range = 0 ↔
      D = C.comp (A.symm.toLinearMap.comp B) := by
    rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot, remainder, sub_eq_zero]
  constructor
  · intro he
    exact h.mp (by omega)
  · intro he
    rw [h.mpr he,add_zero]

/-- A fixed pivot admits exact polynomial arcs with any off-diagonal
first-order blocks and vanishing complementary first-order block. -/
theorem pivot_rank_arc [FiniteDimensional K X] [FiniteDimensional K N]
    (A : X ≃ₗ[K] Y) (B : N →ₗ[K] Y) (C : X →ₗ[K] Q) (t : K) :
    Module.finrank K
      (assemble A.toLinearMap (t • B) (t • C) ((t*t) • C.comp (A.symm.toLinearMap.comp B))).range =
        Module.finrank K X := by
  apply (pivot_rank_iff _ _ _ _).mpr
  ext x
  change (t*t) • C (A.symm (B x)) = t • C (A.symm (t • B x))
  rw [map_smul,map_smul,smul_smul]

/-- Over a characteristic-zero field the linear complementary block of
a quadratic fixed-pivot arc must vanish. Testing the polynomial law at
opposite parameters separates the linear and quadratic coefficients. -/
theorem quadratic_arc_first_order [CharZero K] [FiniteDimensional K X] [FiniteDimensional K N]
    (A : X ≃ₗ[K] Y) (B : N →ₗ[K] Y) (C : X →ₗ[K] Q) (D₁ D₂ : N →ₗ[K] Q)
    (h : ∀ t : K, Module.finrank K
      (assemble A.toLinearMap (t • B) (t • C) (t • D₁+(t*t) • D₂)).range =
        Module.finrank K X) :
    D₁ = 0 ∧ D₂ = C.comp (A.symm.toLinearMap.comp B) := by
  let J := C.comp (A.symm.toLinearMap.comp B)
  have he (t : K) : t • D₁+(t*t) • D₂ = (t*t) • J := by
    rw [(pivot_rank_iff _ _ _ _).mp (h t)]
    ext x
    change t • C (A.symm (t • B x)) = (t*t) • C (A.symm (B x))
    rw [map_smul,map_smul,smul_smul]
  have h₁ : D₁+D₂ = J := by simpa using he 1
  have h₂ : -D₁+D₂ = J := by simpa using he (-1)
  have hz : (2 : K) • D₁ = 0 := by
    rw [two_smul]
    calc
      _ = (D₁+D₂)-(-D₁+D₂) := by abel
      _ = 0 := by rw [h₁,h₂,sub_self]
  have hd := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  exact ⟨hd,by simpa [hd] using h₁⟩


end

end Incidence.Linearized.RankBlock
