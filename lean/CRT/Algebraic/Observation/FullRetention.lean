module

public import CRT.Algebraic.Observation.WireTrace

/-!
# No full cheap band at any tolerance on fixed pins

`bandBarrier` only tests the spectral band. `fullBarrier` starts from
the physical contract and recovers the necessary band dimension.
There is no bound on the pure blocks or on the number of slots.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Matrix Module
variable {n l k : ℕ} {A D J : Sq n} {a b τ r ε : ℝ}
open Quiet
open scoped InnerProductSpace

private def plus (J : Sq n) : Wires n →ₗ[ℂ] Port n where
  toFun v := WithLp.toLp 2 (v.ofLp ∘ Sum.inr + J *ᵥ (v.ofLp ∘ Sum.inl))
  map_add' u v := by
    change WithLp.toLp 2 (_ + J *ᵥ (u.ofLp ∘ Sum.inl + v.ofLp ∘ Sum.inl)) = _
    rw [mulVec_add]
    apply WithLp.ofLp_injective
    change (u.ofLp ∘ Sum.inr + v.ofLp ∘ Sum.inr) + _ = (_ + _) + (_ + _)
    abel
  map_smul' c v := by
    change WithLp.toLp 2 (_ + J *ᵥ (c • (v.ofLp ∘ Sum.inl))) = _
    rw [mulVec_smul]
    exact congrArg (WithLp.toLp 2) (smul_add c _ _).symm

private theorem readPrice (J : Sq n) (v : Wires n) :
    (⟪v,((pick J).toEuclideanLin.adjoint.comp (pick J).toEuclideanLin -
      LinearMap.id : Wires n →ₗ[ℂ] Wires n) v⟫_ℂ).re = ‖plus J v‖^2 - ‖v‖^2 := by
  rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply,inner_sub_right,
    LinearMap.adjoint_inner_right,Complex.sub_re,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K]
  change ((‖(pick J).toEuclideanLin v‖ : ℂ)^2).re - ((‖v‖ : ℂ)^2).re = _
  simp only [← Complex.ofReal_pow,Complex.ofReal_re]
  change amp (pick J *ᵥ v.ofLp)^2 - _ = _
  rw [pick,fromBlocks_mulVec,zero_mulVec,zero_mulVec,zero_add,one_mulVec,add_comm,← size,
    size_sq]
  change _ = amp (v.ofLp ∘ Sum.inr + J *ᵥ (v.ofLp ∘ Sum.inl))^2 - _
  rw [amp_sq]
  simp [energy]

private theorem total (v : Wires n) :
    ‖v‖^2 = energy (v.ofLp ∘ Sum.inl) + energy (v.ofLp ∘ Sum.inr) := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type]
  rfl

/-- The loss cap fails on a vector in the closed band itself. Ties at
the cutoff cannot be discarded. -/
theorem bandBarrier (t : Rotation J) (realJ : Jᴴ = J.transpose)
    (sa : A.IsSymm) (sd : D.IsSymm) (hn : 0 < n) (w : b ≤ a) (u : r < a+b)
    (large : n ≤ finrank ℂ (band (block A 1 D).toEuclideanLin τ)) :
    ¬ ∀ v ∈ band (block A 1 D).toEuclideanLin τ,
      loss J a b (v.ofLp ∘ Sum.inl) (v.ofLp ∘ Sum.inr) ≤ r * ‖v‖^2 := by
  intro h
  have o (v : Wires n) : ‖plus J v‖^2 =
      energy (v.ofLp ∘ Sum.inr + J *ᵥ (v.ofLp ∘ Sum.inl)) := amp_sq _
  have bound (v : Wires n) : ‖plus J v‖^2 ≤ 2 * ‖v‖^2 := by
    rw [o,total,← pairEnergy t]
    exact le_add_of_nonneg_left (by unfold energy; positivity)
  have width : finrank ℂ (Port n) < finrank ℂ (Wires n) := by
    simp [Port,Wires,hn]
  apply traceBarrier _ _ (plus J) τ width bound (readPrice J) (wireBalance t realJ sa sd τ)
    (by simpa [Port] using large)
  intro v e nz
  have g := h v e
  have strict := mul_lt_mul_of_pos_right u (sq_pos_of_pos (norm_pos_iff.mpr nz))
  rw [o,total]
  rw [total] at strict g
  unfold loss at g
  by_contra! neg
  have z := mul_le_mul_of_nonneg_left neg (sub_nonneg.mpr w)
  have j := pairEnergy t (v.ofLp ∘ Sum.inl) (v.ofLp ∘ Sum.inr)
  linarith only [g,strict,z,congrArg (fun d => a*d) j]

private def join (X Y : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    (Fin n → ℂ) →ₗ[ℂ] Wires n where
  toFun v := WithLp.toLp 2 (Sum.elim (X v) (Y v))
  map_add' v w := by
    ext i
    cases i <;> simp
  map_smul' c v := by
    ext i
    cases i <;> simp

/-- Any full-port contract below the midpoint fails at fixed pins.
In contrast, a selected plane alone can pass for large tolerance. -/
theorem fullBarrier (t : Rotation J) (realJ : Jᴴ = J.transpose)
    (sa : A.IsSymm) (sd : D.IsSymm) (hn : 0 < n) (w : b ≤ a) (u : r < a+b)
    (ht : 0 ≤ τ) : ¬ Contract (block A 1 D) J n a b τ r := by
  rintro ⟨⟨X,Y,i,h,_⟩,c⟩
  let F := (block A 1 D).toEuclideanLin
  have inj : Function.Injective (join X Y) := by
    intro v z d
    exact i (Prod.ext (funext fun j => congrArg (fun x => x.ofLp (.inl j)) d)
      (funext fun j => congrArg (fun x => x.ofLp (.inr j)) d))
  have dim : n ≤ finrank ℂ (band F (τ^2)) := by
    have p (v) : ‖F (join X Y v)‖^2 ≤ τ^2 * ‖join X Y v‖^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h v) _
    simpa using retained (join X Y) inj p
  apply bandBarrier t realJ sa sd hn w u dim
  intro v e
  rw [total]
  apply c
  have g := bandBound e
  rw [← mul_pow] at g
  have eq : Sum.elim (v.ofLp ∘ Sum.inl) (v.ofLp ∘ Sum.inr) = v.ofLp := by
    funext i; cases i <;> rfl
  rw [response,size,eq]
  exact le_of_sq_le_sq g (mul_nonneg ht (norm_nonneg _))


/-- At any slot budget the signed harness rules out a strict midpoint
improvement with full retention, even when the tolerance is large. -/
theorem fixedAll {A D : Sq (n+n)} (hn : 0 < n)
    {p : ProjectiveProductPrograms.TupleProgram ((n+n)+(n+n)) k Unit}
    (z : polar (n+n) p = block A 1 D) (w : b ≤ a) (u : r < a+b) (ht : 0 ≤ τ) :
    ¬ Contract (polar (n+n) p) (quarter n) (n+n) a b τ r := by
  have f := ofProgram z
  rw [z]
  apply fullBarrier (quarterRotation n) _ f.1 f.2.1 (by omega) w u ht
  apply Matrix.ext
  intro i j
  let e : Fin n ⊕ Fin n ≃ Fin (n+n) := finSumFinEquiv
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  let M := fromBlocks (0 : Sq n) (1 : Sq n) (-1 : Sq n) (0 : Sq n)
  change star (M (e.symm (e j)) (e.symm (e i))) = M (e.symm (e j)) (e.symm (e i))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  cases i <;> cases j <;> simp [M,Matrix.one_apply]

end Incidence.Pure.Monitor
