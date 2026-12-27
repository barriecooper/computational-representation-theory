module

public import CRT.Algebraic.Deformation.Lifting.LocalPairs

/-! Fixed linear transport and simultaneous concatenation for actual mixed
programs and their closures. Block coordinates split an idempotent over ℂ. -/

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module ProductWitnessTangent ProjectiveProductPrograms Filter Topology
noncomputable section

variable {n m k t s : ℕ} {ι : Type} [Fintype ι]

/-- False selects exact programs, true their topological closure. -/
def budget (limit : Bool) (n k t : ℕ) :=
  if limit then closure (programs n k t) else programs n k t

/-- Both exact and limit budgets give membership in the closed program set. -/
theorem budget.border {limit : Bool} {T : Tensor n n k} (h : T ∈ budget limit n k t) :
    T ∈ closure (programs n k t) := by
  cases limit
  · exact subset_closure h
  · exact h

/-- Fixed left and right factors transport actual programs and their limits. -/
theorem transport_budget {T : Tensor n n k} (L : Matrix (Fin m) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin m) ℂ) {limit : Bool} (h : T ∈ budget limit n k t) :
    (fun i => L * slice T i * R) ∈ budget limit m k t := by
  have step (S : Tensor n n k) (hs : S ∈ programs n k t) :
      (fun i => L * slice S i * R) ∈ programs m k t := by
    obtain ⟨U,V,w,hw⟩ := (paired_slices _).mp hs
    apply (paired_slices _).mpr
    refine ⟨L*U,V*R,w,fun i => ?_⟩
    change L * slice S i * R = _
    rw [hw]
    simp only [Matrix.mul_assoc]
  cases limit
  · exact step T h
  · have hc : Continuous (fun S : Fin k → Sq n => fun i => L * S i * R) :=
      continuous_pi fun i => (continuous_const.matrix_mul (continuous_apply i)).matrix_mul
        continuous_const
    apply closure_mono _ (hc.continuousWithinAt.mem_closure_image (budget.border h))
    rintro _ ⟨S,hS,rfl⟩
    exact step S hS

/-- Independent finite lists of shared pairs concatenate. This gives an
upper bound even if the embedded outputs overlap. -/
theorem sum_programs (T : ι → Fin k → Sq n) (s : ι → ℕ)
    (h : ∀ i, T i ∈ programs n k (s i)) :
    (fun j => ∑ i, T i j) ∈ programs n k (∑ i, s i) := by
  choose U V w hw using fun i => (paired_slices _).mp (h i)
  rw [show ∑ i, s i = Fintype.card (Σ i, Fin (s i)) by simp [Fintype.card_sigma]]
  apply compile_pairs _
    (fun x p => U p.1 x (.inl p.2)) (fun x p => U p.1 x (.inr p.2))
    (fun p => V p.1 (.inl p.2)) (fun p => V p.1 (.inr p.2))
    (fun j p => w p.1 j p.2)
  intro j x y
  rw [Matrix.sum_apply,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  change slice (T i) j x y = _
  rw [hw,Matrix.mul_apply]
  simp only [mul_diagonal,Fintype.sum_sum_type,repeated,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_add_distrib]

/-- Concatenate finitely many shared lists also in the closed border model. -/
theorem sum_budget (T : ι → Fin k → Sq n) (s : ι → ℕ) {limit : Bool}
    (h : ∀ i, T i ∈ budget limit n k (s i)) :
    (fun j => ∑ i, T i j) ∈ budget limit n k (∑ i, s i) := by
  cases limit
  · exact sum_programs T s h
  · have hp : T ∈ closure (Set.univ.pi (fun i => (programs n k (s i) :
        Set (Fin k → Sq n)))) := by
      rw [closure_pi_set]
      exact fun i _ => h i
    have hc : Continuous (fun Z : ι → Fin k → Sq n => fun j => ∑ i, Z i j) :=
      continuous_pi fun j => continuous_finsetSum _ fun i _ => continuous_apply_apply i j
    apply closure_mono _ (hc.continuousWithinAt.mem_closure_image hp)
    rintro _ ⟨Z,hZ,rfl⟩
    exact sum_programs Z s (fun i => hZ i trivial)

/-- Coordinates for the image, with projection along the kernel. -/
structure Block (e : Sq n) (m : ℕ) where
  J : Matrix (Fin n) (Fin m) ℂ
  K : Matrix (Fin m) (Fin n) ℂ
  jk : J*K=e
  kj : K*J=1

variable {e : Sq n}

theorem block_exists (he : e*e=e) (hr : e.rank=m) : Nonempty (Block e m) := by
  let f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := e.toLin'
  have hr' : finrank ℂ (LinearMap.range f) = m := hr
  let u := (finBasisOfFinrankEq ℂ _ hr').equivFun
  let J := f.range.subtype.comp u.symm.toLinearMap
  let K := u.toLinearMap.comp f.rangeRestrict
  have hj : J.comp K = f := by ext x i; simp [J,K]
  have hf : f.comp f = f := by unfold f; rw [← toLin'_mul,he]
  have hk : K.comp J = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have hx : f.rangeRestrict (u.symm x).val = u.symm x := by
      apply Subtype.ext
      change f (u.symm x).val = _
      obtain ⟨v,hv⟩ := (u.symm x).property
      rw [← hv]
      exact LinearMap.congr_fun hf v
    change u (f.rangeRestrict (u.symm x).val) = x
    rw [hx,u.apply_symm_apply]
  refine ⟨⟨LinearMap.toMatrix' J,LinearMap.toMatrix' K,?_,?_⟩⟩
  · rw [← LinearMap.toMatrix'_comp,hj]
    exact LinearMap.toMatrix'_toLin' e
  · rw [← LinearMap.toMatrix'_comp,hk,LinearMap.toMatrix'_id]

theorem Block.rank (B : Block e m) : e.rank=m := by
  have he : e*e=e := by rw [← B.jk,Matrix.mul_assoc,← Matrix.mul_assoc B.K,B.kj,Matrix.one_mul]
  have h := projection_rank e he
  rw [← B.jk,trace_mul_comm,B.kj,trace_one,Fintype.card_fin,B.jk] at h
  exact_mod_cast h.symm

theorem Block.k_left (B : Block e m) : B.K * e = B.K := by
  calc
    _ = B.K * (B.J * B.K) := congrArg (B.K * ·) B.jk.symm
    _ = _ := by rw [← Matrix.mul_assoc,B.kj,Matrix.one_mul]

theorem Block.j_right (B : Block e m) : e * B.J = B.J := by
  calc
    _ = (B.J * B.K) * B.J := congrArg (· * B.J) B.jk.symm
    _ = _ := by rw [Matrix.mul_assoc,B.kj,Matrix.mul_one]

/-- Compress every slice using the same inclusion and projection. -/
def Block.restrict (B : Block e m) (X : Fin k → Sq n) : Fin k → Sq m :=
  fun i => B.K * X i * B.J

end
end Incidence.BilinearTensor
