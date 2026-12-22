module

public import CRT.Algebraic.Deformation.Lifting.SecondSpectrum

/-!
# Reading the variational comparison in ordered eigenframes

Given orthonormal eigenbases of the squared operators in increasing
order, `ordered_energy` identifies their entries with squared trial values.
This proof only uses finite-dimensional geometry. The choice of frames
can vary arbitrarily and no continuity of eigenvectors is assumed.
-/

@[expose] public section
noncomputable section
namespace Incidence.Budget
open LinearMap Module
open scoped RealInnerProductSpace
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {n : ℕ}
  (D : X →ₗ[ℝ] Y) (e : OrthonormalBasis (Fin n) ℝ X) (a : Fin n → ℝ)

omit [FiniteDimensional ℝ X] in
private def block (s : Finset (Fin n)) :=
  Submodule.span ℝ (Set.range (fun j : s => e j))

omit [FiniteDimensional ℝ X] in
private theorem size (s : Finset (Fin n)) : finrank ℝ (block e s) = s.card := by
  have t := finrank_span_eq_card (e.orthonormal.linearIndependent.comp
    (fun j : s => j.val) Subtype.val_injective)
  simpa [block,Function.comp_def] using! t

omit [FiniteDimensional ℝ X] in
private theorem outside (s : Finset (Fin n)) (x : X) (hx : x ∈ block e s)
    (j : Fin n) (hj : j ∉ s) : ⟪e j,x⟫ = 0 := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact e.orthonormal.inner_eq_zero (fun eq => hj (eq.symm ▸ i.property))
  | zero => simp
  | add _ _ _ _ h k => rw [inner_add_right,h,k,add_zero]
  | smul _ _ _ h => rw [real_inner_smul_right,h,mul_zero]

private theorem sums (eig : ∀ j, D.adjoint (D (e j)) = a j • e j) (x : X) :
    ‖D x‖^2 = ∑ j, a j * ⟪e j,x⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,← adjoint_inner_left,← e.sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [adjoint_inner_left,real_inner_comm,← adjoint_inner_left,eig,
    real_inner_smul_left]
  ring

omit [FiniteDimensional ℝ X] in
private theorem mass (x : X) (c : ℝ) :
    c * ‖x‖^2 = ∑ j, c * ⟪e j,x⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,← e.sum_inner_mul_inner,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm x,pow_two]

/-- Min–max identification at index i (zero-based from the bottom).
The dimension of the trial space is i+1, including any null directions. -/
theorem ordered_energy (mono : Monotone a) (eig : ∀ j, D.adjoint (D (e j)) = a j • e j)
    (i : Fin n) (Z : Type) [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (dim : finrank ℝ Z = i.val + 1) : minmax Z D ^ 2 = a i := by
  have nn : 0 ≤ a i := by
    have eq := adjoint_inner_left D (e i) (D (e i))
    rw [eig,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      e.orthonormal.1 i,one_pow,mul_one] at eq
    exact eq.symm ▸ sq_nonneg _
  let S := block e (Finset.Iic i)
  let T := block e (Finset.Ici i)
  have ds : finrank ℝ S = i.val + 1 := (size e _).trans (Fin.card_Iic i)
  have dt : finrank ℝ T = n - i.val := (size e _).trans (Fin.card_Ici i)
  let g := LinearEquiv.ofFinrankEq Z S (dim.trans ds.symm)
  have att : Real.sqrt (a i) ∈ trials Z D := by
    refine ⟨Real.sqrt_nonneg _,S.subtype.comp g.toLinearMap,Subtype.val_injective.comp g.injective,?_⟩
    intro z
    let x := (g z).val
    change ‖D x‖ ≤ Real.sqrt (a i) * ‖x‖
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [sums D e a eig,mul_pow,Real.sq_sqrt nn,mass e]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : j ≤ i
    · exact mul_le_mul_of_nonneg_right (mono h) (sq_nonneg _)
    rw [outside e _ x (g z).property j (by simpa using h)]
    simp
  have eq : minmax Z D = Real.sqrt (a i) := by
    refine le_antisymm (csInf_le ⟨0,fun _ h => h.1⟩ att) (le_csInf ⟨_,att⟩ ?_)
    rintro r ⟨p,f,hf,b⟩
    have m := Submodule.finrank_sup_add_finrank_inf_eq (range f) T
    have ub := Submodule.finrank_le (range f ⊔ T)
    have dx : finrank ℝ X = n := by simpa using finrank_eq_card_basis e.toBasis
    rw [finrank_range_of_inj hf,dim,dt] at m
    have nz : range f ⊓ T ≠ ⊥ := by
      intro eq
      rw [eq,finrank_bot] at m
      omega
    obtain ⟨_,⟨⟨z,rfl⟩,hz⟩,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    have lb : a i * ‖f z‖^2 ≤ ‖D (f z)‖^2 := by
      rw [sums D e a eig,mass e]
      apply Finset.sum_le_sum
      intro j _
      by_cases h : i ≤ j
      · exact mul_le_mul_of_nonneg_right (mono h) (sq_nonneg _)
      rw [outside e _ _ hz j (by simpa using h)]
      simp
    have t := lb.trans (pow_le_pow_left₀ (norm_nonneg _) (b z) 2)
    rw [mul_pow] at t
    exact (Real.sqrt_le_iff.mpr ⟨p,(mul_le_mul_iff_left₀ (sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr ne))).mp t⟩)
  rw [eq,Real.sq_sqrt nn]

open Filter Relative
open scoped Topology

/-- Ordered eigenvalue limit for supplied orthonormal eigenframes.
At index j from the bottom use the same index on the kernel. Neither
a gap between adjacent coefficients nor continuous frames are required. -/
theorem trailing {m : ℕ} (A B C : X →ₗ[ℝ] Y) (L : ℝ → X →L[ℝ] Y)
    (h : ker A ≤ (range A).comap B)
    (hL : Tendsto L (𝓝[≠] 0) (𝓝 C.toContinuousLinearMap))
    (frames : ℝ → OrthonormalBasis (Fin n) ℝ X)
    (small : OrthonormalBasis (Fin m) ℝ (ker A))
    (vals : ℝ → Fin n → ℝ) (μ : Fin m → ℝ)
    (hvals : ∀ t, Monotone (vals t)) (hμ : Monotone μ)
    (eig : ∀ t j, (jet A B L t).adjoint (jet A B L t (frames t j)) = vals t j • frames t j)
    (eff : ∀ j, let W := velocity A (corrected A B C)
                W.adjoint (W (small j)) = μ j • small j)
    (i : Fin n) (j : Fin m) (ij : i.val = j.val) :
    Tendsto (fun t => vals t i / t^4) (𝓝[≠] 0) (𝓝 (μ j)) := by
  let S := block small (Finset.Iic j)
  have ds : finrank ℝ S = j.val + 1 := (size small _).trans (Fin.card_Iic j)
  have lim := second_energy S A B C L h hL S.subtype Subtype.val_injective
  have eq (t : ℝ) := ordered_energy _ (frames t) _ (hvals t) (eig t) i S (by rw [ds,ij])
  simp only [eq,ordered_energy _ small _ hμ eff j S ds] at lim
  exact lim

end Incidence.Budget
