module

public import CRT.Algebraic.Observation.TwoFlags
public import CRT.Algebraic.Observation.PlaneVolume
public import CRT.Algebraic.Observation.PairedAssembly

/-!
# Volume between two ordered products

On a selected graph plane one coordinate flag forces a lower volume
for the mixed operator. An arbitrary pure operator on its projected
plane costs at most the product of its leading singular values.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Flags
open Module LinearMap Finset
open scoped Matrix
variable {n h : ℕ} {s : Fin n → ℝ}
variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- Retain only vectors whose projection is supported through level r. -/
def level (X : E →ₗ[ℂ] Port n) (r : ℕ) : Submodule ℂ E where
  carrier := {w | ∀ i : Fin n, r < i.val → X w i = 0}
  add_mem' := by intro x y a b i hi; simp [a i hi,b i hi]
  zero_mem' := by intro i _; simp
  smul_mem' := by intro c x a i hi; simp [a i hi]

private theorem depth (X : E →ₗ[ℂ] Port n) (r : ℕ) (K : Submodule ℂ E) :
    finrank ℂ K ≤ n-(r+1) + finrank ℂ (K ⊓ level X r : Submodule ℂ E) := by
  let j (i : Fin (n-(r+1))) : Fin n := ⟨r+1+i.val,by omega⟩
  let T : E →ₗ[ℂ] (Fin (n-(r+1)) → ℂ) :=
    (LinearMap.funLeft ℂ ℂ j).comp ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap.comp X)
  have e : ker T ≤ level X r := by
    intro x hx i hi
    let t : Fin (n-(r+1)) := ⟨i.val-(r+1),by omega⟩
    have b : X x (j t) = 0 := congrFun (mem_ker.mp hx) t
    rwa [show j t = i by apply Fin.ext; simp only [j,t]; omega] at b
  have a := T.finrank_range_add_finrank_ker
  have b := T.range.finrank_le
  simp only [Module.finrank_pi,Fintype.card_fin] at b
  have c := Submodule.finrank_mono e
  have d := Submodule.finrank_sup_add_finrank_inf_eq K (level X r)
  have f := (K ⊔ level X r : Submodule ℂ E).finrank_le
  omega

/-- Select both ends of any sublist of the tail, on the same plane. -/
theorem coordinatePlane (X Y : E →ₗ[ℂ] Port n) (K : Submodule ℂ E)
    (d : n-h ≤ finrank ℂ K) (L : Finset (Fin n)) (l : ∀ i ∈ L, h ≤ i.val) :
    ∃ W : Submodule ℂ E, W ≤ K ∧ finrank ℂ W = L.card ∧
      Meets W L (fun i => level X i.val) ∧
      Meets (ι := (Fin n)ᵒᵈ) W L (fun i => level Y (n+h-1-i.val)) := by
  let S := univ.filter fun i : Fin n => h ≤ i.val
  have card : S.card = n-h := by
    by_cases hn : h < n
    · have e : S = Ici (⟨h,hn⟩ : Fin n) := by ext; simp only [S,mem_filter,mem_univ,true_and,mem_Ici,Fin.le_def]
      rw [e,Fin.card_Ici]
    have e : S = ∅ := by ext; simp [S]; omega
    rw [e,card_empty]; omega
  obtain ⟨V,_,v,r⟩ := fill (bot_le : (⊥ : Submodule ℂ E) ≤ K)
    (by simp : finrank ℂ (⊥ : Submodule ℂ E) ≤ S.card) (by rwa [card])
  have u (Z : E →ₗ[ℂ] Port n) : Monotone (level Z) :=
    fun _ _ a _ b i hi => b i (a.trans_lt hi)
  have a : Meets V S (fun i => level X i.val) := by
    intro i hi
    have g := (mem_filter.mp hi).2
    let t : Fin n := ⟨h,by omega⟩
    have e : S.filter (· ≤ i) = Icc t i := by ext; simp only [t,S,mem_filter,mem_univ,true_and,mem_Icc,Fin.le_def]
    rw [e,Fin.card_Icc]
    have := depth X i.val V
    rw [card] at r
    simp only [t]
    omega
  have b : Meets (ι := (Fin n)ᵒᵈ) V S (fun i => level Y (n+h-1-i.val)) := by
    intro i hi
    have g := (mem_filter.mp hi).2
    let j : Fin n := i
    change (S.filter (j ≤ ·)).card ≤ finrank ℂ (V ⊓ level Y (n+h-1-j.val) : Submodule ℂ E)
    have e : S.filter (j ≤ ·) = Ici j := by
      ext x
      simp only [S,mem_filter,mem_univ,true_and,mem_Ici,Fin.le_def,and_iff_right_iff_imp]
      exact fun a => g.trans a
    rw [e,Fin.card_Ici]
    have := depth Y (n+h-1-j.val) V
    rw [card] at r
    change h ≤ j.val at g
    omega
  obtain ⟨W,w,c⟩ := select (F := fun i : Fin n => level X i.val)
    (G := fun i => level Y (n+h-1-i.val))
    (fun _ _ e => u X e) (fun _ _ e => u Y (Nat.sub_le_sub_left e _)) a b r L
    (fun i hi => mem_filter.mpr ⟨mem_univ _,l i hi⟩)
  exact ⟨W,w.trans v,c⟩

variable {ι : Type} [LinearOrder ι] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Lower comparison along one of the flags. The order on the second
list will be the dual of the first order. -/
theorem mixedVolume (p : ∀ i, 0 < s i) (m : Antitone s)
    {W : Submodule ℂ E} {S : Finset ι} (d : finrank ℂ W = S.card)
    (X : E →ₗ[ℂ] Port n) (e : W ≃ₗ[ℂ] H) (L : H →ₗ[ℂ] Port n)
    (j : ∀ w, L (e w) = X w.val) (iso : ∀ w, ‖L w‖ = ‖w‖)
    (r : ι → ℕ) (idx : ι → Fin n) (a : ∀ i ∈ S, r i = (idx i).val)
    (b : Meets W S (fun i => level X (r i))) :
    (∏ i ∈ S, s (idx i))^2 ≤ volumeSq ((portMap (spectrum s)).comp L) := by
  let f := S.orderIsoOfFin rfl
  have eq : ∏ i : Fin S.card, s (idx (f i).val) = ∏ i ∈ S, s (idx i) :=
    (Equiv.prod_comp f.toEquiv (fun i : ↥S => s (idx i.val))).trans
      (prod_finset_coe (fun i => s (idx i)) S)
  rw [volumeProd _ (e.finrank_eq.symm.trans d),← eq,← prod_pow]
  apply prod_le_prod₀ (fun i _ => sq_nonneg _)
  intro i _
  let y := (f i).val
  have hy : y ∈ S := (f i).property
  have g : (Iic i).card ≤ (S.filter (· ≤ y)).card :=
    card_le_card_of_injOn (fun k => (f k).val)
      (fun k hk => mem_filter.mpr ⟨(f k).property,f.monotone (mem_Iic.mp hk)⟩)
      (fun _ _ _ _ he => f.injective (Subtype.ext he))
  rw [Fin.card_Iic] at g
  let U : Submodule ℂ E := W ⊓ level X (r y)
  let u : U ≤ W := inf_le_left
  apply pow_le_pow_left₀ (p _).le
  refine singularTest _ (e.toLinearMap.comp (Submodule.inclusion u))
    (e.injective.comp (Submodule.inclusion_injective u)) (g.trans (b y hy)) ?_
  intro w
  let z := e (Submodule.inclusion u w)
  change (s (idx y))^2 * ‖z‖^2 ≤ ‖portMap (spectrum s) (L z)‖^2
  rw [← iso z,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply sum_le_sum
  intro k _
  change _ ≤ ‖(spectrum s *ᵥ (L z).ofLp) k‖^2
  rw [spectrum,Matrix.mulVec_diagonal,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  by_cases q : k ≤ idx y
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (p _).le (m q) _) (sq_nonneg _)
  have t : L z k = 0 := by
    rw [show L z = X w.val from j _]
    exact w.property.2 k ((a y hy).trans_lt (lt_of_not_ge q))
  change _ ≤ _ * ‖L z k‖^2
  rw [t,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero]

end Incidence.Pure.Flags
