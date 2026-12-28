module

public import CRT.Algebraic.Observation.FlagBounds

/-!
# Multiplicative obstruction on every sublist

Restrict both pure operators to the projections of one selected
kernel plane. The graph equations identify their product of volumes
with the corresponding mixed product, so no graph condition number
enters the price.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure
open Module LinearMap Finset
variable {n h k : ℕ} {s : Fin n → ℝ} {A D : Sq n}

private theorem pureVolume {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A : Sq n) (L : E →ₗ[ℂ] Port n)
    (inj : Function.Injective L) (iso : ∀ x, ‖L x‖ = ‖x‖)
    {l : ℕ} (d : finrank ℂ E = l) :
    volumeSq ((portMap A).comp L) ≤ ∏ i : Fin l, (portMap A).singularValues i ^ 2 := by
  rw [volumeProd _ d]
  apply prod_le_prod₀ (fun i _ => sq_nonneg _)
  intro i _
  exact pow_le_pow_left₀ (singularValues_nonneg _ _) (restrictSingular _ L inj iso i
    (d.symm ▸ i.isLt)) _

private theorem onImages {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (X Y : E →ₗ[ℂ] Port n) (rel : ∀ w, portMap A (X w) + portMap (spectrum s) (Y w) = 0 ∧
      portMap D (Y w) + portMap (spectrum s) (X w) = 0)
    (p : ∀ i, 0 < s i) (m : Antitone s) (S : Finset (Fin n)) (hs : ∀ i ∈ S, h ≤ i.val)
    (W : Submodule ℂ E) (w : finrank ℂ W = S.card)
    (a : Flags.Meets W S (fun i => Flags.level X i.val))
    (b : Flags.Meets (ι := (Fin n)ᵒᵈ) W S (fun i => Flags.level Y (n+h-1-i.val)))
    (x : W ≃ₗ[ℂ] U) (y : W ≃ₗ[ℂ] V) (L : U →ₗ[ℂ] Port n) (R : V →ₗ[ℂ] Port n)
    (iu : Function.Injective L) (iv : Function.Injective R)
    (lu : ∀ i, ‖L i‖ = ‖i‖) (lv : ∀ i, ‖R i‖ = ‖i‖)
    (xu : ∀ i, L (x i) = X i.val) (yv : ∀ i, R (y i) = Y i.val) :
    (∏ i ∈ S, s i * s (flipAt h i)) ≤
    ∏ j : Fin S.card, (portMap A).singularValues j * (portMap D).singularValues j := by
  let e := x.symm.trans y
  have l := Flags.mixedVolume (H := U) p m w X x L xu
    lu Fin.val (fun i => i) (fun _ _ => rfl) a
  have r := Flags.mixedVolume (H := V) (ι := (Fin n)ᵒᵈ) (S := S) p m w Y y R
    yv lv (fun i => n+h-1-i.val) (flipAt h)
    (fun i hi => by have := (tail (hs i hi)).2; omega) b
  have u := pureVolume (E := U) A L iu lu
    (x.finrank_eq.symm.trans w)
  have v := pureVolume (E := V) D R iv lv
    (y.finrank_eq.symm.trans w)
  have f := volumePair (E := U) (H := V)
    ((portMap A).comp L) ((portMap (spectrum s)).comp L)
    ((portMap D).comp R) ((portMap (spectrum s)).comp R) e
  have c (z : U) : X (x.symm z).val = L z :=
    (xu _).symm.trans (congrArg L (x.apply_symm_apply z))
  have t := f (by
      apply LinearMap.ext
      intro z
      have g := (rel (x.symm z).val).1
      rw [c,← yv] at g
      exact eq_neg_of_add_eq_zero_left g)
    (by
      apply LinearMap.ext
      intro z
      have g := (rel (x.symm z).val).2
      rw [c,← yv] at g
      exact eq_neg_of_add_eq_zero_right g)
  apply le_of_sq_le_sq _ (prod_nonneg fun _ _ =>
    mul_nonneg (singularValues_nonneg _ _) (singularValues_nonneg _ _))
  conv_rhs => rw [prod_mul_distrib,mul_pow,← prod_pow,← prod_pow]
  rw [prod_mul_distrib,mul_pow]
  exact ((mul_le_mul l r (sq_nonneg _) (by unfold volumeSq; positivity)).trans_eq t.symm).trans
    (mul_le_mul u v (by unfold volumeSq; positivity) (prod_nonneg fun _ _ => sq_nonneg _))

private theorem graphProduct {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (X Y : E →ₗ[ℂ] Port n) (d : n-h ≤ finrank ℂ E)
    (ix : Function.Injective X) (iy : Function.Injective Y)
    (rel : ∀ w, portMap A (X w) + portMap (spectrum s) (Y w) = 0 ∧
      portMap D (Y w) + portMap (spectrum s) (X w) = 0)
    (p : ∀ i, 0 < s i) (m : Antitone s) (S : Finset (Fin n)) (hs : ∀ i ∈ S, h ≤ i.val) :
    (∏ i ∈ S, s i * s (flipAt h i)) ≤
    ∏ j : Fin S.card, (portMap A).singularValues j * (portMap D).singularValues j := by
  obtain ⟨W,_,w,a,b⟩ := Flags.coordinatePlane X Y ⊤ (h := h)
    (by rw [finrank_top]; omega) S hs
  let U := range (X.domRestrict W)
  let V := range (Y.domRestrict W)
  let x : W ≃ₗ[ℂ] U := LinearEquiv.ofInjective (X.domRestrict W) (ix.comp W.subtype_injective)
  let y : W ≃ₗ[ℂ] V := LinearEquiv.ofInjective (Y.domRestrict W) (iy.comp W.subtype_injective)
  exact onImages (U := ↥U) (V := ↥V) X Y rel p m S hs W w a b x y U.subtype V.subtype
    U.subtype_injective V.subtype_injective (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

/-- Any selected products on the reversed tail are controlled by the
same number of leading singular values of each pure block. -/
theorem subsetProduct (p : ∀ i, 0 < s i) (m : Antitone s)
    (fit : Fits A (spectrum s) D k) (eq : n+h = 2*k) (S : Finset (Fin n))
    (hs : ∀ i ∈ S, h ≤ i.val) :
    (∏ i ∈ S, s i * s (flipAt h i)) ≤
    ∏ j : Fin S.card, (portMap A).singularValues j * (portMap D).singularValues j := by
  obtain ⟨X,Y,d,ix,iy,rel⟩ := graphData p fit
  exact graphProduct X Y (h := h) (by omega) ix iy rel p m S hs

end Incidence.Pure
