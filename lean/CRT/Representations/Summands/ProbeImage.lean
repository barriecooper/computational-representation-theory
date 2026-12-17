module

public import CRT.Representations.Summands.Probes

/-! # Natural images and descent of matrix idempotents -/

@[expose] public section
noncomputable section
namespace Incidence.Probes
open CategoryTheory CategoryTheory.Preadditive
universe u
variable {k : Type} [Field k] {C : Type u} [Category.{0} C] [Preadditive C] [Linear k C]
  {T J : Type} {P : T → C} {X Y Z : C}

variable (k) (P) (e : X ⟶ X)

def fixed (i : T) : Submodule k (P i ⟶ X) where
  carrier := {f | f ≫ e = f}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb; exact (add_comp _ _ _ _ _ _).trans (congrArg₂ (· + ·) ha hb)
  smul_mem' := by intro r a ha; exact (Linear.smul_comp _ _ _ r a e).trans (congrArg (r • ·) ha)

variable {P}
theorem fixed_range (he : e ≫ e = e) (i : T) :
    fixed k P e i = LinearMap.range ((post (k := k) (P := P) e).app i) := by
  ext x
  constructor
  · exact fun h => ⟨x,h⟩
  rintro ⟨f,rfl⟩
  change (f ≫ e) ≫ e = _
  rw [Category.assoc,he]
  rfl

def pull {i j : T} (a : P i ⟶ P j) : fixed k P e j →ₗ[k] fixed k P e i where
  toFun f := ⟨a ≫ f.val,by
    change (a ≫ f.val) ≫ e = a ≫ f.val
    rw [Category.assoc,show f.val ≫ e = f.val from f.property]⟩
  map_add' _ _ := Subtype.ext (comp_add _ _ _ _ _ _)
  map_smul' _ _ := Subtype.ext (Linear.comp_smul _ _ _ _ _ _)

def project (he : e ≫ e = e) (i : T) : (P i ⟶ X) →ₗ[k] fixed k P e i :=
  ((post (k := k) (P := P) e).app i).codRestrict _ fun f => by
    change (f ≫ e) ≫ e = f ≫ e
    rw [Category.assoc,he]

variable (P) (Y)
def Represents := ∃ b : ∀ i, (P i ⟶ Y) ≃ₗ[k] fixed k P e i,
  ∀ i j (a : P i ⟶ P j) (f : P j ⟶ Y), b i (a ≫ f) = pull k e a (b j f)

theorem descent [Fintype J] {L : Type} [Fintype L]
    (R : Resolution P X J) (S : Resolution P Y L) (he : e ≫ e = e) :
    Represents k P Y e ↔ ∃ (r : X ⟶ Y) (s : Y ⟶ X), r ≫ s = e ∧ s ≫ r = 𝟙 Y := by
  constructor
  · rintro ⟨b,n⟩
    let u : Family k P Y X :=
      { app := fun i => (fixed k P e i).subtype.comp (b i).toLinearMap
        natural := fun i j a f => congrArg Subtype.val (n i j a f) }
    let v : Family k P X Y :=
      { app := fun i => (b i).symm.toLinearMap.comp (project k e he i)
        natural := by
          intro i j a f
          apply (b i).injective
          change b i ((b i).symm _) = b i (a ≫ (b j).symm _)
          rw [n,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
          exact Subtype.ext (Category.assoc _ _ _) }
    refine ⟨recover R v,recover S u,detect (k := k) R ?_,detect (k := k) S ?_⟩
    · intro i f
      rw [← Category.assoc,recover_apply,recover_apply]
      exact congrArg Subtype.val ((b i).apply_symm_apply (project k e he i f))
    intro i f
    rw [← Category.assoc,recover_apply,recover_apply,Category.comp_id]
    apply (b i).injective
    change b i ((b i).symm _) = _
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext (b i f).property
  rintro ⟨r,s,rfl,h⟩
  refine ⟨fun i => LinearEquiv.ofLinearMap
    (((post (k := k) (P := P) s).app i).codRestrict _ (fun f => ?_))
    (((post (k := k) (P := P) r).app i).comp (fixed k P (r ≫ s) i).subtype) ?_ ?_,
    fun i j a f => Subtype.ext (Category.assoc _ _ _)⟩
  · change (f ≫ s) ≫ r ≫ s = f ≫ s
    rw [Category.assoc,← Category.assoc s,h,Category.id_comp]
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (Category.assoc x.val r s).trans x.property
  apply LinearMap.ext
  intro x
  change (x ≫ s) ≫ r = x
  rw [Category.assoc,h,Category.comp_id]

variable [Fintype J] {P} (R : Resolution P X J)

/-- In a genuine sum the probe transform is the finite sum of representables. -/
def columns (diag : ∀ j, R.col j ≫ R.row j = 𝟙 _)
    (off : ∀ i j, i ≠ j → R.col i ≫ R.row j = 0) (t : T) :
    (P t ⟶ X) ≃ₗ[k] (∀ j, P t ⟶ P (R.tag j)) where
  toFun f j := f ≫ R.row j
  map_add' _ _ := funext fun _ => add_comp _ _ _ _ _ _
  map_smul' _ _ := funext fun _ => Linear.smul_comp _ _ _ _ _ _
  invFun f := ∑ j, f j ≫ R.col j
  left_inv f := by simp only [Category.assoc,← comp_sum,R.total,Category.comp_id]
  right_inv f := by
    funext j
    change (∑ i, f i ≫ R.col i) ≫ R.row j = f j
    rw [sum_comp,Finset.sum_eq_single j]
    · rw [Category.assoc,diag,Category.comp_id]
    · intro i _ ne
      simp [off i j ne]
    · simp

theorem matrix (t : T) (f : ∀ j, P t ⟶ P (R.tag j)) (j : J) :
    (∑ i, f i ≫ R.col i) ≫ e ≫ R.row j =
      ∑ i, f i ≫ (R.col i ≫ e ≫ R.row j) := by
  simp only [sum_comp,Category.assoc]

end Incidence.Probes
