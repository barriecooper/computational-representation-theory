module

public import CRT.Boolean.Quadratic.XAG

/-! # Affine reductions of simultaneous outputs
Reuse the same products under input substitution, then change the free readout.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic.XAG

open Submodule

variable {V U : Type} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  {n : ℕ} {t : Bool}

private theorem pre (L : U →ₗ[F] V) (a : V) {f : V → F} (h : pol f = 0) :
    pol (fun x => f (L x + a)) = 0 := by
  obtain ⟨l,c,e⟩ := (modulo_affine f 0).mp (by simpa using h)
  suffices pol (fun x => f (L x + a)) = pol (0 : U → F) by simpa
  refine (modulo_affine _ _).mpr ⟨l.comp L,l a + c,fun x => ?_⟩
  simpa [add_assoc] using e (L x + a)

/-- Affine substitution preserves every available register at unchanged count. -/
theorem substitute (L : U →ₗ[F] V) (a : V) {S : Space V} (h : Trace t n S) :
    ∃ T, Trace t n T ∧ ∀ f, pol f ∈ S → pol (fun x => f (L x + a)) ∈ T := by
  induction h with
  | nil =>
    exact ⟨_,.nil,fun _ hf => (mem_bot F).mpr (pre L a ((mem_bot F).mp hf))⟩
  | gate _ f g hf hg flat ih =>
    obtain ⟨T,p,m⟩ := ih
    refine ⟨_,p.gate _ _ (m f hf) (m g hg)
      (fun ht => ⟨pre L a (flat ht).1,pre L a (flat ht).2⟩),fun u hu => ?_⟩
    obtain ⟨v,hv,c,rfl⟩ := (readout _ _ _).mp hu
    exact (readout _ _ _).mpr ⟨_,m v hv,c,rfl⟩

variable {I J O P : Type}

/-- A free reduction of r to q. The span inclusion allows arbitrary XOR mixing,
repetition, dropping outputs and addition of affine forms of the new inputs. -/
def Reduces (r : P → (J → F) → F) (q : O → (I → F) → F) :=
  ∃ L : (J → F) →ₗ[F] (I → F), ∃ a, required r ≤ required (fun i x => q i (L x + a))

/-- Concrete matrix criterion for the free output operation. -/
theorem matrix [Fintype O] (q : O → (I → F) → F) (L : (J → F) →ₗ[F] (I → F))
    (a : I → F) (M : P → O → F) (c : P → (J → F) → F) (h : ∀ j, pol (c j) = 0) :
    Reduces (fun j => c j + ∑ i, M j i • (fun x => q i (L x + a))) q := by
  refine ⟨L,a,span_le.mpr ?_⟩
  rintro _ ⟨j,rfl⟩
  simp only [map_add,h,zero_add,map_sum,map_smul]
  exact sum_mem fun i _ => smul_mem _ _ (subset_span (Set.mem_range_self i))

variable [Fintype I] [Fintype J] {r : P → (J → F) → F} {q : O → (I → F) → F}

/-- Free reductions preserve feasibility at each exact count in both models. -/
theorem Reduces.transfer (d : Reduces r q) (h : Realizes t q n) : Realizes t r n := by
  obtain ⟨L,a,k⟩ := d
  obtain ⟨S,p,m⟩ := exact_iff.mp h
  obtain ⟨T,b,v⟩ := substitute L a p
  refine exact_iff.mpr ⟨T,b,k.trans (span_le.mpr ?_)⟩
  rintro _ ⟨i,rfl⟩
  exact v _ (m (subset_span (Set.mem_range_self i)))

/-- Two reductions, for instance an affine change and its inverse, preserve
the full cost set without requiring existence of a minimum. -/
theorem costs (d : Reduces r q) (e : Reduces q r) (t : Bool) :
    {k | Realizes t r k} = {k | Realizes t q k} :=
  Set.ext fun _ => ⟨e.transfer,d.transfer⟩
/-- Invertible affine input and output changes preserve the full cost set.
The two translations may be arbitrary, including nonzero constants. -/
theorem coordinates [Fintype O] [Fintype P] (q : O → (I → F) → F)
    (L : (J → F) ≃ₗ[F] (I → F)) (a : I → F) (M : (O → F) ≃ₗ[F] (P → F))
    (b : P → F) (t : Bool) :
    {k | Realizes t (fun j x => (M (fun i => q i (L x + a)) + b) j) k} =
    {k | Realizes t q k} := by
  classical
  have changeBasis {A B C D : Type} [Fintype A] (u : A → (C → F) → F)
      (l : (D → F) ≃ₗ[F] (C → F)) (v : C → F) (m : (A → F) ≃ₗ[F] (B → F))
      (w : B → F) :
      Reduces (fun j x => (m (fun i => u i (l x + v)) + w) j) u := by
    have eq (y : A → F) (j : B) : m y j = ∑ i, m (Pi.single i 1) j * y i := by
      have e : ∑ i, y i • (Pi.single i 1 : A → F) = y := by
        funext i
        simp [Finset.sum_apply,Pi.single_apply]
      conv_lhs => rw [← e,map_sum]
      simp [Finset.sum_apply,mul_comm]
    convert matrix u l.toLinearMap v (fun j i => m (Pi.single i 1) j)
      (fun j _ => w j) (fun _ => const_pol _) using 1
    funext j x
    rw [Pi.add_apply,eq]
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      LinearEquiv.coe_coe,add_comm]
  apply costs (changeBasis q L a M b)
  have inv := changeBasis (fun j x => (M (fun i => q i (L x + a)) + b) j)
    L.symm (-(L.symm a)) M.symm (-(M.symm b))
  simpa only [map_add,map_neg,LinearEquiv.apply_symm_apply,add_assoc,
    neg_add_cancel,add_zero,LinearEquiv.symm_apply_apply,add_neg_cancel] using inv


/-- Add new inputs and any affine coordinates on the enlarged domain. -/
def extend (q : O → (I → F) → F) (c : P → (I ⊕ J → F) → F) :
    O ⊕ P → (I ⊕ J → F) → F :=
  Sum.elim (fun i x => q i (fun j => x (.inl j))) c

/-- Projection and zero extension split the padded instance. -/
theorem padded (q : O → (I → F) → F) (c : P → (I ⊕ J → F) → F)
    (h : ∀ j, pol (c j) = 0) (t : Bool) :
    {k | Realizes t (extend q c) k} = {k | Realizes t q k} := by
  apply costs
  · refine ⟨LinearMap.pi (fun i => LinearMap.proj (.inl i)),0,span_le.mpr ?_⟩
    rintro _ ⟨i,rfl⟩
    simp only [add_zero]
    cases i with
    | inl i => exact subset_span (Set.mem_range_self i)
    | inr j => change pol (c j) ∈ _; rw [h]; exact zero_mem _
  · let L : (I → F) →ₗ[F] (I ⊕ J → F) := LinearMap.pi (Sum.elim LinearMap.proj (fun _ => 0))
    refine ⟨L,0,span_le.mpr ?_⟩
    rintro _ ⟨i,rfl⟩
    simp only [add_zero]
    exact subset_span ⟨Sum.inl i,rfl⟩

end Incidence.BooleanQuadratic.XAG
