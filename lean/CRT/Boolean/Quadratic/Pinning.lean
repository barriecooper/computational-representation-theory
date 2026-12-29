module

public import CRT.Boolean.Quadratic.ZeroRegion

/-! # One cut per independent pair

On a product of three-cell sets any prescribed linear combination of
the tested bits can be pinned at no extra cost. Choose its local part
on each pair, using the level one for the sum of the two bits.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs
open Module Submodule
variable {V : Type} [AddCommGroup V] [Module F V]

/-- A triangular sequence of independent binary tests. K is the space
of directions changing none of the bits. -/
inductive Grid : ℕ → Set V → Submodule F V → Prop
  | nil : Grid 0 Set.univ ⊤
  | add {m D K} (prev : Grid m D K) (l r : Dual F V) (c d : F)
      (a b : V) (ha : a ∈ K) (hb : b ∈ K)
      (ea : l a = 1 ∧ r a = 0) (eb : l b = 0 ∧ r b = 1) :
      Grid (m+1) (region D l r c d) (K ⊓ l.ker ⊓ r.ker)

variable {m : ℕ} {D : Set V} {K : Submodule F V}

/-- Untested directions preserve the region. -/
theorem Grid.stable (g : Grid m D K) : ∀ x ∈ D, ∀ y ∈ K, x+y ∈ D := by
  induction g with
  | nil => intros; trivial
  | add p l r c d a b ha hb ea eb ih =>
    intro x hx y hy
    exact ⟨ih _ hx.1 _ hy.1.1,by
      rw [map_add,map_add r,LinearMap.mem_ker.mp hy.1.2,LinearMap.mem_ker.mp hy.2,
        add_zero,add_zero]; exact hx.2⟩

variable [FiniteDimensional F V]

/-- A single scalar level costs at most one dimension. -/
theorem cutDim (U : Submodule F V) (l : Dual F V) :
    finrank F U ≤ finrank F (U ⊓ l.ker : Submodule F V) + 1 := by
  have i := finrank_sup_add_finrank_inf_eq U l.ker
  have j := l.finrank_range_add_finrank_ker
  have r := l.range.finrank_le
  rw [Module.finrank_self] at r
  have b := (U ⊔ l.ker : Submodule F V).finrank_le
  omega

omit [FiniteDimensional F V] in
private theorem chooseLevel (u v c d : F) :
    ∃ i j k : F, (i=1 ∨ j=1) ∧
      (∀ x y : F, i*x+j*y=k → (x+c)*(y+d)=0) ∧
      ∀ x y : F, i*x+j*y=0 → u*x+v*y=0 := by
  revert u v c d
  decide

/-- One level per pair suffices to pin any test supported on the grid. -/
theorem Grid.pin (g : Grid m D K) (p : Dual F V) (h : ∀ y ∈ K, p y = 0) :
    ∃ (U : Submodule F V) (x : V), K ≤ U ∧ finrank F V ≤ finrank F U + m ∧
      (∀ y ∈ U, p y = 0) ∧ ∀ y ∈ U, y+x ∈ D := by
  induction g generalizing p with
  | nil => exact ⟨⊤,0,le_rfl,by simp,h,fun _ _ => trivial⟩
  | @add m D K g l r c d a b ha hb ea eb ih =>
    let t : Dual F V := p - (p a • l + p b • r)
    have ht (y : V) (hy : y ∈ K) : t y = 0 := by
      have e := h (y - (l y • a + r y • b)) ⟨⟨K.sub_mem hy
        (K.add_mem (K.smul_mem _ ha) (K.smul_mem _ hb)),
        by simp [LinearMap.mem_ker,ea,eb]⟩,by simp [LinearMap.mem_ker,ea,eb]⟩
      simpa [t,mul_comm] using e
    obtain ⟨U,x,i,j,k,e⟩ := ih t ht
    obtain ⟨u,v,w,non,zero,rel⟩ := chooseLevel (p a) (p b) c d
    let L : Dual F V := u • l + v • r
    obtain ⟨z,hz,tz⟩ : ∃ z ∈ U, L z = 1 := by
      rcases non with rfl|rfl
      · exact ⟨a,i ha,by simp [L,ea]⟩
      · exact ⟨b,i hb,by simp [L,eb]⟩
    let s := (w-L x) • z
    have hs : s ∈ U := U.smul_mem _ hz
    refine ⟨U ⊓ L.ker,s+x,?_,by have := cutDim U L; omega,?_,?_⟩
    · intro y hy
      exact ⟨i hy.1.1,by simp [L,LinearMap.mem_ker,LinearMap.mem_ker.mp hy.1.2,
        LinearMap.mem_ker.mp hy.2]⟩
    · intro y hy
      exact (sub_eq_zero.mp (k y hy.1)).trans (rel _ _ (LinearMap.mem_ker.mp hy.2))
    intro y hy
    refine ⟨by rw [← add_assoc]; exact e _ (U.add_mem hy.1 hs),zero _ _ ?_⟩
    change L (y+(s+x)) = w
    rw [map_add,map_add,LinearMap.mem_ker.mp hy.2,zero_add]
    simp [s,tz]

end Incidence.BooleanQuadratic.Pairs
