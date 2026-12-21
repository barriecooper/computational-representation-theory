module

public import CRT.Representations.Morphisms.TableDual

/-! # Testing tables by squarefree expansion in global bit coordinates

On a finite bit cube each coordinate is idempotent as a function. Squarefree monomials test
subsets of the active coordinates. This description works in characteristic two, where the
two possible signs cannot distinguish a bit.
-/

@[expose] public section
noncomputable section
namespace Incidence.Tables.Affine
open Finsupp Module
open scoped Classical
variable {S I J k : Type} [Field k]

variable {V : Type} [Finite V]

def polynomial (k : Type) [Field k] (e : S ≃ Set V) :
    (Set V →₀ k) ≃ₗ[k] (S → k) :=
  (LinearEquiv.ofBijective lower ⟨lower_inj,lower_onto⟩).trans
    (LinearEquiv.funCongrLeft k k e)

/-- The monomial for U is one exactly when every bit in U is active. The empty subset gives the
constant test. -/
def mono (k : Type) [Field k] (e : S ≃ Set V) (U : Set V) (s : S) : k :=
  if U ⊆ e s then 1 else 0

omit [Finite V] in
theorem square (e : S ≃ Set V) (U W : Set V) :
    mono k e U * mono k e W = mono k e (U ∪ W) := by
  funext x
  by_cases u : U ⊆ e x <;> by_cases w : W ⊆ e x <;>
    simp [mono,Set.union_subset_iff,u,w]

theorem basis_eval (e : S ≃ Set V) (U : Set V) :
    polynomial k e (single U 1) = mono k e U := by
  funext s
  change weight (Set.Iic (e s)) (single U 1) = _
  simp [mono,weight]

variable {Y A : I → Type} (r : ∀ i, S → Y i) (d : ∀ i, Y i ≃ Set (A i))

abbrev Index (A : I → Type) := Σ i, Set (A i)

def products (k : Type) [Field k] (u : Index A) : S → k :=
  mono k (d u.1) u.2 ∘ r u.1

def localMom (t : ∀ i, Y i →₀ k) (u : Index A) :=
  weight (Set.Ici u.2) (send (d u.1) (t u.1))

theorem local_inj : Function.Injective (localMom (k := k) d) := by
  intro x y e
  funext i
  apply Tables.injective (d i).injective
  exact lower_inj (A := (Set (A i))ᵒᵈ) (k := k) (funext fun a => congrFun e ⟨i,a⟩)

theorem local_push (m : S →₀ k) :
    localMom d (marginal r m) = test (products r d k) m := by
  funext u
  change weight (Set.Ici u.2) (send (d u.1) (send (r u.1) m)) = _
  rw [compose,weight_send]
  rfl

variable (e : S ≃ Set V)

def expand (k : Type) [Field k] (e : S ≃ Set V) :=
  (polynomial k e).symm.toLinearMap ∘ products r d k

variable [Finite S]

theorem moment_image (t : ∀ i, Y i →₀ k) :
    t ∈ LinearMap.range (marginal r) ↔
      ∀ c : Index A →₀ k, linearCombination k (expand r d k e) c = 0 →
        linearCombination k (localMom d t) c = 0 := by
  have h : t ∈ LinearMap.range (marginal r) ↔
      localMom d t ∈ LinearMap.range (test (products r d k)) := by
    constructor
    · rintro ⟨m,rfl⟩
      exact ⟨m,(local_push r d m).symm⟩
    rintro ⟨m,a⟩
    exact ⟨m,local_inj d ((local_push r d m).trans a)⟩
  rw [h,test_image]
  apply forall_congr'
  intro c
  unfold expand
  rw [← apply_linearCombination]
  simp

theorem local_bijective [∀ i, Finite (A i)] (d : ∀ i, Y i ≃ Set (A i)) :
    Function.Bijective (localMom (k := k) d) := by
  refine ⟨local_inj d,fun y => ?_⟩
  have aux (i : I) : ∃ m : Set (A i) →₀ k, ∀ u, weight (Set.Ici u) m = y ⟨i,u⟩ := by
    obtain ⟨m,h⟩ := lower_onto (A := (Set (A i))ᵒᵈ) (fun u => y ⟨i,u⟩)
    exact ⟨m,fun u => congrFun h u⟩
  choose m hm using aux
  refine ⟨fun i => send (d i).symm (m i),?_⟩
  funext u
  rw [localMom,compose,identity ((d u.1) ∘ (d u.1).symm) (fun x => (d u.1).apply_symm_apply x)]
  exact hm u.1 u.2

/-- Marginal rank is the dimension of the span of the pulled-back local products. Count
independent functions rather than their formal labels, since products from different
observations may coincide. -/
theorem product_rank (r : ∀ i, S → Y i) (d : ∀ i, Y i ≃ Set (A i)) :
    finrank k (LinearMap.range (marginal (k := k) r)) =
      finrank k (Submodule.span k (Set.range (products r d k))) := by
  have h : LinearMap.ker (marginal (k := k) r) = LinearMap.ker (test (products r d k)) := by
    apply Submodule.ext
    intro m
    rw [LinearMap.mem_ker,LinearMap.mem_ker,← (local_inj d).eq_iff,local_push]
    simp [show localMom d (0 : ∀ i, Y i →₀ k) = 0 from by ext; simp [localMom]]
  have a := (marginal (k := k) r).finrank_range_add_finrank_ker
  rw [h] at a
  rw [Nat.add_right_cancel (a.trans (test (products r d k)).finrank_range_add_finrank_ker.symm),
    test_rank]

/-- Expand the same product tests in squarefree coordinates on the global cube. Their span
retains the rank without dividing by two or assuming that signs form a basis. -/
theorem moment_rank :
    finrank k (LinearMap.range (marginal (k := k) r)) =
      finrank k (Submodule.span k (Set.range (expand r d k e))) := by
  rw [product_rank r d,expand,Set.range_comp,← Submodule.map_span]
  exact (Submodule.equivMapOfInjective _ (polynomial k e).symm.injective _).finrank_eq

end Incidence.Tables.Affine
