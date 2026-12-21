module

public import CRT.Representations.Morphisms.ParityKernel

/-! # Exact functions contributing to parity row rank

The ternary parity constraints leave two observed bits at each gate. Their squarefree tests
consist of the constant, the two linear terms and a pair product. Leaf observations already
supply the linear terms.
-/

@[expose] public section
noncomputable section
namespace Incidence.RootedPorts.Parity
open Tables Tables.Affine Module
open scoped Classical
variable {V I k : Type} [Field k] (p : I → Fin 3 → V)

def leafBit (k : Type) [Field k] (v : V) (x : space p) : k :=
  if x.val v = 1 then 1 else 0

/-- Multiply the bit functions at the first two ordered ports on the space of satisfying
assignments. Repeated ports may turn this product back into a leaf function. -/
def gateProduct (k : Type) [Field k] (i : I) :=
  leafBit p k (p i 0) * leafBit p k (p i 1)

theorem pair_test (v : V ⊕ I) (u : Set Bool) (x : space p) :
    products (raw p) localBits k ⟨v,u⟩ x =
      (if false ∈ u then leafBit p k (v.elim id fun i => p i 0) x else 1) *
      (if true ∈ u then leafBit p k (v.elim id fun i => p i 1) x else 1) := by
  have h : u ⊆ localBits v (raw p v x) ↔
      (false ∈ u → x.val (v.elim id fun i => p i 0) = 1) ∧
      (true ∈ u → x.val (v.elim id fun i => p i 1) = 1) := by
    constructor
    · intro a
      exact ⟨fun b => a b,fun b => a b⟩
    rintro ⟨a,b⟩ (_|_) e
    · exact a e
    · exact b e
  simp only [products,Function.comp_apply,mono,h,leafBit]
  split_ifs <;> simp_all

variable [Nonempty V]

theorem product_set :
    Set.range (products (raw p) localBits k) =
      insert 1 (Set.range (leafBit p k) ∪ Set.range (gateProduct p k)) := by
  ext f
  constructor
  · rintro ⟨⟨v,u⟩,rfl⟩
    by_cases a : false ∈ u <;> by_cases b : true ∈ u
    · cases v with
      | inl v =>
        refine Or.inr (Or.inl ⟨v,funext fun x => ?_⟩)
        by_cases h : x.val v = 1 <;> simp [pair_test,a,b,leafBit,h]
      | inr i =>
        refine Or.inr (Or.inr ⟨i,funext fun x => ?_⟩)
        simp [pair_test,a,b,gateProduct]
    · exact Or.inr (Or.inl ⟨v.elim id (fun i => p i 0),funext fun x => by simp [pair_test,a,b]⟩)
    · exact Or.inr (Or.inl ⟨v.elim id (fun i => p i 1),funext fun x => by simp [pair_test,a,b]⟩)
    exact Or.inl (funext fun x => by simp [pair_test,a,b])
  rintro (rfl|⟨v,rfl⟩|⟨i,rfl⟩)
  · obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨⟨.inl v,∅⟩,funext fun x => by simp [pair_test]⟩
  · exact ⟨⟨.inl v,{false}⟩,funext fun x => by simp [pair_test]⟩
  · exact ⟨⟨.inr i,Set.univ⟩,funext fun x => by simp [pair_test,gateProduct]⟩

/-- For a finite vertex set, the constant, leaf bits and one product per gate span all the tests
needed for row rank. Dependence is measured on the constrained space over the chosen field. -/
theorem exact_rank [Finite V] :
    finrank k (LinearMap.range (rows (k := k) (layer p) target)) =
      finrank k (Submodule.span k
        (insert 1 (Set.range (leafBit p k) ∪ Set.range (gateProduct p k)))) := by
  rw [row_rank,product_rank _ localBits,product_set]

end Incidence.RootedPorts.Parity
