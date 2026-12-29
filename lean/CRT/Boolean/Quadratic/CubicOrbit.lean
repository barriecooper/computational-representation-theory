module

public import CRT.Boolean.Quadratic.FibreRows

/-! # Prescribing rows for an irreducible cubic

For a turn with J³ = I + J the seven nonzero combinations of a vector
and its first two turns form a single orbit. Use `scale` for selection
in an arbitrary representation, or `prescribed` for an ordered store.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs.Cubic
open Module Submodule Orbit
variable {E : Type} [AddCommGroup E] [Module F E]

/-- The binary polynomial X³ + X + 1 vanishes on the turn. -/
def Relation (J : E →ₗ[F] E) := ∀ x, J (J (J x)) = x + J x

/-- Span through the second turn. -/
def closure (J : E →ₗ[F] E) (A : Submodule F E) :=
  hull J A ⊔ (A.map J).map J

variable {J : E →ₗ[F] E} (rot : Relation J)
include rot

/-- The inverse is I + J². -/
theorem injective : Function.Injective J := by
  intro x y e
  have t := congrArg J (congrArg J e)
  rw [rot,rot,e] at t
  exact add_right_cancel t

private theorem stable (A : Submodule F E) (x : E) (h : x ∈ closure J A) :
    J x ∈ closure J A := by
  obtain ⟨_,m,_,⟨_,⟨z,r,rfl⟩,rfl⟩,rfl⟩ := mem_sup.mp h
  obtain ⟨a,i,_,⟨b,k,rfl⟩,rfl⟩ := mem_sup.mp m
  rw [map_add,map_add,rot]
  exact add_mem (add_mem (mem_sup_left (mem_sup_right (mem_map_of_mem i)))
    (mem_sup_right (mem_map_of_mem (mem_map_of_mem k))))
    (mem_sup_left (add_mem (mem_sup_left r) (mem_sup_right (mem_map_of_mem r))))

variable [FiniteDimensional F E]

private theorem extend {A : Submodule F E} (h : ∀ x ∈ A, J x ∈ A)
    {x : E} (n : x ∉ A) :
    finrank F ↥(A ⊔ F ∙ x ⊔ F ∙ J x ⊔ F ∙ J (J x)) = finrank F A + 3 := by
  have back (v : E) (m : J v ∈ A) : v ∈ A := by
    have z := h _ (h _ m)
    rw [rot] at z
    simpa only [add_assoc,twice,add_zero] using A.add_mem z m
  have one : J x ∉ A ⊔ F ∙ x := by
    intro t
    obtain ⟨a,i,_,k,e⟩ := mem_sup.mp t
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp k
    rcases (show ∀ v : F, v=0 ∨ v=1 by decide) c with rfl|rfl
    · rw [zero_smul,add_zero] at e
      exact n (back _ (e ▸ i))
    rw [one_smul] at e
    apply n ∘ back _ ∘ back _ ∘ back _
    rw [rot,← e,add_left_comm,twice,add_zero]
    exact i
  have two : J (J x) ∉ A ⊔ F ∙ x ⊔ F ∙ J x := by
    intro t
    obtain ⟨a,i,_,k,e⟩ := mem_sup.mp t
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp k
    obtain ⟨b,l,_,m,rfl⟩ := mem_sup.mp i
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp m
    have z : J (J x) + c • J x + d • x ∈ A := by
      rw [← e,add_assoc (b + d • x),twice,add_zero,add_assoc,twice,add_zero]
      exact l
    have bit : ∀ v : F, v=0 ∨ v=1 := by decide
    rcases bit c with rfl|rfl <;> rcases bit d with rfl|rfl <;>
      simp only [zero_smul,one_smul,add_zero] at z
    · exact n (back _ (back _ z))
    · have v := h _ z
      rw [map_add,rot,add_assoc,twice,add_zero] at v
      exact n v
    · apply n ∘ back _ ∘ back _ ∘ back _ ∘ back _
      rw [rot,add_comm]
      exact z
    have v := h _ (h _ z)
    simp only [map_add] at v
    rw [rot,rot,add_comm (J x + _),add_assoc x (J x),← add_assoc (J x),twice,zero_add,add_assoc,twice,add_zero] at v
    exact n v
  rw [finrank_sup_span_singleton two,finrank_sup_span_singleton one,
    finrank_sup_span_singleton n]

private theorem units (P : Submodule F E) (st : ∀ x ∈ P, J x ∈ P) :
    3 ∣ finrank F P := by
  suffices ∀ (k : ℕ) (A : Submodule F E), A ≤ P → (∀ x ∈ A, J x ∈ A) →
      3 ∣ finrank F A → finrank F P ≤ finrank F A + k → 3 ∣ finrank F P by
    exact this (finrank F P) ⊥ bot_le (by simp) (by simp) (by simp)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro A sub h div le
    by_cases r : P ≤ A
    · rw [le_antisymm r sub]; exact div
    obtain ⟨x,m,n⟩ := Set.not_subset.mp (show ¬ (P : Set E) ⊆ A from r)
    let B := A ⊔ F ∙ x ⊔ F ∙ J x ⊔ F ∙ J (J x)
    have e : finrank F B = finrank F A + 3 := extend rot h n
    have small : B ≤ P := sup_le (sup_le (sup_le sub (by simpa using m))
      (by simpa using st _ m)) (by simpa using st _ (st _ m))
    have := finrank_mono small
    refine ih (k-3) (by omega) B small ?_ (by rw [e]; omega) (by omega)
    have eq : B = A ⊔ closure J (F ∙ x) := by
      simp only [closure,hull,Submodule.map_span,Set.image_singleton,B]
      ac_rfl
    rw [eq]
    intro y hy
    obtain ⟨a,i,b,j,rfl⟩ := mem_sup.mp hy
    rw [map_add]
    exact add_mem (mem_sup_left (h _ i)) (mem_sup_right (stable rot _ _ j))

/-- Closed dimensions are multiples of three, so the abstract pair
selection theorem applies even when the original rows are dependent. -/
theorem scale : Scale (closure J) 3 := by
  refine ⟨by decide,fun _ => le_sup_left.trans le_sup_left,?_,fun A =>
    units rot _ (stable rot A)⟩
  intro A B
  simp only [closure,hull,Submodule.map_sup]
  ac_rfl

omit rot [FiniteDimensional F E] in
/-- Pin one prescribed row per product, spanning with two turns. -/
theorem prescribed {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {K : Dual F V →ₗ[F] Dual F V} (r : Relation K)
    {m : ℕ} {S : Space V} (p : Trace false m S)
    (sees : ∀ u : V, (∀ f, pol f ∈ S → ∀ v, pol f u v = 0) → u = 0) :
    ∃ (U : Submodule F V) (x : V), finrank F V ≤ finrank F U + m ∧
      Cleared S U x ∧ closure K U.dualAnnihilator = ⊤ := by
  classical
  obtain ⟨s,all,pin⟩ := prescriptions p sees
  obtain ⟨c,choice,spans⟩ := (scale r).spanning all
  obtain ⟨U,x,n,k,sub⟩ := pin c choice
  exact ⟨U,x,n,k,top_unique (spans ▸ (scale r).mono sub)⟩

end Incidence.BooleanQuadratic.Pairs.Cubic
