module

public import CRT.Boolean.Quadratic.Cells

/-! # Chronological Boolean AND traces and normalization at the output dimension bound. -/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module Submodule
variable {V : Type} [AddCommGroup V]

/-- Stores of polar tables, forgetting precisely the free affine corrections. -/
abbrev Space (V : Type) := Submodule F (V → V → F)

/-- One chronological AND extends the available observation space. -/
def push (S : Space V) (f : V → F) := S ⊔ span F {pol f}

/-- Semantic traces. A register is available exactly when its polarization
is in the current space. In parallel mode both operands must be affine. -/
inductive Trace (parallel : Bool) : ℕ → Space V → Prop
  | nil : Trace parallel 0 ⊥
  | gate {s S} (prev : Trace parallel s S) (f g : V → F)
      (left : pol f ∈ S) (right : pol g ∈ S)
      (flat : parallel = true → pol f = 0 ∧ pol g = 0) :
      Trace parallel (s+1) (push S (f*g))

/-- Free readout from the old wires and the newest register.
The reverse direction compiles a membership proof to an XOR step. -/
theorem readout (S : Space V) (p f : V → F) :
    pol f ∈ push S p ↔ ∃ g : V → F, pol g ∈ S ∧ ∃ c : F, f = g + c • p := by
  constructor
  · intro h
    obtain ⟨y,hy,z,hz,e⟩ := mem_sup.mp h
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hz
    refine ⟨f - c • p, ?_, c, (sub_add_cancel _ _).symm⟩
    rw [map_sub, map_smul, ← e, add_sub_cancel_right]
    exact hy
  · rintro ⟨g,h,c,rfl⟩
    rw [map_add, map_smul]
    exact mem_sup.mpr ⟨_,h,_,mem_span_singleton.mpr ⟨c,rfl⟩,rfl⟩

/-- Alternating second differences are additive in one slot (and by
symmetry both) precisely in degree at most two. -/
theorem quad_iff (f : V → F) :
    Quad f ↔ ∀ a x y, pol f (x+y) a = pol f x a + pol f y a := by
  have id (a x y : V) : pol (diff f a) x y =
      pol f (x+y) a + (pol f x a + pol f y a) := by
    simp only [pol, LinearMap.coe_mk, AddHom.coe_mk, diff, zero_add]
    have h (u : F) : u + u + u = u := by rw [CharTwo.add_self_eq_zero, zero_add]
    -- Collect repeated constants in the binary field.
    conv_lhs =>
      rw [← h (f a), ← h (f 0)]
    abel
  have zero (u v : F) : u + v = 0 ↔ u = v := by decide +revert
  constructor
  · intro h a x y
    rw [← zero, ← id, h]
    rfl
  · intro h a
    funext x y
    rw [id, h, CharTwo.add_self_eq_zero]
    rfl

variable {ι : Type}

/-- The required space forgets affine terms, output order and repetition. -/
def required (q : ι → V → F) : Space V := span F (Set.range fun i => pol (q i))

/-- An affine readout of a quadratic tuple is still quadratic. -/
theorem quad_of_mem {q : ι → V → F} (hq : ∀ i, Quad (q i))
    {f : V → F} (hf : pol f ∈ required q) : Quad f := by
  rw [quad_iff]
  intro a x y
  exact span_induction (p := fun b _ => b (x+y) a = b x a + b y a)
    (by rintro _ ⟨i,rfl⟩; exact (quad_iff _).mp (hq i) a x y)
    (by simp) (by intros; simp_all only [Pi.add_apply]; abel)
    (by intros; simp_all only [Pi.smul_apply, smul_add]) hf

/-- Exact AND count, allowing arbitrary affine readouts for all outputs. -/
def Computes (parallel : Bool) (q : ι → V → F) (s : ℕ) :=
  ∃ S, Trace parallel s S ∧ required q ≤ S

variable [Fintype V] {s : ℕ} {S : Space V} {b : Bool}

/-- A stored AND can add at most one independent polar table, even with feedback. -/
theorem Trace.bound (h : Trace b s S) : finrank F S ≤ s := by
  induction h with
  | nil => simp
  | @gate s S _ f g _ _ _ ih =>
    by_cases e : pol (f*g) ∈ S
    · rw [push, sup_eq_left.mpr ((span_singleton_le_iff_mem _ S).mpr e)]
      omega
    rw [push, finrank_sup_span_singleton (K := F) (V := V → V → F) (p := S) (v := pol (f*g)) e]
    omega

/-- No degree assumption on intermediate registers. -/
theorem dimension_bound {q : ι → V → F} (h : Computes b q s) :
    finrank F (required q) ≤ s := by
  obtain ⟨_,t,e⟩ := h
  exact (Submodule.finrank_mono e).trans t.bound

/-- Any trace with quadratic registers can be flattened at unchanged
cost and unchanged final space. Redundant gates can be padded by zero. -/
theorem Trace.flatten (h : Trace false s S) (hq : ∀ f, pol f ∈ S → Quad f) :
    Trace true s S := by
  induction h with
  | nil => exact .nil
  | @gate s S _ f g hf hg _ ih =>
    have sub : S ≤ push S (f*g) := le_sup_left
    have prev := ih fun u hu => hq u (sub hu)
    by_cases e : pol (f*g) ∈ S
    · rw [push, sup_eq_left.mpr ((span_singleton_le_iff_mem _ S).mpr e)]
      simpa [push] using Trace.gate prev 0 0 (by simp) (by simp) (by simp)
    have hp := hq (f*g) (le_sup_right (b := span F {pol (f*g)})
      (a := S) (subset_span (Set.mem_singleton _)))
    obtain ⟨l,r,hl,hr,eq⟩ := independent_product S f g (hq f (sub hf)) (hq g (sub hg)) hp hf hg e
    rw [eq]
    exact .gate prev l r (by simp [hl]) (by simp [hr]) (fun _ => ⟨hl,hr⟩)

/-- At the dimension bound, unrestricted sequential sharing buys nothing.
The degree constraint is on the requested outputs alone. -/
theorem saturated {q : ι → V → F} (hq : ∀ i, Quad (q i))
    (h : Computes false q s) (tight : s ≤ finrank F (required q)) :
    Computes true q s := by
  obtain ⟨T,t,e⟩ := h
  have eq : required q = T := Submodule.eq_of_le_of_finrank_le (K := F) (V := V → V → F) e (t.bound.trans tight)
  refine ⟨T,t.flatten ?_,e⟩
  intro f hf
  exact quad_of_mem (f := f) hq (eq.symm ▸ hf)

end Incidence.BooleanQuadratic
