module

public import CRT.Boolean.Quadratic.Wedges

/-!
# Straight-line syntax for free affine readouts and charged ANDs

A wire reads a linear form and constant, optionally adding selected
registers. The newest stored product has index zero. Parallel operands
cannot mention registers. Outputs always have access to all registers.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module Submodule

variable (V : Type) [AddCommGroup V] [Module F V]

inductive Wire : Bool → ℕ → Type
  | input {b n} (l : Dual F V) (c : F) : Wire b n
  | step {n} (w : Wire false n) (c : F) : Wire false (n+1)

/-- The index counts stored ANDs, including unused gates. -/
inductive Code (parallel : Bool) : ℕ → Type
  | empty : Code parallel 0
  | gate {n} (p : Code parallel n) (u v : Wire V parallel n) : Code parallel (n+1)

variable {V} {b : Bool} {n : ℕ}

def Wire.eval : {b : Bool} → {n : ℕ} → Wire V b n → (Fin n → V → F) → V → F
  | _, _, .input l c, _ => fun x => l x + c
  | _, _, .step w c, r => w.eval (fun i => r i.succ) + c • r 0

def Code.run : {n : ℕ} → Code V b n → Fin n → V → F
  | _, .empty => Fin.elim0
  | _, .gate p u v => Fin.cons (u.eval p.run * v.eval p.run) p.run

/-- A concrete store realizes the semantic space exactly. -/
def Realizes (r : Fin n → V → F) (S : Space V) :=
  ∀ f : V → F, pol f ∈ S ↔ ∃ w : Wire V false n, w.eval r = f

theorem input_iff (r : Fin n → V → F) (f : V → F) :
    pol f = 0 ↔ ∃ w : Wire V true n, w.eval r = f := by
  constructor
  · intro h
    obtain ⟨l,e⟩ := affine_parts h
    exact ⟨.input l (f 0),funext fun x => (e x).symm⟩
  rintro ⟨w,rfl⟩
  cases w with
  | input l c =>
    change pol (⇑l + fun _ => c) = 0
    rw [map_add, affine_of_linear, const_pol, add_zero]

theorem empty_realizes (b : Bool) : Realizes (Code.empty (V := V) (parallel := b)).run ⊥ := by
  intro f
  change pol f = 0 ↔ _
  constructor
  · intro h
    obtain ⟨l,e⟩ := affine_parts h
    exact ⟨.input l (f 0),funext fun x => (e x).symm⟩
  rintro ⟨w,rfl⟩
  cases w with
  | input l c => exact (input_iff (Code.empty (V := V) (parallel := b)).run _).mpr ⟨.input l c,rfl⟩

theorem Realizes.extend {r : Fin n → V → F} {S : Space V} (h : Realizes r S)
    (p : V → F) : Realizes (Fin.cons p r) (push S p) := by
  intro f
  constructor
  · intro hf
    obtain ⟨g,hg,c,rfl⟩ := (readout S p f).mp hf
    obtain ⟨w,rfl⟩ := (h g).mp hg
    exact ⟨.step w c,rfl⟩
  rintro ⟨w,rfl⟩
  cases w with
  | input l c =>
    have e := (input_iff (Fin.cons p r) _).mpr ⟨.input l c,rfl⟩
    exact (show pol (fun x => l x + c) ∈ push S p by rw [show pol (fun x => l x + c) = 0 from e]; exact zero_mem _)
  | step w c => exact (readout _ _ _).mpr ⟨_,(h _).mpr ⟨w,rfl⟩,c,rfl⟩

theorem Realizes.operand {r : Fin n → V → F} {S : Space V} (h : Realizes r S)
    (b : Bool) (f : V → F) :
    (pol f ∈ S ∧ (b = true → pol f = 0)) ↔ ∃ w : Wire V b n, w.eval r = f := by
  cases b
  · simpa using h f
  · rw [← input_iff]
    simp only [true_implies, and_iff_right_iff_imp]
    intro e
    simp [e]

theorem Code.sound (p : Code V b n) : ∃ S, Trace b n S ∧ Realizes p.run S := by
  induction p with
  | empty => exact ⟨_,.nil,empty_realizes _⟩
  | gate _ u v ih =>
    obtain ⟨S,t,h⟩ := ih
    obtain ⟨a,c⟩ := (h.operand b _).mpr ⟨u,rfl⟩
    obtain ⟨d,e⟩ := (h.operand b _).mpr ⟨v,rfl⟩
    exact ⟨_,.gate t _ _ a d (fun k => ⟨c k,e k⟩),h.extend _⟩

theorem Trace.compile {S : Space V} (t : Trace b n S) :
    ∃ p : Code V b n, Realizes p.run S := by
  induction t with
  | nil => exact ⟨.empty,empty_realizes _⟩
  | gate _ f g a d flat ih =>
    obtain ⟨p,h⟩ := ih
    obtain ⟨u,rfl⟩ := (h.operand b f).mp ⟨a,fun k => (flat k).1⟩
    obtain ⟨v,rfl⟩ := (h.operand b g).mp ⟨d,fun k => (flat k).2⟩
    exact ⟨.gate p u v,h.extend _⟩

/-- Exact transport of the shared store and every output, in both modes. -/
theorem code_iff {ι : Type} (q : ι → V → F) :
    Computes b q n ↔ ∃ (p : Code V b n) (w : ι → Wire V false n),
      ∀ i, (w i).eval p.run = q i := by
  constructor
  · rintro ⟨S,t,e⟩
    obtain ⟨p,h⟩ := t.compile
    choose w hw using fun i => (h (q i)).mp (e (subset_span ⟨i,rfl⟩))
    exact ⟨p,w,hw⟩
  rintro ⟨p,w,e⟩
  obtain ⟨S,t,h⟩ := p.sound
  refine ⟨S,t,span_le.mpr ?_⟩
  rintro _ ⟨i,rfl⟩
  exact (h _).mpr ⟨w i,e i⟩

end Incidence.BooleanQuadratic
