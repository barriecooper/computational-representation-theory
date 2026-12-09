module

public import CRT.Boolean.Circuits.Core
public import CRT.Representations.Sections.IntrinsicCost
public import CRT.Representations.Sections.Core

@[expose] public section

namespace Incidence.BooleanCircuit

/-- Inputs and constants are nullary producers. The two binary labels are AND and OR. -/
abbrev Label (m : Nat) := Fin m ⊕ (Bool ⊕ (Bool ⊕ Unit))

def Label.arity : Label m → Nat
  | .inl _ | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 3
  | .inr (.inr (.inr _)) => 2

def Node.label : Node (Fin m) V → Label m
  | .input i => .inl i
  | .constant b => .inr (.inl b)
  | .and .. => .inr (.inr (.inl false))
  | .or .. => .inr (.inr (.inl true))
  | .not .. => .inr (.inr (.inr ()))

def Node.ports (v : V) (row : Node (Fin m) V) : Fin row.label.arity → V :=
  fun i => (v :: row.operands)[i.val]'(by cases row <;> exact i.isLt)

def signature (m : Nat) : Signature :=
  ⟨Unit, Label m, inferInstance, inferInstance, Label.arity, fun _ _ => ()⟩

/-- The relation reads the output at port zero. Other ports are ordered operands. -/
def Label.accepts (x : Fin m → Bool) : (r : Label m) → (Fin r.arity → Bool) → Prop
  | .inl i, p => p ⟨0, by simp [arity]⟩ = x i
  | .inr (.inl b), p => p ⟨0, by simp [arity]⟩ = b
  | .inr (.inr (.inl false)), p => p ⟨0, by simp [arity]⟩ = (p ⟨1, by simp [arity]⟩ && p ⟨2, by simp [arity]⟩)
  | .inr (.inr (.inl true)), p => p ⟨0, by simp [arity]⟩ = (p ⟨1, by simp [arity]⟩ || p ⟨2, by simp [arity]⟩)
  | .inr (.inr (.inr _)), p => p ⟨0, by simp [arity]⟩ = !p ⟨1, by simp [arity]⟩

def model (x : Fin m → Bool) : Model (signature m) where
  Vertex _ := Bool
  Occurrence r := {p : Fin r.arity → Bool // r.accepts x p}
  port _ i p := p.val i

theorem Node.accepts_iff (row : Node (Fin m) V) (x : Fin m → Bool)
    (s : V → Bool) (v : V) :
    row.label.accepts x (fun i => s (row.ports v i)) ↔ s v = row.eval x s := by
  cases row <;> rfl

namespace Circuit

variable (C : Circuit m n)

def presentation : Presentation (signature m) where
  Vertex _ := Fin n
  Occurrence r := {v : Fin n // (C.row v).label = r}
  port _r i v := (C.row v.val).ports v.val (v.property.symm ▸ i)
  finiteVertex _ := inferInstanceAs (Finite (Fin n))
  finiteOccurrence _ := inferInstanceAs (Finite {_v : Fin n // _})

def toIncidence {x : Fin m → Bool} {s : Fin n → Bool} (h : C.Equations x s) :
    Assignment C.presentation (model x) where
  vertex _ := s
  occurrence r v :=
    ⟨fun i => s (C.presentation.port r i v), by
      obtain ⟨v, hv⟩ := v
      subst r
      exact (Node.accepts_iff _ _ _ _).mpr (h v)⟩
  port _ _ _ := rfl

def fromIncidence {x : Fin m → Bool} (a : Assignment C.presentation (model x)) :
    {s // C.Equations x s} :=
  ⟨a.vertex (), fun v => by
    let e : C.presentation.Occurrence (C.row v).label := ⟨v, rfl⟩
    have h := (a.occurrence _ e).property
    have he : (a.occurrence _ e).val = fun i => a.vertex () ((C.row v).ports v i) :=
      funext (fun i => (a.port _ i e).symm)
    rw [he] at h
    exact (Node.accepts_iff _ _ _ _).mp h⟩

def incidenceEquiv (x : Fin m → Bool) :
    {s // C.Equations x s} ≃ Assignment C.presentation (model x) where
  toFun s := C.toIncidence s.property
  invFun := C.fromIncidence
  left_inv _ := rfl
  right_inv a := by
    apply Hom.ext_components
    · funext s
      cases s
      rfl
    · funext r e
      apply Subtype.ext
      exact funext (fun i => a.port r i e)

@[simp] theorem incidence_wire (x : Fin m → Bool) (s : {s // C.Equations x s})
    (v : Fin n) : (C.incidenceEquiv x s).vertex () v = s.val v := rfl

@[simp] theorem incidence_occurrence (x : Fin m → Bool) (s : {s // C.Equations x s})
    (r : Label m) (v : C.presentation.Occurrence r) (i : Fin r.arity) :
    ((C.incidenceEquiv x s).occurrence r v).val i = s.val (C.presentation.port r i v) := rfl

def boundary : BoundarySpan (Fin m → Bool) Bool where
  State := Σ x : Fin m → Bool, Assignment C.presentation (model x)
  input s := s.1
  output s := s.2.vertex () C.output

def evaluationSection : C.boundary.Section id :=
  ⟨fun x => ⟨x, C.toIncidence (C.assignment_equations x)⟩, rfl⟩

@[simp] theorem evaluationSection_observe :
    C.evaluationSection.observe = C.outputValue := rfl

end Circuit

def witnessClass (m : Nat) : WitnessClass (Fin m → Bool) Bool where
  Template := Σ n, Circuit m n
  cost t := t.2.gateCount
  realizes t U f := ∀ x ∈ U, t.2.outputValue x = f x
  restrict hV h x hx := h x (hV hx)
  congr he h x hx := (h x hx).trans (he hx)

end Incidence.BooleanCircuit
