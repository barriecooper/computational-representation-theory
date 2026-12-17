module

public import CRT.Representations.Morphisms.PortAction

/-! # Rigidity on reachable vertices and splitting substitutions -/

@[expose] public section
namespace Incidence.RootedPorts
variable {V k : Type} [Field k] {P : RootedPorts V} (f : Substitution P P)

theorem fixed_operand (v : V) (h : f.vertex v = v) (i : Fin (P.arity v)) :
    f.vertex (P.operand v i) = P.operand v i := by
  rw [← f.operand]
  generalize f.arity v = e
  generalize f.vertex v = w at e h ⊢
  subst w
  rfl

theorem fixed_output (j : Fin P.outputCount) : f.vertex (P.output j) = P.output j :=
  (f.output j).symm

theorem fixed_reachable {v : V} (h : P.Reachable v) : f.vertex v = v := by
  obtain ⟨p⟩ := h
  induction p with
  | root j => rw [← j.property]; exact fixed_output f _
  | step _ i ih => rw [← i.property]; exact fixed_operand f _ ih _

theorem rigid (h : ∀ v, P.Reachable v) : f = Substitution.id P := by
  have e : f.vertex = id := funext fun v => fixed_reachable f (h v)
  cases f
  cases e
  rfl

abbrev Fixed := {v // f.vertex v = v}

def imagePorts : RootedPorts (Fixed f) where
  arity v := P.arity v.val
  operand v i := ⟨_,fixed_operand f _ v.property i⟩
  outputCount := P.outputCount
  output j := ⟨_,fixed_output f j⟩

def inclusion : Substitution (imagePorts f) P where
  vertex := Subtype.val
  arity _ := rfl
  operand _ _ := rfl
  count := rfl
  output _ := rfl

def retract (h : f.comp f = f) : Substitution P (imagePorts f) where
  vertex v := ⟨_,congrArg (fun g : Substitution P P => g.vertex v) h⟩
  arity := f.arity
  operand v i := Subtype.ext (f.operand v i)
  count := f.count
  output j := Subtype.ext (f.output j)

theorem vertex_ext (g : Substitution P P) (h : ∀ v, f.vertex v = g.vertex v) : f = g := by
  have e := funext h
  cases f
  cases g
  cases e
  rfl

theorem split (h : f.comp f = f) :
    (inclusion f).comp (retract f h) = f ∧
      (retract f h).comp (inclusion f) = Substitution.id (imagePorts f) := by
  exact ⟨rfl,vertex_ext _ _ fun v => Subtype.ext v.property⟩

theorem reflects_idempotent (h : (pull (k := k) f).comp (pull f) = pull f) :
    f.comp f = f := faithful (k := k) _ _ h

end Incidence.RootedPorts
