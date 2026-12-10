module

public import CRT.Foundations.Presentations.Feedback
public import CRT.Representations.Sections.Core

@[expose] public section

namespace Incidence.Feedback

variable {S : Signature} {H A : Presentation S} {M : Model S} {I O Z : Type*}

/-- Retain all states with matching feedback readings. The other two
readouts are the external input and output. -/
def agreeingSpan (Y : BoundarySpan I O) (enter leave : Y.State → Z) : BoundarySpan I O where
  State := {s : Y.State // enter s = leave s}
  input s := Y.input s.val
  output s := Y.output s.val

def closedAssignmentSpan (f g : Hom H.toDiagram A.toDiagram)
    (input : Assignment A M → I) (output : Assignment A M → O) : BoundarySpan I O where
  State := Assignment (close f g) M
  input s := input (s.restrict (quotient f g))
  output s := output (s.restrict (quotient f g))

def agreeingAssignmentSpan (f g : Hom H.toDiagram A.toDiagram)
    (input : Assignment A M → I) (output : Assignment A M → O) : BoundarySpan I O :=
  agreeingSpan ⟨Assignment A M, input, output⟩ (·.restrict f) (·.restrict g)

def restrictionMap (f g : Hom H.toDiagram A.toDiagram)
    (input : Assignment A M → I) (output : Assignment A M → O) :
    BoundarySpan.Map (closedAssignmentSpan f g input output)
      (agreeingAssignmentSpan f g input output) :=
  ⟨assignmentEquiv f g M, rfl, rfl⟩

def descentMap (f g : Hom H.toDiagram A.toDiagram)
    (input : Assignment A M → I) (output : Assignment A M → O) :
    BoundarySpan.Map (agreeingAssignmentSpan f g input output)
      (closedAssignmentSpan f g input output) :=
  ⟨(assignmentEquiv f g M).symm,
    funext fun p => congrArg (fun (q : {a : Assignment A M // a.restrict f = a.restrict g}) =>
      input q.val) ((assignmentEquiv f g M).apply_symm_apply p),
    funext fun p => congrArg (fun (q : {a : Assignment A M // a.restrict f = a.restrict g}) =>
      output q.val) ((assignmentEquiv f g M).apply_symm_apply p)⟩

/-- Simultaneous closing of an ordinary deterministic block leaves the fibre
of fixed pairs. It need not give a total or single-valued external operation. -/
def fixedSpan (g : I → Z → O) (h : I → Z → Z) : BoundarySpan I O :=
  agreeingSpan ⟨I × Z, Prod.fst, fun p => g p.1 p.2⟩ Prod.snd (fun p => h p.1 p.2)

end Incidence.Feedback
