module

public import CRT.SAT.Bounded.Core

@[expose] public section

namespace Incidence.SATSummary

open Std.Sat

theorem eval_literals (x : V → Bool) (c : CNF.Clause V) :
    c.eval x = c.literals.any (fun (i, p) => x i == p) :=
  BoundedSAT.clause_eval_literals x c

end Incidence.SATSummary
