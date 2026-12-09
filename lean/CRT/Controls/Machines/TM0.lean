module

public import CRT.Machines.TM0.Cost
meta import CRT.Machines.TM0.Trace
meta import CRT.Machines.TM0.Core
meta import CRT.Machines.TM0.Cost
meta import CRT.Machines.TM0.Trace
meta import CRT.Machines.TM0.Core
meta import CRT.Execution.Observers.EventObserver
meta import CRT.Execution.Observers.EventExecution
meta import CRT.Execution.Observers.EventErasure
meta import CRT.Execution.Observers.EventErasureCost

namespace Incidence.BoundedTM0
namespace Examples
open Incidence.Instrumentation EventErasure

public def walk : Table 4 1 :=
  #v[.active #v[some (1, .move .left), some (1, .move .left)],
     .active #v[some (2, .write 1), none],
     .active #v[none, some (3, .move .right)],
     .active #v[some (4, .move .right), some (4, .move .right)],
     .accept]

public def looping : Table 0 0 :=
  #v[.active #v[some (0, .move .right)]]

public def start : Config 4 1 := initial [1]

#guard classify walk 0 start == .exhausted
#guard classify walk 3 start == .exhausted
#guard classify walk 4 start == .accepted
#guard classify walk 5 start == .accepted
#guard classify (#v[.accept] : Table 0 0) 0 (initial []) == .accepted
#guard classify (#v[.reject] : Table 0 0) 0 (initial []) == .rejected
#guard classify (#v[.active #v[none]] : Table 0 0) 0 (initial []) == .stuck
#guard classify looping 20 (initial []) == .exhausted

#guard read (run walk 4 start) (-1) == 1
#guard read (run walk 4 start) 0 == 1
#guard read (run walk 4 start) 1 == 0
#guard read (run walk 4 (initial [])) 0 == 0

#guard ((program walk).compile Support.full (EventObserver.trace Packet) 4 start []).2.reverse.map
  (fun p => (p.kind.val, p.first, p.second)) ==
    [(0, some (-1), some (-1)), (2, some 0, some (-1)),
     (1, some 1, some 0), (1, some 1, some 1)]

#guard ((program walk).compile rightDisplacements (EventObserver.trace Packet)
  4 start []).2.reverse.map (fun p => (p.kind.val, p.first, p.second)) ==
    [(1, some 1, none), (1, some 1, none)]

#guard ((program walk).compile Support.empty (transitionCount Packet) 4 start 7).2 == 7
#guard ((program walk).compile occurrences (transitionCount Packet) 4 start 7).2 == 11
#guard ((program walk).runProduct occurrences rightDisplacements
  (transitionCount Packet) displacement 4 start 7 10).2 == (11, 12)

#guard (runFullCosted walk (transitionCount Packet) 4 start 7).2 ==
  ⟨5, 4, 4, 8, 4, 4⟩
#guard (runCompiledCosted walk Support.empty (transitionCount Packet) 4 start 7).2 ==
  ⟨5, 4, 0, 0, 0, 0⟩
#guard (runCompiledCosted walk rightDisplacements displacement 4 start 10).2 ==
  ⟨5, 4, 20, 2, 2, 2⟩

#guard (runCompiledCosted walk Support.empty (transitionCount Packet) 0 start 7).2 ==
  ⟨1, 0, 0, 0, 0, 0⟩
#guard (runCompiledCosted walk rightDisplacements displacement 5 start 10).2 ==
  ⟨6, 4, 20, 2, 2, 2⟩

end Examples
end Incidence.BoundedTM0
