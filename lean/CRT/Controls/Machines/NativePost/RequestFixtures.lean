module

public import CRT.Machines.NativePost.Request
public import CRT.Controls.Machines.NativePost.Fixtures

@[expose] public section

namespace NativePost.Request

open Incidence.BoundedTM0

def empty : Input := ⟨0, Controls.immediate, 0, 0, Fin.elim0⟩

def request (m : Table q 2) (x : Fin n → Bool) (fuel : Nat) : Input :=
  ⟨q, m, n, fuel, x⟩

end NativePost.Request
