module

public import CRT.Machines.NativePost.Bits
meta import CRT.Machines.NativePost.Bits

namespace NativePost

open Std.Sat

-- Invalid width, incomplete header, out-of-range variable, and trailing bits.
#guard (Bits.checkedWrite (CNF.mk #[CNF.Clause.empty] : CNF (Fin 1))).isNone
#guard (Bits.decode [false, false, true, false]).isNone
#guard (Bits.readLiteral 1 [true, true]).isNone
#guard (Bits.decode (Bits.header 1 ++ [false, false, true])).isNone

end NativePost
