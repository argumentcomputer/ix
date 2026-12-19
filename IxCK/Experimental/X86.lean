module

public import IxCK.Experimental.X86.Table
public import IxCK.Experimental.X86.Arena
public import IxCK.Experimental.X86.Wire
public import IxCK.Experimental.X86.Checker
public import IxCK.Experimental.X86.FinalBridge
meta import IxCK.Experimental.X86.Checker
meta import IxCK.Experimental.X86.FinalBridge

@[expose] public section

/-!
# Umbrella Module & Kernel-Reducible Controls (`IxCK.Experimental.X86`)

Re-exports the additive `IxCK-x86` track:
* `Table`: pure open-addressed packed `Array UInt32`/`Array UInt64` hash maps.
* `Arena`: hash-consed SoA `LevelArena`/`ExprArena` + read-only/local `DualArena`.
* `Wire`: chunked `IXK1` binary codec over immortal boxed `Array UInt32` chunks.
* `Checker`: pure `Array`-cached kernel engine with Phase-A/Phase-B C-harness roots.
* `FinalBridge`: unmodified certified `CoreFinal`/`checkDeclsTrieFinal` x86 bridge.

All `#guard` tests below verify positive and negative controls directly in Lean's
kernel during `lake -d IxCK build IxCK.Experimental.X86 --wfail`.
-/

set_option autoImplicit false

namespace Ix.Experimental.X86

-- Array-cached arena engine positive & negative controls
#guard x86SelfTest 0 == 0
#guard x86SelfTest 1 == 1
#guard x86SelfTest 2 == 1
#guard x86SelfTest 3 == 0
#guard x86SelfTest 4 == 1
#guard x86SelfTest 5 == 1
#guard x86SelfTest 6 == 1
#guard x86SelfTest 102 == 6

-- Certified unmodified CoreFinal bridge positive & negative controls
#guard finalCoreCheckSlice 0 == 0
#guard finalCoreCheckSlice 1 == 1
#guard finalCoreCheckSlice 2 == 1
#guard finalCoreCheckSlice 3 == 0
#guard finalCoreCheckSlice 4 == 1
#guard finalCoreCheckSlice 102 == 2

-- Certified unmodified checkDeclsTrieFinal bridge positive & negative controls
#guard finalCheckSlice 0 == 0
#guard finalCheckSlice 1 == 1
#guard finalCheckSlice 2 == 1
#guard finalCheckSlice 3 == 0
#guard finalCheckSlice 4 == 1
#guard finalCheckSlice 102 == 2

end Ix.Experimental.X86
