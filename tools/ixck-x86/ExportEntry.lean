import IxCK.Experimental.X86
import IxCC.BigNat.Proof.NatLibEqns
import IxCC.Nat.Rep

/-!
# `IxCK-x86` Closure Export Entrypoints (`tools/ixck-x86/ExportEntry.lean`)

Compiled from `IxCC/` via `ix compile --no-build --consts-file ... --equations -o X.ixe`
with the 15 canonical `IxCC.BigNat.NatEntry.*_eqn` and 4 `IxCC.NatRep.*_eqn`
theorems bundled alongside the chosen root(s), then lowered directly via
`AutoHints` (zero `equations.json` sidecar!):

* Standalone `Nat → Nat` grounded Mode `0x03` executable:
    `ixcc compile X.ixe --root ixck_x86_selftest --nat-cells --exe X`
    `ixcc verify-exe X --nat-cells --grounded`

* Multi-root Option-A certified `.o` for the C/pthread harness:
    `ixcc compile X.ixe \
       --root ixck_x86_env_empty \
       --root ixck_x86_env_add_batch \
       --root ixck_x86_check_batch \
       --root ixck_x86_selftest \
       --nat-cells --replay-only --emit-cert X.cert -o ixck_x86.o`
    `ixcc check-cert X.ixe \
       --root ixck_x86_env_empty --root ixck_x86_env_add_batch \
       --root ixck_x86_check_batch --root ixck_x86_selftest \
       --nat-cells --cert X.cert`
-/

set_option autoImplicit false

/-- Phase-A root: allocate an empty dense-indexed `EnvX`.
Placed symbol: `cx_ixck_x86_env_empty.placed`. -/
def ixck_x86_env_empty (capHint : Nat) : Ix.Experimental.X86.EnvX :=
  Ix.Experimental.X86.x86EnvEmpty capHint

/-- Phase-A root: decode one `IXK1` chunk buffer (`Array Nat` carrying 32-bit LE words,
`byteLen : Nat`) into `EnvX`. Placed symbol: `cx_ixck_x86_env_add_batch.placed`. -/
def ixck_x86_env_add_batch (env : Ix.Experimental.X86.EnvX) (words : Array Nat) (byteLen : Nat) :
    Ix.Experimental.X86.EnvX :=
  Ix.Experimental.X86.x86EnvAddBatch env words byteLen

/-- Phase-B root: check one `IXK1` or `IXKR` chunk buffer (`Array Nat` carrying 32-bit LE words)
against immortalized read-only `EnvX` using thread-local `DualArena` + open-addressed `Array`
caches. Placed symbol: `cx_ixck_x86_check_batch.placed`. -/
def ixck_x86_check_batch (env : Ix.Experimental.X86.EnvX) (words : Array Nat) (byteLen : Nat)
    (fuel : Nat) : Nat :=
  Ix.Experimental.X86.x86CheckBatch env words byteLen fuel

/-- Standalone 1-arg `Nat → Nat` self-test & micro-benchmark root (Mode `0x03` grounded).
Placed symbol: `cx_ixck_x86_selftest.placed`. -/
def ixck_x86_selftest (caseId : Nat) : Nat :=
  Ix.Experimental.X86.x86SelfTest caseId

/-- Certified unmodified `IxCK.Kernel.Circuit` typing-core bridge (Mode `0x03` grounded). -/
def ixck_x86_final_core (caseId : Nat) : Nat :=
  Ix.Experimental.X86.finalCoreCheckSlice caseId

/-- Certified unmodified `checkDeclsTrieFinal` declaration-checker bridge (Mode `0x03` grounded). -/
def ixck_x86_final_full (caseId : Nat) : Nat :=
  Ix.Experimental.X86.finalCheckSlice caseId
