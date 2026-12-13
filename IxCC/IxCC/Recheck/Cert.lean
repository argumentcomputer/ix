import IxCC.Src.Table.Cert
import IxCC.Src.Admit
import IxCC.Src.Relevance.Syntax
import IxCC.Anf.Pipeline
import IxCC.Xv.Alloc.Output
import IxCC.Xv.Stacking.Frame
import IxCC.X86.Layout.Order
import IxCC.X86.ELF
import IxCC.Xv.XlSemantics
import IxCC.Xv.Select.IsaTarget
import IxCC.Own.Plain.CopyGate

/-! # The compiler's certificate and configuration

The certificate (D17) is the untrusted
data `produce` hands to `Recheck.run`: every oracle decision and every
output a validator re-checks, and nothing else. Its fields are the ones the
Phase 1 passes read today, in pipeline order:

| Field | Pass | Style |
| --- | --- | --- |
| `table` | the unfolding table (`Table.ofCert`) | V |
| `relevance` | installation and the relevance check | V |
| `mid` | P1–P4 and pruning (`Anf.Pipeline.run`) | P, oracle |
| `alloc` | allocation (`Validate.program`, `Alloc.applyProgram`) | V |
| `frames` | frame layouts (`FrameLayout.check` in `Stacking.run`) | V |
| `order` | block order (`Order.check`) | V |

Styles P and V are those of decision D17 (`docs/compiler-design.md`). This
certificate has no field for an Own program (the plain-RC route wraps it with
the proposed ownership code in `Recheck.RcReplay.Cert`), for selection (its rules are deterministic)
or for rel8 choices (every branch is `rel32` or falls through, and linearisation
decides the fall-through). The certificate is plain data, lists in
function and label order; `Recheck.Json` serialises it. -/

namespace IxCC.Recheck

/-- The SysV entry wrapper passes the region and at most five arguments. -/
def maxParams : Nat := 5

structure Config where
  /-- The table checks' configuration (the enabled primitives, the inline cap). -/
  table : Src.Table.Config := {}
  /-- The roots' names, by root position: the exported symbols are
  `cx_<name>` (`Rt.symbolOf`), `root<i>` where a name is missing. -/
  names : List String := []
  /-- The calling convention's clobber sets (allocation, stacking); enables 14 GPRs (`rbp`). -/
  env : Xv.Xl.Env := .withRbp
  /-- The object's provenance note; `none` names the first root's address
  (`defaultProvenance`). -/
  provenance : Option X86.ELF.Provenance := none
  /-- The producer's budgets for the middle end's oracles (not read by
  `run`). -/
  budgets : Anf.Pipeline.Budgets := {}
  /-- The producer's admission limits (not read by `run`). -/
  admit : Src.AdmitConfig := {}
  /-- Maximum back-end work budget for `checkBackWork` / `Defun.checkSources`
  (defaults to `Anf.maxBackWork = 1 <<< 28` for the native x86 back end). -/
  maxBackWork : Nat := Anf.maxBackWork
  /-- The target ISA the replay selects for (`Xv.Select.selectFor`): the portable x86-64 base
  by default, `some .v3` for x86-64-v3, `none` for `Xv.Select.select` itself (BMI2 `mulx` for
  every widening multiply). Routes that do not thread a target (plain RC without `--opt`, the
  standard-input routes, BigNat) replay `select` whatever this says; the tier their programs
  need is read off the replayed program (`Exe.Cert.requiredIsaOf`). -/
  isa : Option Xv.Select.IsaTarget := some .base
  /-- The tier every replayed program must stay within (`Xv.Select.programAllowsIsa`, the
  verifiers' admission gate); `none` admits every program. -/
  requireIsa : Option Xv.Select.IsaTarget := none
  /-- The source constants' assertions, by `Src.CId`, that the FIR optimiser's copy gate reads
  (`Own.Plain.FirOpt.run`): code is never copied into a function whose assertions do not subsume
  the copied function's. Set from the kernel reading (`Config.forInput`); the default gates
  nothing. Completeness only: `DefAsserts.checkFirInline` refuses a copy the gate let through. -/
  copyGate : Own.Plain.CopyGate.Gate := .leaf
  deriving Inhabited

/-- The provenance of an object compiled from the root at `root`: the
Phase 1 pipeline (lowering version 1) under its default pass policy
(version 1). -/
def defaultProvenance (root : Ixon.Address) : X86.ELF.Provenance := .ixir1Policy root 1 1

/-! ## Provenance of an object not fully covered by certificate replay

An `ixir1Policy` provenance note ends in two little-endian 32-bit words, the lowering version and
the pass-policy version (`X86.ELF.Provenance.bytes`). Every object the certified routes write has
pass policy 1 (or 2 for certified `OptReplay` `--opt`) and lowering 1 (zero RC, `defaultProvenance`)
or 3 (plain RC). `--uncertified` selects replay only. `uncertifiedPolicyBit` (the top bit of
the pass-policy word) now marks objects whose lowering is not end-to-end covered by a soundness
theorem — specifically lib-pinned partial-replay `--bignat` objects (lowering `4 = bigNatLowering`,
pass policy `1` or `2` with `uncertifiedPolicyBit` set). A provenance note alone does not establish
the certification level or the semantics of the pinned library. -/

/-- The bit of the pass-policy word that marks an object without end-to-end coverage. -/
def uncertifiedPolicyBit : UInt32 := 0x80000000

/-- The pass-policy version of an object built by `Backend.compileOpt` (`--opt`). -/
def optPassPolicy : UInt32 := 2

/-- The lowering version of an object built by `Rt.BigNat.lowerRepBig` (`--bignat`). -/
def bigNatLowering : UInt32 := 4

/-- The provenance of an uncertified object compiled from the root at `root`: lowering
`lowering`, pass policy `passPolicy` with `uncertifiedPolicyBit` set. -/
def uncertifiedProvenance (root : Ixon.Address) (lowering passPolicy : UInt32) :
    X86.ELF.Provenance :=
  .ixir1Policy root lowering (passPolicy ||| uncertifiedPolicyBit)

/-- Whether a provenance says the object is covered by certificate replay (its pass-policy word
without `uncertifiedPolicyBit`). -/
def provenanceCovered : X86.ELF.Provenance → Bool
  | .ixir1Policy _ _ passPolicy => passPolicy &&& uncertifiedPolicyBit == 0
  | .ixir2 _ => true

/-- The certificate: untrusted, linear in the program's size. -/
structure Cert where
  table : Src.Table.TableCert := {}
  relevance : Src.Relevance.Ann := {}
  mid : Anf.Pipeline.Cert := {}
  /-- One allocation per Xv function, in function order. -/
  alloc : List Xv.Alloc.Output := []
  /-- One frame layout per Xl function, in function order. -/
  frames : List Xv.Stacking.FrameLayout := []
  /-- The block order, per layout group. -/
  order : X86.Layout.Order := []
  /-- Whether `rbp` was enabled as a 14th allocatable GPR when producing this certificate. -/
  allowRbp : Bool := false
  deriving Inhabited

end IxCC.Recheck
