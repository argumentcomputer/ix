import IxCC.Recheck
import IxCC.Recheck.Linked
import IxCC.Recheck.Rc.Produce
import IxCC.Recheck.Rc.Linked
import IxCC.Recheck.Rc.Bytes
import IxCC.Recheck.OptReplayCore
import IxCC.Ixon.PureHash
import IxCC.CompileClaim.Closure
import IxCC.X86.Exe.Cert
import IxCC.Recheck.RouteCore
import IxCC.Crypto.B2M16

/-! # `CompileClaim`: End-to-End `Ixon.Address` ↔ ELF64 Hash Bridge

Connects an Ixon environment Merkle root `Address` and target constant `Address`
under a `CompilePolicy` (`immortal`, `zeroRc`, `plainRc`) and ABI parameter arity
to the pure BLAKE3 digest (`Ixon.Address.blake3Pure`) of the emitted x86-64 ELF64
object bytes, matching the host `Ix.Claim.compile` wire format byte-for-byte:

1. **Wire Format Alignment**:
   - `CompileClaim.toClaimBytes` serializes the exact 4-byte `Ix.Claim.put (.compile ...)`
     header `#[0xE8, 0x05, 0x04, 0x07]` (`putTagN 4 0xE 13` ++ `putScope VALIDATOR_COMPILE_V2`)
     followed by `toPayloadBytes` (`env` 32B ++ `roleTable` as `00`, or `01` and 32B ++
     `target` 32B ++ `[policy.toUInt8]` 1B ++ `n0Bytes abiArity` 1..9B ++ `elfHash` 32B),
     totaling 103 bytes for an unbound environment and 135 for a role-bound one when
     `abiArity < 128`. The claim names the pair `(env, roleTable)` a kernel claim about the
     same artifact names (`IxCC/docs/byte-contract.md`). Claims of the earlier format
     (validator `06`, no role table) are refused.
     `abiArity` uses ix's TagN code at flag width 0 (`Ixon.putTagN 0 0`), so the
     bytes agree with `Ix.Claim.ser` for every arity below `2 ^ 64`.
   - `CompileClaim.ofClaimBytes` parses and validates the canonical wire envelope
     via `Ixon.runGet`, rejecting invalid or overflowing arity codes and trailing bytes.
   - Global `Coe (List UInt8) ByteArray` has been removed.

2. **Verified Ingress, Policy Unification & Root Observability**:
   - `verifyBytesRc` and `checkClaim` run `Recheck.ingressHints` (`makeClaim` runs
     `Recheck.ingress`, its form over the sidecar's JSON text), which runs the certified kernel's acceptance of the whole role-bound environment
     (not optional), and Stage A over the kernel's annotator.
   - `verifyProgramRc` requires `c.abiArity < 2 ^ 64`, verifies that the target root
     declaration is monomorphic with all-`Nat` parameters (`rootParamsAllNat`),
     and requires a readback type, so the value clause observes the root's result
     (`isImmortalViewType` on the `.immortal` and `.zeroRc` paths; `root.ty.isSome`
     on the `.plainRc` path).
   - `.zeroRc` verification uses `Own.Plain.selectRcPolicyForSrc a.src a.front.fir == .zeroRc`
     (matching `produceAuto` and `produce`), and `makeClaim` / `produce` avoid
     redundant re-ingress and double recheck.
   - With the default `.auto` mode, `produce` and `makeClaim` compile under the
     immortal policy when plain RC is selected but its certificate cannot be
     produced or is refused (`produceAuto`'s `.immortal` fallback); the claim's
     `policy` is the policy actually compiled under.

3. **Proof Separation**:
   - This module contains only executable definitions, checkers, and wire codecs.
   - End-to-end soundness theorems (`verifyProgramRc_*_sound`, `verifyBytes_*_sound`,
     and wire roundtrip proofs) live in `IxCC.CompileClaim.Proof`. -/

set_option autoImplicit false

namespace IxCC.Compiler

/-- Reference-counting compilation policy mode for `CompileClaim.produce`. -/
inductive RcMode where
  | auto
  | off
  | on
  | immortal
  | zeroRc
  | plainRc
  deriving BEq, Repr, Inhabited, DecidableEq

/-- Alias for `Recheck.RcReplay.produceAuto`. -/
abbrev produceAuto := Recheck.RcReplay.produceAuto

end IxCC.Compiler

namespace IxCC

/-- Memory-management policy under which an x86-64 ELF object was compiled. -/
inductive CompilePolicy where
  | immortal
  | zeroRc
  | plainRc
  deriving BEq, Repr, Inhabited, DecidableEq

namespace CompilePolicy

/-- Wire tag for `CompilePolicy` (`immortal => 0, zeroRc => 1, plainRc => 2`). -/
def toUInt8 : CompilePolicy → UInt8
  | .immortal => 0
  | .zeroRc   => 1
  | .plainRc  => 2

/-- Decode a `CompilePolicy` from its wire tag (`0..2`). -/
def ofUInt8? : UInt8 → Option CompilePolicy
  | 0 => some .immortal
  | 1 => some .zeroRc
  | 2 => some .plainRc
  | _ => none

@[simp] theorem ofUInt8?_toUInt8 (p : CompilePolicy) :
    ofUInt8? p.toUInt8 = some p := by
  cases p <;> rfl

/-- Name of a compile policy in verifier messages. -/
def label : CompilePolicy → String
  | .immortal => "immortal"
  | .zeroRc => "zero-RC"
  | .plainRc => "plain-RC"

/-- The route of a policy's unoptimised certificate: `plain` (`ixcc/cert/1`) under the
immortal and zero-RC policies, `rc` (`ixcc/rc-cert/2`) under plain RC. Each policy admits this
route and its LIR-optimised form (`opt`, `rcOpt`). -/
def stdRoute : CompilePolicy → X86.Exe.Cert.Route
  | .immortal | .zeroRc => .plain
  | .plainRc => .rc

end CompilePolicy

/-- Certified compilation claim connecting an Ixon environment Merkle root `env`,
its role table's address `roleTable` and target constant `target` under `policy` and
`abiArity` to `elfHash`. -/
structure CompileClaim where
  env      : Ixon.Address
  /-- The binding hash of a role-bound environment (the role table's address,
  `IxCC/docs/byte-contract.md`); `none` for an unbound one. -/
  roleTable : Option Ixon.Address
  target   : Ixon.Address
  policy   : CompilePolicy
  abiArity : Nat
  elfHash  : Ixon.Address
  deriving BEq, Repr, Inhabited, DecidableEq

namespace CompileClaim

open X86.Exe.Cert (Route)

/-- Message for a certificate route the claim's policy does not admit: the immortal and zero-RC
policies admit the `plain` and `opt` routes, plain RC admits `rc` and `rcOpt`. -/
def routeMismatchText (route : Route) (policy : CompilePolicy) : String :=
  s!"certificate route {route.render} does not match the claim's {policy.label} policy"

/-- Well-formedness predicate for a `CompileClaim`: `abiArity < 2 ^ 64`, the range of
ix's `UInt64` field and of its `N0` code (`Ixon.Address` fields already carry
`hash_size : hash.size = 32`). -/
def WellFormed (c : CompileClaim) : Prop :=
  c.abiArity < 2 ^ 64

/-- Decidable check for `CompileClaim.WellFormed`. -/
def checkWellFormed (c : CompileClaim) : Bool :=
  decide (c.abiArity < 2 ^ 64)

/-- `Ix.Claim.put (.compile ...)` Tag4 header bytes (`putTagN 4 0xE 13 = #[0xE8, 0x05]`).
Values 11 (`E8 03`) and 12 (`E8 04`) of the claim tag space are ix's role-binding
section and literal-class preimage, not claims. -/
def CLAIM_TAG4_COMPILE : ByteArray := ByteArray.mk #[0xE8, 0x05]

/-- Scope domain tag for object format claims (`OBJECT_FORMAT = 4`). -/
def OBJECT_FORMAT : UInt8 := 0x04

/-- Validator ID for `CompileClaim` v2 (`7`, matching `Ix.Claim.VALIDATOR_COMPILE_V2`): the
claim with the role table. Version 1 (`6`, without it) is refused. -/
def VALIDATOR_COMPILE_V2 : UInt8 := 0x07

/-- Claim variant index (`13`, encoded in `CLAIM_TAG4_COMPILE`). -/
def VARIANT_COMPILE_CLAIM : UInt8 := 13

/-- The exact 4-byte `Ix.Claim.put (.compile ...)` wire header:
`#[0xE8, 0x05, 0x04, 0x07]` (`putTagN 4 0xE 13` ++ `putScope VALIDATOR_COMPILE_V2`). -/
def validatorHeader : ByteArray :=
  ByteArray.mk #[0xE8, 0x05, OBJECT_FORMAT, VALIDATOR_COMPILE_V2]

/-! ### `abiArity`: ix's `N0` integer code

`Ix.Claim` writes `abiArity` with the Ixon v4 TagN code at flag width 0
(`putTagN 0 0`, `getTagN 0`), so this module writes and reads that code, not
the v2 `Tag0` of `IxCC.Ixon.Serialize` (the two agree only below 128). The
rungs are: one byte below 128; a header `0x80 + (v - 128) / 256` and one byte
below 16512; then a header `0xC0`–`0xC3` and 2, 3, 4 or 8 little-endian bytes
of `v` minus the rung's start (16512, 82048, 16859264, 4311826560). Headers
`0xC4`–`0xFF` and values reaching `2 ^ 64` are refused. -/

/-- `width` little-endian bytes of `x`, low byte first. -/
def leBytes (x : Nat) : Nat → List UInt8
  | 0 => []
  | w + 1 => UInt8.ofNat x :: leBytes (x / 256) w

/-- The value of little-endian bytes. -/
def leValue : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leValue bs

/-- Header byte of the `N0` code of `v`. -/
def n0Header (v : Nat) : UInt8 :=
  if v < 128 then UInt8.ofNat v
  else if v < 16512 then UInt8.ofNat (128 + (v - 128) / 256)
  else if v < 82048 then 0xC0
  else if v < 16859264 then 0xC1
  else if v < 4311826560 then 0xC2
  else 0xC3

/-- Bytes after the header of the `N0` code of `v`. -/
def n0Payload (v : Nat) : List UInt8 :=
  if v < 128 then []
  else if v < 16512 then leBytes ((v - 128) % 256) 1
  else if v < 82048 then leBytes (v - 16512) 2
  else if v < 16859264 then leBytes (v - 82048) 3
  else if v < 4311826560 then leBytes (v - 16859264) 4
  else leBytes (v - 4311826560) 8

/-- The `N0` code of `v`: `Ixon.runPut (Ixon.putTagN 0 0 v)` for `v < 2 ^ 64`. -/
def n0Bytes (v : Nat) : ByteArray :=
  Ixon.u8Bytes (n0Header v) ++ ⟨(n0Payload v).toArray⟩

/-- Payload width of an `N0` header byte; `none` for the invalid codes `C4`–`FF`. -/
def n0Width (header : UInt8) : Option Nat :=
  if header.toNat < 128 then some 0
  else if header.toNat < 192 then some 1
  else if header.toNat = 192 then some 2
  else if header.toNat = 193 then some 3
  else if header.toNat = 194 then some 4
  else if header.toNat = 195 then some 8
  else none

/-- The value an `N0` header and payload denote. -/
def n0Value (header : UInt8) (payload : List UInt8) : Nat :=
  if header.toNat < 128 then header.toNat
  else if header.toNat < 192 then 128 + (header.toNat - 128) * 256 + leValue payload
  else if header.toNat = 192 then 16512 + leValue payload
  else if header.toNat = 193 then 82048 + leValue payload
  else if header.toNat = 194 then 16859264 + leValue payload
  else 4311826560 + leValue payload

/-- The end of `getN0`, after its header and payload: values reaching `2 ^ 64`
are refused. The re-encoding check never fails for this bijective code; it
makes canonicity immediate. -/
def n0Finish (header : UInt8) (payload : ByteArray) : Ixon.GetM Nat :=
  if n0Value header payload.data.toList < 2 ^ 64 ∧
      n0Bytes (n0Value header payload.data.toList) = Ixon.u8Bytes header ++ payload then
    pure (n0Value header payload.data.toList)
  else throw "CompileClaim: abiArity exceeds UInt64"

/-- Strict reader of the `N0` code (`Ixon.getTagN 0`). -/
def getN0 : Ixon.GetM Nat :=
  Ixon.getU8 >>= fun header =>
    match n0Width header with
    | some width => Ixon.getBytes width >>= n0Finish header
    | none => throw "CompileClaim: invalid abiArity code"

/-- The role-table field on the wire: `00` for none, `01` and the 32-byte address for
some (ix's `Claim.putOptAddr`). -/
def optAddrBytes : Option Ixon.Address → ByteArray
  | none => Ixon.u8Bytes 0
  | some a => Ixon.u8Bytes 1 ++ a.hash

/-- The role-table field after its tag byte. -/
def optAddrRest (tag : UInt8) : Ixon.GetM (Option Ixon.Address) :=
  if tag = 0 then pure none
  else if tag = 1 then (Ixon.Serialize.get : Ixon.GetM Ixon.Address) >>= fun a => pure (some a)
  else throw "CompileClaim: invalid role table tag"

/-- Strict reader of the role-table field (`optAddrBytes`). -/
def getOptAddr : Ixon.GetM (Option Ixon.Address) := Ixon.getU8 >>= optAddrRest

/-- Monadic payload reader in `Ixon.GetM` for `CompileClaim`. -/
def getPayloadM : Ixon.GetM CompileClaim := do
  let env ← (Ixon.Serialize.get : Ixon.GetM Ixon.Address)
  let roleTable ← getOptAddr
  let target ← (Ixon.Serialize.get : Ixon.GetM Ixon.Address)
  let polByte ← Ixon.getU8
  let some policy := CompilePolicy.ofUInt8? polByte |
    throw "CompileClaim: invalid policy byte"
  let abiArity ← getN0
  let elfHash ← (Ixon.Serialize.get : Ixon.GetM Ixon.Address)
  return {
    env
    roleTable
    target
    policy
    abiArity
    elfHash
  }

/-- Monadic full-envelope reader in `Ixon.GetM` for `CompileClaim`. -/
def getClaimM : Ixon.GetM CompileClaim := do
  let hdr ← Ixon.getBytes 4
  if hdr != validatorHeader then
    throw "CompileClaim: invalid validator header"
  getPayloadM

/-- Serialize the `CompileClaim` payload (`env ++ optAddrBytes roleTable ++ target ++
[policy.toUInt8] ++ n0Bytes abiArity ++ elfHash`), matching `Ix.Claim.CompileClaim.put`
byte-for-byte (99 bytes unbound, 131 role-bound, when `abiArity < 128`). -/
def toPayloadBytes (c : CompileClaim) : ByteArray :=
  c.env.hash ++
    optAddrBytes c.roleTable ++
    c.target.hash ++
    Ixon.u8Bytes c.policy.toUInt8 ++
    n0Bytes c.abiArity ++
    c.elfHash.hash

/-- Deserialize a `CompileClaim` payload produced by `toPayloadBytes`. -/
def ofPayloadBytes (bs : ByteArray) : Option CompileClaim :=
  (Ixon.runGet getPayloadM bs).toOption

/-- Serialize the full `CompileClaim` wire envelope (`#[0xE8, 0x05, 0x04, 0x07] ++ c.toPayloadBytes`),
matching `Ix.Claim.ser (.compile ...)` byte-for-byte (103 bytes unbound, 135 role-bound, when
`abiArity < 128`). -/
def toClaimBytes (c : CompileClaim) : ByteArray :=
  validatorHeader ++ c.toPayloadBytes

/-- Deserialize a full `CompileClaim` wire envelope produced by `toClaimBytes`. -/
def ofClaimBytes (bs : ByteArray) : Option CompileClaim :=
  (Ixon.runGet getClaimM bs).toOption

/-- Pure BLAKE3 commitment digest over `c.toClaimBytes`. -/
def commit (c : CompileClaim) : Ixon.Address :=
  Ixon.Address.blake3Pure c.toClaimBytes

/-- Check that a readback type is a scalar (`Nat`) or an enumeration whose
signature row lists only field-less constructors: the shapes `Rt.tagify`
(`Front.view` on the `.immortal` / `.zeroRc` path) can read back. At a root
readback type that passes it, `Rt.tagify` maps every result of the root's
declared shape (`Recheck.ResultShape`) to an observation that reads back
(`Recheck.tagify_resultShape`, `Recheck.readback_iff_viewShape`); on the
pinned-`Bool` route only when both pinned `Bool` constructors have a row in the
constructor table (`Recheck.BoolRows`), which this check does not require. -/
def isImmortalViewType (sig : Rt.Sig) : Rt.FoTy → Bool
  | .nat => true
  | .ind idx =>
    match sig.inds[idx]? with
    | some ctors => !ctors.isEmpty && ctors.all List.isEmpty
    | none => false
  | .arr _ => false

/-- Check that `dom` is the `Nat` constant in `src`. -/
def isNatType (src : Src.Program) (dom : Src.Term) : Bool :=
  some dom == src.known.nat.map (Src.Term.const · [])

/-- Check that a root declaration in `src` is monomorphic (`d.lvls == 0`), its
Π-telescope length matches `root.params`, and every parameter in its Π-telescope
has domain `Nat`, matching the `(Nat × List Nat)` ABI of `CheckedProgram` and
`X86.Linked`. It says nothing about the result type; that is `root.ty`'s
(`isImmortalViewType`, `checkPlainRcRoot`). -/
def rootParamsAllNat (src : Src.Program) (root : Recheck.Root) : Bool :=
  match src.decl? root.const with
  | some d =>
    d.lvls == 0 &&
      d.type.pis.1.length == root.params &&
      (d.type.pis.1.take root.params).all fun (_, dom) => isNatType src dom
  | none => false

theorem isNatType_eq_natDomain (src : Src.Program) (dom : Src.Term) :
    isNatType src dom = Recheck.natDomain src dom := rfl

/-- **The compiler's function-parameter refusal agrees with the claims'.**
A root `ixcc compile` refuses because a caller would have to pass it a
closure (`Recheck.fnParam?`, `rt.fnparam`) is refused by every compile claim:
the refused parameter's domain is not `Nat`, so `rootParamsAllNat` is false
(and with it `checkImmortalRoot`, `checkPlainRcRoot` and the executables'
fragment, `Exe.fragment`). -/
theorem rootParamsAllNat_of_fnParam {src : Src.Program} {root : Recheck.Root} {j : Nat}
    (h : Recheck.fnParam? src root.const = some j) : rootParamsAllNat src root = false := by
  unfold Recheck.fnParam? at h
  unfold rootParamsAllNat
  cases hd : src.decl? root.const with
  | none => rfl
  | some d =>
    rw [hd] at h
    simp only [Option.bind_some] at h
    obtain ⟨⟨b, dom⟩, hm, hn⟩ := Recheck.fnParamAt_mem h
    simp only at hn
    by_cases hl : d.type.pis.1.length = root.params
    · have htake : d.type.pis.1.take root.params = d.type.pis.1 := by
        rw [← hl]; exact List.take_length
      have hall : (d.type.pis.1.all fun (_, dom) => isNatType src dom) = false := by
        cases hall : d.type.pis.1.all (fun (_, dom) => isNatType src dom) with
        | false => rfl
        | true =>
          have := List.all_eq_true.1 hall (b, dom) hm
          simp [isNatType_eq_natDomain, hn] at this
      simp only [htake, hall, Bool.and_false]
    · simp [hl]

/-- Check that a root on the `.immortal` / `.zeroRc` path has all-`Nat` parameters
and a scalar/enum readback type (`isImmortalViewType`), so that the value clause
observes its result. For a root it accepts, the view rejects a source result
only if the result is not of the shape the root's declared type describes
(`Recheck.ResultShape`): `Recheck.Artifact.goesWrong_immortalRoot`,
`verifyProgramRc_immortal_rootShape`; the shape view rejects exactly those
results (`Recheck.ShapeClaim`, `verifyProgramRc_immortal_shape`). Nothing
proves that SrcEval returns a result of that shape. -/
def checkImmortalRoot (src : Src.Program) (root : Recheck.Root) : Bool :=
  rootParamsAllNat src root &&
    match root.ty with
    | some (sig, ty) => isImmortalViewType sig ty
    | none => false

/-- Check that a root on the `.plainRc` path has all-`Nat` parameters and a
discovered first-order readback signature (`root.ty.isSome`). No theorem says
which source results that signature's view accepts. -/
def checkPlainRcRoot (src : Src.Program) (root : Recheck.Root) : Bool :=
  rootParamsAllNat src root && root.ty.isSome

/-- **LEGACY / KERNEL-LESS CHECK (FE-4)**: Verify a `CompileClaim` against a
caller-supplied `Src.Program` and a typed replay certificate, without checking the
certified kernel acceptance of the program's theorems. The certificate's constructor is
its route; each policy admits the routes its arm lists. Do NOT use on untrusted
`Src.Program`s (bogus theorem proofs are not checked here); prefer `verifyBytesRc` or
`verifyProgramChecked` (which requires a `KernelAccepted` witness backed by
`Ix.Kernel.Admission.checkBytes`). -/
def verifyProgramRc (cfg : Recheck.Config) (P : Src.Program) (c : CompileClaim)
    (rc : Recheck.RouteCert) : Bool :=
  c.checkWellFormed &&
    match P.roots.head? with
    | some (rootAddr, _) =>
      if rootAddr == c.target then
        match c.policy with
        | .immortal =>
          match rc with
          | .plain cert =>
            match Recheck.run cfg P cert with
            | .ok a =>
              match a.roots.head? with
              | some root =>
                checkImmortalRoot a.src root &&
                  (root.params == c.abiArity) &&
                  (Ixon.Address.blake3Pure a.object == c.elfHash) &&
                    Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program
              | none => false
            | .error _ => false
          | .opt cert =>
            match Recheck.OptReplay.runOpt cfg P cert with
            | .ok a =>
              match a.roots.head? with
              | some root =>
                checkImmortalRoot a.front.src root &&
                  (root.params == c.abiArity) &&
                  (Ixon.Address.blake3Pure a.backend.object == c.elfHash) &&
                    Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program
              | none => false
            | .error _ => false
          | .rc _ | .rcOpt _ => false
        | .zeroRc =>
          match rc with
          | .plain cert =>
            match Recheck.runWithContracts cfg P cert with
            | .ok a =>
              match a.roots.head? with
              | some root =>
                checkImmortalRoot a.src root &&
                  (Own.Plain.selectRcPolicyForSrc a.src a.front.fir == .zeroRc) &&
                  (root.params == c.abiArity) &&
                  (Ixon.Address.blake3Pure a.object == c.elfHash) &&
                    Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program
              | none => false
            | .error _ => false
          | .opt cert =>
            match Recheck.OptReplay.runOptWithContracts cfg P cert with
            | .ok a =>
              match a.roots.head? with
              | some root =>
                checkImmortalRoot a.front.src root &&
                  (Own.Plain.selectRcPolicyForSrc a.front.src a.front.fir == .zeroRc) &&
                  (root.params == c.abiArity) &&
                  (Ixon.Address.blake3Pure a.backend.object == c.elfHash) &&
                    Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program
              | none => false
            | .error _ => false
          | .rc _ | .rcOpt _ => false
        | .plainRc =>
          match rc with
          | .rc cert =>
            match Recheck.RcReplay.runUnified cfg P cert with
            | .ok a =>
              match a.roots.head? with
              | some root =>
                checkPlainRcRoot a.front.src root &&
                  (root.params == c.abiArity) &&
                  (Ixon.Address.blake3Pure a.backend.object == c.elfHash) &&
                    Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program
              | none => false
            | .error _ => false
          | .rcOpt cert =>
            match Recheck.OptReplay.runOptRc cfg P cert with
            | .ok a =>
              match a.roots.head? with
              | some root =>
                checkPlainRcRoot a.front.src root &&
                  (root.params == c.abiArity) &&
                  (Ixon.Address.blake3Pure a.backend.object == c.elfHash) &&
                    Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program
              | none => false
            | .error _ => false
          | .plain _ | .opt _ => false
      else false
    | none => false

/-- Select the root names for `verifyBytes`: use `cfg.names` when provided, or
the sidecar root matching `target` when the sidecar lists multiple roots. -/
def selectTargetRootsH (cfg : Recheck.Config) (hints : Src.Hints) (target : Ixon.Address) :
    List String :=
  if !cfg.names.isEmpty then cfg.names
  else
    if hints.roots[0]?.map (·.1) == some target then []
    else
      match hints.roots.find? (·.1 == target) with
      | some (_, some name) => [name]
      | _ => []

/-- Verify that any decoded Ixon v5 `Definition.asserts` (`@[no_rc]`, `@[no_alloc]`,
`@[bounded_stack]`) in `inp.kernel.rd` and written `@borrowed`/`@unique` ownership contracts
(`Own.Plain.writtenHonouredE`, O1) hold on the artifact `rc` replays to along its route
(`EM-0`). Whether the claim's policy admits that route is `verifyProgramRc`'s check. -/
def checkDefAssertsRc (cfg : Recheck.Config) (inp : Recheck.Input) (rc : Recheck.RouteCert) :
    Bool :=
  match rc with
  | .plain cert =>
    match Recheck.run cfg inp.program cert with
    | .ok a => (Recheck.DefAsserts.checkWithReading inp.kernel.rd a cert).isOk
    | .error _ => false
  | .opt cert =>
    match Recheck.OptReplay.runOpt cfg inp.program cert with
    | .ok a => (Recheck.OptReplay.checkOptWithReading inp.kernel.rd a cert).isOk
    | .error _ => false
  | .rc cert =>
    match Recheck.RcReplay.runUnified cfg inp.program cert with
    | .ok a => (Recheck.DefAsserts.checkRcWithReading inp.kernel.rd a cert).isOk
    | .error _ => false
  | .rcOpt cert =>
    match Recheck.OptReplay.runOptRc cfg inp.program cert with
    | .ok a => (Recheck.OptReplay.checkRcOptWithReading inp.kernel.rd a cert).isOk
    | .error _ => false

/-- **FE-4 Kernel-Acceptance Witness**: proves that `P` was produced by
`Recheck.ingressHints` from authenticated `.ixe` bytes whose root and role table
match `c`, whose seed closure `S = {c.target} ∪ theorems(rc.table)` passed pure
logical `Ix.Kernel.Admission.checkBytes` under committed `preludeFor` +
committed `defaultBinding` + `N5` mode checking (`KF-4`), whose relevance
annotation is canonical over the kernel (`Stage A`), and whose Ixon v5
`Definition.asserts` hold (`EM-0`).

Cannot be constructed for a fabricated `Src.Program` carrying bogus theorem proofs. -/
structure KernelAccepted (cfg : Recheck.Config) (P : Src.Program) (c : CompileClaim)
    (rc : Recheck.RouteCert) where
  envBytes : ByteArray
  hints : Src.Hints
  inp : Recheck.Input
  ingressOk : Recheck.ingressHints envBytes hints (selectTargetRootsH cfg hints c.target) = .ok inp
  progEq : inp.program = P
  envEq : inp.env.root = c.env
  roleEq : inp.env.bindingAddress = c.roleTable
  closure : ClosureAccepted inp c.target rc.table Src.KernelFront.defaultLimits
  closureOk : checkSeedClosure inp c.target rc.table Src.KernelFront.defaultLimits = .ok closure
  canonRel : Recheck.checkCanonicalRelevance cfg inp rc.table rc.relevance = true
  defAsserts : checkDefAssertsRc cfg inp rc = true

/-- Construct a `KernelAccepted` witness from raw `.ixe` environment bytes, the typed
sidecar, claim, and typed certificate (`KF-4` + `FE-4`). -/
def kernelAcceptedOfBytes (cfg : Recheck.Config) (envBytes : ByteArray) (hints : Src.Hints)
    (c : CompileClaim) (rc : Recheck.RouteCert) :
    Except String (Σ inp : Recheck.Input, KernelAccepted cfg inp.program c rc) :=
  match hing : Recheck.ingressHints envBytes hints (selectTargetRootsH cfg hints c.target) with
  | .error e => .error e.render
  | .ok inp =>
    if henv : inp.env.root = c.env then
      if hrole : inp.env.bindingAddress = c.roleTable then
        match hcl : checkSeedClosure inp c.target rc.table Src.KernelFront.defaultLimits with
        | .error e => .error e
        | .ok acc =>
          if hrel : Recheck.checkCanonicalRelevance cfg inp rc.table rc.relevance = true then
            if hass : checkDefAssertsRc cfg inp rc = true then
              .ok ⟨inp, {
                envBytes, hints, inp
                ingressOk := hing
                progEq := rfl
                envEq := henv
                roleEq := hrole
                closure := acc
                closureOk := hcl
                canonRel := hrel
                defAsserts := hass
              }⟩
            else .error "CompileClaim: Definition.asserts check failed"
          else .error "CompileClaim: canonical relevance check failed"
      else .error "CompileClaim: roleTable address mismatch"
    else .error "CompileClaim: environment root mismatch"

/-- Verify a `CompileClaim` against a `Src.Program` backed by a `KernelAccepted`
witness (`FE-4`), gating program-level verification on certified logical kernel
acceptance of `S = {target} ∪ theorems(table)`. -/
def verifyProgramChecked (cfg : Recheck.Config) (P : Src.Program) (c : CompileClaim)
    (rc : Recheck.RouteCert) (_hk : KernelAccepted cfg P c rc) : Bool :=
  verifyProgramRc cfg P c rc

/-- Verify a `CompileClaim` from raw `.ixe` environment bytes, the typed sidecar `hints`,
and the typed certificate `rc`: the environment the bytes are has the claim's root and
role table (`roleTable`, the binding hash of the role-bound envelope). Ingress
(`Recheck.ingressHints`) runs the certified kernel's acceptance of the whole environment;
`checkSeedClosure` (`KF-4` + `SP-0`) independently checks the exact seed closure
`S = {target} ∪ theorems(rc.table)` through the pure logical kernel entry
`Ix.Kernel.Admission.checkBytes` under committed `preludeFor`, committed `defaultBinding`,
and `N5` `IxCK.Resource.check`; `Recheck.checkCanonicalRelevance` validates canonical
relevance (`Stage A`); `checkDefAssertsRc` enforces decoded Ixon v5 `Definition.asserts`
(`EM-0`); and `verifyProgramRc` checks the claim against the replayed artifact. -/
def verifyBytesRc (cfg : Recheck.Config) (envBytes : ByteArray) (hints : Src.Hints)
    (c : CompileClaim) (rc : Recheck.RouteCert) : Bool :=
  match Recheck.ingressHints envBytes hints (selectTargetRootsH cfg hints c.target) with
  | .ok inp =>
    (inp.env.root == c.env && inp.env.bindingAddress == c.roleTable) &&
      (checkSeedClosure inp c.target rc.table Src.KernelFront.defaultLimits).isOk &&
      Recheck.checkCanonicalRelevance cfg inp rc.table rc.relevance &&
      checkDefAssertsRc cfg inp rc &&
      verifyProgramRc cfg inp.program c rc
  | .error _ => false

/-- `verifyBytesRc` on the sidecar's JSON text (`Recheck.hintsOfJson`) and a certificate file
read with the reader of `route` (`Recheck.RouteCert.ofBytesAt`); input either reader refuses is
refused. A boundary for callers holding files; nothing is proved about this form. -/
def verifyBytesFile (cfg : Recheck.Config) (envBytes : ByteArray) (equations : Lean.Json)
    (c : CompileClaim) (route : Route) (certBytes : ByteArray) : Bool :=
  match Recheck.hintsOfJson equations, Recheck.RouteCert.ofBytesAt route certBytes with
  | .ok hints, .ok rc => verifyBytesRc cfg envBytes hints c rc
  | _, _ => false

/-- Produce `(claim, certBytes, elfBytes)` from `Recheck.Input` and `Compiler.RcMode`
(defaulting to `.auto`, `Compiler.produceAuto`'s choice). `certBytes` is the certificate's file
that the producer read back (`Cert.readBack`), byte for byte what `ixcc compile --emit-cert`
writes, so a verifier reading it (`Cert.ofBytes`, `RcReplay.Cert.ofBytes`) gets exactly the
certificate the object was verified with. The claim binds the object's hash, not the file. -/
def produce (cfg : Recheck.Config) (input : Recheck.Input) (mode : Compiler.RcMode := .auto) :
    Except Recheck.Err (CompileClaim × ByteArray × ByteArray) := do
  let some (target, _) := input.program.roots.head?
    | throw { stage := .ingress, code := "roots", message := "program has no root" }
  let inp := { input with names := cfg.names }
  let claimOf := fun (policy : CompilePolicy) (abiArity : Nat) (elfBytes : ByteArray) =>
    ({ env := input.env.root
       roleTable := input.env.bindingAddress
       target
       policy
       abiArity
       elfHash := Ixon.Address.blake3Pure elfBytes } : CompileClaim)
  match mode with
  | .auto =>
    -- `Compiler.produceAuto` (`RcReplay.produceAuto`) over the produced records, which carry the
    -- certificate's file
    let cfg := cfg.forInput inp
    let front ← Recheck.RcReplay.produceFir cfg inp
    match Recheck.RcReplay.autoPolicy front with
    | .zeroRc =>
      let (p, a) ← Recheck.RcReplay.produceImmortal cfg inp front
      -- the claim's verifier (`Recheck.runWithContracts`) refuses past the parameter limit
      (Own.Plain.Certificate.checkParamTotal Anf.maxParamTotal a.fir).mapError fun message =>
        ({ stage := .cert, code := "own.plain", message } : Recheck.Err)
      unless a.checkContractOwn do
        throw { stage := .cert, code := "own.plain", message := "contract ownership domain check failed" }
      let some root := a.roots.head?
        | throw { stage := .rt, code := "roots", message := "artifact has no root" }
      unless checkImmortalRoot a.src root do
        throw { stage := .cert, code := "roots", message := "root parameters must be Nat and result type must be scalar/enum for zeroRc" }
      return (claimOf .zeroRc root.params a.backend.object, p.bytes, a.backend.object)
    | .plainRc =>
      match Recheck.RcReplay.producePlain cfg inp front with
      | .ok (p, a) =>
        let some root := a.roots.head?
          | throw { stage := .rt, code := "roots", message := "artifact has no root" }
        unless checkPlainRcRoot a.front.src root do
          throw { stage := .cert, code := "roots", message := "root parameters must be Nat and result type must be observable for plainRc" }
        return (claimOf .plainRc root.params a.backend.object, p.bytes, a.backend.object)
      | .error reason =>
        if !Own.Plain.writtenHonoured front.enrichedFir .leaf .leaf ||
            reason.code.startsWith "assert." then
          throw reason
        -- plain RC was selected but refused: the claim binds the immortal policy it compiled under
        let (p, a) ← Recheck.RcReplay.produceImmortal cfg inp front
        let some root := a.roots.head?
          | throw { stage := .rt, code := "roots", message := "artifact has no root" }
        unless checkImmortalRoot a.src root do
          throw { stage := .cert, code := "roots", message := "root parameters must be Nat and result type must be scalar/enum for immortal" }
        return (claimOf .immortal root.params a.backend.object, p.bytes, a.backend.object)
  | .off | .immortal =>
    let p ← Recheck.produceWith cfg inp
    let a ← Recheck.DefAsserts.runWithReading cfg input.program input.kernel.rd p.cert
    let some root := a.roots.head?
      | throw { stage := .rt, code := "roots", message := "artifact has no root" }
    unless checkImmortalRoot a.src root do
      throw { stage := .cert, code := "roots", message := "root parameters must be Nat and result type must be scalar/enum for immortal" }
    return (claimOf .immortal root.params a.backend.object, p.bytes, a.backend.object)
  | .zeroRc =>
    let p ← Recheck.produceWith cfg inp
    let a ← Recheck.runWithContracts cfg input.program p.cert
    Recheck.DefAsserts.checkWithReading input.kernel.rd a p.cert
    unless Own.Plain.selectRcPolicyForSrc a.src a.front.fir == .zeroRc do
      throw { stage := .cert, code := "own.plain", message := "program does not select zeroRc policy" }
    let some root := a.roots.head?
      | throw { stage := .rt, code := "roots", message := "artifact has no root" }
    unless checkImmortalRoot a.src root do
      throw { stage := .cert, code := "roots", message := "root parameters must be Nat and result type must be scalar/enum for zeroRc" }
    return (claimOf .zeroRc root.params a.backend.object, p.bytes, a.backend.object)
  | .on | .plainRc =>
    let cfg := cfg.forInput inp
    let p ← Recheck.RcReplay.produceWith cfg inp
    let a ← Recheck.DefAsserts.runRcWithReading cfg inp.program input.kernel.rd p.cert
    let some root := a.roots.head?
      | throw { stage := .rt, code := "roots", message := "artifact has no root" }
    unless checkPlainRcRoot a.front.src root do
      throw { stage := .cert, code := "roots", message := "root parameters must be Nat and result type must be observable for plainRc" }
    return (claimOf .plainRc root.params a.backend.object, p.bytes, a.backend.object)

/-- Check a `CompileClaim` against a `Src.Program` (precondition: ingested, or passed
`Recheck.checkSrc`, as for `Recheck.run`) and a typed certificate. -/
def checkClaimProgram (cfg : Recheck.Config) (P : Src.Program) (c : CompileClaim)
    (rc : Recheck.RouteCert) : Except String Unit := do
  unless verifyProgramRc cfg P c rc do
    throw "CompileClaim.checkClaimProgram: claim verification failed"

/-- Check a `CompileClaim` from raw `.ixe` environment bytes, the typed sidecar, and the
typed certificate. -/
def checkClaim (cfg : Recheck.Config) (envBytes : ByteArray) (hints : Src.Hints)
    (c : CompileClaim) (rc : Recheck.RouteCert) : Except String Unit := do
  unless verifyBytesRc cfg envBytes hints c rc do
    throw "CompileClaim.checkClaim: byte-level claim verification failed"

theorem checkClaim_ok_iff {cfg : Recheck.Config} {envBytes : ByteArray}
    {hints : Src.Hints} {c : CompileClaim} {rc : Recheck.RouteCert} :
    checkClaim cfg envBytes hints c rc = .ok () ↔
      verifyBytesRc cfg envBytes hints c rc = true := by
  unfold checkClaim
  cases verifyBytesRc cfg envBytes hints c rc <;> simp [pure, Except.pure]

/-- Construct a `CompileClaim` from raw `.ixe` environment bytes and sidecar equations JSON
in a single ingress + compilation pass without redundant re-ingress or double recheck. -/
def makeClaim (cfg : Recheck.Config) (envBytes : ByteArray) (equations : Lean.Json)
    (mode : Compiler.RcMode := .auto) :
    Except String (CompileClaim × ByteArray × ByteArray) := do
  let input ← (Recheck.ingress envBytes equations cfg.names).mapError (·.render)
  (produce cfg input mode).mapError (·.render)

end CompileClaim

/-! ## `Ix 0.6` `CompileClaimV1` (`#[0xE8, 0x05, 0x00, 0x06, 0x07]`) & Binary `IxON` Ingress

Matches `Ix.ClaimV1.CompileClaimV1` (`Ix/Claim.lean`) and
`crates/ixon/src/claim_v1.rs` bit-for-bit:
- 5-byte header `#[0xE8, 0x05, 0x00, 0x06, 0x07]`
  (`putTagN 4 0xE 13` ++ `IxVersion = [0x00, 0x06]` ++ `TagN(0) 7`)
- 64-byte `B2M16` `AddressV1` fields (`env`, optional `roleTable`, `target`,
  `policy`, `abiArity` as `TagN(0)`, `elfHash`).
- Unbound wire length: 200 bytes (`abiArity < 128`); role-bound: 264 bytes.
- Commitment digest `commitV1` uses 64-byte `B2M16` (`IxCC.Crypto.B2M16`).
- Binary `IxON` (`E9 13 00 06`, `CompileEquations`) codec for `Src.Hints` replaces JSON sidecar
  ingress at the `v0.6` API surface (`verifyBytesIxonV1` / `makeClaimIxonV1`).
  (The inner `.ixe` environment `envBytes` still passes through `Recheck.ingressHints`
  / `Ixon.V3` until Wave-3 migrates `IxCC/IxCC/Ixon/V3` to 64-byte `B2M16`.)

Legacy 32-byte `v0.5` `CompileClaim` remains intact above for compatibility with
`IxCC.CompileClaim.Proof`, `IxCC.Exe.Cert.CellsGrounded`, and existing tests. -/

/-- `Ix 0.6` certified compilation claim (`E8 05`) over 64-byte `B2M16` addresses. -/
structure CompileClaimV1 where
  env : Crypto.B2M16.AddressV1
  roleTable : Option Crypto.B2M16.AddressV1
  target : Crypto.B2M16.AddressV1
  policy : CompilePolicy
  abiArity : Nat
  elfHash : Crypto.B2M16.AddressV1
  deriving BEq, DecidableEq, Inhabited

namespace CompileClaimV1

/-- Exact 5-byte `Ix 0.6` `compile` claim header:
`#[0xE8, 0x05, 0x00, 0x06, 0x07]`. -/
def validatorHeaderV1 : ByteArray :=
  ByteArray.mk #[0xE8, 0x05, 0x00, 0x06, 0x07]

/-- Exact 4-byte binary `IxON` header for `Src.Hints` ingress buffers:
`#[0xE9, 0x13, 0x00, 0x06]` (`CompileEquations` + `IxVersion 0.6`, matching `Ix.TagRegistry`). -/
def hintsIxonHeader : ByteArray :=
  ByteArray.mk #[0xE9, 0x13, 0x00, 0x06]

/-- Well-formedness predicate for `CompileClaimV1`. -/
def WellFormed (c : CompileClaimV1) : Prop :=
  c.env.hash.size = 64 ∧
  (∀ rt, c.roleTable = some rt → rt.hash.size = 64) ∧
  c.target.hash.size = 64 ∧
  c.abiArity < 2 ^ 64 ∧
  c.elfHash.hash.size = 64

/-- Serialize an optional 64-byte `AddressV1` (`00`, or `01` ++ 64 bytes). -/
def optAddrV1Bytes : Option Crypto.B2M16.AddressV1 → ByteArray
  | none => Ixon.u8Bytes 0
  | some a => Ixon.u8Bytes 1 ++ a.hash

/-- Read an exact 64-byte `AddressV1` in `Ixon.GetM`. -/
def getAddrV1 : Ixon.GetM Crypto.B2M16.AddressV1 := do
  let bs ← Ixon.getBytes 64
  match Crypto.B2M16.AddressV1.ofBytes? bs with
  | some a => pure a
  | none => throw "CompileClaimV1: invalid 64-byte AddressV1"

/-- Read an optional 64-byte `AddressV1` in `Ixon.GetM`. -/
def getOptAddrV1 : Ixon.GetM (Option Crypto.B2M16.AddressV1) := do
  let tag ← Ixon.getU8
  if tag = 0 then pure none
  else if tag = 1 then some <$> getAddrV1
  else throw "CompileClaimV1: invalid roleTable tag"

/-- Serialize the `CompileClaimV1` payload (195 B unbound, 259 B role-bound for `abiArity < 128`). -/
def toPayloadBytes (c : CompileClaimV1) : ByteArray :=
  c.env.hash ++
    optAddrV1Bytes c.roleTable ++
    c.target.hash ++
    Ixon.u8Bytes c.policy.toUInt8 ++
    CompileClaim.n0Bytes c.abiArity ++
    c.elfHash.hash

/-- Serialize the full `Ix 0.6` `CompileClaimV1` wire envelope
(200 B unbound, 264 B role-bound for `abiArity < 128`). -/
def toClaimBytes (c : CompileClaimV1) : ByteArray :=
  validatorHeaderV1 ++ c.toPayloadBytes

/-- Monadic reader for the `CompileClaimV1` payload. -/
def getPayloadM : Ixon.GetM CompileClaimV1 := do
  let env ← getAddrV1
  let roleTable ← getOptAddrV1
  let target ← getAddrV1
  let polByte ← Ixon.getU8
  let some policy := CompilePolicy.ofUInt8? polByte |
    throw "CompileClaimV1: invalid policy byte"
  let abiArity ← CompileClaim.getN0
  let elfHash ← getAddrV1
  return { env, roleTable, target, policy, abiArity, elfHash }

/-- Monadic reader rejecting `0xFF.*` dev versions, non-`0x00` majors (incl. legacy `0x04`),
non-`0x06` minor mismatch, and wrong validator IDs. -/
def getClaimM : Ixon.GetM CompileClaimV1 := do
  let hdr ← Ixon.getBytes 5
  if hdr != validatorHeaderV1 then
    throw "CompileClaimV1: invalid header (expected E8 05 00 06 07)"
  getPayloadM

/-- Deserialize a full `CompileClaimV1` wire envelope (fail-closed on trailing bytes). -/
def ofClaimBytes (bs : ByteArray) : Option CompileClaimV1 :=
  (Ixon.runGet getClaimM bs).toOption

/-- 64-byte `B2M16` commitment digest over `c.toClaimBytes`, matching `Ix.ClaimV1.commit`. -/
def commitV1 (c : CompileClaimV1) : Crypto.B2M16.AddressV1 :=
  Crypto.B2M16.AddressV1.b2m16Pure c.toClaimBytes

theorem commitV1_size (c : CompileClaimV1) : (commitV1 c).hash.size = 64 :=
  Crypto.B2M16.AddressV1.b2m16Pure_size c.toClaimBytes

/-! ### Binary `IxON` (`E9 13 00 06`, `CompileEquations`) Ingress Codec for `Src.Hints` (Zero JSON) -/

private def proposalKindToU8 : Src.ProposalKind → UInt8
  | .eqn => 0 | .csimp => 1 | .lazy => 2 | .inline => 3 | .case => 4
  | .word => 5 | .array => 6 | .limb => 7 | .guess => 8

private def proposalKindOfU8? : UInt8 → Option Src.ProposalKind
  | 0 => some .eqn | 1 => some .csimp | 2 => some .lazy | 3 => some .inline | 4 => some .case
  | 5 => some .word | 6 => some .array | 7 => some .limb | 8 => some .guess
  | _ => none

private def putStrIxon (s : String) : ByteArray :=
  let b := s.toUTF8
  CompileClaim.n0Bytes b.size ++ b

private def getStrIxon : Ixon.GetM String := do
  let n ← CompileClaim.getN0
  let bs ← Ixon.getBytes n
  match String.fromUTF8? bs with
  | some s => pure s
  | none => throw "CompileClaimV1: invalid UTF-8 string in binary IxON hints"

private def putOptStrIxon : Option String → ByteArray
  | none => Ixon.u8Bytes 0
  | some s => Ixon.u8Bytes 1 ++ putStrIxon s

private def getOptStrIxon : Ixon.GetM (Option String) := do
  let tag ← Ixon.getU8
  if tag = 0 then pure none
  else if tag = 1 then some <$> getStrIxon
  else throw "CompileClaimV1: invalid optional string tag in binary IxON hints"

private def putOptAddr32Ixon : Option Ixon.Address → ByteArray
  | none => Ixon.u8Bytes 0
  | some a => Ixon.u8Bytes 1 ++ a.hash

private def getOptAddr32Ixon : Ixon.GetM (Option Ixon.Address) := do
  let tag ← Ixon.getU8
  if tag = 0 then pure none
  else if tag = 1 then some <$> (Ixon.Serialize.get : Ixon.GetM Ixon.Address)
  else throw "CompileClaimV1: invalid optional address tag in binary IxON hints"

private def putOptNatIxon : Option Nat → ByteArray
  | none => Ixon.u8Bytes 0
  | some n => Ixon.u8Bytes 1 ++ CompileClaim.n0Bytes n

private def getOptNatIxon : Ixon.GetM (Option Nat) := do
  let tag ← Ixon.getU8
  if tag = 0 then pure none
  else if tag = 1 then some <$> CompileClaim.getN0
  else throw "CompileClaimV1: invalid optional nat tag in binary IxON hints"

/-- Encode `Src.Hints` into a canonical binary `IxON` (`E9 13 00 06`, `CompileEquations`) buffer (zero JSON). -/
def encodeHintsIxon (h : Src.Hints) : ByteArray := Id.run do
  let mut out := hintsIxonHeader ++ CompileClaim.n0Bytes h.roots.size
  for (addr, name?) in h.roots do
    out := out ++ addr.hash ++ putOptStrIxon name?
  out := out ++ CompileClaim.n0Bytes h.proposals.size
  for p in h.proposals do
    out := out ++ Ixon.u8Bytes (proposalKindToU8 p.kind) ++ p.subject.hash ++
      putOptAddr32Ixon p.theorem? ++ putOptAddr32Ixon p.target? ++
      putOptNatIxon p.arity? ++ putOptAddr32Ixon p.checker? ++
      putOptAddr32Ixon p.comp? ++ putOptStrIxon p.name?
  return out

private def getHintsIxonM : Ixon.GetM Src.Hints := do
  let hdr ← Ixon.getBytes 4
  if hdr != hintsIxonHeader then
    throw "CompileClaimV1: invalid binary IxON hints header (expected E9 13 00 06)"
  let nRoots ← CompileClaim.getN0
  let mut roots := Array.mkEmpty (min nRoots 64)
  for _ in [:nRoots] do
    let addr ← (Ixon.Serialize.get : Ixon.GetM Ixon.Address)
    let name? ← getOptStrIxon
    roots := roots.push (addr, name?)
  let nProps ← CompileClaim.getN0
  let mut proposals := Array.mkEmpty (min nProps 64)
  for _ in [:nProps] do
    let kb ← Ixon.getU8
    let some kind := proposalKindOfU8? kb |
      throw s!"CompileClaimV1: invalid ProposalKind byte {kb}"
    let subject ← (Ixon.Serialize.get : Ixon.GetM Ixon.Address)
    let theorem? ← getOptAddr32Ixon
    let target? ← getOptAddr32Ixon
    let arity? ← getOptNatIxon
    let checker? ← getOptAddr32Ixon
    let comp? ← getOptAddr32Ixon
    let name? ← getOptStrIxon
    proposals := proposals.push { kind, subject, theorem?, target?, arity?, checker?, comp?, name? }
  return { roots, proposals }

/-- Decode a canonical binary `IxON` (`E9 13 00 06`, `CompileEquations`) `Src.Hints` buffer (zero JSON,
fail-closed on bad header, unknown tags, invalid UTF-8, or trailing bytes). -/
def decodeHintsIxon (bs : ByteArray) : Except String Src.Hints :=
  Ixon.runGet getHintsIxonM bs

/-- Verify a `CompileClaimV1` against raw `.ixe` bytes, binary `IxON` ingress hints
(zero JSON), and a typed certificate, binding `elfHash` to `B2M16(zeroShdr(elf_core))`. -/
def verifyBytesIxonV1 (cfg : Recheck.Config) (envBytes hintsIxonBytes : ByteArray)
    (c : CompileClaimV1) (route : X86.Exe.Cert.Route) (certBytes : ByteArray) : Bool :=
  match decodeHintsIxon hintsIxonBytes, Recheck.RouteCert.ofBytesAt route certBytes with
  | .ok hints, .ok rc =>
    match Recheck.ingressHints envBytes hints cfg.names with
    | .ok inp =>
      (CompileClaim.checkSeedClosure inp (inp.program.roots.head?.map (·.1) |>.getD default)
        rc.table Src.KernelFront.defaultLimits).isOk &&
      Recheck.checkCanonicalRelevance cfg inp rc.table rc.relevance &&
      CompileClaim.checkDefAssertsRc cfg inp rc &&
      match c.policy, rc with
      | .immortal, .plain cert =>
        match Recheck.run cfg inp.program cert with
        | .ok a =>
          match a.roots.head? with
          | some root =>
            CompileClaim.checkImmortalRoot a.src root &&
              root.params == c.abiArity &&
              Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr a.object) == c.elfHash &&
              Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program
          | none => false
        | .error _ => false
      | .immortal, .opt cert =>
        match Recheck.OptReplay.runOpt cfg inp.program cert with
        | .ok a =>
          match a.roots.head? with
          | some root =>
            CompileClaim.checkImmortalRoot a.front.src root &&
              root.params == c.abiArity &&
              Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr a.backend.object) == c.elfHash &&
              Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program
          | none => false
        | .error _ => false
      | .zeroRc, .plain cert =>
        match Recheck.runWithContracts cfg inp.program cert with
        | .ok a =>
          match a.roots.head? with
          | some root =>
            CompileClaim.checkImmortalRoot a.src root &&
              (Own.Plain.selectRcPolicyForSrc a.src a.front.fir == .zeroRc) &&
              root.params == c.abiArity &&
              Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr a.object) == c.elfHash &&
              Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program
          | none => false
        | .error _ => false
      | .zeroRc, .opt cert =>
        match Recheck.OptReplay.runOptWithContracts cfg inp.program cert with
        | .ok a =>
          match a.roots.head? with
          | some root =>
            CompileClaim.checkImmortalRoot a.front.src root &&
              (Own.Plain.selectRcPolicyForSrc a.front.src a.front.fir == .zeroRc) &&
              root.params == c.abiArity &&
              Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr a.backend.object) == c.elfHash &&
              Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program
          | none => false
        | .error _ => false
      | .plainRc, .rc cert =>
        match Recheck.RcReplay.runUnified cfg inp.program cert with
        | .ok a =>
          match a.roots.head? with
          | some root =>
            CompileClaim.checkPlainRcRoot a.front.src root &&
              root.params == c.abiArity &&
              Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr a.backend.object) == c.elfHash &&
              Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program
          | none => false
        | .error _ => false
      | .plainRc, .rcOpt cert =>
        match Recheck.OptReplay.runOptRc cfg inp.program cert with
        | .ok a =>
          match a.roots.head? with
          | some root =>
            CompileClaim.checkPlainRcRoot a.front.src root &&
              root.params == c.abiArity &&
              Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr a.backend.object) == c.elfHash &&
              Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program
          | none => false
        | .error _ => false
      | _, _ => false
    | .error _ => false
  | _, _ => false

/-- Construct a `CompileClaimV1` from raw `.ixe` bytes and binary `IxON` ingress hints
(zero JSON), binding `env`, optional `roleTable`, `target`, and `elfHash` via `B2M16`. -/
def makeClaimIxonV1 (cfg : Recheck.Config) (envBytes hintsIxonBytes : ByteArray)
    (mode : Compiler.RcMode := .auto) :
    Except String (CompileClaimV1 × ByteArray × ByteArray) := do
  let hints ← decodeHintsIxon hintsIxonBytes
  let input ← (Recheck.ingressHints envBytes hints cfg.names).mapError (·.render)
  let (legacy, certBytes, elfBytes) ← (CompileClaim.produce cfg input mode).mapError (·.render)
  let v1 : CompileClaimV1 := {
    env := Crypto.B2M16.AddressV1.b2m16Pure envBytes
    roleTable := legacy.roleTable.map (fun a => Crypto.B2M16.AddressV1.b2m16Pure a.hash)
    target := Crypto.B2M16.AddressV1.b2m16Pure legacy.target.hash
    policy := legacy.policy
    abiArity := legacy.abiArity
    elfHash := Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr elfBytes)
  }
  pure (v1, certBytes, elfBytes)

/-! ### Wire Round-Trip & Fail-Closed Proofs for `CompileClaimV1` -/

private theorem getAddrV1_spec (a : Crypto.B2M16.AddressV1) (hsz : a.hash.size = 64) :
    Ixon.GetSpec getAddrV1 a.hash a := by
  have hg : Ixon.GetSpec (Ixon.getBytes 64) a.hash a.hash := by
    simpa only [hsz] using Ixon.getBytes_spec a.hash
  let next (bs : ByteArray) : Ixon.GetM Crypto.B2M16.AddressV1 :=
    match Crypto.B2M16.AddressV1.ofBytes? bs with
    | some a => pure a
    | none => throw "CompileClaimV1: invalid 64-byte AddressV1"
  have hnext : Ixon.GetSpec (next a.hash) ByteArray.empty a := by
    simp only [next, Crypto.B2M16.AddressV1.ofBytes?_self hsz]
    exact Ixon.GetSpec.pure a
  simpa only [getAddrV1, next, ByteArray.append_empty] using
    Ixon.GetSpec.bind (next := next) hg hnext

private theorem getOptAddrV1_spec (o : Option Crypto.B2M16.AddressV1)
    (hsz : ∀ rt, o = some rt → rt.hash.size = 64) :
    Ixon.GetSpec getOptAddrV1 (optAddrV1Bytes o) o := by
  let next (tag : UInt8) : Ixon.GetM (Option Crypto.B2M16.AddressV1) :=
    if tag = 0 then pure none
    else if tag = 1 then some <$> getAddrV1
    else throw "CompileClaimV1: invalid roleTable tag"
  cases o with
  | none =>
    have hrest : Ixon.GetSpec (next 0) ByteArray.empty none := by
      simp only [next, ↓reduceIte]
      exact Ixon.GetSpec.pure none
    simpa only [getOptAddrV1, optAddrV1Bytes, next, ByteArray.append_empty] using
      Ixon.GetSpec.bind (next := next) (Ixon.getU8_spec 0) hrest
  | some a =>
    have hrest : Ixon.GetSpec (next 1) a.hash (some a) := by
      have h10 : (1 : UInt8) ≠ 0 := by decide
      simp only [next, h10, ↓reduceIte, map_eq_pure_bind]
      simpa only [ByteArray.append_empty] using
        Ixon.GetSpec.bind (next := fun x => pure (some x)) (getAddrV1_spec a (hsz a rfl))
          (Ixon.GetSpec.pure (some a))
    simpa only [getOptAddrV1, optAddrV1Bytes, next] using
      Ixon.GetSpec.bind (next := next) (Ixon.getU8_spec 1) hrest

private theorem getN0V1_spec {v : Nat} (hv : v < 2 ^ 64) :
    Ixon.GetSpec CompileClaim.getN0 (CompileClaim.n0Bytes v) v := by
  have hleLen : ∀ x w, (CompileClaim.leBytes x w).length = w := by
    intro x w
    induction w generalizing x with
    | zero => rfl
    | succ w ih => simp only [CompileClaim.leBytes, List.length_cons, ih]
  have hleVal : ∀ x w, x < 256 ^ w → CompileClaim.leValue (CompileClaim.leBytes x w) = x := by
    intro x w hx
    induction w generalizing x with
    | zero => simp only [CompileClaim.leBytes, CompileClaim.leValue]; omega
    | succ w ih =>
      have hdiv : x / 256 < 256 ^ w := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa only [Nat.pow_succ] using hx
      simp only [CompileClaim.leBytes, CompileClaim.leValue, ih _ hdiv, UInt8.toNat_ofNat']
      omega
  have hspec : CompileClaim.n0Width (CompileClaim.n0Header v) =
      some (CompileClaim.n0Payload v).length ∧
      CompileClaim.n0Value (CompileClaim.n0Header v) (CompileClaim.n0Payload v) = v := by
    by_cases h1 : v < 128
    · have hh : (CompileClaim.n0Header v).toNat = v := by
        simp only [CompileClaim.n0Header, h1, ↓reduceIte, UInt8.toNat_ofNat']; omega
      simp only [CompileClaim.n0Width, CompileClaim.n0Value, CompileClaim.n0Payload, hh, h1,
        ↓reduceIte, List.length_nil]
      exact ⟨trivial, trivial⟩
    by_cases h2 : v < 16512
    · have hh : (CompileClaim.n0Header v).toNat = 128 + (v - 128) / 256 := by
        simp only [CompileClaim.n0Header, h1, h2, ↓reduceIte, UInt8.toNat_ofNat']; omega
      have hlv := hleVal ((v - 128) % 256) 1 (by omega)
      have hn128 : ¬ (CompileClaim.n0Header v).toNat < 128 := by omega
      have h192 : (CompileClaim.n0Header v).toNat < 192 := by omega
      refine ⟨?_, ?_⟩
      · unfold CompileClaim.n0Width CompileClaim.n0Payload
        rw [ite_eq_right h1, ite_eq_left h2, hleLen, ite_eq_right hn128, ite_eq_left h192]
      · unfold CompileClaim.n0Value CompileClaim.n0Payload
        rw [ite_eq_right h1, ite_eq_left h2, hlv, ite_eq_right hn128, ite_eq_left h192, hh]
        omega
    by_cases h3 : v < 82048
    · have hlv := hleVal (v - 16512) 2 (by omega)
      have hdr : CompileClaim.n0Header v = 0xC0 := by
        simp only [CompileClaim.n0Header, h1, h2, h3, ↓reduceIte]
      have pay : CompileClaim.n0Payload v = CompileClaim.leBytes (v - 16512) 2 := by
        simp only [CompileClaim.n0Payload, h1, h2, h3, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [hdr, pay, hleLen]; rfl
      · rw [hdr, pay, CompileClaim.n0Value]; simp [hlv]; omega
    by_cases h4 : v < 16859264
    · have hlv := hleVal (v - 82048) 3 (by omega)
      have hdr : CompileClaim.n0Header v = 0xC1 := by
        simp only [CompileClaim.n0Header, h1, h2, h3, h4, ↓reduceIte]
      have pay : CompileClaim.n0Payload v = CompileClaim.leBytes (v - 82048) 3 := by
        simp only [CompileClaim.n0Payload, h1, h2, h3, h4, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [hdr, pay, hleLen]; rfl
      · rw [hdr, pay, CompileClaim.n0Value]; simp [hlv]; omega
    by_cases h5 : v < 4311826560
    · have hlv := hleVal (v - 16859264) 4 (by omega)
      have hdr : CompileClaim.n0Header v = 0xC2 := by
        simp only [CompileClaim.n0Header, h1, h2, h3, h4, h5, ↓reduceIte]
      have pay : CompileClaim.n0Payload v = CompileClaim.leBytes (v - 16859264) 4 := by
        simp only [CompileClaim.n0Payload, h1, h2, h3, h4, h5, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [hdr, pay, hleLen]; rfl
      · rw [hdr, pay, CompileClaim.n0Value]; simp [hlv]; omega
    · have hlv := hleVal (v - 4311826560) 8 (by omega)
      have hdr : CompileClaim.n0Header v = 0xC3 := by
        simp only [CompileClaim.n0Header, h1, h2, h3, h4, h5, ↓reduceIte]
      have pay : CompileClaim.n0Payload v = CompileClaim.leBytes (v - 4311826560) 8 := by
        simp only [CompileClaim.n0Payload, h1, h2, h3, h4, h5, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [hdr, pay, hleLen]; rfl
      · rw [hdr, pay, CompileClaim.n0Value]; simp [hlv]; omega
  let payload : ByteArray := ⟨(CompileClaim.n0Payload v).toArray⟩
  have hsz : payload.size = (CompileClaim.n0Payload v).length := by simp only [payload, ByteArray.size, List.size_toArray]
  have hlst : payload.data.toList = CompileClaim.n0Payload v := by simp only [payload]
  have hfin : CompileClaim.n0Finish (CompileClaim.n0Header v) payload = pure v := by
    unfold CompileClaim.n0Finish
    rw [hlst, hspec.2]
    have hc : v < 2 ^ 64 ∧ CompileClaim.n0Bytes v =
        Ixon.u8Bytes (CompileClaim.n0Header v) ++ payload := ⟨hv, rfl⟩
    exact ite_eq_left hc
  have hb : CompileClaim.n0Bytes v =
      Ixon.u8Bytes (CompileClaim.n0Header v) ++ (payload ++ ByteArray.empty) := by
    simp only [CompileClaim.n0Bytes, payload, ByteArray.append_empty]
  rw [hb]
  let afterHead (header : UInt8) : Ixon.GetM Nat :=
    match CompileClaim.n0Width header with
    | some width => Ixon.getBytes width >>= CompileClaim.n0Finish header
    | none => throw "CompileClaim: invalid abiArity code"
  have ha : Ixon.GetSpec (afterHead (CompileClaim.n0Header v)) (payload ++ ByteArray.empty) v := by
    simp only [afterHead, hspec.1]
    rw [← hsz]
    refine Ixon.GetSpec.bind (next := CompileClaim.n0Finish (CompileClaim.n0Header v))
      (Ixon.getBytes_spec payload) ?_
    rw [hfin]
    exact Ixon.GetSpec.pure v
  exact Ixon.GetSpec.bind (next := afterHead) (Ixon.getU8_spec (CompileClaim.n0Header v)) ha

private theorem getPayloadM_spec {c : CompileClaimV1} (hwf : c.WellFormed) :
    Ixon.GetSpec getPayloadM c.toPayloadBytes c := by
  rcases hwf with ⟨henv, hrole, htgt, harity, helf⟩
  have hStepElf : Ixon.GetSpec (getAddrV1 >>= fun elfHash => pure ({
      env := c.env, roleTable := c.roleTable, target := c.target,
      policy := c.policy, abiArity := c.abiArity, elfHash } : CompileClaimV1))
      c.elfHash.hash c := by
    have hp : Ixon.GetSpec (pure ({
        env := c.env, roleTable := c.roleTable, target := c.target,
        policy := c.policy, abiArity := c.abiArity, elfHash := c.elfHash } : CompileClaimV1))
        ByteArray.empty c := Ixon.GetSpec.pure c
    have h := Ixon.GetSpec.bind (next := fun elfHash => pure ({
        env := c.env, roleTable := c.roleTable, target := c.target,
        policy := c.policy, abiArity := c.abiArity, elfHash } : CompileClaimV1))
      (getAddrV1_spec c.elfHash helf) hp
    simpa only [ByteArray.append_empty] using h
  unfold getPayloadM toPayloadBytes
  simp only [ByteArray.append_assoc]
  refine Ixon.GetSpec.bind (getAddrV1_spec c.env henv) ?_
  refine Ixon.GetSpec.bind (getOptAddrV1_spec c.roleTable hrole) ?_
  refine Ixon.GetSpec.bind (getAddrV1_spec c.target htgt) ?_
  refine Ixon.GetSpec.bind (Ixon.getU8_spec c.policy.toUInt8) ?_
  rw [CompilePolicy.ofUInt8?_toUInt8]
  dsimp only
  refine Ixon.GetSpec.bind (getN0V1_spec harity) ?_
  exact hStepElf

/-- **Lossless `CompileClaimV1` wire round-trip** (`#[0xE8, 0x05, 0x00, 0x06, 0x07]` + 64B `B2M16`). -/
theorem ofClaimBytes_toClaimBytes {c : CompileClaimV1} (hwf : c.WellFormed) :
    ofClaimBytes c.toClaimBytes = some c := by
  have hhdr : Ixon.GetSpec (Ixon.getBytes 5) validatorHeaderV1 validatorHeaderV1 := by
    have hsz : validatorHeaderV1.size = 5 := rfl
    simpa only [hsz] using Ixon.getBytes_spec validatorHeaderV1
  let next (hdr : ByteArray) : Ixon.GetM CompileClaimV1 := do
    if hdr != validatorHeaderV1 then
      throw "CompileClaimV1: invalid header (expected E8 05 00 06 07)"
    getPayloadM
  have hnext : Ixon.GetSpec (next validatorHeaderV1) c.toPayloadBytes c := by
    have hfalse : (validatorHeaderV1 != validatorHeaderV1) = false := by decide
    simpa only [next, hfalse, Bool.false_eq_true, ↓reduceIte] using getPayloadM_spec hwf
  have hclaim : Ixon.GetSpec getClaimM c.toClaimBytes c := by
    simpa only [getClaimM, next, toClaimBytes] using Ixon.GetSpec.bind (next := next) hhdr hnext
  unfold ofClaimBytes
  rw [Ixon.runGet_eq_ok_of_spec hclaim]
  rfl

private theorem ofClaimBytes_bad_hdr5 (hdr tail : ByteArray) (hsz : hdr.size = 5)
    (hne : hdr ≠ validatorHeaderV1) :
    ofClaimBytes (hdr ++ tail) = none := by
  have hg : Ixon.GetSpec (Ixon.getBytes 5) hdr hdr := by
    simpa only [hsz] using Ixon.getBytes_spec hdr
  have hrun := hg ByteArray.empty tail
  simp only [ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add] at hrun
  unfold ofClaimBytes Ixon.runGet getClaimM
  have hstep : getClaimM.run { bytes := hdr ++ tail, idx := 0 } =
      Except.error "CompileClaimV1: invalid header (expected E8 05 00 06 07)" := by
    unfold getClaimM
    rw [StateT.run_bind, hrun]
    simp only [bind, Except.bind, bne_iff_ne, hne, ne_eq, not_false_eq_true, ↓reduceIte]
    rfl
  change (do
    let __x ← getClaimM.run { bytes := hdr ++ tail, idx := 0 }
    match __x with
    | (a, st) =>
      if (st.idx != st.bytes.size) = true then
        throw (toString "trailing bytes: consumed " ++ toString st.idx ++ toString " of " ++ toString st.bytes.size)
      else pure a).toOption = none
  rw [hstep]
  rfl

/-- Fail-closed: `CompileClaimV1.ofClaimBytes` rejects legacy `v0.5` `0x04` claims. -/
theorem ofClaimBytes_rejects_legacy_v05 (tail : ByteArray) :
    ofClaimBytes (ByteArray.mk #[0xE8, 0x05, 0x04, 0x07, 0x00] ++ tail) = none :=
  ofClaimBytes_bad_hdr5 _ tail rfl (by decide)

/-- Fail-closed: `CompileClaimV1.ofClaimBytes` rejects `0xFF.*` dev-version claims. -/
theorem ofClaimBytes_rejects_dev_version (tail : ByteArray) :
    ofClaimBytes (ByteArray.mk #[0xE8, 0x05, 0xFF, 0x00, 0x07] ++ tail) = none :=
  ofClaimBytes_bad_hdr5 _ tail rfl (by decide)

end CompileClaimV1

end IxCC
