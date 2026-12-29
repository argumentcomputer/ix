import IxCCAiur.Mutable.Elab.WitnessIO
import Ix.Frontend.Elab.CircuitEntryV2Proof

set_option autoImplicit false
set_option backward.do.legacy false

/-! # End-to-End Goldilocks Multi-STARK Soundness for `VerifyElabV2` via `IxCCAiur.Mutable`

Composes:
1. `Aiur.Mutable.Circuit.mutable_circuit_sound` / `optimized_mutable_circuit_sound`
   (Goldilocks Multi-STARK AIR + offline sorted `<MEM_TRACE:w>` / `<SLICE_INIT:3>` / `<RANGE16>`
   within `maxRustClockTicks = 2^32 - 1` (`< 2^32`, matching Rust `MAX_CLOCK_EXCLUSIVE = 1 << 32`) + certified
   circuit optimization `checkMutSystemOpt`),
2. `IxCCAiur.Mutable.Elab.WitnessIO.compileFirToMutableWithWitness_stark_sound_goldilocks_general`
   & `compileFirToMutableWithWitness_opt_stark_sound_goldilocks_general`
   (certified Perceus/FBIP + `MutPtr`/`MutSlice` heap/RAM simulation + arbitrary-length
   witness-stream ingress `"elab.witness.len"` / `"elab.witness.byte"` + `SingleCallWitnessDiscipline`
   + `starkFirOpt`), and
3. `Ix.Frontend.Elab.CircuitEntryV2Proof.verifyElabV2MutableEntry_sound`
   (wire-exact `ElabClaimV2` `E8 0B 00 07 03`, `BLAKE2b-512` `B2M16` commitment & source
   bindings, Pollack Defenses 1–5 on source & `moduleName`, safe `set_option` allowlist,
   fail-closed external metadata rejection, Tier-1 `Prop`-only `ProofWitnessBundleV2` authenticity,
   `Nodup`, closedness & kernel proof-term typecheck, fail-closed `MetaCore` v2 + `SimpV2` +
   pure `MetaIr` execution, unconditional user-`axiom` rejection, prelude-only axiom allowlist,
   pairwise name uniqueness, private-value/struct-field confinement, canonical kind-dispatched
   output commitment, and exact `Ix.ClaimV1.de` paired linkage).

Explicit TCB / refinement boundary (`P1-2`):
- `FirRefinesVerifyElabV2 fir exp` is the explicit front-end compilation refinement obligation
  connecting the compiled `IxCC.Fir.Program` produced by `ix compile` → `Recheck.RcReplay.produceFir`
  to the pure Lean function `verifyElabV2MutableEntry`. It is separated cleanly here so downstream
  consumers can audit the exact boundary between front-end `.ixe` lowering and the fully
  machine-checked `IxCC.Fir → IxCCAiur.Mutable → Aiur.Mutable.Circuit` proof stack.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`.
Strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace IxCCAiur.Mutable.Elab.Soundness

open Aiur.Mutable
open IxCCAiur.Mutable
open IxCCAiur.Mutable.Elab.WitnessIO
open Ix.Frontend.Elab.CircuitEntryV2
open Ix.Frontend.Elab.CircuitEntryV2Proof

/-! ## 1. Public 16-Word `B2M16` Commitment Inputs & Scalar Return Bridge -/

/-- Canonical 16-element list of little-endian 32-bit public digest words passed to
`witness_main0(d0, ..., d15)`. -/
def digestWords16 (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat) : List Nat :=
  [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]

/-- Every 32-bit public digest word is strictly below `fieldEntryLimit` (`2 ^ 63`). -/
theorem digestWords16_lt_fieldEntryLimit
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (hwords : ∀ w ∈ digestWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15, w < 2 ^ 32) :
    ∀ w ∈ digestWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15, w < fieldEntryLimit := by
  intro w hw
  have hlt := hwords w hw
  unfold fieldEntryLimit
  omega

/-- Any `ScalarOutputMatch` relating a FIR `Nat` literal `.lit (.nat m)` to Goldilocks `1 : GF`
forces `m = 1` (by `PrimSpec.goldilocks_smallCast` injectivity below `2 ^ 63`). -/
theorem scalarOutputMatch_nat_one_eq {ctors : List IxCC.Lam.CtorInfo} {m : Nat}
    (h : ScalarOutputMatch ctors (.lit (.nat m)) (1 : PrimSpec.GF)) : m = 1 := by
  rcases h with ⟨n, hnLt, hweq, hreq⟩ | ⟨_, _, _, hweq, _, _, _⟩
  · injection hweq with hlit
    injection hlit with hmn
    have h1 : (1 : PrimSpec.GF) = ((1 : Nat) : PrimSpec.GF) := Nat.cast_one.symm
    rw [h1] at hreq
    have hnEq : 1 = n := PrimSpec.goldilocks_smallCast.inj
      (by unfold PrimSpec.castBound; omega)
      (by unfold fieldEntryLimit at hnLt; unfold PrimSpec.castBound; omega)
      hreq
    omega
  · cases hweq

/-! ## 2. Explicit Front-End Compilation Refinement Obligation (`FirRefinesVerifyElabV2`) -/

/-- **Explicit Front-End Compilation Refinement Obligation (`P1-2`):**
Links a compiled `IxCC.Fir.Program` export `exp` (produced from `.ixe` by
`Recheck.RcReplay.produceFir`) to the pure Lean entrypoint `verifyElabV2MutableEntry`:
whenever `exp` evaluates on 16 public 32-bit digest words `d0..d15` plus a trailing byte array
`bs` (`∀ b ∈ bs, b < 256`) to a value matching Goldilocks `1 : GF`, then
`verifyElabV2MutableEntry d0..d15 (Array.mk bs) = 1`.

Everything downstream of `fir` (`starkFirOpt` → Perceus/FBIP `checkOwnedAuto` →
`lowerOwnPlainWithCert` → `WitnessIO` → `Aiur.Mutable.Circuit.compile` → `checkMutSystemOpt` →
`AcceptedMutTrace`) and everything upstream of `verifyElabV2MutableEntry` (`CircuitEntryV2Proof`)
is 100% machine-checked in Lean; this predicate isolates the exact front-end `.ixe → IxCC.Fir`
refinement assumption. -/
def FirRefinesVerifyElabV2 (fir : IxCC.Fir.Program) (exp : IxCC.Fir.FunId) : Prop :=
  ∀ (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat)
    (bs : List Nat) (k : Nat) (w : IxCC.Fir.Val),
    (∀ b ∈ bs, b < 256) →
    IxCC.Fir.evalCall fir k exp
      (IxCC.Fir.litArgs (digestWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
        ++ [firByteArrayVal bs]) = .ok w →
    ScalarOutputMatch fir.ctors w (1 : PrimSpec.GF) →
    verifyElabV2MutableEntry
      d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 (Array.mk bs) = 1

/-- Construct `FirRefinesVerifyElabV2` directly from standard exact-value FIR refinement
(`evalCall ... = .ok w → w = .lit (.nat (verifyElabV2MutableEntry ...))`). -/
theorem firRefinesVerifyElabV2_of_exact_eval {fir : IxCC.Fir.Program} {exp : IxCC.Fir.FunId}
    (hexact : ∀ (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat)
      (bs : List Nat) (k : Nat) (w : IxCC.Fir.Val),
      (∀ b ∈ bs, b < 256) →
      IxCC.Fir.evalCall fir k exp
        (IxCC.Fir.litArgs (digestWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
          ++ [firByteArrayVal bs]) = .ok w →
      w = .lit (.nat (verifyElabV2MutableEntry
        d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 (Array.mk bs)))) :
    FirRefinesVerifyElabV2 fir exp := by
  intro d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 bs k w hbs heval hmatch
  have hw := hexact d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 bs k w hbs heval
  rw [hw] at hmatch
  exact scalarOutputMatch_nat_one_eq hmatch

/-! ## 3. Fast Table-Sharing Typecheck, Structural & Single-Call Witness Invariants -/

/-- Certified packaging invariants for `compileFirToMutableWithWitness`:
a passing `typecheckWithoutTables` check over Goldilocks guarantees full `Aiur.Mutable.typecheck`,
global `noMemoize = true`, zero immutable pointer instructions across every function, and the
machine-checked `SingleCallWitnessDiscipline` on all appended witness-ingress functions (`P1-5`). -/
theorem compileElabV2_typecheck_and_invariants
    {fir : IxCC.Fir.Program} {P : IxCC.Own.Plain.Program} {prog progW : MutProgram Nat}
    (hcompW : compileFirToMutableWithWitness fir = .ok (P, prog, progW))
    (htcFast : typecheckWithoutTables (progW.toField PrimSpec.GF) = .ok ()) :
    Aiur.Mutable.typecheck (progW.toField PrimSpec.GF) = .ok () ∧
    progW.noMemoize = true ∧
    (∀ func ∈ progW.functions, noImmutablePtrs func.body = true) ∧
    ∃ extra,
      mkWitnessFunctionsWithCert P (witnessShapeCert P.source) = .ok extra ∧
      progW = { prog with functions := prog.functions ++ extra } ∧
      SingleCallWitnessDiscipline extra := by
  have hinv := compileFirToMutableWithWitness_invariants hcompW
  obtain ⟨extra, hextra, hprogW⟩ := hinv.2.2.2.1
  exact ⟨compileFirToMutableWithWitness_typecheck_of_withoutTables hcompW htcFast,
    hinv.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2,
    extra, hextra, hprogW, mkWitnessFunctionsWithCert_singleCall_discipline hextra⟩

/-! ## 4. End-to-End Goldilocks Multi-STARK Soundness Capstones -/

/-- **End-to-End Goldilocks Multi-STARK Soundness for `VerifyElabV2` (`IxCCAiur.Mutable`):**
Any accepted Goldilocks Multi-STARK trace of the compiled `VerifyElabV2` mutable circuit
`witness_main<i>` on 16 public 32-bit commitment words `d0..d15` outputting `1` (within the Rust
`<MEM_TRACE:w>` clock budget `≤ maxRustClockTicks = 2^32 - 1`, i.e., `< 2^32`) certifies the existence of a valid byte
array witness `bs` (`∀ b ∈ bs, b < 256`) satisfying the full `VerifyElabV2MutableSpec`. -/
theorem verifyElabV2_mutable_stark_sound_goldilocks
    {fir : IxCC.Fir.Program} {P : IxCC.Own.Plain.Program} {prog progW : MutProgram Nat}
    {system : Aiur.Mutable.Circuit.MutSystem PrimSpec.GF}
    (hcompW : compileFirToMutableWithWitness fir = .ok (P, prog, progW))
    (htcProg : Aiur.Mutable.typecheck (prog.toField PrimSpec.GF) = .ok ())
    (hsys : Aiur.Mutable.Circuit.compile (progW.toField PrimSpec.GF) = .ok system)
    {i : Nat} {exp : IxCC.Fir.FunId}
    (hentry : Aiur.Mutable.checkEntry (progW.toField PrimSpec.GF) (witnessEntryName i) = .ok ())
    (hexp : fir.exports[i]? = some exp)
    (hexpLt : exp < fir.size)
    (hrefine : FirRefinesVerifyElabV2 fir exp)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (hwords : ∀ w ∈ digestWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15, w < 2 ^ 32)
    {wires : List (Aiur.Mutable.MutWireValue PrimSpec.GF)}
    {output : Aiur.Mutable.MutWireValue PrimSpec.GF}
    {tOut : PrimSpec.GF}
    (trace : Aiur.Mutable.Circuit.AcceptedMutTrace system
      ⟨witnessEntryName i, wires, output, some (0, tOut)⟩)
    (hticks : trace.totalOwnTicks ≤ maxRustClockTicks)
    (hargs : Aiur.Mutable.Circuit.Compiler.DecodesValues
      (progW.toField PrimSpec.GF).enums wires
      (Aiur.Mutable.Circuit.entryValues
        ((digestWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15).map
          fun n => .field (n : PrimSpec.GF))))
    (hres : output.decode (progW.toField PrimSpec.GF).enums = some (.field (1 : PrimSpec.GF))) :
    ∃ bs : List Nat, (∀ b ∈ bs, b < 256) ∧
      VerifyElabV2MutableSpec d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 (Array.mk bs) := by
  obtain ⟨bs, hbsLt, k, w, _, _, heval, _, hmatch⟩ :=
    compileFirToMutableWithWitness_stark_sound_goldilocks_general
      hcompW htcProg hsys hentry hexp hexpLt
      (digestWords16_lt_fieldEntryLimit hwords) trace hticks hargs hres
  have h1 : verifyElabV2MutableEntry
      d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 (Array.mk bs) = 1 :=
    hrefine d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 bs k w hbsLt heval hmatch
  exact ⟨bs, hbsLt, verifyElabV2MutableEntry_sound h1⟩

/-- **Certified-Optimized End-to-End Goldilocks Multi-STARK Soundness for `VerifyElabV2`:**
Exact counterpart of `verifyElabV2_mutable_stark_sound_goldilocks` through certified circuit
optimization (`checkMutSystemOpt origSys optSys cert = true`) and
`Aiur.Mutable.Circuit.optimized_mutable_circuit_sound` within `maxRustClockTicks = 2^32 - 1` (`< 2^32`). -/
theorem verifyElabV2_mutable_opt_stark_sound_goldilocks
    {fir : IxCC.Fir.Program} {P : IxCC.Own.Plain.Program} {prog progW : MutProgram Nat}
    {origSys optSys : Aiur.Mutable.Circuit.MutSystem PrimSpec.GF}
    {cert : Aiur.Mutable.Circuit.MutOptCert PrimSpec.GF}
    (hcompW : compileFirToMutableWithWitness fir = .ok (P, prog, progW))
    (htcProg : Aiur.Mutable.typecheck (prog.toField PrimSpec.GF) = .ok ())
    (hsys : Aiur.Mutable.Circuit.compile (progW.toField PrimSpec.GF) = .ok origSys)
    (hopt : Aiur.Mutable.Circuit.checkMutSystemOpt origSys optSys cert = true)
    {i : Nat} {exp : IxCC.Fir.FunId}
    (hentry : Aiur.Mutable.checkEntry (progW.toField PrimSpec.GF) (witnessEntryName i) = .ok ())
    (hexp : fir.exports[i]? = some exp)
    (hexpLt : exp < fir.size)
    (hrefine : FirRefinesVerifyElabV2 fir exp)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (hwords : ∀ w ∈ digestWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15, w < 2 ^ 32)
    {wires : List (Aiur.Mutable.MutWireValue PrimSpec.GF)}
    {output : Aiur.Mutable.MutWireValue PrimSpec.GF}
    {tOut : PrimSpec.GF}
    (optTrace : Aiur.Mutable.Circuit.AcceptedMutTrace optSys
      ⟨witnessEntryName i, wires, output, some (0, tOut)⟩)
    (hticks : optTrace.totalOwnTicks ≤ maxRustClockTicks)
    (hargs : Aiur.Mutable.Circuit.Compiler.DecodesValues
      (progW.toField PrimSpec.GF).enums wires
      (Aiur.Mutable.Circuit.entryValues
        ((digestWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15).map
          fun n => .field (n : PrimSpec.GF))))
    (hres : output.decode (progW.toField PrimSpec.GF).enums = some (.field (1 : PrimSpec.GF))) :
    ∃ bs : List Nat, (∀ b ∈ bs, b < 256) ∧
      VerifyElabV2MutableSpec d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 (Array.mk bs) := by
  obtain ⟨bs, hbsLt, k, w, _, _, heval, _, hmatch⟩ :=
    compileFirToMutableWithWitness_opt_stark_sound_goldilocks_general
      hcompW htcProg hsys hopt hentry hexp hexpLt
      (digestWords16_lt_fieldEntryLimit hwords) optTrace hticks hargs hres
  have h1 : verifyElabV2MutableEntry
      d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 (Array.mk bs) = 1 :=
    hrefine d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 bs k w hbsLt heval hmatch
  exact ⟨bs, hbsLt, verifyElabV2MutableEntry_sound h1⟩

/-- **Unpacked Claim, Pollack-Defense, Environment & Paired-Linkage Extraction Corollary:**
Directly unpacks ALL key downstream consumer facts (`ElabClaimV2.decode`, `WF`, `B2M16` commitment
and source hashes, `Sym.validateUtf8SourceSafe` on source & `moduleName`, zero unauthenticated
external addresses/imports, strict `parseCircuitModule`, `PostElabEnvSpec`, canonical
`computeKindOutputAddr?`, and exact `Ix.ClaimV1.de` paired linkage) from an accepted
certified-optimized Goldilocks Multi-STARK proof of `witness_main<i>`. -/
theorem verifyElabV2_mutable_opt_stark_extracts_claim_and_defenses
    {fir : IxCC.Fir.Program} {P : IxCC.Own.Plain.Program} {prog progW : MutProgram Nat}
    {origSys optSys : Aiur.Mutable.Circuit.MutSystem PrimSpec.GF}
    {cert : Aiur.Mutable.Circuit.MutOptCert PrimSpec.GF}
    (hcompW : compileFirToMutableWithWitness fir = .ok (P, prog, progW))
    (htcProg : Aiur.Mutable.typecheck (prog.toField PrimSpec.GF) = .ok ())
    (hsys : Aiur.Mutable.Circuit.compile (progW.toField PrimSpec.GF) = .ok origSys)
    (hopt : Aiur.Mutable.Circuit.checkMutSystemOpt origSys optSys cert = true)
    {i : Nat} {exp : IxCC.Fir.FunId}
    (hentry : Aiur.Mutable.checkEntry (progW.toField PrimSpec.GF) (witnessEntryName i) = .ok ())
    (hexp : fir.exports[i]? = some exp)
    (hexpLt : exp < fir.size)
    (hrefine : FirRefinesVerifyElabV2 fir exp)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (hwords : ∀ w ∈ digestWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15, w < 2 ^ 32)
    {wires : List (Aiur.Mutable.MutWireValue PrimSpec.GF)}
    {output : Aiur.Mutable.MutWireValue PrimSpec.GF}
    {tOut : PrimSpec.GF}
    (optTrace : Aiur.Mutable.Circuit.AcceptedMutTrace optSys
      ⟨witnessEntryName i, wires, output, some (0, tOut)⟩)
    (hticks : optTrace.totalOwnTicks ≤ maxRustClockTicks)
    (hargs : Aiur.Mutable.Circuit.Compiler.DecodesValues
      (progW.toField PrimSpec.GF).enums wires
      (Aiur.Mutable.Circuit.entryValues
        ((digestWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15).map
          fun n => .field (n : PrimSpec.GF))))
    (hres : output.decode (progW.toField PrimSpec.GF).enums = some (.field (1 : PrimSpec.GF))) :
    ∃ (mode : Nat) (claimBytes srcBytes : ByteArray) (ec : ElabClaimV2Core)
      (wb? : Option (List TheoremProofWitnessCore)) (targetClaim? metaIr? : Option ByteArray)
      (targetConstName? : Option CName) (modAst : SModule),
      mode < 3 ∧
      digestMatchesWords16 (AddressV1.b2m16Pure claimBytes).hash
        d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = true ∧
      Ix.Frontend.VerifyElabV2.ElabClaimV2.decode claimBytes = .ok (toVerifyClaim ec) ∧
      (toVerifyClaim ec).WF ∧
      Ix.Frontend.Sym.validateUtf8SourceSafe (listNatToSym ec.moduleName) = true ∧
      ec.importsAddr? = none ∧ ec.syntaxAddr? = none ∧ ec.exportsAddr? = none ∧
      (AddressV1.b2m16Pure srcBytes).hash = ec.sourceAddr ∧
      Ix.Frontend.Sym.validateUtf8SourceSafe (Ix.Frontend.Sym.ofUInt8List srcBytes.data.toList) = true ∧
      (∀ expWit, ec.proofWitness? = some expWit →
        ∃ ws, wb? = some ws ∧
          ValidatedCircuitWitnessBundleSpec ws expWit ∧
          Ix.Cert.Frontend.V2.ValidatedProofWitnessBundleSpec (toVerifyWitnessBundle ws) ⟨expWit⟩) ∧
      parseCircuitModule (byteArrayToListNat srcBytes) = some modAst ∧
      modAst.imports = [] ∧
      (modAst.isModuleFile = true → ec.moduleName ≠ []) ∧
      ((ec.kind = 0 ∧ mode = 0 ∧
        ec.seedPrelude = false ∧ ec.proofWitness? = none ∧
        computeParsedModuleAddr modAst = ec.outputAddr) ∨
       (ec.kind ≠ 0 ∧
        ∃ (elabEnv0 finalEnv : CEnv) (consumed : List CName),
          let metaCfg : CMetaConfig := { transparency := 2, respectTransparency := modAst.respectTrans }
          let baseEnv := if ec.seedPrelude then seedCircuitPrelude {} else {}
          elabDeclList metaCfg wb? modAst.decls baseEnv [] = some (elabEnv0, consumed) ∧
          (∀ ws, wb? = some ws → allWitnessesConsumed consumed ws = true) ∧
          (match metaIr? with
            | none => finalEnv = elabEnv0
            | some irBa => mode = 2 ∧ runCircuitMetaIr metaCfg elabEnv0 irBa = some finalEnv) ∧
          PostElabEnvSpec finalEnv ∧
          computeKindOutputAddr? ec.kind baseEnv.consts.size modAst targetConstName? finalEnv = some ec.outputAddr ∧
          (mode = 1 → ∃ tBa, targetClaim? = some tBa ∧
            ValidatedPairedClaimV1Spec ec pinnedPairedSpecDigest pinnedPairedBindingDigest tBa))) := by
  obtain ⟨_, _, mode, claimBytes, srcBytes, ec, wb?, targetClaim?, metaIr?, targetConstName?, modAst,
    hmode, hcdig, _, hdecOk, hwf, hmodSafe, himpN, hstxN, hexpN,
    hsrcHash, hutfSafe, _, hwbSome, hparse, himpNil, hmodFile, hbranch⟩ :=
    verifyElabV2_mutable_opt_stark_sound_goldilocks
      hcompW htcProg hsys hopt hentry hexp hexpLt hrefine hwords optTrace hticks hargs hres
  exact ⟨mode, claimBytes, srcBytes, ec, wb?, targetClaim?, metaIr?, targetConstName?, modAst,
    hmode, hcdig, hdecOk, hwf, hmodSafe, himpN, hstxN, hexpN,
    hsrcHash, hutfSafe, hwbSome, hparse, himpNil, hmodFile, hbranch⟩

end IxCCAiur.Mutable.Elab.Soundness
