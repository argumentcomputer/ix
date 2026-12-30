import IxCC.Incremental.Driver
import IxCC.Cli
import IxCC.Backend

/-!
# Incremental Compilation & Caching Test Suite (`IxCCTests.IncrementalTests`)

End-to-end determinism, soundness, security hardening, corruption-rejection, and
speedup gates for `IxCC.Incremental`:
1. Compile-time `#print axioms` fences verifying every theorem in `Codec`, `AnfCodec`,
   and `Key` uses strictly standard Lean axioms (`⊆ [propext, Classical.choice, Quot.sound]`).
2. Canonical codec, `HMAC-B2M16` / `B2M16` self-validating envelope integrity checks
   (1-bit flips across every header field, truncation, trailing bytes, wrong kind/key,
   unkeyed downgrade rejection), and complete key-separation checks (`P1-2`).
3. Stage-1 Front-End / ANF delta cache (`anfConvertCached`): 200-global closure cold vs
   warm 100%-hit vs 1-constant edit (`99.5%` hit rate, bit-identical to `Anf.convert`).
4. Adversarial negative security gates:
   - **`P1-1`**: unkeyed forgery rejection, insider HMAC-signed poisoned `Alloc.Output`,
     poisoned `FrameLayout`, poisoned `Xv.Func`, semantically wrong `Lir.Func` (`ret 42`
     with empty/missing `PlanCode`), and ill-scoped `Anf.GDef` — all rejected cleanly,
     recomputed, and self-healed to bit-exact `.o` / `Anf`!
   - **`P1-2`**: `copyGateHash`, `denyHash`, `compilerTag`, `maxLocalOptBlocks`, and
     `mergeJumpFuel` separation (0 stale hits on simulated compiler upgrade / config change).
   - **`P1-3`**: symlink cache entry (`/dev/zero`), symlink shard dir, pre-read `maxEntryBytes`
     cap, crafted 10,000-byte `0x80` LEB128 bignum bomb (0 OOM), `0600`/`0700` permissions,
     stale `.tmp.*` pruning (`P2-5`), unreadable `chmod 000` → `.ioError` (`P2-4`), and
     `maxWorkers` clamping (`P2-3`).
5. Multi-hundred-function (1,000-function) loop-heavy SSA closure E2E gates:
   - Cold `--no-cache` vs cold `--cache-dir` vs warm 100%-hit → identical `.o` SHA-256 (`cmp=0`),
   - 1-function edit → identical `.o` SHA-256 to cold rebuild, `> 95%` hit rate, speedup,
   - Callee ABI change → automatic caller invalidation & identical `.o` SHA-256,
   - Corrupted cache entry (1-bit flip on disk) → rejected, recomputed, self-healed,
   - Cross-ISA shared cache isolation (`.base` vs `.modern`).
6. CLI fail-closed refusals (`verify-exe`, `check-cert`, `compile --cert`, `--stream`, `--stdin`).
-/

set_option autoImplicit false

namespace IxCCTests.IncrementalTests

open System
open IxCC
open IxCC.Incremental.Codec
open IxCC.Incremental.AnfCodec
open IxCC.Incremental.Key
open IxCC.Incremental.Store
open IxCC.Incremental.PerFunc
open IxCC.Incremental.Driver

/-! ## 1. Compile-Time Axiom Fences (Strictly Standard Lean Axioms Only) -/

/-- info: 'IxCC.Incremental.Codec.decodeLirFunc_encodeLirFunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.decodeLirFunc_encodeLirFunc

/-- info: 'IxCC.Incremental.Codec.decodeOptLirFunc_encodeOptLirFunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.decodeOptLirFunc_encodeOptLirFunc

/-- info: 'IxCC.Incremental.Codec.decodeBoolLirFunc_encodeBoolLirFunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.decodeBoolLirFunc_encodeBoolLirFunc

/-- info: 'IxCC.Incremental.Codec.decodeLirPlanned_encodeLirPlanned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.decodeLirPlanned_encodeLirPlanned

/-- info: 'IxCC.Incremental.Codec.decodeXvFunc_encodeXvFunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.decodeXvFunc_encodeXvFunc

/-- info: 'IxCC.Incremental.Codec.decodeAllocOutput_encodeAllocOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.decodeAllocOutput_encodeAllocOutput

/-- info: 'IxCC.Incremental.Codec.decodeFrameLayout_encodeFrameLayout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.decodeFrameLayout_encodeFrameLayout

/-- info: 'IxCC.Incremental.Codec.decodeAllocStack_encodeAllocStack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.decodeAllocStack_encodeAllocStack

/-- info: 'IxCC.Incremental.Codec.decodeBackendFunc_encodeBackendFunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.decodeBackendFunc_encodeBackendFunc

/-- info: 'IxCC.Incremental.Codec.ctBytesEq_iff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.ctBytesEq_iff_eq

/-- info: 'IxCC.Incremental.BuildDigest.compilerBuildDigest_ne_empty' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Incremental.BuildDigest.compilerBuildDigest_ne_empty

/-- info: 'IxCC.Incremental.BuildDigest.compilerBuildModuleCount_ge_150' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Incremental.BuildDigest.compilerBuildModuleCount_ge_150

/-- info: 'IxCC.Incremental.Codec.unwrapEntryKeyed_wrapEntryKeyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.unwrapEntryKeyed_wrapEntryKeyed

/-- info: 'IxCC.Incremental.Codec.unwrapEntryKeyed_rejects_unkeyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.unwrapEntryKeyed_rejects_unkeyed

/-- info: 'IxCC.Incremental.Codec.unwrapEntry_wrapEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.unwrapEntry_wrapEntry

/-- info: 'IxCC.Incremental.Codec.unwrapEntry_too_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.unwrapEntry_too_short

/-- info: 'IxCC.Incremental.Codec.unwrapEntry_wrong_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.unwrapEntry_wrong_kind

/-- info: 'IxCC.Incremental.Codec.unwrapEntry_wrong_key_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.unwrapEntry_wrong_key_bytes

/-- info: 'IxCC.Incremental.AnfCodec.decodeAnfGDef_encodeAnfGDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.AnfCodec.decodeAnfGDef_encodeAnfGDef

/-- info: 'IxCC.Incremental.Key.preimage_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Key.preimage_injective

/-- info: 'IxCC.Incremental.Key.domain_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Key.domain_separation

/-- info: 'IxCC.Incremental.Key.flag_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Key.flag_separation

/-- info: 'IxCC.Incremental.Key.payload_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Key.payload_separation

/-- info: 'IxCC.Incremental.Key.deriveKey_deterministic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Key.deriveKey_deterministic

/-- info: 'IxCC.Incremental.Key.deriveKey_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Key.deriveKey_size

/-- info: 'IxCC.Incremental.Key.backendFuncPayload_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Key.backendFuncPayload_injective

/-- info: 'IxCC.Incremental.Key.backendFunc_isa_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Key.backendFunc_isa_separation

/-- info: 'IxCC.Incremental.Key.backendFunc_allowRbp_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Key.backendFunc_allowRbp_separation

/-- info: 'IxCC.Incremental.Key.backendFunc_copyGate_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Key.backendFunc_copyGate_separation

/-- info: 'IxCC.Incremental.Key.backendFunc_denyHash_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Key.backendFunc_denyHash_separation

/-- info: 'IxCC.Incremental.Key.backendFunc_passParams_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Key.backendFunc_passParams_separation

/-- info: 'IxCC.Incremental.Key.backendFunc_input_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Key.backendFunc_input_separation

/-- info: 'IxCC.Incremental.Key.xvSelect_func_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Key.xvSelect_func_separation

/-! ## 2. Test Helpers & Multi-Hundred-Function Closure Generator -/

private def need (cond : Bool) (msg : String) : IO Unit := do
  unless cond do
    throw (IO.userError s!"IncrementalTests FAILED: {msg}")

private def sha256OfBytes (tmpDir : FilePath) (name : String) (bs : ByteArray) :
    IO (FilePath × String) := do
  let p := tmpDir / name
  IO.FS.writeBinFile p bs
  let out ← IO.Process.output { cmd := "sha256sum", args := #[p.toString] }
  need (out.exitCode == 0) s!"sha256sum failed for {name}: {out.stderr}"
  let hex := (out.stdout.splitOn " ").headD ""
  need (hex.length == 64) s!"unexpected sha256sum output: {out.stdout}"
  return (p, hex)

private def assertFilesEqual (p1 p2 : FilePath) (label : String) : IO Unit := do
  let out ← IO.Process.output { cmd := "cmp", args := #[p1.toString, p2.toString] }
  need (out.exitCode == 0) s!"{label}: cmp detected byte mismatch between {p1} and {p2}"

private def fmtRatio (coldMs warmMs : Nat) : String :=
  if warmMs == 0 then "inf"
  else
    let tenths := (coldMs * 10) / warmMs
    s!"{tenths / 10}.{tenths % 10}x"

/-- Build a loop-rich multi-block SSA function with GVN/CSE, algebraic simp, div-by-10
strength reduction, natural-loop LICM, distinct non-cancelling per-function constants,
and optional call to `callee?`. -/
private def mkLoopKernelFunc (idx : Nat) (rounds : Nat := 12) (tweak : Nat := 0)
    (callee? : Option Nat := none) (extraParam : Bool := false) : Lir.Func := Id.run do
  let k := UInt64.ofNat (idx * 131 + 17 + tweak * 997)
  let c10 := UInt64.ofNat 10
  let mut blks : Array Lir.Block := #[]
  blks := blks.push {
    params := []
    body := #[
      .assign 2 (.bin .add .w64 (.v 0) (.imm 0)),
      .assign 3 (.bin .mul .w64 (.v 2) (.imm 1)),
      .assign 4 (.bin .add .w64 (.v 3) (.imm k)),
      .assign 5 (.bin .add .w64 (.imm k) (.v 3))
    ]
    term := .jump ⟨1, [.imm 0, .v 4]⟩
  }
  let exitLbl := rounds + 2
  blks := blks.push {
    params := [6, 7]
    body := #[]
    term := .br .uge .w64 (.v 6) (.v 1) ⟨exitLbl, []⟩ ⟨2, []⟩
  }
  let mut nextReg := 10
  for r in [:rounds] do
    let r0 := nextReg
    let r1 := nextReg + 1
    let r2 := nextReg + 2
    let r3 := nextReg + 3
    let r4 := nextReg + 4
    let r5 := nextReg + 5
    let r6 := nextReg + 6
    let r7 := nextReg + 7
    let curAcc : Lir.Arg := if r == 0 then .v 7 else .v (nextReg - 1)
    let nextLbl := r + 3
    let salt := UInt64.ofNat ((idx + 1) * 37 + r * 7 + tweak * 19 + 3)
    blks := blks.push {
      params := []
      body := #[
        -- loop-invariant CSE pair + distinct salt that survives GVN/LICM
        .assign r0 (.bin .add .w64 (.v 0) (.imm salt)),
        .assign r1 (.bin .mul .w64 (.v r0) (.imm 8)),
        .assign r2 (.bin .add .w64 (.v 0) (.imm salt)),
        .assign r3 (.bin .mul .w64 (.v r2) (.imm 8)),
        .assign r4 (.bin .add .w64 (.v r1) (.v r3)),
        -- div by constant 10 (Granlund-Montgomery strength reduction)
        .assign r5 (.bin .udiv .w64 curAcc (.imm c10)),
        .assign r6 (.bin .add .w64 (.v r5) (.v r4)),
        .assign r7 (.bin .add .w64 curAcc (.v r6))
      ]
      term :=
        if r + 1 == rounds then
          .jump ⟨1, [.v 6, .v r7]⟩
        else
          .jump ⟨nextLbl, []⟩
    }
    nextReg := nextReg + 8
  let exitBody : Array Lir.Stmt := match callee? with
    | none => #[]
    | some g =>
        if extraParam then
          #[.call [nextReg] g [.v 7, .v 1, .imm 1]]
        else
          #[.call [nextReg] g [.v 7, .v 1]]
  let exitRet : Lir.Arg := match callee? with
    | none => .v 7
    | some _ => .v nextReg
  blks := blks.push {
    params := []
    body := exitBody
    term := .ret [exitRet]
  }
  let params := if extraParam && callee?.isNone then [0, 1, 9] else [0, 1]
  { name := s!"inc_kernel_{idx}"
    params
    results := 1
    conv := if idx == 0 then .sysvExport "ix_inc_root" else .internal
    blocks := blks }

/-- Build a chain-reachable `Lir.Func` dispatcher that calls every function in `targets`
based on `v0`, ensuring every function in the closure is live and retained in `.text`. -/
private def mkDispatchFunc (idx : Nat) (targets : Array Nat) (exported : Bool) : Lir.Func := Id.run do
  let n := targets.size
  if n == 0 then
    return {
      name := s!"inc_disp_{idx}"
      params := [0, 1]
      results := 1
      conv := if exported then .sysvExport "ix_inc_root" else .internal
      blocks := #[{ params := [], body := #[], term := .ret [.v 0] }]
    }
  let mut blks : Array Lir.Block := #[]
  for i in [:n] do
    let tgt := targets[i]!
    if i + 1 < n then
      let callBlk := 2 * i + 1
      let nextBlk := 2 * (i + 1)
      blks := blks.push {
        params := []
        body := #[]
        term := .br .eq .w64 (.v 0) (.imm (UInt64.ofNat i)) ⟨callBlk, []⟩ ⟨nextBlk, []⟩
      }
      blks := blks.push {
        params := []
        body := #[.call [10 + i] tgt [.v 0, .v 1]]
        term := .ret [.v (10 + i)]
      }
    else
      blks := blks.push {
        params := []
        body := #[.call [10 + i] tgt [.v 0, .v 1]]
        term := .ret [.v (10 + i)]
      }
  { name := s!"inc_disp_{idx}"
    params := [0, 1]
    results := 1
    conv := if exported then .sysvExport "ix_inc_root" else .internal
    blocks := blks }

/-- Build a fully-reachable `nFuncs`-function loop-heavy SSA closure:
function `0` dispatches to `groups` level-1 dispatchers (`1 .. groups`), which dispatch to all
remaining loop kernels (`groups + 1 .. nFuncs - 1`), plus an internal call edge `leaf0 → leaf1`
so callee ABI invalidation is also exercised. Every function is live in `.text`. -/
private def mkClosureProgram (nFuncs : Nat) (rounds : Nat := 10) : Lir.Program := Id.run do
  if nFuncs ≤ 8 then
    let funcs := (List.range nFuncs).toArray.map fun i =>
      let callee? := if i + 1 < nFuncs then some (i + 1) else none
      mkLoopKernelFunc i rounds 0 callee? false
    return { funcs, main := 0 }
  let groups := 32
  let leafStart := groups + 1
  let leafCount := nFuncs - leafStart
  let perGroup := (leafCount + groups - 1) / groups
  let mut funcs : Array Lir.Func := Array.mkEmpty nFuncs
  let rootTargets := (List.range groups).toArray.map (· + 1)
  funcs := funcs.push (mkDispatchFunc 0 rootTargets true)
  for g in [:groups] do
    let lo := leafStart + g * perGroup
    let hi := min nFuncs (lo + perGroup)
    let tgts :=
      if lo < hi then
        ((List.range (hi - lo)).toArray.map (· + lo)).filter (· != leafStart + 1)
      else #[]
    funcs := funcs.push (mkDispatchFunc (g + 1) tgts false)
  for i in [leafStart:nFuncs] do
    let callee? := if i == leafStart && i + 1 < nFuncs then some (i + 1) else none
    funcs := funcs.push (mkLoopKernelFunc i rounds 0 callee? false)
  return { funcs, main := 0 }

private def mkBenchCfg (isa? : Option Xv.Select.IsaTarget := none) (allowRbp : Bool := false) :
    Backend.Config :=
  { provenance := .ixir2 (Ixon.Address.replicate 0x5A)
    isa := isa?
    env := { allowRbp } }

/-- Collect all `.ixcc` cache entry files under `dir` using fuel-bounded total recursion
(zero `partial`, never follows symlinks). -/
private def collectCacheFilesLoop : Nat → FilePath → IO (Array FilePath)
  | 0, _ => pure #[]
  | depth + 1, dir => do
      let mut out : Array FilePath := #[]
      match ← dir.symlinkMetadata.toBaseIO with
      | .ok m =>
          if m.type != .dir then return out
          for entry in ← dir.readDir do
            let p := entry.path
            match ← p.symlinkMetadata.toBaseIO with
            | .ok em =>
                if em.type == .dir then
                  out := out ++ (← collectCacheFilesLoop depth p)
                else if em.type == .file && p.extension == some "ixcc" then
                  out := out.push p
            | .error _ => pure ()
          return out
      | .error _ => return out

private def collectCacheFiles (dir : FilePath) : IO (Array FilePath) :=
  collectCacheFilesLoop 8 dir

private def flipBitInFile (p : FilePath) (offsetFromEnd : Nat := 1) : IO Unit := do
  let bs ← IO.FS.readBinFile p
  need (bs.size ≥ offsetFromEnd && offsetFromEnd > 0) s!"file too short to flip bit: {p}"
  let idx := bs.size - offsetFromEnd
  let flipped := bs.set! idx (bs[idx]! ^^^ 0x01)
  IO.FS.writeBinFile p flipped

/-- Build a `Lam.Program` where global `i` computes `(x + (i + tweak)) * 3`, testing
Stage-1 ANF per-constant delta caching and `validAnfHit`. -/
private def mkLamClosure (n : Nat) (editIdx? : Option Nat := none) (editDelta : Nat := 77) :
    Lam.Program :=
  let gs : List (Lam.GlobalId × Lam.Global) := (List.range n).map fun i =>
    let k := if editIdx? == some i then i + 1 + editDelta else i + 1
    let body : Lam.Term :=
      .lam .strict .many
        (.letE Anf.freshLet
          (.prim .natAdd [.var 0, .lit (.nat k)])
          (.prim .natMul [.var 0, .lit (.nat 3)]))
    (i, { key := .const i [], body, result := .shared })
  { globals := Src.NatMap.ofList gs, size := n, roots := [0], ctors := [], known := {} }

/-! ## 3. Unit Tests: Envelope Integrity, Key Completeness & Stage-1 ANF Delta Cache -/

private def testEnvelopeAndKeys : IO Unit := do
  IO.println "=== [1/9] Envelope HMAC-B2M16 Integrity & Complete Key Separation ==="
  let f0 := mkLoopKernelFunc 0 4
  let f1 := mkLoopKernelFunc 1 4
  let p := mkClosureProgram 4 4
  let nonEmptyGate : Own.Plain.CopyGate.Gate :=
    Src.NatMap.leaf.insert 0 { alloc := .noAlloc, inPlace := true }
  let nonEmptyDeny : Lir.Opt.CopyDeny :=
    Src.NatMap.leaf.insert 0 ((Src.NatMap.leaf : Src.NatSet).insert 1 ())
  let flagsBase : CompileFlags := { isa := some .base, opt := true, allowRbp := false }
  let flagsModern : CompileFlags := { isa := some .modern, opt := true, allowRbp := false }
  let flagsAvx : CompileFlags := { isa := some .avx512, opt := true, allowRbp := false }
  let flagsRbp : CompileFlags := { isa := some .base, opt := true, allowRbp := true }
  let flagsPacked : CompileFlags := { isa := some .base, opt := true, packedExports := true }
  let flagsGate : CompileFlags := { flagsBase with copyGateHash := copyGateHash nonEmptyGate }
  let flagsDeny : CompileFlags := { flagsBase with denyHash := copyDenyHash nonEmptyDeny }
  let flagsTag : CompileFlags :=
    { flagsBase with passParams := { compilerTag := "ixcc-0.7-upgraded" } }
  let flagsBlocks : CompileFlags :=
    { flagsBase with passParams := { maxLocalOptBlocks := Lir.Opt.maxLocalOptBlocks - 1 } }
  let flagsFuel : CompileFlags :=
    { flagsBase with passParams := { mergeJumpFuel := Lir.Opt.mergeJumpFuel - 1 } }

  -- Build-time automatic compiler digest sanity checks (P1-2r)
  let bDigest := IxCC.Incremental.BuildDigest.compilerBuildDigest
  let bMods := IxCC.Incremental.BuildDigest.compilerBuildModuleCount
  need (bDigest.length == 128) s!"compilerBuildDigest length expected 128, got {bDigest.length}"
  need (bDigest.toList.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f'))
    s!"compilerBuildDigest is not lowercase hex: {bDigest}"
  need (bMods ≥ 150) s!"compilerBuildModuleCount suspiciously low: {bMods}"
  need ((defaultCompilerTag.splitOn s!"build={bDigest}").length > 1)
    s!"defaultCompilerTag missing automatic build digest: {defaultCompilerTag}"

  -- Constant-time byte-equality checks (P2-3)
  let ctA := ByteArray.mk (Array.replicate 64 (0x5A : UInt8))
  let ctB := ByteArray.mk (Array.replicate 64 (0x5A : UInt8))
  need (ctBytesEq ctA ctB) "ctBytesEq rejected equal 64-byte arrays"
  need (!ctBytesEq ctA (ctB.push 0x00)) "ctBytesEq accepted unequal lengths"
  for pos in [0, 1, 31, 32, 62, 63] do
    let ctDiff := ctB.set! pos (ctB[pos]! ^^^ 0x01)
    need (!ctBytesEq ctA ctDiff) s!"ctBytesEq accepted mismatch at byte {pos}"

  -- Round-trip encode/decode of Lir.Func, Option Lir.Func, Bool × Lir.Func & LirPlannedArtifact
  need (decodeLirFunc (encodeLirFunc f0) == some f0) "Lir.Func codec round-trip failed"
  need (decodeLirFunc (encodeLirFunc f1) == some f1) "Lir.Func codec round-trip (f1) failed"
  need (decodeOptLirFunc (encodeOptLirFunc none) == some none) "Option Lir.Func (none) round-trip failed"
  need (decodeOptLirFunc (encodeOptLirFunc (some f0)) == some (some f0))
    "Option Lir.Func (some f0) round-trip failed"
  need (decodeBoolLirFunc (encodeBoolLirFunc (false, f0)) == some (false, f0))
    "Bool × Lir.Func (false) round-trip failed"
  need (decodeBoolLirFunc (encodeBoolLirFunc (true, f1)) == some (true, f1))
    "Bool × Lir.Func (true) round-trip failed"
  let planned : LirPlannedArtifact := { func := f0, plan? := some { blocks := #[], extra := [] } }
  need (decodeLirPlanned (encodeLirPlanned planned) == some planned)
    "LirPlannedArtifact codec round-trip failed"

  -- Domain separation across all 7 structural Lir.Opt ArtifactKinds (13..19)
  let structuralKeys : List (String × CacheKey) := [
    ("lirVerOddFn", lirVerOddFnKey flagsBase p f0 [0] #[] false),
    ("lirInlHelp", lirInlHelpKey flagsBase p f0 0 0 f1 #[] false),
    ("lirVerOdd", lirVerOddKey flagsBase p f0 #[] false),
    ("lirIfConv", lirIfConvKey flagsBase p f0 0 #[] false),
    ("lirInlSelf", lirInlSelfKey flagsBase p 0 f0 0 0 #[] false),
    ("lirUnroll", lirUnrollKey flagsBase p f0 #[] false),
    ("lirSinkLoad", lirSinkLoadKey flagsBase p f0 #[] false)
  ]
  for (lblA, kA) in structuralKeys do
    for (lblB, kB) in structuralKeys do
      if lblA != lblB then
        need (kA != kB) s!"domain separation failed between {lblA} and {lblB}"
  need (lirVerOddKey flagsBase p f0 #[] false != lirVerOddKey flagsBase p f0 #[] true)
    "overCap separation failed for lirVerOddKey"

  -- Alpha-normalization (`FunId`-shift & diagnostic-name invariance for real `.ixe` edits)
  let shift := 17
  let pShift : Lir.Program :=
    { funcs := Array.replicate shift (mkLoopKernelFunc 999 2) ++
        p.funcs.map (fun f =>
          match AlphaFunMap.mapLirFunc? s!"shifted_{f.name}" (fun g => some (g + shift)) f with
          | some fs => fs
          | none => f)
      main := p.main + shift }
  let fCaller0 := p.funcs[0]!
  let fCallerShift := pShift.funcs[shift]!
  let amap0 := AlphaFunMap.ofLirFunc (some 0) fCaller0
  need ((amap0.normLirFunc? fCaller0).bind (amap0.denormLirFunc? fCaller0.name) == some fCaller0)
    "AlphaFunMap Lir.Func round-trip failed"
  need (lirLocalKey flagsBase p fCaller0 == lirLocalKey flagsBase pShift fCallerShift)
    "lirLocalKey not invariant under FunId shift + name change"
  need (lirSlowExitKey flagsBase p fCaller0 #[] true == lirSlowExitKey flagsBase pShift fCallerShift #[] true)
    "lirSlowExitKey not invariant under FunId shift + name change"
  need (lirTailLoopKey flagsBase p 0 fCaller0 #[] true == lirTailLoopKey flagsBase pShift shift fCallerShift #[] true)
    "lirTailLoopKey not invariant under FunId shift + name change"
  need (lirInlSelfKey flagsBase p 0 fCaller0 0 0 #[] true == lirInlSelfKey flagsBase pShift shift fCallerShift 0 0 #[] true)
    "lirInlSelfKey not invariant under FunId shift + name change"
  need (backendFuncKey flagsBase {} fCaller0 == backendFuncKey flagsBase {} fCallerShift)
    "backendFuncKey not invariant under FunId shift + name change"

  -- Key separation checks across ISA, allowRbp, packedExports, copyGate, deny, passParams, domain, input
  let kBase := backendFuncKey flagsBase {} f0
  let kModern := backendFuncKey flagsModern {} f0
  let kAvx := backendFuncKey flagsAvx {} f0
  let kRbp := backendFuncKey flagsRbp {} f0
  let kPacked := backendFuncKey flagsPacked {} f0
  let kGate := backendFuncKey flagsGate {} f0
  let kDeny := backendFuncKey flagsDeny {} f0
  let kTag := backendFuncKey flagsTag {} f0
  let kBlocks := backendFuncKey flagsBlocks {} f0
  let kFuel := backendFuncKey flagsFuel {} f0
  let kF1 := backendFuncKey flagsBase {} f1
  let kSel := xvSelectKey flagsBase f0
  let kLir := lirLocalKey flagsBase p f0
  -- All 8 newly bound Lir.Opt block/size/growth constants in PassParams (P1-2r)
  let extraPassParamVariants : List (String × PassParams) := [
    ("selfInlineMaxBlocks", { selfInlineMaxBlocks := Lir.Opt.selfInlineMaxBlocks + 1 }),
    ("maxLoopLeafCallerBlocks", { maxLoopLeafCallerBlocks := Lir.Opt.maxLoopLeafCallerBlocks + 1 }),
    ("tagUnswitchMaxLoopBlocks", { tagUnswitchMaxLoopBlocks := Lir.Opt.TagUnswitch.maxLoopBlocks + 1 }),
    ("tagUnswitchMaxRegionBlocks", { tagUnswitchMaxRegionBlocks := Lir.Opt.TagUnswitch.maxRegionBlocks + 1 }),
    ("tagUnswitchMaxEntryBlocks", { tagUnswitchMaxEntryBlocks := Lir.Opt.TagUnswitch.maxEntryBlocks + 1 }),
    ("tagUnswitchMaxRegionTotal", { tagUnswitchMaxRegionTotal := Lir.Opt.TagUnswitch.maxRegionTotal + 1 }),
    ("tagUnswitchMaxGuards", { tagUnswitchMaxGuards := Lir.Opt.TagUnswitch.maxGuards + 1 }),
    ("tagUnswitchMaxGrowth", { tagUnswitchMaxGrowth := Lir.Opt.TagUnswitch.maxGrowth + 1 })
  ]
  for (lbl, pp) in extraPassParamVariants do
    let kVar := backendFuncKey { flagsBase with passParams := pp } {} f0
    need (kBase != kVar) s!"PassParams.{lbl} key collision (P1-2r)"
  need (kBase != kModern) "ISA base vs modern key collision"
  need (kBase != kAvx) "ISA base vs avx512 key collision"
  need (kModern != kAvx) "ISA modern vs avx512 key collision"
  need (kBase != kRbp) "allowRbp key collision"
  need (kBase != kPacked) "packedExports key collision"
  need (kBase != kGate) "copyGateHash key collision (P1-2)"
  need (kBase != kDeny) "denyHash key collision (P1-2)"
  need (kBase != kTag) "compilerTag key collision (P1-2)"
  need (kBase != kBlocks) "maxLocalOptBlocks key collision (P1-2)"
  need (kBase != kFuel) "mergeJumpFuel key collision (P1-2)"
  need (kBase != kF1) "distinct Lir.Func key collision"
  need (kBase != kSel) "domain separation backendFunc vs xvSelect failed"
  need (kBase != kLir) "domain separation backendFunc vs lirLocal failed"

  -- Unkeyed and keyed HMAC-B2M16 envelope wrap/unwrap & single-bit flip rejection across every field
  let payload := encodeLirFunc f0
  let macKeyA := "secret-cache-key-aaaaaaaaaaaaaaaa".toUTF8
  let macKeyB := "secret-cache-key-bbbbbbbbbbbbbbbb".toUTF8
  let wrappedUnkeyed := wrapEntry .backendFunc kBase payload
  let wrappedKeyed := wrapEntryKeyed (some macKeyA) .backendFunc kBase payload
  need (unwrapEntry .backendFunc kBase wrappedUnkeyed == some payload) "unkeyed envelope round-trip failed"
  need (unwrapEntryKeyed (some macKeyA) .backendFunc kBase wrappedKeyed == some payload)
    "keyed HMAC-B2M16 envelope round-trip failed"
  need (unwrapEntryKeyed (some macKeyA) .backendFunc kBase wrappedUnkeyed == none)
    "keyed unwrap accepted unkeyed forgery (P1-1)"
  need (unwrapEntryKeyed (some macKeyB) .backendFunc kBase wrappedKeyed == none)
    "wrong HMAC key accepted (P1-1)"
  need (unwrapEntry .backendFunc kBase wrappedKeyed == none)
    "unkeyed unwrap accepted keyed entry"
  need (unwrapEntryKeyed (some macKeyA) .xvSelect kBase wrappedKeyed == none)
    "wrong ArtifactKind accepted"
  need (unwrapEntryKeyed (some macKeyA) .backendFunc kModern wrappedKeyed == none)
    "wrong CacheKey accepted"
  need (unwrapEntryKeyed (some macKeyA) .backendFunc kBase
      (wrappedKeyed.extract 0 (wrappedKeyed.size - 1)) == none)
    "truncated envelope accepted"
  need (unwrapEntryKeyed (some macKeyA) .backendFunc kBase (wrappedKeyed.push 0x00) == none)
    "trailing byte envelope accepted"
  -- Flip 1 bit in magic (0), schemaVersion (9), kind (12), authMode (13), key (40),
  -- payloadLen (80), HMAC tag (100), and payload body (last byte)
  for pos in [0, 9, 12, 13, 40, 80, 100, wrappedKeyed.size - 1] do
    let bad := wrappedKeyed.set! pos (wrappedKeyed[pos]! ^^^ 0x01)
    need (unwrapEntryKeyed (some macKeyA) .backendFunc kBase bad == none)
      s!"1-bit flip at byte {pos} was NOT rejected by unwrapEntryKeyed"
  IO.println "  [ok] HMAC-B2M16 envelope round-trip, downgrade/wrong-key/8-field 1-bit flips rejected, P1-2 keys separated"

private def testStage1AnfDeltaCache : IO Unit := do
  IO.println "=== [2/9] Stage-1 Front-End / ANF Per-Constant Delta Cache (200 globals) ==="
  let n := 200
  let lam0 := mkLamClosure n none
  let lamEdit := mkLamClosure n (some 100) 99
  let srcEmpty : Src.Program := default
  let flags : CompileFlags := { isa := some .base, opt := true }
  let ref0 ← IO.ofExcept (Anf.convert lam0)
  let refEdit ← IO.ofExcept (Anf.convert lamEdit)

  let encAnf (p : Anf.Program) : List (Anf.GlobalId × ByteArray) :=
    p.globalList.map fun (g, d) => (g, encodeAnfGDef d)
  IO.FS.withTempDir fun tmpDir => do
    let cfg : CacheConfig := { dir := tmpDir / "anf-cache" }
    -- Cold populate
    let (anfCold, stCold) ← IO.ofExcept (← anfConvertCached (some cfg) flags 4 srcEmpty lam0)
    need (encAnf anfCold == encAnf ref0) "ANF cold cached != Anf.convert"
    need (stCold.hits == 0 && stCold.misses == n)
      s!"ANF cold expected 0 hits / {n} misses, got {stCold.hits}/{stCold.misses}"
    -- Warm 100%-hit rebuild
    let (anfWarm, stWarm) ← IO.ofExcept (← anfConvertCached (some cfg) flags 4 srcEmpty lam0)
    need (encAnf anfWarm == encAnf ref0) "ANF warm cached != Anf.convert"
    need (stWarm.hits == n && stWarm.misses == 0)
      s!"ANF warm expected {n} hits / 0 misses, got {stWarm.hits}/{stWarm.misses}"
    -- 1-constant edit (global 100)
    let (anfEd, stEd) ← IO.ofExcept (← anfConvertCached (some cfg) flags 4 srcEmpty lamEdit)
    need (encAnf anfEd == encAnf refEdit) "ANF 1-edit cached != Anf.convert(edited)"
    need (stEd.hits == n - 1 && stEd.misses == 1)
      s!"ANF 1-edit expected {n - 1} hits / 1 miss, got {stEd.hits}/{stEd.misses}"
    need (stEd.hitRateTenths ≥ 950) s!"ANF 1-edit hit rate below 95%: {stEd.hitRateStr}"
    IO.println s!"  [ok] Stage-1 ANF delta cache: cold={stCold.hits}/{stCold.total} ({stCold.wallMs} ms), \
      warm={stWarm.hits}/{stWarm.total} ({stWarm.hitRateStr}, {stWarm.wallMs} ms), \
      1-edit={stEd.hits}/{stEd.total} ({stEd.hitRateStr}, {stEd.wallMs} ms), bit-exact=true"

/-! ## 4. Adversarial Security Gates (`P1-1`, `P1-2`, `P1-3`, `P2-3`, `P2-4`, `P2-5`) -/

private def testAdversarialP1_1_CacheHitValidation : IO Unit := do
  IO.println "=== [3/9] Adversarial P1-1 Gate: Unkeyed Forgery & Insider HMAC-Signed Poison Injection ==="
  let p := mkClosureProgram 6 4
  need p.wellFormed s!"small adversarial closure not well-formed: {p.check}"
  let bcfg := mkBenchCfg (some .base) false
  let refArt ← (Backend.compileOpt p bcfg).mapError toString |> IO.ofExcept

  IO.FS.withTempDir fun tmpDir => do
    let cacheDir := tmpDir / "p1_1-cache"
    let cacheCfg : CacheConfig := { dir := cacheDir }
    let (artPop, _) ← (← compileLirCached (some cacheCfg) p bcfg true 2).mapError toString |> IO.ofExcept
    need (artPop.object == refArt.object) "initial populate mismatch"

    let macKey ← IO.FS.readBinFile (cacheKeyPath cacheDir)
    need (macKey.size == 32) s!"expected 32-byte .ixcc-cache.key, got {macKey.size}"

    let flags : CompileFlags :=
      { isa := bcfg.isa
        opt := true
        allowRbp := bcfg.env.allowRbp
        packedExports := false
        natCells := true
        relaxShort := bcfg.layoutOpts.relaxShort
        alignLoops := bcfg.layoutOpts.alignLoops
        externsEnabled := false }
    let optP := Lir.Opt.run p
    let fOpt := optP.funcs[0]!
    let beKey := backendFuncKey flags bcfg.env fOpt
    let bePath := entryPath cacheDir .backendFunc beKey
    let origRaw ← IO.FS.readBinFile bePath
    let some origPayload := unwrapEntryKeyed (some macKey) .backendFunc beKey origRaw
      | throw (IO.userError "failed to unwrap honest backendFunc entry")
    let some origArt := decodeBackendFunc origPayload
      | throw (IO.userError "failed to decode honest backendFunc artifact")

    -- (a) Unkeyed `wrapEntry` forgery (no HMAC key) must be rejected & recomputed!
    IO.FS.writeBinFile bePath (wrapEntry .backendFunc beKey origPayload)
    let (aUnkeyed, stUnkeyed) ← (← compileLirCached (some cacheCfg) p bcfg true 2).mapError toString |> IO.ofExcept
    need (aUnkeyed.object == refArt.object) "unkeyed forgery corrupted output .o"
    need (stUnkeyed.backendCombined.corrupt ≥ 1)
      s!"unkeyed forgery was NOT rejected as corrupt (stats={repr stUnkeyed.backendCombined})"

    -- (b1) Insider HMAC-signed poisoned Alloc.Output (empty blocks) → rejected by Xv.Validate.func!
    let badAllocArt : BackendFuncArtifact :=
      { origArt with alloc := { origArt.alloc with blocks := [] } }
    IO.FS.writeBinFile bePath
      (wrapEntryKeyed (some macKey) .backendFunc beKey (encodeBackendFunc badAllocArt))
    let (aBadAlloc, stBadAlloc) ← (← compileLirCached (some cacheCfg) p bcfg true 2).mapError toString |> IO.ofExcept
    need (aBadAlloc.object == refArt.object) "poisoned Alloc.Output corrupted output .o"
    need (stBadAlloc.backendCombined.corrupt ≥ 1)
      s!"poisoned Alloc.Output was NOT rejected by Validate.func (stats={repr stBadAlloc.backendCombined})"

    -- (b2) Insider HMAC-signed poisoned FrameLayout (inflated frame.size) → rejected by FrameLayout.check!
    let badFrameArt : BackendFuncArtifact :=
      { origArt with frame := { origArt.frame with size := origArt.frame.size + 64 } }
    IO.FS.writeBinFile bePath
      (wrapEntryKeyed (some macKey) .backendFunc beKey (encodeBackendFunc badFrameArt))
    let (aBadFrame, stBadFrame) ← (← compileLirCached (some cacheCfg) p bcfg true 2).mapError toString |> IO.ofExcept
    need (aBadFrame.object == refArt.object) "poisoned FrameLayout corrupted output .o"
    need (stBadFrame.backendCombined.corrupt ≥ 1)
      s!"poisoned FrameLayout was NOT rejected by FrameLayout.check (stats={repr stBadFrame.backendCombined})"

    -- (b3) Insider HMAC-signed poisoned Xv.Func (mismatched result count) → rejected by checkXvFuncWf!
    let badXvArt : BackendFuncArtifact :=
      { origArt with xvFunc := { origArt.xvFunc with results := origArt.xvFunc.results + 1 } }
    IO.FS.writeBinFile bePath
      (wrapEntryKeyed (some macKey) .backendFunc beKey (encodeBackendFunc badXvArt))
    let (aBadXv, stBadXv) ← (← compileLirCached (some cacheCfg) p bcfg true 2).mapError toString |> IO.ofExcept
    need (aBadXv.object == refArt.object) "poisoned Xv.Func corrupted output .o"
    need (stBadXv.backendCombined.corrupt ≥ 1)
      s!"poisoned Xv.Func was NOT rejected by checkXvFuncWf (stats={repr stBadXv.backendCombined})"

    -- (c) Insider HMAC-signed semantically wrong Lir.Func (`ret 42`) → rejected by checkFuncWithPlan!
    let fOrig := p.funcs[0]!
    let lirKey := lirLocalKey flags p fOrig
    let lirPath := entryPath cacheDir .lirLocal lirKey
    let evilLirFunc : Lir.Func :=
      { fOrig with blocks := #[{ params := [], body := #[], term := .ret [.imm 42] }] }
    -- Attack c1: plan? = none
    let evilNoPlan : LirPlannedArtifact := { func := evilLirFunc, plan? := none }
    IO.FS.writeBinFile lirPath
      (wrapEntryKeyed (some macKey) .lirLocal lirKey (encodeLirPlanned evilNoPlan))
    let (aEvil1, stEvil1) ← (← compileLirCached (some cacheCfg) p bcfg true 2).mapError toString |> IO.ofExcept
    need (aEvil1.object == refArt.object) "evil Lir.Func (no plan) corrupted output .o"
    need (stEvil1.lirOpt.corrupt ≥ 1)
      s!"evil Lir.Func (no plan) was NOT rejected by validLirPlannedHit (stats={repr stEvil1.lirOpt})"
    -- Attack c2: bogus PlanCode
    let evilBogusPlan : LirPlannedArtifact :=
      { func := evilLirFunc, plan? := some { blocks := #[], extra := [] } }
    IO.FS.writeBinFile lirPath
      (wrapEntryKeyed (some macKey) .lirLocal lirKey (encodeLirPlanned evilBogusPlan))
    let (aEvil2, stEvil2) ← (← compileLirCached (some cacheCfg) p bcfg true 2).mapError toString |> IO.ofExcept
    need (aEvil2.object == refArt.object) "evil Lir.Func (bogus plan) corrupted output .o"
    need (stEvil2.lirOpt.corrupt ≥ 1)
      s!"evil Lir.Func (bogus plan) was NOT rejected by checkFuncWithPlan (stats={repr stEvil2.lirOpt})"

    -- (d) Insider HMAC-signed ill-scoped Anf.GDef → rejected by Anf.Exp.ws!
    let lam := mkLamClosure 10 none
    let anfRef ← IO.ofExcept (Anf.convert lam)
    let anfCacheDir := tmpDir / "p1_1-anf"
    let anfCfg : CacheConfig := { dir := anfCacheDir }
    let (_, _) ← IO.ofExcept (← anfConvertCached (some anfCfg) flags 2 default lam)
    let anfMacKey ← IO.FS.readBinFile (cacheKeyPath anfCacheDir)
    let some gl5 := lam.global? 5 | throw (IO.userError "missing global 5")
    let anfKey5 := anfConstKey flags default (Anf.Convert.arities lam) gl5
    let anfPath5 := entryPath anfCacheDir .anfConst anfKey5
    let evilAnf : Anf.GDef :=
      { key := gl5.key, ps := [.many], result := gl5.result, body := .ret (.var 99) }
    IO.FS.writeBinFile anfPath5
      (wrapEntryKeyed (some anfMacKey) .anfConst anfKey5 (encodeAnfGDef evilAnf))
    let (anfRecovered, stAnfRec) ← IO.ofExcept (← anfConvertCached (some anfCfg) flags 2 default lam)
    let encAnf (q : Anf.Program) := q.globalList.map fun (g, d) => (g, encodeAnfGDef d)
    need (encAnf anfRecovered == encAnf anfRef) "ill-scoped Anf.GDef corrupted Anf.Program"
    need (stAnfRec.corrupt ≥ 1)
      s!"ill-scoped Anf.GDef was NOT rejected by validAnfHit (stats={repr stAnfRec})"

    IO.println "  [ok] P1-1 closed: unkeyed forgery + 6/6 insider HMAC-signed poison attacks (Alloc/Frame/Xv/Lir×2/Anf) rejected & self-healed"

private def testAdversarialP1_2_KeyCompleteness : IO Unit := do
  IO.println "=== [4/9] Adversarial P1-2 Gate: Compiler Upgrade & Pass-Config Cache Key Isolation ==="
  let p := mkClosureProgram 6 4
  let bcfg := mkBenchCfg (some .base) false
  let refArt ← (Backend.compileOpt p bcfg).mapError toString |> IO.ofExcept

  IO.FS.withTempDir fun tmpDir => do
    let cacheCfg : CacheConfig := { dir := tmpDir / "p1_2-cache" }
    -- Populate cache with default config
    let (_, st0) ← (← compileLirCached (some cacheCfg) p bcfg true 2).mapError toString |> IO.ofExcept
    need (st0.totalHits == 0 && st0.totalWrites > 0) "expected initial writes"
    -- Verify warm hit on identical config
    let (_, stWarm) ← (← compileLirCached (some cacheCfg) p bcfg true 2).mapError toString |> IO.ofExcept
    need (stWarm.totalHits > 0 && stWarm.totalMisses == 0) "expected 100% warm hit"

    -- Simulated compiler upgrade (`compilerTag` change): MUST get 0 stale hits!
    let (aUpg, stUpg) ←
      (← compileLirCached (some cacheCfg) p bcfg true 2 .leaf true false .leaf
        { compilerTag := "ixcc-0.8-simulated-upgrade" }).mapError toString |> IO.ofExcept
    need (aUpg.object == refArt.object) "upgraded compilerTag output mismatch"
    need (stUpg.totalHits == 0) s!"stale cache hits served across compilerTag upgrade: {stUpg.totalHits}"

    -- Pass fuel/cap change (`maxLocalOptBlocks`): MUST get 0 stale hits!
    let (aBlk, stBlk) ←
      (← compileLirCached (some cacheCfg) p bcfg true 2 .leaf true false .leaf
        { maxLocalOptBlocks := Lir.Opt.maxLocalOptBlocks - 1 }).mapError toString |> IO.ofExcept
    need (aBlk.object == refArt.object) "maxLocalOptBlocks output mismatch"
    need (stBlk.totalHits == 0) s!"stale cache hits served across maxLocalOptBlocks change: {stBlk.totalHits}"

    -- All 8 newly added Lir.Opt block/size/growth constants: MUST get 0 stale hits (P1-2r)!
    let p1_2rVariants : List (String × PassParams) := [
      ("selfInlineMaxBlocks", { selfInlineMaxBlocks := Lir.Opt.selfInlineMaxBlocks + 1 }),
      ("maxLoopLeafCallerBlocks", { maxLoopLeafCallerBlocks := Lir.Opt.maxLoopLeafCallerBlocks + 1 }),
      ("tagUnswitchMaxLoopBlocks", { tagUnswitchMaxLoopBlocks := Lir.Opt.TagUnswitch.maxLoopBlocks + 1 }),
      ("tagUnswitchMaxRegionBlocks", { tagUnswitchMaxRegionBlocks := Lir.Opt.TagUnswitch.maxRegionBlocks + 1 }),
      ("tagUnswitchMaxEntryBlocks", { tagUnswitchMaxEntryBlocks := Lir.Opt.TagUnswitch.maxEntryBlocks + 1 }),
      ("tagUnswitchMaxRegionTotal", { tagUnswitchMaxRegionTotal := Lir.Opt.TagUnswitch.maxRegionTotal + 1 }),
      ("tagUnswitchMaxGuards", { tagUnswitchMaxGuards := Lir.Opt.TagUnswitch.maxGuards + 1 }),
      ("tagUnswitchMaxGrowth", { tagUnswitchMaxGrowth := Lir.Opt.TagUnswitch.maxGrowth + 1 })
    ]
    for (lbl, pp) in p1_2rVariants do
      let (aVar, stVar) ←
        (← compileLirCached (some cacheCfg) p bcfg true 2 .leaf true false .leaf pp).mapError toString |> IO.ofExcept
      need (aVar.object == refArt.object) s!"PassParams.{lbl} output mismatch"
      need (stVar.totalHits == 0) s!"stale cache hits served across PassParams.{lbl} change: {stVar.totalHits}"

    -- `copyGate` change: MUST get 0 stale hits!
    let gate1 : Own.Plain.CopyGate.Gate :=
      Src.NatMap.leaf.insert 0 { alloc := .noAlloc, inPlace := true }
    let (aGate, stGate) ←
      (← compileLirCached (some cacheCfg) p bcfg true 2 .leaf true false gate1 {}).mapError toString |> IO.ofExcept
    need (aGate.object == refArt.object) "copyGate output mismatch"
    need (stGate.totalHits == 0) s!"stale cache hits served across copyGate change: {stGate.totalHits}"

    -- `deny` change: MUST get 0 stale hits!
    let deny1 : Lir.Opt.CopyDeny :=
      Src.NatMap.leaf.insert 0 ((Src.NatMap.leaf : Src.NatSet).insert 1 ())
    let (_, stDeny) ←
      (← compileLirCached (some cacheCfg) p bcfg true 2 deny1).mapError toString |> IO.ofExcept
    need (stDeny.totalHits == 0) s!"stale cache hits served across deny change: {stDeny.totalHits}"

    IO.println "  [ok] P1-2 closed: 0 stale hits across compilerTag upgrade, maxLocalOptBlocks, copyGate, and CopyDeny changes"

private def testAdversarialP1_3_StoreAndDecoderHardening : IO Unit := do
  IO.println "=== [5/9] Adversarial P1-3/P2-3/P2-4/P2-5 Gate: Symlinks, Size Cap, 0x80 Bignum, Perms, .tmp Prune, Workers Cap ==="
  -- (a) Crafted 10,000-byte `0x80` LEB128 bignum bomb (must fail fast with 0 OOM!)
  let tBomb0 ← IO.monoMsNow
  let bomb : ByteArray := ByteArray.mk ((Array.replicate 10000 (0x80 : UInt8)).push 0x01)
  need ((Lir.Opt.TraceCodec.getNat bomb 0).isNone) "getNat accepted 10,000-byte 0x80 bomb"
  need ((Lir.Opt.TraceCodec.getNatBig bomb 0).isNone) "getNatBig accepted 10,000-byte 0x80 bomb"
  need ((Lir.Opt.TraceCodec.getNatF 10000 1 0 bomb 0).isNone) "getNatF accepted 10,000-byte 0x80 bomb"
  need ((decodeLirFunc bomb).isNone) "decodeLirFunc accepted 0x80 bomb"
  need ((decodeLirPlanned bomb).isNone) "decodeLirPlanned accepted 0x80 bomb"
  need ((decodeBackendFunc bomb).isNone) "decodeBackendFunc accepted 0x80 bomb"
  need ((decodeAnfGDef bomb).isNone) "decodeAnfGDef accepted 0x80 bomb"
  let dtBomb := (← IO.monoMsNow) - tBomb0
  need (dtBomb < 1000) s!"0x80 bignum bomb took too long ({dtBomb} ms)"

  IO.FS.withTempDir fun tmpDir => do
    let cacheDir := tmpDir / "p1_3-cache"
    let cfg ← prepareCache { dir := cacheDir }
    let key1 := backendFuncKey { isa := some .base } {} (mkLoopKernelFunc 0 2)
    let key2 := backendFuncKey { isa := some .modern } {} (mkLoopKernelFunc 1 2)
    let key3 := backendFuncKey { isa := some .avx512 } {} (mkLoopKernelFunc 2 2)
    let payload := ByteArray.mk (Array.replicate 512 (0x41 : UInt8))

    -- Normal write + permission verification (`0600` entry & key, `0700` shard dir)
    let okW ← writeEntry cfg .backendFunc key1 payload 0
    need okW "writeEntry failed on clean cache"
    let kp := cacheKeyPath cacheDir
    let p1 := entryPath cacheDir .backendFunc key1
    let s1 := shardDirOf cacheDir .backendFunc key1
    let statMode (path : FilePath) : IO String := do
      let out ← IO.Process.output { cmd := "stat", args := #["-c", "%a", path.toString] }
      need (out.exitCode == 0) s!"stat failed on {path}: {out.stderr}"
      return out.stdout.trimAscii.toString
    let kpMode ← statMode kp
    let p1Mode ← statMode p1
    let s1Mode ← statMode s1
    need (kpMode == "600") s!"expected .ixcc-cache.key mode 600, got {kpMode}"
    need (p1Mode == "600") s!"expected cache entry mode 600, got {p1Mode}"
    need (s1Mode == "700") s!"expected shard dir mode 700, got {s1Mode}"

    -- On-disk HMAC-signed 0x80 bomb → `.corrupt` instantaneously
    let okBomb ← writeEntry cfg .backendFunc key2 bomb 0
    need okBomb "writeEntry failed for bomb test"
    match ← readEntry cfg .backendFunc key2 decodeBackendFunc with
    | .corrupt => pure ()
    | other => throw (IO.userError s!"expected .corrupt on HMAC-signed 0x80 bomb, got {repr other}")

    -- (b) Oversized pre-read cap (`maxEntryBytes := 256` rejects 512+150 byte entry!)
    let smallCfg : CacheConfig := { cfg with maxEntryBytes := 256 }
    match ← readEntry smallCfg .backendFunc key1 (fun b => some b) with
    | .corrupt => pure ()
    | other => throw (IO.userError s!"expected .corrupt on oversized entry, got {repr other}")
    let okOver ← writeEntry smallCfg .backendFunc key3 payload 0
    need (!okOver) "writeEntry unexpectedly accepted payload exceeding maxEntryBytes"

    -- (c) Symlink cache entry pointing to `/dev/zero` → rejected cleanly with `.ioError` & no hang!
    let pSym := entryPath cacheDir .backendFunc key3
    let sSym := shardDirOf cacheDir .backendFunc key3
    IO.FS.createDirAll sSym
    let ln1 ← IO.Process.output { cmd := "ln", args := #["-s", "/dev/zero", pSym.toString] }
    need (ln1.exitCode == 0) s!"ln -s /dev/zero failed: {ln1.stderr}"
    match ← readEntry cfg .backendFunc key3 (fun b => some b) with
    | .ioError _ => pure ()
    | other => throw (IO.userError s!"expected .ioError on /dev/zero symlink entry, got {repr other}")
    let okSymW ← writeEntry cfg .backendFunc key3 payload 0
    need (!okSymW) "writeEntry unexpectedly overwrote a symlink entry"

    -- (d) Symlink shard directory → rejected cleanly on read & write!
    let decoyDir := tmpDir / "decoy-shard"
    IO.FS.createDirAll decoyDir
    let key4 := xvSelectKey { isa := some .base } (mkLoopKernelFunc 3 2)
    let shard4 := shardDirOf cacheDir .xvSelect key4
    if let some parent4 := shard4.parent then
      IO.FS.createDirAll parent4
    let ln2 ← IO.Process.output { cmd := "ln", args := #["-s", decoyDir.toString, shard4.toString] }
    need (ln2.exitCode == 0) s!"ln -s shard failed: {ln2.stderr}"
    match ← readEntry cfg .xvSelect key4 (fun b => some b) with
    | .ioError _ => pure ()
    | other => throw (IO.userError s!"expected .ioError on symlink shard dir, got {repr other}")
    let okShardSymW ← writeEntry cfg .xvSelect key4 payload 0
    need (!okShardSymW) "writeEntry unexpectedly wrote through symlink shard dir"

    -- (e) Unreadable `chmod 000` entry → `.ioError` (distinct from `.miss`, P2-4)!
    let ch0 ← IO.Process.output { cmd := "chmod", args := #["000", p1.toString] }
    need (ch0.exitCode == 0) "chmod 000 failed"
    try
      match ← readEntry cfg .backendFunc key1 (fun b => some b) with
      | .ioError _ => pure ()
      | other => throw (IO.userError s!"expected .ioError on chmod 000 entry, got {repr other}")
    finally
      let _ ← IO.Process.output { cmd := "chmod", args := #["600", p1.toString] }

    -- (e2) P2-1: Pre-existing `.ixcc-cache.key` mode, hard-link, and symlink verification → `.ioError`!
    let freshCfg : CacheConfig := { dir := cacheDir }
    -- chmod 644 on .ixcc-cache.key must be refused with `.ioError` on read and `false` on write
    let chKey644 ← IO.Process.output { cmd := "chmod", args := #["644", kp.toString] }
    need (chKey644.exitCode == 0) "chmod 644 .ixcc-cache.key failed"
    try
      match ← readEntry freshCfg .backendFunc key1 (fun b => some b) with
      | .ioError _ => pure ()
      | other => throw (IO.userError s!"P2-1: expected .ioError on 0644 .ixcc-cache.key, got {repr other}")
      let okW644 ← writeEntry freshCfg .backendFunc key2 payload 0
      need (!okW644) "P2-1: writeEntry unexpectedly succeeded with 0644 .ixcc-cache.key"
    finally
      let _ ← IO.Process.output { cmd := "chmod", args := #["600", kp.toString] }

    -- chmod 000 on .ixcc-cache.key must be refused with `.ioError` (not `.corrupt`)
    let chKey000 ← IO.Process.output { cmd := "chmod", args := #["000", kp.toString] }
    need (chKey000.exitCode == 0) "chmod 000 .ixcc-cache.key failed"
    try
      match ← readEntry freshCfg .backendFunc key1 (fun b => some b) with
      | .ioError _ => pure ()
      | other => throw (IO.userError s!"P2-1: expected .ioError on 0000 .ixcc-cache.key, got {repr other}")
    finally
      let _ ← IO.Process.output { cmd := "chmod", args := #["600", kp.toString] }

    -- Hard-linked .ixcc-cache.key (nlink=2) must be refused with `.ioError`
    let hardLinkPath := tmpDir / "key-hardlink"
    let lnH ← IO.Process.output { cmd := "ln", args := #[kp.toString, hardLinkPath.toString] }
    need (lnH.exitCode == 0) s!"ln hardlink failed: {lnH.stderr}"
    try
      match ← readEntry freshCfg .backendFunc key1 (fun b => some b) with
      | .ioError _ => pure ()
      | other => throw (IO.userError s!"P2-1: expected .ioError on hard-linked .ixcc-cache.key, got {repr other}")
    finally
      let _ ← (IO.FS.removeFile hardLinkPath).toBaseIO

    -- Symlink .ixcc-cache.key must be refused with `.ioError` (not `.corrupt`)
    let symKeyCacheDir := tmpDir / "p2_1-symkey-cache"
    let symCfg0 ← prepareCache { dir := symKeyCacheDir }
    let okSymSeed ← writeEntry symCfg0 .backendFunc key1 payload 0
    need okSymSeed "seed write for symlink key test failed"
    let realKeyFile := tmpDir / "real-key-target"
    IO.FS.rename (cacheKeyPath symKeyCacheDir) realKeyFile
    let lnSymK ← IO.Process.output
      { cmd := "ln", args := #["-s", realKeyFile.toString, (cacheKeyPath symKeyCacheDir).toString] }
    need (lnSymK.exitCode == 0) s!"ln -s .ixcc-cache.key failed: {lnSymK.stderr}"
    let freshSymCfg : CacheConfig := { dir := symKeyCacheDir }
    match ← readEntry freshSymCfg .backendFunc key1 (fun b => some b) with
    | .ioError _ => pure ()
    | other => throw (IO.userError s!"P2-1: expected .ioError on symlink .ixcc-cache.key, got {repr other}")
    let okWSymK ← writeEntry freshSymCfg .backendFunc key2 payload 0
    need (!okWSymK) "P2-1: writeEntry unexpectedly succeeded with symlink .ixcc-cache.key"

    -- (f) Stale `.tmp.*` pruning (`P2-5`)
    let tmpRoot := cacheDir / ".ixcc-cache.key.tmp.99.99.deadbeef"
    let tmpShard := s1 / ".deadbeef.tmp.99.99.0.cafebabe"
    IO.FS.writeBinFile tmpRoot "stale".toUTF8
    IO.FS.writeBinFile tmpShard "stale".toUTF8
    let pruned ← pruneStaleTempFiles cacheDir 0 64
    need (pruned ≥ 2) s!"expected ≥ 2 stale .tmp files pruned, got {pruned}"
    need (!(← tmpRoot.pathExists) && !(← tmpShard.pathExists)) "stale .tmp files survived prune"
    need (← p1.pathExists) "prune deleted real .ixcc entry!"
    need (← kp.pathExists) "prune deleted .ixcc-cache.key!"

    -- (g) `maxWorkers` thread-count cap (`P2-3`): huge worker count succeeds cleanly
    let (wRes, wSt) ← parMapIdxIO 100000 (fun _ => 1) 16 fun _ i => pure (i * 3, { hits := 1 })
    need (wRes.size == 16 && wRes[15]! == 45 && wSt.hits == 16)
      "parMapIdxIO with workers=100000 failed"

    IO.println s!"  [ok] P1-3/P2-3/P2-4/P2-5 closed: 0x80 bomb ({dtBomb}ms), /dev/zero & shard symlinks refused, \
      size cap enforced, perms 600/600/700, chmod 000→ioError, {pruned} stale .tmp pruned, workers=100000 capped"

/-! ## 5. Live E2E Multi-Hundred-Function Closure Gates (1,000 Functions) -/

private def testMultiFuncDeterminismAndSpeedup : IO Unit := do
  let nFuncs := 1000
  let rounds := 10
  let workers := 8
  IO.println s!"=== [6/9] E2E {nFuncs}-Function Reachable Closure: Cold vs Warm vs 1-Function Edit (workers={workers}) ==="
  let p := mkClosureProgram nFuncs rounds
  need p.wellFormed s!"initial {nFuncs}-function closure not well-formed: {p.check}"
  let bcfg := mkBenchCfg (some .base) false

  IO.FS.withTempDir fun tmpDir => do
    let cacheCfg : CacheConfig := { dir := tmpDir / "cache" }

    -- Reference uncached `Backend.compileOpt`
    let refArt ← (Backend.compileOpt p bcfg).mapError toString |> IO.ofExcept
    let (pRef, shaRef) ← sha256OfBytes tmpDir "ref.o" refArt.object

    -- Gate 1a: Cold `--no-cache`
    let (artNoCache, stNoCache) ← (← compileLirCached none p bcfg true workers).mapError toString |> IO.ofExcept
    let (pNoCache, shaNoCache) ← sha256OfBytes tmpDir "cold_nocache.o" artNoCache.object
    assertFilesEqual pRef pNoCache "cold --no-cache vs Backend.compileOpt"
    need (shaNoCache == shaRef) "cold --no-cache SHA-256 mismatch"

    -- Gate 1b: Cold `--cache-dir` (populate)
    let (artColdCache, stColdCache) ← (← compileLirCached (some cacheCfg) p bcfg true workers).mapError toString |> IO.ofExcept
    let (pColdCache, shaColdCache) ← sha256OfBytes tmpDir "cold_cache.o" artColdCache.object
    assertFilesEqual pRef pColdCache "cold --cache-dir vs reference"
    need (shaColdCache == shaRef) "cold --cache-dir SHA-256 mismatch"
    -- Alpha-normalization (`AlphaFunMap`) deduplicates structurally identical dispatchers
    -- within a cold build too (`groups = 32` identical dispatchers), so all unique leaf
    -- kernels must miss & write (`totalWrites ≥ nFuncs`, `backendCombined.misses ≥ nFuncs - 32`).
    need (stColdCache.totalWrites ≥ nFuncs && stColdCache.backendCombined.misses ≥ nFuncs - 32)
      s!"cold --cache-dir expected ≥{nFuncs} writes and ≥{nFuncs - 32} backend misses, got hits={stColdCache.totalHits} writes={stColdCache.totalWrites} beMisses={stColdCache.backendCombined.misses}"

    -- Gate 1c: Warm 100%-hit `--cache-dir`
    let (artWarm, stWarm) ← (← compileLirCached (some cacheCfg) p bcfg true workers).mapError toString |> IO.ofExcept
    let (pWarm, shaWarm) ← sha256OfBytes tmpDir "warm_100.o" artWarm.object
    assertFilesEqual pRef pWarm "warm 100%-hit vs reference"
    need (shaWarm == shaRef) "warm 100%-hit SHA-256 mismatch"
    need (stWarm.totalHits > 0 && stWarm.totalMisses == 0)
      s!"warm 100%-hit expected 0 misses, got hits={stWarm.totalHits} misses={stWarm.totalMisses}"

    IO.println s!"  [ok] Gate 1 (Cold vs Warm 100%-hit, {nFuncs} fns, .o={artWarm.object.size}B, sha256={shaRef}):"
    IO.println s!"       cold --no-cache : total={stNoCache.totalMs} ms (lirOpt={stNoCache.lirOpt.wallMs} ms, backend={stNoCache.backendCombined.wallMs} ms, lay+fin={stNoCache.layFinishMs} ms)"
    IO.println s!"       cold --cache-dir: total={stColdCache.totalMs} ms (writes={stColdCache.totalWrites})"
    IO.println s!"       warm 100%-hit   : total={stWarm.totalMs} ms (lirOpt={stWarm.lirOpt.wallMs} ms, backend={stWarm.backendCombined.wallMs} ms, lay+fin={stWarm.layFinishMs} ms, hits={stWarm.totalHits}, misses={stWarm.totalMisses}, rate={stWarm.allStages.hitRateStr}, speedup={fmtRatio stNoCache.totalMs stWarm.totalMs})"

    -- Gate 2: 1-function body edit in the 1,000-function closure (edit leaf kernel #500)
    let editIdx := 500
    let pEdited : Lir.Program :=
      { p with funcs := p.funcs.set! editIdx (mkLoopKernelFunc editIdx rounds 5 none false) }
    need pEdited.wellFormed s!"edited closure not well-formed: {pEdited.check}"

    let (artEditCold, stEditCold) ← (← compileLirCached none pEdited bcfg true workers).mapError toString |> IO.ofExcept
    let (pEditCold, shaEditCold) ← sha256OfBytes tmpDir "edit_cold.o" artEditCold.object
    need (shaEditCold != shaRef) "edited function did not change output .o bytes"

    let (artEditWarm, stEditWarm) ← (← compileLirCached (some cacheCfg) pEdited bcfg true workers).mapError toString |> IO.ofExcept
    let (pEditWarm, shaEditWarm) ← sha256OfBytes tmpDir "edit_warm.o" artEditWarm.object
    assertFilesEqual pEditCold pEditWarm "warm 1-function edit vs cold rebuild of edited closure"
    need (shaEditWarm == shaEditCold) "warm 1-function edit SHA-256 mismatch"
    need (stEditWarm.allStages.hitRateTenths ≥ 950)
      s!"1-function edit hit rate below 95%: {stEditWarm.allStages.hitRateStr}"
    need (stEditWarm.backendCombined.hits == nFuncs - 1 && stEditWarm.backendCombined.misses == 1)
      s!"expected {nFuncs - 1} backend hits / 1 miss, got {stEditWarm.backendCombined.hits}/{stEditWarm.backendCombined.misses}"
    need (stEditWarm.totalMs < stEditCold.totalMs)
      s!"expected warm 1-edit ({stEditWarm.totalMs} ms) faster than cold ({stEditCold.totalMs} ms)"

    IO.println s!"  [ok] Gate 2 (1-Function Edit @ fn#{editIdx}/{nFuncs}, .o={artEditWarm.object.size}B, sha256={shaEditCold}):"
    IO.println s!"       cold edited     : total={stEditCold.totalMs} ms (lirOpt={stEditCold.lirOpt.wallMs} ms, backend={stEditCold.backendCombined.wallMs} ms, lay+fin={stEditCold.layFinishMs} ms)"
    IO.println s!"       warm 1-edit     : total={stEditWarm.totalMs} ms (lirOpt={stEditWarm.lirOpt.wallMs} ms, backend={stEditWarm.backendCombined.wallMs} ms, lay+fin={stEditWarm.layFinishMs} ms)"
    IO.println s!"       hit-rate        : {stEditWarm.allStages.hitRateStr} (hits={stEditWarm.totalHits}, misses={stEditWarm.totalMisses}, backend={stEditWarm.backendCombined.hits}/{stEditWarm.backendCombined.total}), speedup={fmtRatio stEditCold.totalMs stEditWarm.totalMs}"

    -- Gate 3: Corrupted cache entries (1-bit flip on disk in both lir-local and backend-func)
    IO.println "=== [7/9] Gate 3: Corrupted Cache Entries (1-Bit Flip on Disk) ==="
    let lirFiles ← collectCacheFiles (cacheCfg.dir / "v2" / "lir-local")
    let beFiles ← collectCacheFiles (cacheCfg.dir / "v2" / "backend-func")
    need (!lirFiles.isEmpty && !beFiles.isEmpty) "expected populated v2 lir-local and backend-func cache shards"
    flipBitInFile lirFiles[0]! 1
    flipBitInFile beFiles[0]! 1
    let (artCorr, stCorr) ← (← compileLirCached (some cacheCfg) pEdited bcfg true workers).mapError toString |> IO.ofExcept
    let (pCorr, shaCorr) ← sha256OfBytes tmpDir "edit_corrupt_recover.o" artCorr.object
    assertFilesEqual pEditCold pCorr "corrupted cache recovery vs cold rebuild"
    need (shaCorr == shaEditCold) "corrupted cache recovery SHA-256 mismatch"
    need (stCorr.totalCorrupt ≥ 2)
      s!"expected at least 2 corrupt detections, got {stCorr.totalCorrupt}"
    -- Subsequent rebuild must be 100% clean (self-healed!)
    let (artHealed, stHealed) ← (← compileLirCached (some cacheCfg) pEdited bcfg true workers).mapError toString |> IO.ofExcept
    need (artHealed.object == artEditCold.object) "self-healed cache rebuild mismatch"
    need (stHealed.totalCorrupt == 0 && stHealed.totalMisses == 0)
      s!"expected 0 corrupt & 0 misses after self-heal, got corrupt={stHealed.totalCorrupt} misses={stHealed.totalMisses}"
    IO.println s!"  [ok] Gate 3 (1-bit corruption): detected corrupt={stCorr.totalCorrupt}, recomputed & self-healed, \
      sha256={shaCorr} (exact match)"

    -- Gate 4: Cross-ISA shared cache isolation (.base vs .modern in same --cache-dir)
    IO.println "=== [8/9] Gate 4: Cross-ISA & Callee-ABI Invalidation Isolation ==="
    let bcfgMod := mkBenchCfg (some .modern) false
    let (artModCold, _) ← (← compileLirCached none pEdited bcfgMod true workers).mapError toString |> IO.ofExcept
    let (pModCold, shaModCold) ← sha256OfBytes tmpDir "mod_cold.o" artModCold.object
    let (artModCached1, stMod1) ← (← compileLirCached (some cacheCfg) pEdited bcfgMod true workers).mapError toString |> IO.ofExcept
    let (pModC1, _) ← sha256OfBytes tmpDir "mod_cache1.o" artModCached1.object
    assertFilesEqual pModCold pModC1 "modern cold cached vs modern uncached"
    -- Zero cross-ISA hits on all distinct functions (allowing intra-build alpha-dedup across
    -- the 32 structurally identical level-1 dispatchers inside the modern build itself).
    need (stMod1.backendCombined.misses ≥ nFuncs - 32 && stMod1.totalWrites ≥ nFuncs)
      s!"expected 0 cross-ISA hits when switching ISA base → modern (≥{nFuncs - 32} backend misses), got hits={stMod1.totalHits} beMisses={stMod1.backendCombined.misses} writes={stMod1.totalWrites}"
    let (artModCached2, stMod2) ← (← compileLirCached (some cacheCfg) pEdited bcfgMod true workers).mapError toString |> IO.ofExcept
    need (artModCached2.object == artModCold.object && stMod2.totalMisses == 0)
      "modern warm hit mismatch"
    -- Re-verify base build still hits 100% cleanly from the same shared cache dir
    let (artBaseAgain, stBaseAgain) ← (← compileLirCached (some cacheCfg) pEdited bcfg true workers).mapError toString |> IO.ofExcept
    need (artBaseAgain.object == artEditCold.object && stBaseAgain.totalMisses == 0)
      "base build contaminated by modern build in shared cache dir"

    -- Callee ABI signature invalidation: add 1 parameter to callee #34 and update caller #33
    let abiCaller := 33
    let abiCallee := 34
    let pAbi : Lir.Program :=
      { pEdited with
        funcs := (pEdited.funcs.set! abiCallee (mkLoopKernelFunc abiCallee rounds 0 none true))
          |>.set! abiCaller (mkLoopKernelFunc abiCaller rounds 0 (some abiCallee) true) }
    need pAbi.wellFormed s!"ABI-edited program not well-formed: {pAbi.check}"
    let (artAbiCold, _) ← (← compileLirCached none pAbi bcfg true workers).mapError toString |> IO.ofExcept
    let (artAbiWarm, stAbiWarm) ← (← compileLirCached (some cacheCfg) pAbi bcfg true workers).mapError toString |> IO.ofExcept
    need (artAbiWarm.object == artAbiCold.object) "ABI-edited warm rebuild != cold rebuild"
    need (stAbiWarm.backendCombined.misses ≥ 2)
      s!"expected >= 2 misses for ABI edit (callee+caller), got {stAbiWarm.backendCombined.misses}"
    IO.println s!"  [ok] Gate 4: ISA base/modern shared cache 0 cross-contamination (modern sha256={shaModCold.take 16}...), \
      callee ABI change invalidated {stAbiWarm.backendCombined.misses} fns cleanly, bit-exact=true"

/-! ## 6. CLI Fail-Closed Refusal Gate (`verify-exe`, `check-cert`, `--cert`, `--stream`, `--stdin`) -/

private def testCliRefusals : IO Unit := do
  IO.println "=== [9/9] Gate 5: CLI Fail-Closed Cache Refusal on Verification, --stream & --stdin ==="
  let expectParseRefused (args : List String) (label : String) : IO Unit := do
    match IxCC.Cli.parse args with
    | .ok _ => throw (IO.userError s!"{label}: Cli.parse unexpectedly ACCEPTED {args}")
    | .error msg =>
        need ((msg.splitOn "cache").length > 1) s!"{label}: unexpected error message '{msg}'"

  expectParseRefused ["verify-exe", "foo.elf", "--cache-dir", "/tmp/c"] "verify-exe --cache-dir"
  expectParseRefused ["verify-exe", "foo.elf", "--no-cache"] "verify-exe --no-cache"
  expectParseRefused ["check-cert", "foo.ixe", "--cert", "a.cert", "--cache-dir", "/tmp/c"]
    "check-cert --cache-dir"
  expectParseRefused ["check-cert", "foo.ixe", "--cert", "a.cert", "--no-cache"]
    "check-cert --no-cache"
  expectParseRefused ["compile", "foo.ixe", "-o", "a.o", "--cert", "a.cert", "--cache-dir", "/tmp/c"]
    "compile --cert --cache-dir"
  expectParseRefused ["compile", "foo.ixe", "-o", "a.o", "--cert", "a.cert", "--no-cache"]
    "compile --cert --no-cache (P2-4)"
  expectParseRefused ["compile", "foo.ixe", "-o", "a.o", "--cache-dir", "/tmp/c", "--no-cache"]
    "compile --cache-dir --no-cache"
  expectParseRefused ["compile", "foo.ixe", "-o", "a.o", "--stream", "--replay-only", "--cache-dir", "/tmp/c"]
    "compile --stream --cache-dir (P2-1)"
  expectParseRefused ["compile", "foo.ixe", "--exe", "a.elf", "--stdin", "--cache-dir", "/tmp/c"]
    "compile --stdin --cache-dir (P2-1)"

  -- Positive CLI parse checks on `compile`
  match IxCC.Cli.parse ["compile", "foo.ixe", "-o", "a.o", "--cache-dir", "my-cache", "--stats"] with
  | .ok o =>
      need (o.cacheDir == some (FilePath.mk "my-cache") && !o.noCache && o.stats)
        "compile --cache-dir parse mismatch"
  | .error e => throw (IO.userError s!"compile --cache-dir failed to parse: {e}")

  match IxCC.Cli.parse ["compile", "foo.ixe", "-o", "a.o", "--no-cache"] with
  | .ok o =>
      need (o.cacheDir.isNone && o.noCache) "compile --no-cache parse mismatch"
  | .error e => throw (IO.userError s!"compile --no-cache failed to parse: {e}")

  -- Live subprocess refusal check if `.lake/build/bin/ixcc` exists in cwd
  let ixccBin : FilePath := ".lake/build/bin/ixcc"
  if ← ixccBin.pathExists then
    let out1 ← IO.Process.output
      { cmd := ixccBin.toString, args := #["verify-exe", "/dev/null", "--cache-dir", "/tmp/ixcc-bad-cache"] }
    need (out1.exitCode == 2)
      s!"subprocess `ixcc verify-exe --cache-dir` expected exit 2, got {out1.exitCode}"
    let out2 ← IO.Process.output
      { cmd := ixccBin.toString, args := #["verify-exe", "/dev/null", "--no-cache"] }
    need (out2.exitCode == 2)
      s!"subprocess `ixcc verify-exe --no-cache` expected exit 2, got {out2.exitCode}"
    IO.println "  [ok] Gate 5: Cli.parse (9/9 refusals, 2/2 accepts) + live `ixcc verify-exe` subprocess (exit=2) passed"
  else
    IO.println "  [ok] Gate 5: Cli.parse (9/9 refusals, 2/2 accepts) passed"

def runAll : IO Unit := do
  testEnvelopeAndKeys
  testStage1AnfDeltaCache
  testAdversarialP1_1_CacheHitValidation
  testAdversarialP1_2_KeyCompleteness
  testAdversarialP1_3_StoreAndDecoderHardening
  testMultiFuncDeterminismAndSpeedup
  testCliRefusals
  IO.println "ALL INCREMENTAL COMPILATION GATES PASSED!"

end IxCCTests.IncrementalTests

def main : IO Unit := IxCCTests.IncrementalTests.runAll
