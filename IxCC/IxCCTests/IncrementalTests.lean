import IxCC.Incremental.Driver
import IxCC.Cli
import IxCC.Backend

/-!
# Incremental Compilation & Caching Test Suite (`IxCCTests.IncrementalTests`)

End-to-end determinism, soundness, corruption-rejection, and speedup gates for
`IxCC.Incremental`:
1. Compile-time `#print axioms` fences verifying every theorem in `Codec`, `AnfCodec`,
   and `Key` uses strictly standard Lean axioms (`⊆ [propext, Classical.choice, Quot.sound]`).
2. Canonical codec & `B2M16` self-validating envelope integrity checks (1-bit flips across
   header/kind/key/length/digest/payload, truncation, trailing bytes, wrong kind/key).
3. Stage-1 Front-End / ANF delta cache (`anfConvertCached`): 200-global closure cold vs
   warm 100%-hit vs 1-constant edit (`99.5%` hit rate, bit-identical to `Anf.convert`).
4. Multi-hundred-function (500-function) loop-heavy SSA closure E2E gates:
   - Cold `--no-cache` vs cold `--cache-dir` vs warm 100%-hit → identical `.o` SHA-256 (`cmp=0`),
   - 1-function edit → identical `.o` SHA-256 to cold rebuild of edited closure, `> 95%` hit
     rate, and measured wall-time speedup (`cold ms` vs `warm-1-edit ms`),
   - Callee ABI change → automatic caller invalidation & identical `.o` SHA-256,
   - Corrupted cache entry (1-bit flip on disk) → rejected by `B2M16` check (`corrupt >= 2`),
     recomputed transparently, identical `.o` SHA-256,
   - Cross-ISA shared cache isolation (`.base` vs `.modern`),
   - `ixcc verify-exe --cache-dir ...` (and `check-cert`, `compile --cert`) → refused fail-closed!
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
  -- For each i < n - 1: block 2*i tests v0 == i; true -> call targets[i] (block 2*i+1), false -> next test (2*(i+1))
  -- Last target n-1 sits at block 2*(n-1)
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
  -- fn 0: root dispatcher to group dispatchers 1..groups
  let rootTargets := (List.range groups).toArray.map (· + 1)
  funcs := funcs.push (mkDispatchFunc 0 rootTargets true)
  -- fn 1..groups: group dispatchers to leaf slices
  for g in [:groups] do
    let lo := leafStart + g * perGroup
    let hi := min nFuncs (lo + perGroup)
    let tgts :=
      if lo < hi then
        ((List.range (hi - lo)).toArray.map (· + lo)).filter (· != leafStart + 1)
      else #[]
    funcs := funcs.push (mkDispatchFunc (g + 1) tgts false)
  -- fn leafStart..nFuncs-1: distinct loop kernels (with leafStart calling leafStart+1 for ABI test)
  for i in [leafStart:nFuncs] do
    let callee? := if i == leafStart && i + 1 < nFuncs then some (i + 1) else none
    funcs := funcs.push (mkLoopKernelFunc i rounds 0 callee? false)
  return { funcs, main := 0 }

private def mkBenchCfg (isa? : Option Xv.Select.IsaTarget := none) (allowRbp : Bool := false) :
    Backend.Config :=
  { provenance := .ixir2 (Ixon.Address.replicate 0x5A)
    isa := isa?
    env := { allowRbp } }

/-- Collect all `.ixcc` cache entry files under `dir` recursively. -/
private partial def collectCacheFiles (dir : FilePath) : IO (Array FilePath) := do
  let mut out : Array FilePath := #[]
  if !(← dir.isDir) then return out
  for entry in ← dir.readDir do
    let p := entry.path
    if ← p.isDir then
      out := out ++ (← collectCacheFiles p)
    else if p.extension == some "ixcc" then
      out := out.push p
  return out

private def flipBitInFile (p : FilePath) (offsetFromEnd : Nat := 1) : IO Unit := do
  let bs ← IO.FS.readBinFile p
  need (bs.size ≥ offsetFromEnd && offsetFromEnd > 0) s!"file too short to flip bit: {p}"
  let idx := bs.size - offsetFromEnd
  let flipped := bs.set! idx (bs[idx]! ^^^ 0x01)
  IO.FS.writeBinFile p flipped

/-! ## 3. Unit Tests: Envelope Integrity, Key Separation & Stage-1 ANF Delta Cache -/

private def testEnvelopeAndKeys : IO Unit := do
  IO.println "=== [1/6] Envelope B2M16 Integrity & Key Separation ==="
  let f0 := mkLoopKernelFunc 0 4
  let f1 := mkLoopKernelFunc 1 4
  let p := mkClosureProgram 4 4
  let flagsBase : CompileFlags := { isa := some .base, opt := true, allowRbp := false }
  let flagsModern : CompileFlags := { isa := some .modern, opt := true, allowRbp := false }
  let flagsAvx : CompileFlags := { isa := some .avx512, opt := true, allowRbp := false }
  let flagsRbp : CompileFlags := { isa := some .base, opt := true, allowRbp := true }
  let flagsPacked : CompileFlags := { isa := some .base, opt := true, packedExports := true }

  -- Round-trip encode/decode of Lir.Func
  need (decodeLirFunc (encodeLirFunc f0) == some f0) "Lir.Func codec round-trip failed"
  need (decodeLirFunc (encodeLirFunc f1) == some f1) "Lir.Func codec round-trip (f1) failed"

  -- Key separation checks across ISA, allowRbp, packedExports, domain, and function body
  let kBase := backendFuncKey flagsBase {} f0
  let kModern := backendFuncKey flagsModern {} f0
  let kAvx := backendFuncKey flagsAvx {} f0
  let kRbp := backendFuncKey flagsRbp {} f0
  let kPacked := backendFuncKey flagsPacked {} f0
  let kF1 := backendFuncKey flagsBase {} f1
  let kSel := xvSelectKey flagsBase f0
  let kLir := lirLocalKey flagsBase p f0
  need (kBase != kModern) "ISA base vs modern key collision"
  need (kBase != kAvx) "ISA base vs avx512 key collision"
  need (kModern != kAvx) "ISA modern vs avx512 key collision"
  need (kBase != kRbp) "allowRbp key collision"
  need (kBase != kPacked) "packedExports key collision"
  need (kBase != kF1) "distinct Lir.Func key collision"
  need (kBase != kSel) "domain separation backendFunc vs xvSelect failed"
  need (kBase != kLir) "domain separation backendFunc vs lirLocal failed"

  -- Envelope wrap/unwrap and exhaustive single-bit flip rejection across every field
  let payload := encodeLirFunc f0
  let wrapped := wrapEntry .backendFunc kBase payload
  need (unwrapEntry .backendFunc kBase wrapped == some payload) "envelope round-trip failed"
  need (unwrapEntry .xvSelect kBase wrapped == none) "wrong ArtifactKind accepted"
  need (unwrapEntry .backendFunc kModern wrapped == none) "wrong CacheKey accepted"
  need (unwrapEntry .backendFunc kBase (wrapped.extract 0 (wrapped.size - 1)) == none)
    "truncated envelope accepted"
  need (unwrapEntry .backendFunc kBase (wrapped.push 0x00) == none)
    "trailing byte envelope accepted"
  -- Flip 1 bit in magic (0), schemaVersion (9), kind (12), key (40), payloadLen (80),
  -- B2M16 digest (100), and payload body (last byte)
  for pos in [0, 9, 12, 40, 80, 100, wrapped.size - 1] do
    let bad := wrapped.set! pos (wrapped[pos]! ^^^ 0x01)
    need (unwrapEntry .backendFunc kBase bad == none)
      s!"1-bit flip at byte {pos} was NOT rejected by unwrapEntry"
  IO.println "  [ok] B2M16 envelope round-trip, 7/7 1-bit flip rejections, truncation/trailing/kind/key separation"

/-- Build a 200-global `Lam.Program` where global `i` computes `(x + (i + tweak)) * 3`
(plus chain call from global 0 to global 1), testing Stage-1 ANF per-constant delta caching. -/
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

private def testStage1AnfDeltaCache : IO Unit := do
  IO.println "=== [2/6] Stage-1 Front-End / ANF Per-Constant Delta Cache (200 globals) ==="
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

/-! ## 4. Live E2E Multi-Hundred-Function Closure Gates (500 Functions) -/

private def testMultiFuncDeterminismAndSpeedup : IO Unit := do
  let nFuncs := 1000
  let rounds := 10
  let workers := 8
  IO.println s!"=== [3/6] E2E {nFuncs}-Function Reachable Closure: Cold vs Warm vs 1-Function Edit (workers={workers}) ==="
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
    need (stColdCache.totalHits == 0 && stColdCache.totalWrites > 0)
      s!"cold --cache-dir expected 0 hits and >0 writes, got hits={stColdCache.totalHits} writes={stColdCache.totalWrites}"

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
    IO.println "=== [4/6] Gate 3: Corrupted Cache Entries (1-Bit Flip on Disk) ==="
    let lirFiles ← collectCacheFiles (cacheCfg.dir / "v1" / "lir-local")
    let beFiles ← collectCacheFiles (cacheCfg.dir / "v1" / "backend-func")
    need (!lirFiles.isEmpty && !beFiles.isEmpty) "expected populated lir-local and backend-func cache shards"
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
    IO.println "=== [5/6] Gate 4: Cross-ISA & Callee-ABI Invalidation Isolation ==="
    let bcfgMod := mkBenchCfg (some .modern) false
    let (artModCold, _) ← (← compileLirCached none pEdited bcfgMod true workers).mapError toString |> IO.ofExcept
    let (pModCold, shaModCold) ← sha256OfBytes tmpDir "mod_cold.o" artModCold.object
    let (artModCached1, stMod1) ← (← compileLirCached (some cacheCfg) pEdited bcfgMod true workers).mapError toString |> IO.ofExcept
    let (pModC1, _) ← sha256OfBytes tmpDir "mod_cache1.o" artModCached1.object
    assertFilesEqual pModCold pModC1 "modern cold cached vs modern uncached"
    need (stMod1.totalHits == 0)
      s!"expected 0 hits when switching ISA base → modern, got {stMod1.totalHits}"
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

/-! ## 5. CLI Fail-Closed Refusal Gate (`verify-exe --cache-dir`, `check-cert --cache-dir`) -/

private def testCliRefusals : IO Unit := do
  IO.println "=== [6/6] Gate 5: CLI Fail-Closed Cache Refusal on Verification Paths ==="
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
  expectParseRefused ["compile", "foo.ixe", "-o", "a.o", "--cache-dir", "/tmp/c", "--no-cache"]
    "compile --cache-dir --no-cache"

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
    IO.println "  [ok] Gate 5: Cli.parse (6/6 refusals, 2/2 accepts) + live `ixcc verify-exe` subprocess (exit=2) passed"
  else
    IO.println "  [ok] Gate 5: Cli.parse (6/6 refusals, 2/2 accepts) passed"

def runAll : IO Unit := do
  testEnvelopeAndKeys
  testStage1AnfDeltaCache
  testMultiFuncDeterminismAndSpeedup
  testCliRefusals
  IO.println "ALL INCREMENTAL COMPILATION GATES PASSED!"

end IxCCTests.IncrementalTests

def main : IO Unit := IxCCTests.IncrementalTests.runAll
