import Lean
import IxCC.Crypto.B2M16
import IxCC.Recheck.NatCells
import IxCC.Incremental.Codec
import IxCC.Incremental.AnfCodec

/-!
# Automatic Build-Time Compiler Digest (`IxCC.Incremental.BuildDigest`)

Computes a deterministic, path-free 512-bit (`128`-hex-char) `B2M16` fingerprint at Lean
elaboration time over the entire transitive compiler module closure imported by
`Recheck.NatCells` (`Src`, `Lam`, `Anf`, `Fir`, `Own.Plain`, `Cfg.Rc`, `Rt`, `Lir`,
`Lir.Opt`, `Xv.{Select,Alloc,Stacking,ExternLower}`, `X86`, `Backend`, `IxMP`, `IxCK`)
plus `Incremental.{Codec,AnfCodec}` and `Lean.versionString`.

Because Lake tracks every transitive import of this module, **any** edit to any lowering,
optimization, selection, allocation, stacking, x86 encoding, or cache-codec definition
automatically re-elaborates `compilerBuildDigest` and invalidates stale `--replay-only`
cache entries in `defaultCompilerTag` with zero manual version bumps and zero reliance on
`.git` or filesystem paths.

**TCB isolation (`ImportFence`):** Producer-only under `IxCC.Incremental.*`; never imported
by `Recheck.NatCells`, `Recheck`, `RcReplay`, `Exe.Cert.*`, or `verify-exe`.
-/

set_option autoImplicit false

namespace IxCC.Incremental.BuildDigest

open Lean Elab Term

private def isCompilerModule (n : Name) : Bool :=
  let s := n.toString
  s == "IxCC" || s.startsWith "IxCC." ||
  s == "IxCK" || s.startsWith "IxCK." ||
  s == "IxMP" || s.startsWith "IxMP." ||
  s == "IxFP" || s.startsWith "IxFP."

private def rotl64 (x : UInt64) (k : UInt64) : UInt64 :=
  (x <<< k) ||| (x >>> (64 - k))

private def mix4 (s : UInt64 × UInt64 × UInt64 × UInt64) (x : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 :=
  let (h0, h1, h2, h3) := s
  let h0' := (h0 ^^^ x) * 0x9E3779B97F4A7C15
  let h1' := rotl64 (h1 + x * 0xBF58476D1CE4E5B9) 27 ^^^ h0'
  let h2' := (h2 ^^^ rotl64 x 13) * 0x94D049BB133111EB + h1'
  let h3' := rotl64 (h3 ^^^ (x + 0x517CC1B727220A95)) 31 + h2'
  (h0', h1', h2', h3')

private def safetyTag : DefinitionSafety → UInt64
  | .safe => 1
  | .unsafe => 2
  | .partial => 3

private def hintsTag : ReducibilityHints → UInt64
  | .opaque => 1
  | .abbrev => 2
  | .regular h => 3 + h.toUInt64 * 17

private def quotKindTag : QuotKind → UInt64
  | .type => 1
  | .ctor => 2
  | .lift => 3
  | .ind => 4

private def hashConstantInfo (s0 : UInt64 × UInt64 × UInt64 × UInt64) (ci : ConstantInfo) :
    UInt64 × UInt64 × UInt64 × UInt64 :=
  let s1 := mix4 (mix4 s0 ci.name.hash) (UInt64.ofNat ci.name.toString.utf8ByteSize)
  let s2 := ci.levelParams.foldl (init := mix4 s1 (UInt64.ofNat ci.levelParams.length))
    fun acc lp => mix4 acc lp.hash
  let s3 := mix4 s2 ci.type.hash
  match ci with
  | .defnInfo v =>
      let s4 := mix4 (mix4 s3 0x101) v.value.hash
      mix4 (mix4 s4 (safetyTag v.safety)) (hintsTag v.hints)
  | .thmInfo v =>
      mix4 (mix4 s3 0x102) v.value.hash
  | .opaqueInfo v =>
      mix4 (mix4 (mix4 s3 0x103) v.value.hash) (if v.isUnsafe then 2 else 1)
  | .axiomInfo v =>
      mix4 (mix4 s3 0x104) (if v.isUnsafe then 2 else 1)
  | .quotInfo v =>
      mix4 (mix4 s3 0x105) (quotKindTag v.kind)
  | .inductInfo v =>
      let s4 := mix4 (mix4 (mix4 (mix4 s3 0x106) (UInt64.ofNat v.numParams))
        (UInt64.ofNat v.numIndices)) (UInt64.ofNat v.ctors.length)
      let s5 := v.ctors.foldl (init := s4) fun acc c => mix4 acc c.hash
      mix4 (mix4 s5 (if v.isRec then 2 else 1)) (if v.isUnsafe then 2 else 1)
  | .ctorInfo v =>
      mix4 (mix4 (mix4 (mix4 s3 0x107) (UInt64.ofNat v.cidx))
        (UInt64.ofNat v.numParams)) (UInt64.ofNat v.numFields)
  | .recInfo v =>
      mix4 (mix4 (mix4 (mix4 (mix4 (mix4 s3 0x108) (UInt64.ofNat v.numParams))
        (UInt64.ofNat v.numIndices)) (UInt64.ofNat v.numMotives))
        (UInt64.ofNat v.numMinors)) (if v.k then 2 else 1)

private def pushLenStr (buf : ByteArray) (s : String) : ByteArray :=
  let bs := s.toUTF8
  (IxCC.Crypto.B2M16.pushWord64 buf (UInt64.ofNat bs.size)).append bs

private def computeEnvDigest (env : Environment) : String × Nat := Id.run do
  let names := env.header.moduleNames
  let data := env.header.moduleData
  let mut mods : Array (String × Nat) := #[]
  for i in [:names.size] do
    let nm := names[i]!
    if isCompilerModule nm then
      mods := mods.push (nm.toString, i)
  mods := mods.qsort fun a b => a.1 < b.1
  let mut buf : ByteArray := ByteArray.emptyWithCapacity (64 + mods.size * 80)
  buf := pushLenStr buf "ixcc/compiler-build-digest/v1"
  buf := pushLenStr buf Lean.versionString
  buf := IxCC.Crypto.B2M16.pushWord64 buf (UInt64.ofNat mods.size)
  for (modStr, idx) in mods do
    let md := data[idx]!
    let mut st : UInt64 × UInt64 × UInt64 × UInt64 :=
      (0x6A09E667F3BCC908, 0xBB67AE8584CAA73B, 0x3C6EF372FE94F82B, 0xA54FF53A5F1D36F1)
    st := mix4 st (UInt64.ofNat md.imports.size)
    for imp in md.imports do
      st := mix4 st imp.module.hash
    st := mix4 st (UInt64.ofNat md.constants.size)
    for ci in md.constants do
      st := hashConstantInfo st ci
    st := mix4 st (UInt64.ofNat md.extraConstNames.size)
    for en in md.extraConstNames do
      st := mix4 st en.hash
    st := mix4 st (UInt64.ofNat md.entries.size)
    for (extName, extEntries) in md.entries do
      st := mix4 (mix4 st extName.hash) (UInt64.ofNat extEntries.size)
    buf := pushLenStr buf modStr
    buf := IxCC.Crypto.B2M16.pushWord64 buf (UInt64.ofNat md.constants.size)
    buf := IxCC.Crypto.B2M16.pushWord64 buf (UInt64.ofNat md.extraConstNames.size)
    buf := IxCC.Crypto.B2M16.pushWord64 buf st.1
    buf := IxCC.Crypto.B2M16.pushWord64 buf st.2.1
    buf := IxCC.Crypto.B2M16.pushWord64 buf st.2.2.1
    buf := IxCC.Crypto.B2M16.pushWord64 buf st.2.2.2
  let hex := (IxCC.Crypto.B2M16.root buf).toHex
  return (hex, mods.size)

local elab "ixcc_compiler_build_digest%" : term => do
  let (hex, n) := computeEnvDigest (← getEnv)
  unless hex.length == 128 && hex.toList.all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) do
    throwError s!"BuildDigest: malformed compilerBuildDigest '{hex}'"
  unless n ≥ 150 do
    throwError s!"BuildDigest: unexpectedly small transitive module count ({n})"
  return Lean.mkStrLit hex

local elab "ixcc_compiler_module_count%" : term => do
  let (_, n) := computeEnvDigest (← getEnv)
  return Lean.mkNatLit n

/-- Automatic build-time 512-bit (`128`-hex-char) `B2M16` fingerprint of the entire
transitive compiler lowering, optimization, selection, allocation, stacking, codegen,
and cache-codec module closure plus `Lean.versionString`. -/
def compilerBuildDigest : String := ixcc_compiler_build_digest%

/-- Number of transitive compiler modules (`IxCC.*`, `IxCK.*`, `IxMP.*`, `IxFP.*`) bound
into `compilerBuildDigest`. -/
def compilerBuildModuleCount : Nat := ixcc_compiler_module_count%

theorem compilerBuildDigest_ne_empty : compilerBuildDigest ≠ "" := by
  decide

theorem compilerBuildModuleCount_ge_150 : 150 ≤ compilerBuildModuleCount := by
  decide

end IxCC.Incremental.BuildDigest
