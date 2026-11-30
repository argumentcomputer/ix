import IxCC.Recheck.Run
import IxCC.Recheck.Produce
import IxCC.Recheck.Json
import IxCC.Recheck.OptReplay
import IxCC.Recheck.Proof.RunFir
import IxCC.Recheck.Proof.Back
import IxCC.Lam.Erase.Array
import IxCC.Fir.Proof.ArrayLower
import IxCC.Fir.Proof.Rep
import IxCC.Rt.BigNat.LowerBig
import IxCC.Rt.BigNat.LowerBigProof
import IxCC.Ixon.PureHash
import IxCC.Backend.Proof.Exports
import IxCC.Backend.Proof.Driver
import IxCC.Backend.Proof.Funcs

/-!
# Certified `--bignat` Replay (`Recheck.BigNatReplay`)

Brings Phase 4 arbitrary-precision `Nat` compilation (`Rt.BigNat.lowerRepBig`,
DR1/DR2/DR3/DR4 `Fir.Rep.Cert`, frozen compiled pure-Lean `IxCC.BigNat.Entry`
library digest, and optional validated `Lir.Opt` optimization) onto a certified
replay path mirroring `Recheck.OptReplay`, with **certified provenance** (lowering
`bigNatLowering = 4`, pass policy `1` or `optPassPolicy = 2`, ZERO
`uncertifiedPolicyBit`):

- **`BigNatReplayCert`** carries:
  - `base : Recheck.Cert` (source unfolding table, relevance annotation, ANF
    middle-end cert, post-lowering register allocation, frame layouts, block order),
  - `rep : Fir.Rep.Cert` (Stage W2/DR3 representation certificate),
  - `bigNatLibDigest : Ixon.Address` (pure BLAKE3 digest pinning the compiled
    `IxCC.BigNat.Entry` library `CompiledBigNatLib`),
  - optional `optLir : Option Lir.Program` and `optPlan : Option Lir.Opt.ProgPlan`
    validated by `OptReplay.checkOptCert`.
- **`BigNatReplayCert.toText` / `ofText` / `parse` / `readBack`**: lossless JSON
  codec (`"ixcc/bignat-cert/1"`) guarded by `CertJson.checkJsonText`.
- **`runFront` / `run`**: deterministic certified replay running:
  `bigNatLibDigest` check → `Recheck.front` → `Lam.Erase.Array.eraseWithArrays` →
  `Recheck.anfOf` → `Fir.lowerArr` → `Fir.Rep.{check,checkWithArrays}` →
  `Own.immortal` → `Cfg.lower` → `Recheck.checkParams` →
  `Rt.LowerRep.checkArrayAnalyses` → `Rt.BigNat.lowerRepBig` →
  `splitCriticalEdges` → `Lir.Program.check` → optional `OptReplay.checkOptCert` →
  `Xv.Select.select` → `Xv.Validate.program` → `Xv.Alloc.applyProgram` →
  `Backend.lay` → `Recheck.checkSymbols` → `Backend.finish` (with certified
  `bigNatProvenance`).
- **`produce` / `compile`**: untrusted producer synthesizing and reading back a
  `BigNatReplayCert` (both unoptimized and validated-`--opt`).
- **Compositional soundness (`run_sound`)** strictly within
  `[propext, Classical.choice, Quot.sound]`:
  1. `bigNatLibDigest lib = cert.bigNatLibDigest` (pinned library identity),
  2. `Recheck.provenanceCovered (bigNatProvenance cfg a.front cert.optLir.isSome) = true`
     (no `uncertifiedPolicyBit`),
  3. `∃ D : X86.Driver, D.Ok a.backend.encoded.text.size` (`run_driver_exists`),
  4. `Sem.RefinesOn (a.front.Covered cert.base) ⟨a.front.src, a.front.checked⟩ a.front.fir`
     and `Fir.Rep.check a.front.fir cert.rep = true` whenever `cert.rep.hasArrays = false`
     (`front_fir_refines`, plus `front_fir_eq_recheck_runFir` connecting directly
     to `Recheck.front_fir`, and `front_rep_sound` via `Fir.Proof.Rep.run_sound`),
  5. `Rt.BigNat.LirProgramNoOvf a.front.lowered.program` and
     `∀ g k args mem ctx, Lir.eval { a.front.lowered.program with main := g } k args mem ctx ≠ .resource .natOverflow`
     via `Rt.BigNat.lowerRepBig_noNatOverflow` and `lirEval_ne_natOverflow`
     (`run_noNatOverflow`),
  6. `Backend.call_sim_export` composed with optional `OptReplay.checkOptCert_sim_at`
     at every exported symbol `g` (`cx_init` and every root: `call_sim_export`).
-/

set_option autoImplicit false

namespace IxCC.Recheck.BigNatReplay

open Lean (Json)
open IxCC.Sem (Result Obs Lang Sim)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.X86 (Driver)
open IxCC.X86.ObjectEval (Lifted call call_mono)
open IxCC.Xv.Stacking.Proof (EntryInv)

/-! ## Pure-Lean Canonical Digest of `CompiledBigNatLib` -/

section LibDigest

private def encWidth : X86.Width → String
  | .w8 => "8" | .w16 => "16" | .w32 => "32" | .w64 => "64"

private def encExt : Lir.Ext → String
  | .zero => "z" | .sign => "s"

private def encScale : X86.Scale → String
  | .one => "1" | .two => "2" | .four => "4" | .eight => "8"

private def encBase : Lir.Base → String
  | .v x => s!"v{x}" | .ctx => "c"

private def encAddr (m : Lir.Addr) : String :=
  let b := match m.base with | none => "_" | some b => encBase b
  let idx := match m.index with | none => "_" | some (x, sc) => s!"{x}*{encScale sc}"
  s!"[{b},{idx},{m.disp}]"

private def encArg : Lir.Arg → String
  | .v x => s!"v{x}" | .imm w => s!"i{w.toNat}"

private def encCond : Lir.Cond → String
  | .eq => "eq" | .ne => "ne" | .ult => "ult" | .ule => "ule"
  | .ugt => "ugt" | .uge => "uge" | .slt => "slt" | .sle => "sle"
  | .sgt => "sgt" | .sge => "sge" | .tz => "tz" | .tnz => "tnz"

private def encBinOp : Lir.BinOp → String
  | .add => "add" | .sub => "sub" | .and => "and" | .or => "or"
  | .xor => "xor" | .mul => "mul" | .shl => "shl" | .shr => "shr"
  | .sar => "sar" | .rol => "rol" | .ror => "ror" | .udiv => "udiv" | .urem => "urem"

private def encOvf : Lir.Ovf → String
  | .addC => "addC" | .subB => "subB" | .mulOvf => "mulOvf"

private def encLimbOp : Lir.LimbOp → String
  | .mulWide64 a b => s!"mw({encArg a},{encArg b})"
  | .divWide64 hi lo d => s!"dw({encArg hi},{encArg lo},{encArg d})"
  | .addCarry64 a b c => s!"ac({encArg a},{encArg b},{encArg c})"
  | .subBorrow64 a b c => s!"sb({encArg a},{encArg b},{encArg c})"

private def encRhs : Lir.Rhs → String
  | .arg a => s!"a({encArg a})"
  | .bin o w a b => s!"b({encBinOp o},{encWidth w},{encArg a},{encArg b})"
  | .load w e m => s!"l({encWidth w},{encExt e},{encAddr m})"
  | .addr m => s!"m({encAddr m})"
  | .select c w a b t f => s!"s({encCond c},{encWidth w},{encArg a},{encArg b},{encArg t},{encArg f})"
  | .test c w a b => s!"t({encCond c},{encWidth w},{encArg a},{encArg b})"
  | .bsr64 a => s!"r({encArg a})"

private def encList (xs : List String) : String :=
  "[" ++ ",".intercalate xs ++ "]"

private def encStmt : Lir.Stmt → String
  | .assign x r => s!"={x}:{encRhs r}"
  | .limb r1 r2 op => s!"L{r1},{r2}:{encLimbOp op}"
  | .store w m a => s!"S({encWidth w},{encAddr m},{encArg a})"
  | .call rs f as => s!"C({encList (rs.map toString)},{f},{encList (as.map encArg)})"

private def encEdge (e : Lir.Edge) : String :=
  s!"@{e.target}{encList (e.args.map encArg)}"

private def encResource : Sem.Resource → String
  | .heap => "heap" | .stack => "stack" | .natOverflow => "natOverflow"

private def encTerm : Lir.Term → String
  | .jump e => s!"j({encEdge e})"
  | .br c w a b t f => s!"br({encCond c},{encWidth w},{encArg a},{encArg b},{encEdge t},{encEdge f})"
  | .brOvf o x a b ok ovf => s!"bo({encOvf o},{x},{encArg a},{encArg b},{encEdge ok},{encEdge ovf})"
  | .ret as => s!"ret{encList (as.map encArg)}"
  | .tail f as => s!"tail({f},{encList (as.map encArg)})"
  | .fail r => s!"fail({encResource r})"
  | .trap => "trap"

private def encBlock (b : Lir.Block) : String :=
  s!"B({encList (b.params.map toString)},{encList (b.body.toList.map encStmt)},{encTerm b.term},{if b.cold then "1" else "0"})"

private def encConv : Lir.Conv → String
  | .internal => "int"
  | .sysvExport sym => s!"exp:{sym.length}:{sym}"

private def encFunc (f : Lir.Func) : String :=
  s!"F({f.name.length}:{f.name},{encList (f.params.map toString)},{f.results},{encConv f.conv},{encList (f.blocks.toList.map encBlock)})"

private def encFirRep : Fir.Rep → String
  | .obj => "obj" | .tobj => "tobj" | .word => "word" | .erased => "erased"

/-- Canonical pure-Lean domain-separated serialization of a `CompiledBigNatLib`
(total structural recursion; hashes every function body, entry index, constructor tag,
and `SlowNat.small` field representation). -/
def canonicalLibString (lib : Rt.BigNat.CompiledBigNatLib) : String :=
  let entries := encList (lib.entries.map fun (op, fid) => s!"{op.key}={fid}")
  let funcs := encList (lib.funcs.map encFunc)
  s!"ixcc/bignat-lib/1|{lib.smallTag}|{lib.bigTag}|{encFirRep lib.smallFieldRep}|" ++
    s!"{lib.optNoneTag}|{lib.optSomeTag}|{lib.boolFalseTag}|{lib.boolTrueTag}|{entries}|{funcs}"

/-- Deterministic pure-Lean BLAKE3 digest of a compiled `IxCC.BigNat.Entry` library.
Uses `Ixon.Address.blake3Pure` (standard axioms `[propext, Quot.sound]` only). -/
def bigNatLibDigest (lib : Rt.BigNat.CompiledBigNatLib) : Ixon.Address :=
  Ixon.Address.blake3Pure (canonicalLibString lib).toUTF8

end LibDigest

/-! ## Certificate Structure & JSON Codec (`"ixcc/bignat-cert/1"`) -/

/-- Certified `--bignat` replay certificate:
- `base`: standard front-half + post-lowering backend certificate (`Recheck.Cert`),
- `rep`: Stage W2 / DR3 representation certificate (`Fir.Rep.Cert`),
- `bigNatLibDigest`: BLAKE3 commitment to the linked pure-Lean `CompiledBigNatLib`,
- `optLir` / `optPlan`: optional externally supplied optimized `Lir.Program` and
  relational verification plan (`Lir.Opt.ProgPlan`). -/
structure BigNatReplayCert where
  base : Recheck.Cert
  rep : Fir.Rep.Cert := {}
  bigNatLibDigest : Ixon.Address := default
  optLir : Option Lir.Program := none
  optPlan : Option Lir.Opt.ProgPlan := none
  deriving Inhabited

namespace Codec

open IxCC.Recheck.CertJson (Dec str nat arr getNat getStr getBool getArr listOf nats field natKey? pair)

def formatTag : String := "ixcc/bignat-cert/1"

private def maxDecodeDepth : Nat := 1024

private def optJson {α : Type} (f : α → Json) : Option α → Json
  | none => Json.null
  | some x => f x

private def optJson? {α : Type} (f : Json → Dec α) : Json → Dec (Option α)
  | .null => pure none
  | j => some <$> f j

private def wordJson (w : X86.Word) : Json := nat w.toNat

private def wordJson? (j : Json) : Dec X86.Word := do
  let n ← getNat j
  if n < 2 ^ 64 then pure (UInt64.ofNat n)
  else throw s!"word literal {n} out of UInt64 range"

private def intJson (i : Int) : Json := Json.num (Lean.JsonNumber.fromInt i)

private def intJson? (j : Json) : Dec Int := j.getInt?

/-! ### `Fir.Rep` & `Key` JSON -/

private def firRepJson : Fir.Rep → Json
  | .obj => str "obj"
  | .tobj => str "tobj"
  | .word => str "word"
  | .erased => str "erased"

private def firRepJson? (j : Json) : Dec Fir.Rep := do
  match ← getStr j with
  | "obj" => pure .obj
  | "tobj" => pure .tobj
  | "word" => pure .word
  | "erased" => pure .erased
  | s => throw s!"bad Fir.Rep: {s}"

private def arrayRepKindJson : Src.ArrayRepKind → Json
  | .boxed => str "boxed"
  | .bytes => str "bytes"
  | .limbs => str "limbs"

private def arrayRepKindJson? (j : Json) : Dec Src.ArrayRepKind := do
  match ← getStr j with
  | "boxed" => pure .boxed
  | "bytes" => pure .bytes
  | "limbs" => pure .limbs
  | s => throw s!"bad ArrayRepKind: {s}"

private def arrayPrimOpJson : Fir.Rep.ArrayPrimOp → Json
  | .emptyCap => str "emptyCap"
  | .size => str "size"
  | .get => str "get"
  | .getBang => str "getBang"
  | .set => str "set"
  | .push => str "push"
  | .pop => str "pop"
  | .extract => str "extract"
  | .copySlice => str "copySlice"
  | .swap => str "swap"

private def arrayPrimOpJson? (j : Json) : Dec Fir.Rep.ArrayPrimOp := do
  match ← getStr j with
  | "emptyCap" => pure .emptyCap
  | "size" => pure .size
  | "get" => pure .get
  | "getBang" => pure .getBang
  | "set" => pure .set
  | "push" => pure .push
  | "pop" => pure .pop
  | "extract" => pure .extract
  | "copySlice" => pure .copySlice
  | "swap" => pure .swap
  | s => throw s!"bad ArrayPrimOp: {s}"

private def headJson : Src.Head → Json
  | .ctor c => arr [str "ctor", nat c]
  | .quotMk c => arr [str "qmk", nat c]
  | .quotLift c => arr [str "qlift", nat c]
  | .recr r => arr [str "rec", nat r]
  | .cases c => arr [str "cases", nat c]
  | .prim op => arr [str "prim", str op.name]
  | .word w op => arr [str "word", str (op.leanName w)]
  | .array op => arr [str "array", str op.leanName]
  | .limb op => arr [str "limb", str op.leanName]

private def headJson? (j : Json) : Dec Src.Head := do
  match ← getArr j with
  | [.str "ctor", c] => .ctor <$> natKey? c
  | [.str "qmk", c] => .quotMk <$> natKey? c
  | [.str "qlift", c] => .quotLift <$> natKey? c
  | [.str "rec", r] => .recr <$> natKey? r
  | [.str "cases", c] => .cases <$> natKey? c
  | [.str "prim", .str op] => .prim <$> CertJson.primOp? op
  | [.str "word", .str name] => do let (w, op) ← CertJson.wordOp? name; pure (.word w op)
  | [.str "array", .str name] => .array <$> CertJson.arrayOp? name
  | [.str "limb", .str name] => .limb <$> CertJson.limbOp? name
  | _ => throw s!"bad Src.Head: {j.compress}"

mutual
  private def ctorKeyJson : Key.CtorKey → Json
    | .src c => arr [str "s", nat c]
    | .clo g n => arr [str "c", gKeyJson g, nat n]
    | .arr => str "a"

  private def gKeyJson : Key.GKey → Json
    | .const c p => arr [str "c", nat c, arr (p.map Json.bool)]
    | .byName c p => arr [str "b", nat c, arr (p.map Json.bool)]
    | .recStar r p => arr [str "r", nat r, arr (p.map Json.bool)]
    | .wrapper h p => arr [str "w", headJson h, arr (p.map Json.bool)]
    | .spec g as => arr [str "s", gKeyJson g, arr (argKeyListJson as)]
    | .worker g ks => arr [str "k", gKeyJson g, arr (ks.map Json.bool)]
    | .lam g path => arr [str "l", gKeyJson g, arr (path.map nat)]
    | .dispatch n => arr [str "d", nat n]
    | .entry g n => arr [str "e", gKeyJson g, nat n]

  private def argKeyJson : Key.ArgKey → Json
    | .glob g => arr [str "g", gKeyJson g]
    | .con c as => arr [str "c", ctorKeyJson c, arr (argKeyListJson as)]
    | .lit n => arr [str "n", nat n]
    | .hole i => arr [str "h", nat i]

  private def argKeyListJson : List Key.ArgKey → List Json
    | [] => []
    | a :: as => argKeyJson a :: argKeyListJson as
end

mutual
  private def ctorKeyJson? : Nat → Json → Dec Key.CtorKey
    | 0, _ => throw "CtorKey nesting exceeds limit"
    | _ + 1, .str "a" => pure .arr
    | fuel + 1, j => do
      match ← getArr j with
      | [.str "s", c] => .src <$> natKey? c
      | [.str "c", g, n] => return .clo (← gKeyJson? fuel g) (← getNat n)
      | _ => throw s!"bad CtorKey: {j.compress}"

  private def gKeyJson? : Nat → Json → Dec Key.GKey
    | 0, _ => throw "GKey nesting exceeds limit"
    | fuel + 1, j => do
      match ← getArr j with
      | [.str "c", c, p] => return .const (← natKey? c) (← listOf getBool p)
      | [.str "b", c, p] => return .byName (← natKey? c) (← listOf getBool p)
      | [.str "r", r, p] => return .recStar (← natKey? r) (← listOf getBool p)
      | [.str "w", h, p] => return .wrapper (← headJson? h) (← listOf getBool p)
      | [.str "s", g, as] => return .spec (← gKeyJson? fuel g) (← argKeyListJson? fuel (← getArr as))
      | [.str "k", g, ks] => return .worker (← gKeyJson? fuel g) (← listOf getBool ks)
      | [.str "l", g, path] => return .lam (← gKeyJson? fuel g) (← nats path)
      | [.str "d", n] => .dispatch <$> getNat n
      | [.str "e", g, n] => return .entry (← gKeyJson? fuel g) (← getNat n)
      | _ => throw s!"bad GKey: {j.compress}"

  private def argKeyJson? : Nat → Json → Dec Key.ArgKey
    | 0, _ => throw "ArgKey nesting exceeds limit"
    | fuel + 1, j => do
      match ← getArr j with
      | [.str "g", g] => .glob <$> gKeyJson? fuel g
      | [.str "c", c, as] => return .con (← ctorKeyJson? fuel c) (← argKeyListJson? fuel (← getArr as))
      | [.str "n", n] => .lit <$> getNat n
      | [.str "h", i] => .hole <$> getNat i
      | _ => throw s!"bad ArgKey: {j.compress}"

  private def argKeyListJson? : Nat → List Json → Dec (List Key.ArgKey)
    | _, [] => pure []
    | fuel, j :: js => return (← argKeyJson? fuel j) :: (← argKeyListJson? fuel js)
end

private def ctorRepJson (cr : Fir.Rep.CtorRep) : Json :=
  arr [ctorKeyJson cr.key, nat cr.nobj, nat cr.nscalar, firRepJson cr.objRep]

private def ctorRepJson? (j : Json) : Dec Fir.Rep.CtorRep := do
  match ← getArr j with
  | [k, no, ns, orep] =>
    return { key := ← ctorKeyJson? maxDecodeDepth k
             nobj := ← getNat no
             nscalar := ← getNat ns
             objRep := ← firRepJson? orep }
  | _ => throw s!"bad CtorRep: {j.compress}"

private def funCertJson (fc : Fir.Rep.FunCert) : Json :=
  arr [
    arr (fc.params.map firRepJson),
    firRepJson fc.ret,
    arr (fc.vars.toList.map fun (v, r) => arr [nat v, firRepJson r]),
    arr (fc.joins.toList.map fun (j, rs) => arr [nat j, arr (rs.map firRepJson)])]

private def funCertJson? (j : Json) : Dec Fir.Rep.FunCert := do
  match ← getArr j with
  | [ps, ret, vs, js] =>
    let params ← listOf firRepJson? ps
    let ret ← firRepJson? ret
    let vars ← listOf (pair natKey? firRepJson?) vs
    let joins ← listOf (pair natKey? (listOf firRepJson?)) js
    return { params, ret, vars := Src.NatMap.ofList vars, joins := Src.NatMap.ofList joins }
  | _ => throw s!"bad FunCert: {j.compress}"

private def arrayPrimSpecJson (s : Fir.Rep.ArrayPrimSpec) : Json :=
  arr [arrayPrimOpJson s.op, arrayRepKindJson s.kind, arr (s.argIdx.map nat)]

private def arrayPrimSpecJson? (j : Json) : Dec Fir.Rep.ArrayPrimSpec := do
  match ← getArr j with
  | [op, k, idxs] =>
    return { op := ← arrayPrimOpJson? op, kind := ← arrayRepKindJson? k, argIdx := ← nats idxs }
  | _ => throw s!"bad ArrayPrimSpec: {j.compress}"

def repCertJson (c : Fir.Rep.Cert) : Json :=
  Json.mkObj [
    ("funs", arr (c.funs.toList.map fun (f, fc) => arr [nat f, funCertJson fc])),
    ("ctors", arr (c.ctors.map ctorRepJson)),
    ("arrayPrims", arr (c.arrayPrims.toList.map fun (f, sp) => arr [nat f, arrayPrimSpecJson sp])),
    ("arrayMkKey", optJson ctorKeyJson c.arrayMkKey),
    ("arrayMkKind", arrayRepKindJson c.arrayMkKind),
    ("byteArrayMkKey", optJson ctorKeyJson c.byteArrayMkKey),
    ("listNilTag", nat c.listNilTag),
    ("listConsTag", nat c.listConsTag)]

def repCertJson? (j : Json) : Dec Fir.Rep.Cert := do
  let funs ← listOf (pair natKey? funCertJson?) (← field j "funs")
  let ctors ← listOf ctorRepJson? (← field j "ctors")
  let arrayPrims ← listOf (pair natKey? arrayPrimSpecJson?) (← field j "arrayPrims")
  let arrayMkKey ← optJson? (ctorKeyJson? maxDecodeDepth) (← field j "arrayMkKey")
  let arrayMkKind ← arrayRepKindJson? (← field j "arrayMkKind")
  let byteArrayMkKey ← optJson? (ctorKeyJson? maxDecodeDepth) (← field j "byteArrayMkKey")
  let listNilTag ← getNat (← field j "listNilTag")
  let listConsTag ← getNat (← field j "listConsTag")
  return {
    funs := Src.NatMap.ofList funs
    ctors
    arrayPrims := Src.NatMap.ofList arrayPrims
    arrayMkKey, arrayMkKind, byteArrayMkKey, listNilTag, listConsTag }

/-! ### `Lir.Program` JSON -/

private def widthJson : X86.Width → Json
  | .w8 => nat 8 | .w16 => nat 16 | .w32 => nat 32 | .w64 => nat 64

private def widthJson? (j : Json) : Dec X86.Width := do
  match ← getNat j with
  | 8 => pure .w8 | 16 => pure .w16 | 32 => pure .w32 | 64 => pure .w64
  | n => throw s!"bad Width: {n}"

private def extJson : Lir.Ext → Json
  | .zero => str "z" | .sign => str "s"

private def extJson? (j : Json) : Dec Lir.Ext := do
  match ← getStr j with
  | "z" => pure .zero | "s" => pure .sign
  | s => throw s!"bad Ext: {s}"

private def scaleJson : X86.Scale → Json
  | .one => nat 1 | .two => nat 2 | .four => nat 4 | .eight => nat 8

private def scaleJson? (j : Json) : Dec X86.Scale := do
  match ← getNat j with
  | 1 => pure .one | 2 => pure .two | 4 => pure .four | 8 => pure .eight
  | n => throw s!"bad Scale: {n}"

private def baseJson : Lir.Base → Json
  | .v x => nat x | .ctx => str "c"

private def baseJson? : Json → Dec Lir.Base
  | .str "c" => pure .ctx
  | j => .v <$> getNat j

private def addrJson (m : Lir.Addr) : Json :=
  arr [
    optJson baseJson m.base,
    optJson (fun (x, sc) => arr [nat x, scaleJson sc]) m.index,
    intJson m.disp]

private def addrJson? (j : Json) : Dec Lir.Addr := do
  match ← getArr j with
  | [b, idx, d] =>
    return { base := ← optJson? baseJson? b
             index := ← optJson? (pair getNat scaleJson?) idx
             disp := ← intJson? d }
  | _ => throw s!"bad Addr: {j.compress}"

private def argJson : Lir.Arg → Json
  | .v x => arr [str "v", nat x]
  | .imm w => arr [str "i", wordJson w]

private def argJson? (j : Json) : Dec Lir.Arg := do
  match ← getArr j with
  | [.str "v", x] => .v <$> getNat x
  | [.str "i", w] => .imm <$> wordJson? w
  | _ => throw s!"bad Lir.Arg: {j.compress}"

private def condJson : Lir.Cond → Json
  | .eq => str "eq" | .ne => str "ne" | .ult => str "ult" | .ule => str "ule"
  | .ugt => str "ugt" | .uge => str "uge" | .slt => str "slt" | .sle => str "sle"
  | .sgt => str "sgt" | .sge => str "sge" | .tz => str "tz" | .tnz => str "tnz"

private def condJson? (j : Json) : Dec Lir.Cond := do
  match ← getStr j with
  | "eq" => pure .eq | "ne" => pure .ne | "ult" => pure .ult | "ule" => pure .ule
  | "ugt" => pure .ugt | "uge" => pure .uge | "slt" => pure .slt | "sle" => pure .sle
  | "sgt" => pure .sgt | "sge" => pure .sge | "tz" => pure .tz | "tnz" => pure .tnz
  | s => throw s!"bad Cond: {s}"

private def binOpJson : Lir.BinOp → Json
  | .add => str "add" | .sub => str "sub" | .and => str "and" | .or => str "or"
  | .xor => str "xor" | .mul => str "mul" | .shl => str "shl" | .shr => str "shr"
  | .sar => str "sar" | .rol => str "rol" | .ror => str "ror"
  | .udiv => str "udiv" | .urem => str "urem"

private def binOpJson? (j : Json) : Dec Lir.BinOp := do
  match ← getStr j with
  | "add" => pure .add | "sub" => pure .sub | "and" => pure .and | "or" => pure .or
  | "xor" => pure .xor | "mul" => pure .mul | "shl" => pure .shl | "shr" => pure .shr
  | "sar" => pure .sar | "rol" => pure .rol | "ror" => pure .ror
  | "udiv" => pure .udiv | "urem" => pure .urem
  | s => throw s!"bad BinOp: {s}"

private def ovfJson : Lir.Ovf → Json
  | .addC => str "addC" | .subB => str "subB" | .mulOvf => str "mulOvf"

private def ovfJson? (j : Json) : Dec Lir.Ovf := do
  match ← getStr j with
  | "addC" => pure .addC | "subB" => pure .subB | "mulOvf" => pure .mulOvf
  | s => throw s!"bad Ovf: {s}"

private def limbOpJson : Lir.LimbOp → Json
  | .mulWide64 a b => arr [str "mw", argJson a, argJson b]
  | .divWide64 hi lo d => arr [str "dw", argJson hi, argJson lo, argJson d]
  | .addCarry64 a b c => arr [str "ac", argJson a, argJson b, argJson c]
  | .subBorrow64 a b c => arr [str "sb", argJson a, argJson b, argJson c]

private def limbOpJson? (j : Json) : Dec Lir.LimbOp := do
  match ← getArr j with
  | [.str "mw", a, b] => return .mulWide64 (← argJson? a) (← argJson? b)
  | [.str "dw", hi, lo, d] => return .divWide64 (← argJson? hi) (← argJson? lo) (← argJson? d)
  | [.str "ac", a, b, c] => return .addCarry64 (← argJson? a) (← argJson? b) (← argJson? c)
  | [.str "sb", a, b, c] => return .subBorrow64 (← argJson? a) (← argJson? b) (← argJson? c)
  | _ => throw s!"bad Lir.LimbOp: {j.compress}"

private def rhsJson : Lir.Rhs → Json
  | .arg a => arr [str "a", argJson a]
  | .bin o w a b => arr [str "b", binOpJson o, widthJson w, argJson a, argJson b]
  | .load w e m => arr [str "l", widthJson w, extJson e, addrJson m]
  | .addr m => arr [str "m", addrJson m]
  | .select c w a b t f =>
    arr [str "s", condJson c, widthJson w, argJson a, argJson b, argJson t, argJson f]
  | .test c w a b => arr [str "t", condJson c, widthJson w, argJson a, argJson b]
  | .bsr64 a => arr [str "r", argJson a]

private def rhsJson? (j : Json) : Dec Lir.Rhs := do
  match ← getArr j with
  | [.str "a", a] => .arg <$> argJson? a
  | [.str "b", o, w, a, b] => return .bin (← binOpJson? o) (← widthJson? w) (← argJson? a) (← argJson? b)
  | [.str "l", w, e, m] => return .load (← widthJson? w) (← extJson? e) (← addrJson? m)
  | [.str "m", m] => .addr <$> addrJson? m
  | [.str "s", c, w, a, b, t, f] =>
    return .select (← condJson? c) (← widthJson? w) (← argJson? a) (← argJson? b) (← argJson? t) (← argJson? f)
  | [.str "t", c, w, a, b] => return .test (← condJson? c) (← widthJson? w) (← argJson? a) (← argJson? b)
  | [.str "r", a] => .bsr64 <$> argJson? a
  | _ => throw s!"bad Lir.Rhs: {j.compress}"

private def stmtJson : Lir.Stmt → Json
  | .assign x r => arr [str "a", nat x, rhsJson r]
  | .limb r1 r2 op => arr [str "l", nat r1, nat r2, limbOpJson op]
  | .store w m a => arr [str "s", widthJson w, addrJson m, argJson a]
  | .call rs f as => arr [str "c", arr (rs.map nat), nat f, arr (as.map argJson)]

private def stmtJson? (j : Json) : Dec Lir.Stmt := do
  match ← getArr j with
  | [.str "a", x, r] => return .assign (← getNat x) (← rhsJson? r)
  | [.str "l", r1, r2, op] => return .limb (← getNat r1) (← getNat r2) (← limbOpJson? op)
  | [.str "s", w, m, a] => return .store (← widthJson? w) (← addrJson? m) (← argJson? a)
  | [.str "c", rs, f, as] => return .call (← nats rs) (← getNat f) (← listOf argJson? as)
  | _ => throw s!"bad Lir.Stmt: {j.compress}"

private def edgeJson (e : Lir.Edge) : Json :=
  arr [nat e.target, arr (e.args.map argJson)]

private def edgeJson? (j : Json) : Dec Lir.Edge := do
  match ← getArr j with
  | [t, as] => return { target := ← getNat t, args := ← listOf argJson? as }
  | _ => throw s!"bad Lir.Edge: {j.compress}"

private def resourceJson : Sem.Resource → Json
  | .heap => str "heap" | .stack => str "stack" | .natOverflow => str "natOverflow"

private def resourceJson? (j : Json) : Dec Sem.Resource := do
  match ← getStr j with
  | "heap" => pure .heap | "stack" => pure .stack | "natOverflow" => pure .natOverflow
  | s => throw s!"bad Resource: {s}"

private def termJson : Lir.Term → Json
  | .jump e => arr [str "j", edgeJson e]
  | .br c w a b t f => arr [str "b", condJson c, widthJson w, argJson a, argJson b, edgeJson t, edgeJson f]
  | .brOvf o x a b ok ovf => arr [str "o", ovfJson o, nat x, argJson a, argJson b, edgeJson ok, edgeJson ovf]
  | .ret as => arr [str "r", arr (as.map argJson)]
  | .tail f as => arr [str "t", nat f, arr (as.map argJson)]
  | .fail r => arr [str "f", resourceJson r]
  | .trap => str "x"

private def termJson? : Json → Dec Lir.Term
  | .str "x" => pure .trap
  | j => do
    match ← getArr j with
    | [.str "j", e] => .jump <$> edgeJson? e
    | [.str "b", c, w, a, b, t, f] =>
      return .br (← condJson? c) (← widthJson? w) (← argJson? a) (← argJson? b) (← edgeJson? t) (← edgeJson? f)
    | [.str "o", o, x, a, b, ok, ovf] =>
      return .brOvf (← ovfJson? o) (← getNat x) (← argJson? a) (← argJson? b) (← edgeJson? ok) (← edgeJson? ovf)
    | [.str "r", as] => .ret <$> listOf argJson? as
    | [.str "t", f, as] => return .tail (← getNat f) (← listOf argJson? as)
    | [.str "f", r] => .fail <$> resourceJson? r
    | _ => throw s!"bad Lir.Term: {j.compress}"

private def blockJson (b : Lir.Block) : Json :=
  arr [arr (b.params.map nat), arr (b.body.toList.map stmtJson), termJson b.term, Json.bool b.cold]

private def blockJson? (j : Json) : Dec Lir.Block := do
  match ← getArr j with
  | [ps, body, term, cold] =>
    return { params := ← nats ps
             body := (← listOf stmtJson? body).toArray
             term := ← termJson? term
             cold := ← getBool cold }
  | _ => throw s!"bad Lir.Block: {j.compress}"

private def convJson : Lir.Conv → Json
  | .internal => str "i"
  | .sysvExport sym => arr [str "e", str sym]

private def convJson? : Json → Dec Lir.Conv
  | .str "i" => pure .internal
  | j => do
    match ← getArr j with
    | [.str "e", .str sym] => pure (.sysvExport sym)
    | _ => throw s!"bad Lir.Conv: {j.compress}"

private def funcJson (f : Lir.Func) : Json :=
  arr [str f.name, arr (f.params.map nat), nat f.results, arr (f.blocks.toList.map blockJson), convJson f.conv]

private def funcJson? (j : Json) : Dec Lir.Func := do
  match ← getArr j with
  | [name, ps, res, bs, conv] =>
    return { name := ← getStr name
             params := ← nats ps
             results := ← getNat res
             blocks := (← listOf blockJson? bs).toArray
             conv := ← convJson? conv }
  | _ => throw s!"bad Lir.Func: {j.compress}"

def lirProgramJson (p : Lir.Program) : Json :=
  arr [arr (p.funcs.toList.map funcJson), nat p.main]

def lirProgramJson? (j : Json) : Dec Lir.Program := do
  match ← getArr j with
  | [fs, m] => return { funcs := (← listOf funcJson? fs).toArray, main := ← getNat m }
  | _ => throw s!"bad Lir.Program: {j.compress}"

/-! ### `Lir.Opt.ProgPlan` JSON -/

private def symExprJson : Lir.Opt.SymExpr → Json
  | .reg x => arr [str "r", nat x]
  | .imm w => arr [str "i", wordJson w]
  | .ctx => str "c"
  | .bin o w a b => arr [str "b", binOpJson o, widthJson w, symExprJson a, symExprJson b]
  | .select c w a b t f =>
    arr [str "s", condJson c, widthJson w, symExprJson a, symExprJson b, symExprJson t, symExprJson f]
  | .test c w a b => arr [str "t", condJson c, widthJson w, symExprJson a, symExprJson b]
  | .bsr64 a => arr [str "g", symExprJson a]
  | .mulHi a b => arr [str "mh", symExprJson a, symExprJson b]
  | .divQ hi lo d => arr [str "dq", symExprJson hi, symExprJson lo, symExprJson d]
  | .divR hi lo d => arr [str "dr", symExprJson hi, symExprJson lo, symExprJson d]
  | .addCLo a b c => arr [str "al", symExprJson a, symExprJson b, symExprJson c]
  | .addCHi a b c => arr [str "ah", symExprJson a, symExprJson b, symExprJson c]
  | .subBLo a b c => arr [str "sl", symExprJson a, symExprJson b, symExprJson c]
  | .subBHi a b c => arr [str "sh", symExprJson a, symExprJson b, symExprJson c]
  | .load snap w e a => arr [str "l", nat snap, widthJson w, extJson e, symExprJson a]

private def symExprJson? : Nat → Json → Dec Lir.Opt.SymExpr
  | 0, _ => throw "SymExpr nesting exceeds limit"
  | _ + 1, .str "c" => pure .ctx
  | fuel + 1, j => do
    match ← getArr j with
    | [.str "r", x] => .reg <$> getNat x
    | [.str "i", w] => .imm <$> wordJson? w
    | [.str "b", o, w, a, b] =>
      return .bin (← binOpJson? o) (← widthJson? w) (← symExprJson? fuel a) (← symExprJson? fuel b)
    | [.str "s", c, w, a, b, t, f] =>
      return .select (← condJson? c) (← widthJson? w) (← symExprJson? fuel a) (← symExprJson? fuel b)
        (← symExprJson? fuel t) (← symExprJson? fuel f)
    | [.str "t", c, w, a, b] =>
      return .test (← condJson? c) (← widthJson? w) (← symExprJson? fuel a) (← symExprJson? fuel b)
    | [.str "g", a] => .bsr64 <$> symExprJson? fuel a
    | [.str "mh", a, b] => return .mulHi (← symExprJson? fuel a) (← symExprJson? fuel b)
    | [.str "dq", hi, lo, d] =>
      return .divQ (← symExprJson? fuel hi) (← symExprJson? fuel lo) (← symExprJson? fuel d)
    | [.str "dr", hi, lo, d] =>
      return .divR (← symExprJson? fuel hi) (← symExprJson? fuel lo) (← symExprJson? fuel d)
    | [.str "al", a, b, c] =>
      return .addCLo (← symExprJson? fuel a) (← symExprJson? fuel b) (← symExprJson? fuel c)
    | [.str "ah", a, b, c] =>
      return .addCHi (← symExprJson? fuel a) (← symExprJson? fuel b) (← symExprJson? fuel c)
    | [.str "sl", a, b, c] =>
      return .subBLo (← symExprJson? fuel a) (← symExprJson? fuel b) (← symExprJson? fuel c)
    | [.str "sh", a, b, c] =>
      return .subBHi (← symExprJson? fuel a) (← symExprJson? fuel b) (← symExprJson? fuel c)
    | [.str "l", snap, w, e, a] =>
      return .load (← getNat snap) (← widthJson? w) (← extJson? e) (← symExprJson? fuel a)
    | _ => throw s!"bad SymExpr: {j.compress}"

private def pfactJson (f : Lir.Opt.PFact) : Json :=
  arr [condJson f.cond, widthJson f.width, symExprJson f.lhs, symExprJson f.rhs, Json.bool f.result]

private def pfactJson? (j : Json) : Dec Lir.Opt.PFact := do
  match ← getArr j with
  | [c, w, l, r, res] =>
    return { cond := ← condJson? c
             width := ← widthJson? w
             lhs := ← symExprJson? maxDecodeDepth l
             rhs := ← symExprJson? maxDecodeDepth r
             result := ← getBool res }
  | _ => throw s!"bad PFact: {j.compress}"

private def blockInvJson (inv : Lir.Opt.BlockInv) : Json :=
  arr [
    arr (inv.srcDef.map nat),
    arr (inv.tgtOf.map fun (y, e) => arr [nat y, symExprJson e]),
    arr (inv.srcEq.map fun (x, e) => arr [nat x, symExprJson e]),
    arr (inv.facts.map pfactJson)]

private def blockInvJson? (j : Json) : Dec Lir.Opt.BlockInv := do
  match ← getArr j with
  | [sd, to_, se, fs] =>
    return { srcDef := ← nats sd
             tgtOf := ← listOf (pair getNat (symExprJson? maxDecodeDepth)) to_
             srcEq := ← listOf (pair getNat (symExprJson? maxDecodeDepth)) se
             facts := ← listOf pfactJson? fs }
  | _ => throw s!"bad BlockInv: {j.compress}"

private def blockPlanJson (bp : Lir.Opt.BlockPlan) : Json :=
  arr [nat bp.target, blockInvJson bp.entryInv, arr (bp.afterCalls.map blockInvJson)]

private def blockPlanJson? (j : Json) : Dec Lir.Opt.BlockPlan := do
  match ← getArr j with
  | [t, ei, ac] =>
    return { target := ← getNat t
             entryInv := ← blockInvJson? ei
             afterCalls := ← listOf blockInvJson? ac }
  | _ => throw s!"bad BlockPlan: {j.compress}"

private def funcPlanJson (fp : Lir.Opt.FuncPlan) : Json :=
  arr (fp.blocks.toList.map (optJson blockPlanJson))

private def funcPlanJson? (j : Json) : Dec Lir.Opt.FuncPlan := do
  return { blocks := (← listOf (optJson? blockPlanJson?) j).toArray }

def progPlanJson (p : Lir.Opt.ProgPlan) : Json :=
  arr (p.funcs.toList.map (optJson funcPlanJson))

def progPlanJson? (j : Json) : Dec Lir.Opt.ProgPlan := do
  return { funcs := (← listOf (optJson? funcPlanJson?) j).toArray }

/-! ### Top-level `BigNatReplayCert` JSON (`"ixcc/bignat-cert/1"`) -/

def toJson (c : BigNatReplayCert) : Json :=
  Json.mkObj [
    ("format", str formatTag),
    ("base", CertJson.cert c.base),
    ("rep", repCertJson c.rep),
    ("bigNatLibDigest", str c.bigNatLibDigest.toHex),
    ("optLir", optJson lirProgramJson c.optLir),
    ("optPlan", optJson progPlanJson c.optPlan)]

def ofJson (j : Json) : Dec BigNatReplayCert := do
  let fmt ← getStr (← field j "format")
  unless fmt == formatTag do
    throw s!"bignat.cert: unsupported format {fmt}"
  let base ← CertJson.cert? (← field j "base")
  let rep ← repCertJson? (← field j "rep")
  let digestHex ← getStr (← field j "bigNatLibDigest")
  let some bigNatLibDigest := Ixon.Address.fromString digestHex
    | throw s!"bignat.cert: invalid bigNatLibDigest {digestHex}"
  let optLir ← optJson? lirProgramJson? (← field j "optLir")
  let optPlan ← optJson? progPlanJson? (← field j "optPlan")
  if optLir.isNone && optPlan.isSome then
    throw "bignat.cert: optPlan provided without optLir"
  pure { base, rep, bigNatLibDigest, optLir, optPlan }

end Codec

def BigNatReplayCert.toJson (c : BigNatReplayCert) : Json := Codec.toJson c

def BigNatReplayCert.ofJson (j : Json) : Except String BigNatReplayCert := Codec.ofJson j

def BigNatReplayCert.toText (c : BigNatReplayCert) : String := c.toJson.compress

def BigNatReplayCert.ofText (text : String) : Except String BigNatReplayCert := do
  CertJson.checkJsonText text
  let json ← Json.parse text
  BigNatReplayCert.ofJson json

def BigNatReplayCert.parse (text : String) : Except Err BigNatReplayCert :=
  (BigNatReplayCert.ofText text).mapError fun message =>
    { stage := .cert, code := "cert.parse", message }

def BigNatReplayCert.toFile (c : BigNatReplayCert) : String := c.toText ++ "\n"

structure BigNatReplayCert.Read where
  text : String
  cert : BigNatReplayCert
  read : BigNatReplayCert.parse text = .ok cert

def BigNatReplayCert.readBack (c : BigNatReplayCert) : Except Err BigNatReplayCert.Read :=
  let text := c.toFile
  match h : BigNatReplayCert.parse text with
  | .ok d => .ok ⟨text, d, h⟩
  | .error e => .error e

/-! ## Certified `--bignat` Replay Pipeline -/

/-- Front-half result of certified `--bignat` replay, from `Recheck.front` through
`Rt.BigNat.lowerRepBig` and critical-edge splitting + `Lir.Program.check`. -/
structure BigNatFront where
  src : Src.Program
  checked : Src.Relevance.Checked
  lam : Lam.Program
  info : Lam.Erase.Array.ArrayEraseInfo
  anf : Anf.Program
  fir : Fir.Program
  own : Own.Program
  cfg : Cfg.Program
  /-- Raw `Rt.BigNat.lowerRepBig` output before `splitCriticalEdges`. -/
  lowered0 : Rt.Lowered
  /-- Final critical-edge-split, `Lir.Program.check`-verified lowered output. -/
  lowered : Rt.Lowered

/-- Covered inputs of a `BigNatFront` under `base : Recheck.Cert` (`Recheck.Covered`). -/
def BigNatFront.Covered (f : BigNatFront) (c : Recheck.Cert) : Nat × List Nat → Prop :=
  Recheck.Covered c.mid f.src f.lam f.anf

/-- Full artifact produced by certified `--bignat` replay (`BigNatReplay.run`). -/
structure BigNatArtifact where
  front : BigNatFront
  finalLir : Lir.Program
  xv : Xv.VProgram
  xl : Xv.LProgram
  backend : Backend.Artifact
  roots : List Recheck.Root

def BigNatArtifact.object (a : BigNatArtifact) : ByteArray := a.backend.object
def BigNatArtifact.bytes (a : BigNatArtifact) : List UInt8 := a.object.data.toList
abbrev BigNatArtifact.blocks (a : BigNatArtifact) : Nat := a.backend.stacked.program.blocks.size

/-- **Certified `--bignat` provenance** (lowering `bigNatLowering = 4`, pass policy
`1` or `optPassPolicy = 2` — ZERO `uncertifiedPolicyBit`). -/
def bigNatProvenance (cfg : Config) (f : BigNatFront) (hasOpt : Bool) : X86.ELF.Provenance :=
  cfg.provenance.getD
    (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default)
      Recheck.bigNatLowering (if hasOpt then Recheck.optPassPolicy else 1))

/-- Every default `bigNatProvenance` has `uncertifiedPolicyBit = 0` (`provenanceCovered = true`). -/
theorem bigNatProvenance_covered (cfg : Config) (f : BigNatFront) (hasOpt : Bool)
    (hnone : cfg.provenance = none) :
    Recheck.provenanceCovered (bigNatProvenance cfg f hasOpt) = true := by
  simp only [bigNatProvenance, hnone, Option.getD_none, Recheck.provenanceCovered,
    Recheck.optPassPolicy, Recheck.uncertifiedPolicyBit]
  cases hasOpt <;> decide

/-- Backend configuration for certified `--bignat` replay. -/
def bigNatBackendConfig (cfg : Config) (f : BigNatFront) (cert : BigNatReplayCert) : Backend.Config :=
  { f.lowered.config (bigNatProvenance cfg f cert.optLir.isSome) with
    layouts := some cert.base.frames
    order := some cert.base.order
    env := cfg.env }

/-- Validate the optional LIR optimization certificate against lowered program `p`. -/
def checkOptPart (p : Lir.Program) (optLir : Option Lir.Program) (optPlan : Option Lir.Opt.ProgPlan) :
    Except Err Lir.Program :=
  match optLir, optPlan with
  | none, none => .ok p
  | none, some _ =>
      .error { stage := .cert, code := "bignat.opt",
               message := "bignat.replay: optPlan supplied without optLir" }
  | some q, plan => OptReplay.checkOptCert p q plan

/-- Post-erasure stages of certified `--bignat` front-half replay (`anfOf → Fir.lowerArr →
Fir.Rep.{check,checkWithArrays} → Own.immortal → Cfg.lower → checkParams →
checkArrayAnalyses → Rt.BigNat.lowerRepBig → splitCriticalEdges → Lir.Program.check`). -/
def runFrontAfterErase (cfg : Config) (lib : Rt.BigNat.CompiledBigNatLib)
    (cert : BigNatReplayCert) (src : Src.Program) (checked : Src.Relevance.Checked)
    (lam : Lam.Program) (info : Lam.Erase.Array.ArrayEraseInfo) : Except Err BigNatFront := do
  let anf ← Recheck.anfOf cert.base src lam
  let fir ← (Fir.lowerArr anf).mapError Err.ofFir
  let repOk :=
    if cert.rep.hasArrays then Fir.Rep.checkWithArrays fir cert.rep
    else Fir.Rep.check fir cert.rep
  unless repOk do
    throw { stage := .fir, code := "fir.rep",
            message := "bignat.replay: Fir.Rep certificate check failed" }
  let own := Own.immortal fir
  let C := Cfg.lower own
  Recheck.checkParams cfg C (C.exports.zipIdx.map fun (fn, i) => (i, fn))
  (Rt.LowerRep.checkArrayAnalyses cert.rep C).mapError Err.ofRt
  let lowered0 ← (Rt.BigNat.lowerRepBig { names := cfg.names } lib cert.rep C).mapError Err.ofRt
  let prog0 := lowered0.program.splitCriticalEdges
  match prog0.check with
  | .ok () => pure ()
  | .error e => throw { stage := .rt, code := "rt.lir", message := toString e }
  let lowered : Rt.Lowered := { lowered0 with program := prog0 }
  pure { src, checked, lam, info, anf, fir, own, cfg := C, lowered0, lowered }

/-- **Certified `--bignat` front-half replay**: verifies the compiled `BigNat` library
digest, replays `Recheck.front → Lam.erase / Lam.Erase.Array.eraseWithArrays →
Recheck.anfOf → Fir.lowerArr → Fir.Rep.{check,checkWithArrays} → Own.immortal →
Cfg.lower → Recheck.checkParams → Rt.LowerRep.checkArrayAnalyses →
Rt.BigNat.lowerRepBig → splitCriticalEdges → Lir.Program.check`. -/
def runFront (cfg : Config) (lib : Rt.BigNat.CompiledBigNatLib) (P : Src.Program)
    (cert : BigNatReplayCert) : Except Err BigNatFront := do
  unless bigNatLibDigest lib == cert.bigNatLibDigest do
    throw { stage := .cert, code := "bignat.digest",
            message := s!"bignat.replay: BigNat library digest mismatch (expected {cert.bigNatLibDigest.toHex}, got {(bigNatLibDigest lib).toHex})" }
  let (src, checked) ← Recheck.front cfg P cert.base
  let (lam, _, info) ←
    if cert.rep.hasArrays then
      (Lam.Erase.Array.eraseWithArrays src checked .fixed [] none).mapError Err.ofErase
    else do
      let (l, st) ← (Lam.erase src checked).mapError Err.ofErase
      pure (l, st, {})
  runFrontAfterErase cfg lib cert src checked lam info

/-- **Certified `--bignat` full replay**: replays `runFront`, validates any optional
`Lir.Opt` certificate via `checkOptPart`, selects Xv, validates and applies register
allocation, lays out & validates the typed x86-64 program, checks symbol distinctness,
and finishes the checked ELF64 object with certified provenance (`bigNatProvenance`). -/
def run (cfg : Config) (lib : Rt.BigNat.CompiledBigNatLib) (P : Src.Program)
    (cert : BigNatReplayCert) : Except Err BigNatArtifact := do
  let f ← runFront cfg lib P cert
  let finalLir ← checkOptPart f.lowered.program cert.optLir cert.optPlan
  let xv ← (Xv.Select.select finalLir).mapError Err.ofSelect
  (Xv.Validate.program cfg.env xv cert.base.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv cert.base.alloc).mapError fun msg =>
    { stage := .alloc, code := "alloc.apply", message := msg }
  let bcfg := bigNatBackendConfig cfg f cert
  let (stacked, program, exports) ← (Backend.lay xl bcfg).mapError Err.ofBackend
  Recheck.checkSymbols stacked.exports
  let backend ← (Backend.finish xl.main stacked program exports
    (bigNatProvenance cfg f cert.optLir.isSome)).mapError Err.ofBackend
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.exports.zip f.lowered.roots))
  let roots := Recheck.rootsOf cfg f.src f.cfg f.lowered rows
  pure { front := f, finalLir, xv, xl, backend, roots }

/-! ## Structural & Zero-`natOverflow` Lemmas -/

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- Program-level `splitCriticalEdges` preserves `LirProgramNoOvf`. -/
theorem program_splitCriticalEdges_noNatOverflow {p : Lir.Program}
    (hp : Rt.BigNat.LirProgramNoOvf p) :
    Rt.BigNat.LirProgramNoOvf p.splitCriticalEdges := by
  intro f hf
  unfold Lir.Program.splitCriticalEdges at hf
  simp only [List.mem_map] at hf
  obtain ⟨f0, hf0, rfl⟩ := hf
  exact Rt.BigNat.splitCriticalEdges_noNatOverflow (hp f0 hf0)

private theorem splitCriticalEdges_conv (F : Lir.Func) : F.splitCriticalEdges.conv = F.conv := by
  unfold Lir.Func.splitCriticalEdges
  dsimp only
  split <;> rfl

private theorem splitCriticalEdges_params (F : Lir.Func) : F.splitCriticalEdges.params = F.params := by
  unfold Lir.Func.splitCriticalEdges
  dsimp only
  split <;> rfl

private theorem splitCriticalEdges_results (F : Lir.Func) : F.splitCriticalEdges.results = F.results := by
  unfold Lir.Func.splitCriticalEdges
  dsimp only
  split <;> rfl

/-- `Lir.Program.splitCriticalEdges` preserves every function's calling convention,
parameters, and result count at its exact `FunId`. -/
theorem splitCriticalEdges_func {p : Lir.Program} {g : Lir.FunId} {F : Lir.Func}
    (hF : p.funcs[g]? = some F) :
    p.splitCriticalEdges.funcs[g]? = some F.splitCriticalEdges ∧
    F.splitCriticalEdges.conv = F.conv ∧
    F.splitCriticalEdges.params = F.params ∧
    F.splitCriticalEdges.results = F.results := by
  refine ⟨?_, splitCriticalEdges_conv F, splitCriticalEdges_params F, splitCriticalEdges_results F⟩
  rw [Lir.Program.splitCriticalEdges_eq]
  simp [hF]

private theorem arrayPrimFuncBig_iface {arrBase : Fir.FunId} {f : Fir.FunId} {fd : Cfg.Fun}
    {fc : Fir.Rep.FunCert} {spec : Fir.Rep.ArrayPrimSpec} {conv : Lir.Conv} {F : Lir.Func}
    (h : Rt.BigNat.arrayPrimFuncBig arrBase f fd fc spec conv = .ok F) :
    F.conv = conv ∧ F.params.length = fd.params.length ∧ F.results = 1 := by
  unfold Rt.BigNat.arrayPrimFuncBig at h
  cases hb0 : fd.blocks.head? with
  | none => simp [hb0, throw, throwThe, MonadExceptOf.throw] at h
  | some b0 =>
    simp only [hb0] at h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    simp only [bind, Except.bind] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨splitCriticalEdges_conv _, ?_, splitCriticalEdges_results _⟩
      rw [splitCriticalEdges_params, List.length_map]
      simp [Cfg.Fun.params, hb0]
    · simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem functionRawRepBig_params_len {T : Rt.Lower.Tables} {procs : Rt.BigNat.BigNatProcs}
    {cert : Fir.Rep.Cert} {f : Fir.FunId} {fd : Cfg.Fun}
    {sc : Rt.LowerRep.StrCtx} {bc : Rt.BigNat.BigNatLitCtx} {rc : Rt.LowerRep.RcCtx}
    {params : List Lir.VReg} {raw : List Lir.Block}
    (h : Rt.BigNat.functionRawRepBig T procs cert f fd sc bc rc = .ok (params, raw)) :
    params.length = fd.params.length := by
  unfold Rt.BigNat.functionRawRepBig at h
  cases hb0 : fd.blocks.head? with
  | none => simp [hb0, throw, throwThe, MonadExceptOf.throw] at h
  | some b0 =>
    simp only [hb0] at h
    cases hmis : Rt.Lower.misordered fd with
    | some _ => simp [hmis, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | none =>
      simp only [hmis] at h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hpar, -⟩ := h
      rw [← hpar]
      simp only [Cfg.Fun.params, hb0]
      split <;> simp

private theorem functionRepBig_iface {T : Rt.Lower.Tables} {procs : Rt.BigNat.BigNatProcs}
    {cert : Fir.Rep.Cert} {f : Fir.FunId} {fd : Cfg.Fun} {conv : Lir.Conv}
    {sc : Rt.LowerRep.StrCtx} {bc : Rt.BigNat.BigNatLitCtx} {rc : Rt.LowerRep.RcCtx} {F : Lir.Func}
    (h : Rt.BigNat.functionRepBig T procs cert f fd conv sc bc rc = .ok F) :
    F.conv = conv ∧ F.params.length = fd.params.length ∧ F.results = 1 := by
  unfold Rt.BigNat.functionRepBig at h
  have hnonArr :
      (do
        let (params, raw) ← Rt.BigNat.functionRawRepBig T procs cert f fd sc bc rc
        let seen := Rt.Lower.reachable raw
        unless Rt.Lower.reachClosed raw seen do
          throw (Rt.Error.internal f "a reached block has an unreached successor")
        pure (Lir.Func.splitCriticalEdges
          { name := s!"f{f}", params, results := 1,
            blocks := (Rt.Lower.pruneWith seen raw).toArray, conv })) = .ok F →
      F.conv = conv ∧ F.params.length = fd.params.length ∧ F.results = 1 := by
    intro h0
    obtain ⟨⟨params, raw⟩, hraw, h0⟩ := except_bind_ok h0
    simp only [bind, Except.bind] at h0
    split at h0
    · simp only [pure, Except.pure, Except.ok.injEq] at h0
      subst h0
      exact ⟨splitCriticalEdges_conv _,
        by rw [splitCriticalEdges_params]; exact functionRawRepBig_params_len hraw,
        splitCriticalEdges_results _⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h0
  cases hrc : rc.enabled with
  | false =>
    simp only [hrc, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    exact hnonArr h
  | true =>
    simp only [hrc, ↓reduceIte] at h
    cases hsp : cert.arrayPrims.get? f with
    | some spec =>
      simp only [hsp] at h
      exact arrayPrimFuncBig_iface h
    | none =>
      simp only [hsp, bind, Except.bind, pure, Except.pure] at h
      exact hnonArr h

private theorem functionsRepBig_spec {T : Rt.Lower.Tables} {procs : Rt.BigNat.BigNatProcs}
    {cert : Fir.Rep.Cert} {P : Cfg.Program} {roots : List (Fir.FunId × String)}
    {fs : List Nat} {sc : Rt.LowerRep.StrCtx} {bc : Rt.BigNat.BigNatLitCtx} {rc : Rt.LowerRep.RcCtx}
    {funcs : List Lir.Func}
    (h : Rt.BigNat.functionsRepBig T procs cert P roots fs sc bc rc = .ok funcs) :
    funcs.length = fs.length ∧
    ∀ (i : Nat) (f : Fir.FunId), fs[i]? = some f →
      ∃ (fd : Cfg.Fun) (F : Lir.Func), P.fun? f = some fd ∧ funcs[i]? = some F ∧
        F.conv = (match roots.lookup f with | some s => .sysvExport s | none => .internal) ∧
        F.params.length = fd.params.length ∧ F.results = 1 := by
  induction fs generalizing funcs with
  | nil =>
    unfold Rt.BigNat.functionsRepBig at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun _ _ hi => by cases hi⟩
  | cons f fs ih =>
    unfold Rt.BigNat.functionsRepBig at h
    cases hfd : P.fun? f with
    | none => simp [hfd, throw, throwThe, MonadExceptOf.throw] at h
    | some fd =>
      simp only [hfd] at h
      obtain ⟨F, hF, h⟩ := except_bind_ok h
      obtain ⟨rest, hrest, h⟩ := except_bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hlen, hall⟩ := ih hrest
      obtain ⟨hconv, hpar, hres⟩ := functionRepBig_iface hF
      refine ⟨by simp [hlen], fun i fn hi => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact ⟨fd, F, hfd, rfl, hconv, hpar, hres⟩
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hi ⊢
        exact hall i' fn hi

private theorem lookup_dedup_roots (named : List (Fir.FunId × String)) {r : Nat} {fn : Fir.FunId}
    {sym : String}
    (hr : (named.map fun (f, s) => (f, (named.lookup f).getD s))[r]? = some (fn, sym)) :
    (named.map fun (f, s) => (f, (named.lookup f).getD s)).lookup fn = some sym := by
  have hmem : (fn, sym) ∈ named.map fun (f, s) => (f, (named.lookup f).getD s) :=
    List.mem_of_getElem? hr
  rw [List.mem_map] at hmem
  obtain ⟨⟨f0, s0⟩, hmem0, heq⟩ := hmem
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  have hlk : ∃ s1, named.lookup f0 = some s1 := by
    clear hr
    induction named with
    | nil => cases hmem0
    | cons hd tl ih =>
      simp only [List.lookup]
      cases hbeq : (f0 == hd.1) with
      | true => exact ⟨hd.2, rfl⟩
      | false =>
        rcases List.mem_cons.mp hmem0 with rfl | htl
        · simp at hbeq
        · exact ih htl
  obtain ⟨s1, hs1⟩ := hlk
  have hmapLk : ∀ (xs : List (Fir.FunId × String)) (v : String),
      xs.lookup f0 = some v →
      (xs.map fun (f, s) => (f, (named.lookup f).getD s)).lookup f0 = some ((named.lookup f0).getD v) := by
    intro xs
    induction xs with
    | nil => intro _ hx; cases hx
    | cons hd tl ih =>
      intro v hx
      simp only [List.map_cons, List.lookup] at hx ⊢
      cases hbeq : (f0 == hd.1) with
      | true =>
        simp only [hbeq] at hx
        cases hx
        have hfeq : f0 = hd.1 := beq_iff_eq.mp hbeq
        rw [hfeq]
      | false =>
        simp only [hbeq] at hx
        exact ih v hx
  simp [hmapLk named s1 hs1, hs1]

/-- `Rt.BigNat.lowerRepBig` preserves the `cx_init` slot (`lo.init = P.size`) and every
root's export symbol and parameter count. -/
theorem lowerRepBig_shape {cfg : Rt.Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {cert : Fir.Rep.Cert} {P : Cfg.Program} {lo : Rt.Lowered}
    (h : Rt.BigNat.lowerRepBig cfg lib cert P = .ok lo) :
    lo.init = P.size ∧
    lo.roots.map Prod.fst = P.exports ∧
    lo.program.funcs[lo.init]? = some Rt.Procs.cxInit ∧
    (∀ {r : Nat} {fn : Fir.FunId} {sym : String}, lo.roots[r]? = some (fn, sym) → fn < P.size →
      ∃ fd F, P.fun? fn = some fd ∧ lo.program.funcs[fn]? = some F ∧
        F.conv = .sysvExport sym ∧ F.params.length = fd.params.length ∧ F.results = 1) := by
  unfold Rt.BigNat.lowerRepBig at h
  cases hmain : P.exports.head? with
  | none => simp [hmain, throw, throwThe, MonadExceptOf.throw] at h
  | some main =>
    simp only [hmain] at h
    cases hrange : P.funs.toList.find? (P.size ≤ ·.1) with
    | some _ => simp [hrange, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | none =>
      simp only [hrange] at h
      obtain ⟨wp, hwrap, h⟩ := except_bind_ok h
      obtain ⟨funcs, hfuncs, h⟩ := except_bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hlen, hall⟩ := functionsRepBig_spec hfuncs
      simp only [List.length_range] at hlen
      refine ⟨rfl, ?_, ?_, ?_⟩
      · simp [List.map_map, Function.comp_def]
      · show (funcs ++ [Rt.Procs.cxInit, _, _] ++ _ ++ _ ++ _ ++ _).toArray[P.size]? = _
        rw [List.getElem?_toArray, List.append_assoc, List.append_assoc, List.append_assoc,
          List.append_assoc, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        rfl
      · intro r fn sym hr hlt
        have hrg : (List.range P.size)[fn]? = some fn := by
          rw [List.getElem?_range hlt]
        obtain ⟨fd, F, hfd, hF, hconv, hpar, hres⟩ := hall fn fn hrg
        have hlk := lookup_dedup_roots _ hr
        rw [hlk] at hconv
        refine ⟨fd, F, hfd, ?_, hconv, hpar, hres⟩
        show (funcs ++ [Rt.Procs.cxInit, _, _] ++ _ ++ _ ++ _ ++ _).toArray[fn]? = some F
        rw [List.getElem?_toArray, List.append_assoc, List.append_assoc, List.append_assoc,
          List.append_assoc, List.getElem?_append_left (by rw [hlen]; exact hlt)]
        exact hF

/-! ## Soundness Theorems for `BigNatReplay.runFront` and `BigNatReplay.run` -/

private theorem runFrontAfterErase_spec {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {cert : BigNatReplayCert} {src : Src.Program} {checked : Src.Relevance.Checked}
    {lam : Lam.Program} {info : Lam.Erase.Array.ArrayEraseInfo} {f : BigNatFront}
    (h : runFrontAfterErase cfg lib cert src checked lam info = .ok f) :
    f.src = src ∧
    f.checked = checked ∧
    f.lam = lam ∧
    f.info = info ∧
    Recheck.anfOf cert.base f.src f.lam = .ok f.anf ∧
    Fir.lowerArr f.anf = .ok f.fir ∧
    (if cert.rep.hasArrays then Fir.Rep.checkWithArrays f.fir cert.rep
     else Fir.Rep.check f.fir cert.rep) = true ∧
    f.own = Own.immortal f.fir ∧
    f.cfg = Cfg.lower f.own ∧
    Recheck.checkParams cfg f.cfg (f.cfg.exports.zipIdx.map fun (fn, i) => (i, fn)) = .ok () ∧
    Rt.LowerRep.checkArrayAnalyses cert.rep f.cfg = .ok () ∧
    Rt.BigNat.lowerRepBig { names := cfg.names } lib cert.rep f.cfg = .ok f.lowered0 ∧
    f.lowered = { f.lowered0 with program := f.lowered0.program.splitCriticalEdges } ∧
    f.lowered.program.wellFormed = true := by
  unfold runFrontAfterErase at h
  simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h
  cases hanf : Recheck.anfOf cert.base src lam with
  | error e => simp [hanf] at h
  | ok anf =>
    simp only [hanf] at h
    cases hfir : Fir.lowerArr anf with
    | error e => simp [hfir] at h
    | ok fir =>
      simp only [hfir] at h
      cases hrep : (if cert.rep.hasArrays then Fir.Rep.checkWithArrays fir cert.rep
                    else Fir.Rep.check fir cert.rep) with
      | false => simp [hrep, throw, throwThe, MonadExceptOf.throw] at h
      | true =>
        simp only [hrep, ↓reduceIte] at h
        cases hpar : Recheck.checkParams cfg (Cfg.lower (Own.immortal fir))
            ((Cfg.lower (Own.immortal fir)).exports.zipIdx.map fun (fn, i) => (i, fn)) with
        | error e => simp [hpar] at h
        | ok u =>
          simp only [hpar] at h
          cases harr : Rt.LowerRep.checkArrayAnalyses cert.rep (Cfg.lower (Own.immortal fir)) with
          | error e => simp [harr] at h
          | ok u' =>
            simp only [harr] at h
            cases hlow : Rt.BigNat.lowerRepBig { names := cfg.names } lib cert.rep
                (Cfg.lower (Own.immortal fir)) with
            | error e => simp [hlow] at h
            | ok lowered0 =>
              simp only [hlow] at h
              cases hchk : lowered0.program.splitCriticalEdges.check with
              | error e => simp [hchk, throw, throwThe, MonadExceptOf.throw] at h
              | ok u'' =>
                simp only [hchk, Except.ok.injEq] at h
                subst h
                exact ⟨rfl, rfl, rfl, rfl, hanf, hfir, hrep, rfl, rfl,
                  hpar, harr, hlow, rfl,
                  by simp [Lir.Program.wellFormed, hchk, Except.toBool]⟩

/-- Exact specification of `runFront`: extracts every accepted front-half stage. -/
theorem runFront_spec {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {f : BigNatFront}
    (h : runFront cfg lib P cert = .ok f) :
    bigNatLibDigest lib = cert.bigNatLibDigest ∧
    Recheck.front cfg P cert.base = .ok (f.src, f.checked) ∧
    (if cert.rep.hasArrays then
       ∃ st, Lam.Erase.Array.eraseWithArrays f.src f.checked .fixed [] none = .ok (f.lam, st, f.info)
     else
       (∃ st, Lam.erase f.src f.checked = .ok (f.lam, st)) ∧ f.info = {}) ∧
    Recheck.anfOf cert.base f.src f.lam = .ok f.anf ∧
    Fir.lowerArr f.anf = .ok f.fir ∧
    (if cert.rep.hasArrays then Fir.Rep.checkWithArrays f.fir cert.rep
     else Fir.Rep.check f.fir cert.rep) = true ∧
    f.own = Own.immortal f.fir ∧
    f.cfg = Cfg.lower f.own ∧
    Recheck.checkParams cfg f.cfg (f.cfg.exports.zipIdx.map fun (fn, i) => (i, fn)) = .ok () ∧
    Rt.LowerRep.checkArrayAnalyses cert.rep f.cfg = .ok () ∧
    Rt.BigNat.lowerRepBig { names := cfg.names } lib cert.rep f.cfg = .ok f.lowered0 ∧
    f.lowered = { f.lowered0 with program := f.lowered0.program.splitCriticalEdges } ∧
    f.lowered.program.wellFormed = true := by
  unfold runFront at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hdig : (bigNatLibDigest lib == cert.bigNatLibDigest) with
  | false => simp [hdig, throw, throwThe, MonadExceptOf.throw] at h
  | true =>
    simp only [hdig, ↓reduceIte, pure, Except.pure] at h
    have hdigEq : bigNatLibDigest lib = cert.bigNatLibDigest := beq_iff_eq.mp hdig
    cases hfr : Recheck.front cfg P cert.base with
    | error e => simp [hfr] at h
    | ok sc =>
      obtain ⟨src, checked⟩ := sc
      simp only [hfr] at h
      cases ha : cert.rep.hasArrays with
      | true =>
        simp only [ha, ↓reduceIte] at h
        cases her : Lam.Erase.Array.eraseWithArrays src checked .fixed [] none with
        | error e => simp [her] at h
        | ok lsi =>
          obtain ⟨lam, st, info⟩ := lsi
          simp only [her] at h
          obtain ⟨rfl, rfl, rfl, rfl, hanf, hfir, hrep, hown, hcfg, hpar, harr, hlow, hsplit, hwf⟩ :=
            runFrontAfterErase_spec h
          rw [ha] at hrep
          exact ⟨hdigEq, rfl, ⟨st, her⟩, hanf, hfir, hrep, hown, hcfg, hpar, harr, hlow, hsplit, hwf⟩
      | false =>
        simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        cases her : Lam.erase src checked with
        | error e => simp [her] at h
        | ok ls =>
          obtain ⟨lam, st⟩ := ls
          simp only [her] at h
          obtain ⟨rfl, rfl, rfl, hinfo, hanf, hfir, hrep, hown, hcfg, hpar, harr, hlow, hsplit, hwf⟩ :=
            runFrontAfterErase_spec h
          rw [ha] at hrep
          exact ⟨hdigEq, rfl, ⟨⟨st, her⟩, hinfo⟩, hanf, hfir, hrep, hown, hcfg, hpar, harr, hlow, hsplit, hwf⟩

/-- When `noUnboxCIds src .fixed = []`, `Lam.Erase.Array.eraseWithArrays` reduces
definitionally to `Lam.erase`. -/
theorem eraseWithArrays_eq_erase {p : Src.Program} {ch : Src.Relevance.Checked}
    {L : Lam.Program} {st : Lam.Erase.Stats} {info : Lam.Erase.Array.ArrayEraseInfo}
    (hno : Lam.Erase.Array.noUnboxCIds p .fixed = [])
    (h : Lam.Erase.Array.eraseWithArrays p ch .fixed [] none = .ok (L, st, info)) :
    Lam.erase p ch = .ok (L, st) := by
  unfold Lam.Erase.Array.eraseWithArrays at h
  rw [hno] at h
  change (Lam.erase p ch >>= fun (L0, stats) => pure (L0, stats, _)) = .ok (L, st, info) at h
  obtain ⟨⟨L0, stats⟩, her, heq⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, -⟩ := heq
  exact her

/-- **Source-to-Fir refinement for `BigNatReplay.runFront`**: whenever
`cert.rep.hasArrays = false` (every non-array `--bignat` program, even when its
frozen `.ixe` closure contains unused `Array`/`ByteArray` declarations), the Fir
program refines the checked source on every covered input
(`Sem.RefinesOn (f.Covered cert.base) ⟨f.src, f.checked⟩ f.fir`), composing
`Lam.Erase.Proof.erase_refines`, `Recheck.anfOf_refines`, and
`Fir.Proof.lowerArr_refines`. -/
theorem front_fir_refines {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {f : BigNatFront}
    (h : runFront cfg lib P cert = .ok f)
    (hnoArr : cert.rep.hasArrays = false) :
    Sem.RefinesOn (f.Covered cert.base) (⟨f.src, f.checked⟩ : CheckedProgram) f.fir := by
  obtain ⟨-, -, her, hanf, hfir, -⟩ := runFront_spec h
  rw [hnoArr] at her
  obtain ⟨⟨st, her0⟩, -⟩ := her
  exact Sem.RefinesOn.refines_trans (Lam.Erase.Proof.erase_refines her0)
    ((Recheck.anfOf_refines hanf).trans_refines (Fir.Proof.lowerArr_refines hfir))

/-- Direct connection to `Recheck.runFir` and `Recheck.front_fir`: whenever
`cert.rep.hasArrays = false` and `Fir.lower f.anf = .ok f.fir`, `Recheck.runFir`
accepts the exact same front half. -/
theorem front_fir_eq_recheck_runFir {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {f : BigNatFront}
    (h : runFront cfg lib P cert = .ok f)
    (hnoArr : cert.rep.hasArrays = false)
    (hlow : Fir.lower f.anf = .ok f.fir) :
    Recheck.runFir cfg P cert.base =
      .ok { src := f.src, checked := f.checked, lam := f.lam, anf := f.anf, fir := f.fir } := by
  obtain ⟨-, hfr, her, hanf, -⟩ := runFront_spec h
  rw [hnoArr] at her
  obtain ⟨⟨st, her0⟩, -⟩ := her
  unfold Recheck.runFir
  rw [hfr]
  simp only [bind, Except.bind, her0, Except.mapError, hanf, hlow, pure, Except.pure]

/-- **Representation soundness for `BigNatReplay.runFront`**: whenever
`cert.rep.hasArrays = false`, `Fir.Rep.check f.fir cert.rep = true` and every
Fir function call preserves `Fir.Proof.Rep.ValOk` (`Fir.Proof.Rep.run_sound`). -/
theorem front_rep_sound {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {f : BigNatFront}
    (h : runFront cfg lib P cert = .ok f)
    (hnoArr : cert.rep.hasArrays = false)
    {fn : Fir.FunId} {k : Nat} {args : List Fir.Val} {v : Fir.Val}
    (hfn : fn < f.fir.size)
    (hargs : Sem.Forall2 (Fir.Proof.Rep.ValOk cert.rep) (cert.rep.funCert fn).params args)
    (hrun : Fir.run f.fir k fn args = .ok v) :
    Fir.Proof.Rep.ValOk cert.rep (cert.rep.funCert fn).ret v := by
  obtain ⟨-, -, -, -, -, hrep, -⟩ := runFront_spec h
  rw [hnoArr] at hrep
  exact Fir.Proof.Rep.run_sound hrep hfn hargs hrun

/-- **Structural and semantic zero-`natOverflow` for `runFront`**: composing
`Rt.BigNat.lowerRepBig_noNatOverflow`, `program_splitCriticalEdges_noNatOverflow`,
`lirProgramNoOvf_iff_checkEmpty`, and `lirEval_ne_natOverflow`. -/
theorem runFront_noNatOverflow {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {f : BigNatFront}
    (h : runFront cfg lib P cert = .ok f)
    (hlib : ∀ fn ∈ lib.funcs, Rt.BigNat.LirFuncNoOvf fn) :
    Rt.BigNat.LirProgramNoOvf f.lowered0.program ∧
    Rt.BigNat.LirProgramNoOvf f.lowered.program ∧
    BigNat.Bootstrap.checkLirHasNoNatOverflow f.lowered.program = [] ∧
    (∀ g k args mem ctx,
      Lir.eval { f.lowered.program with main := g } k args mem ctx ≠ .resource .natOverflow) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlow, hsplit, -⟩ := runFront_spec h
  have h0 : Rt.BigNat.LirProgramNoOvf f.lowered0.program :=
    Rt.BigNat.lowerRepBig_noNatOverflow hlow hlib
  have h1 : Rt.BigNat.LirProgramNoOvf f.lowered.program := by
    rw [hsplit]
    exact program_splitCriticalEdges_noNatOverflow h0
  refine ⟨h0, h1, (Rt.BigNat.lirProgramNoOvf_iff_checkEmpty _).mp h1, ?_⟩
  intro g k args mem ctx
  have hg : Rt.BigNat.LirProgramNoOvf { f.lowered.program with main := g } := h1
  exact Rt.BigNat.lirEval_ne_natOverflow hg k args mem ctx

/-- Specification of `checkOptPart`. -/
theorem checkOptPart_spec {p q : Lir.Program} {optLir : Option Lir.Program}
    {optPlan : Option Lir.Opt.ProgPlan}
    (h : checkOptPart p optLir optPlan = .ok q) :
    (optLir = none ∧ optPlan = none ∧ q = p) ∨
    (∃ q0, optLir = some q0 ∧ q = q0 ∧ q.wellFormed = true ∧
      ∃ plan, Lir.Opt.checkProgramWithPlan p q plan = true) := by
  unfold checkOptPart at h
  cases optLir with
  | none =>
    cases optPlan with
    | none =>
      simp only [Except.ok.injEq] at h
      exact .inl ⟨rfl, rfl, h.symm⟩
    | some _ => cases h
  | some q0 =>
    obtain ⟨hq, hwf, plan, hplan⟩ := OptReplay.checkOptCert_spec h
    exact .inr ⟨q0, rfl, hq, hwf, plan, hplan⟩

/-- `checkOptPart` preserves every function's calling convention, parameters, and result count. -/
theorem checkOptPart_func {p q : Lir.Program} {optLir : Option Lir.Program}
    {optPlan : Option Lir.Opt.ProgPlan}
    (h : checkOptPart p optLir optPlan = .ok q) {g : Lir.FunId} {F : Lir.Func}
    (hF : p.funcs[g]? = some F) :
    ∃ G, q.funcs[g]? = some G ∧ G.conv = F.conv ∧ G.params = F.params ∧ G.results = F.results := by
  unfold checkOptPart at h
  cases optLir with
  | none =>
    cases optPlan with
    | none =>
      simp only [Except.ok.injEq] at h
      subst h
      exact ⟨F, hF, rfl, rfl, rfl⟩
    | some _ => cases h
  | some q0 =>
    exact OptReplay.checkOptCert_func h hF

/-- Clocked simulation of `checkOptPart` at any entry function `g` (`cx_init` or any root). -/
theorem checkOptPart_sim_at {p q : Lir.Program} {optLir : Option Lir.Program}
    {optPlan : Option Lir.Opt.ProgPlan}
    (h : checkOptPart p optLir optPlan = .ok q) (g : Lir.FunId)
    (args : List X86.Word) (mem : X86.Memory) (ctx : X86.Word) :
    Sim Eq id
      (fun k => Lir.eval { p with main := g } k args mem ctx)
      (fun k => Lir.eval { q with main := g } k args mem ctx) := by
  unfold checkOptPart at h
  cases optLir with
  | none =>
    cases optPlan with
    | none =>
      simp only [Except.ok.injEq] at h
      subst h
      exact { forward := fun k hk => ⟨k, by
                cases hres : Lir.eval { p with main := g } k args mem ctx with
                | ok v => exact .ok rfl
                | timeout => exact absurd hres hk
                | resource r => exact .resource r
                | trap => exact .trap
                | stuck => exact .stuck⟩
              timeout := fun _ hk => .inl hk }
    | some _ => cases h
  | some q0 =>
    exact OptReplay.checkOptCert_sim_at h g args mem ctx

/-- Exact decomposition of `BigNatReplay.run`. -/
theorem run_parts {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {a : BigNatArtifact}
    (h : run cfg lib P cert = .ok a) :
    runFront cfg lib P cert = .ok a.front ∧
    checkOptPart a.front.lowered.program cert.optLir cert.optPlan = .ok a.finalLir ∧
    Xv.Select.select a.finalLir = .ok a.xv ∧
    Xv.Validate.run cfg.env a.xv cert.base.alloc = .ok a.xl ∧
    Backend.emit a.xl (bigNatBackendConfig cfg a.front cert) = .ok a.backend ∧
    Backend.SymbolsApart a.backend := by
  unfold run at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : runFront cfg lib P cert with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases ho : checkOptPart f.lowered.program cert.optLir cert.optPlan with
    | error e => simp [ho] at h
    | ok finalLir =>
      simp only [ho] at h
      cases hs : Xv.Select.select finalLir with
      | error e => simp [hs] at h
      | ok xv =>
        simp only [hs] at h
        cases hv : Xv.Validate.program cfg.env xv cert.base.alloc with
        | error e => simp [hv] at h
        | ok u =>
          simp only [hv] at h
          cases ha : Xv.Alloc.applyProgram xv cert.base.alloc with
          | error e => simp [ha] at h
          | ok xl =>
            simp only [ha] at h
            cases hl : Backend.lay xl (bigNatBackendConfig cfg f cert) with
            | error e => simp [hl] at h
            | ok r =>
              obtain ⟨stacked, program, exports⟩ := r
              simp only [hl] at h
              cases hsym : Recheck.checkSymbols stacked.exports with
              | error e => simp [hsym] at h
              | ok u' =>
                simp only [hsym] at h
                cases hfin : Backend.finish xl.main stacked program exports
                    (bigNatProvenance cfg f cert.optLir.isSome) with
                | error e => simp [hfin] at h
                | ok backend =>
                  simp only [hfin, pure, Except.pure, Except.ok.injEq] at h
                  subst h
                  refine ⟨rfl, ho, hs, ?_, ?_, ?_⟩
                  · unfold Xv.Validate.run; rw [hv]; exact ha
                  · have hsym' : Backend.checkSymbols stacked.exports = .ok () := by
                      unfold Recheck.checkSymbols at hsym
                      unfold Backend.checkSymbols
                      split at hsym
                      · rename_i hs0; simp only [Recheck.sharedSymbol?] at hs0; rw [hs0]; rfl
                      · cases hsym
                    unfold Backend.emit
                    simp only [bind, Except.bind]
                    rw [hl]
                    simp only [hsym']
                    exact hfin
                  · have hnd := Recheck.checkSymbols_ok hsym
                    have hst := Recheck.finish_stacked hfin
                    show (backend.stacked.exports.map (·.symbol)).Nodup
                    rw [hst]
                    exact hnd

/-- Every ELF64 object accepted by `BigNatReplay.run` has a valid driver satisfying
`X86.Driver.Ok`. -/
theorem run_driver_exists {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {a : BigNatArtifact}
    (h : run cfg lib P cert = .ok a) :
    ∃ D : Driver, D.Ok a.backend.encoded.text.size := by
  obtain ⟨-, -, -, -, he, -⟩ := run_parts h
  obtain ⟨_, em⟩ := Backend.emit_parts he
  apply X86.Driver.exists_ok
  rw [← em.encoded, em.stream.textLength]
  exact em.stream.textBound

/-- `cx_init` remains a 2-argument SysV export `cx_init` after `BigNatReplay.run`. -/
theorem run_init {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {a : BigNatArtifact}
    (h : run cfg lib P cert = .ok a) :
    ∃ xf, a.xl.funcs[a.front.lowered.init]? = some xf ∧
      xf.conv = .sysvExport Rt.Procs.initSymbol ∧ xf.params.length = 2 := by
  obtain ⟨hf, ho, hs, hv, -, -⟩ := run_parts h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlow, hsplit, -⟩ := runFront_spec hf
  obtain ⟨-, -, hinit0, -⟩ := lowerRepBig_shape hlow
  obtain ⟨hsp, hspConv, hspPar, -⟩ := splitCriticalEdges_func hinit0
  have hinit : a.front.lowered.program.funcs[a.front.lowered.init]? =
      some Rt.Procs.cxInit.splitCriticalEdges := by
    rw [hsplit]; exact hsp
  obtain ⟨G, hG, hGconv, hGpar, -⟩ := checkOptPart_func ho hinit
  obtain ⟨xf, hxf, hxc, hxp⟩ := Backend.xl_func hs hv hG
  exact ⟨xf, hxf, hxc.trans (hGconv.trans hspConv), by rw [hxp, hGpar, hspPar]; rfl⟩

/-- Every lowered root `fn < a.front.cfg.size` remains a SysV export of its exact
symbol and arity after `BigNatReplay.run`. -/
theorem run_root {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {a : BigNatArtifact}
    (h : run cfg lib P cert = .ok a) {r fn : Nat} {sym : String}
    (hr : a.front.lowered.roots[r]? = some (fn, sym))
    (hlt : fn < a.front.cfg.size) :
    ∃ xf, a.xl.funcs[fn]? = some xf ∧ xf.conv = .sysvExport sym ∧
      xf.params.length = Recheck.cfgParams a.front.cfg fn ∧ fn ≠ a.front.lowered.init := by
  obtain ⟨hf, ho, hs, hv, -, -⟩ := run_parts h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlow, hsplit, -⟩ := runFront_spec hf
  obtain ⟨hinitEq, -, -, hroot0⟩ := lowerRepBig_shape hlow
  have hr0 : a.front.lowered0.roots[r]? = some (fn, sym) := by
    rw [hsplit] at hr; exact hr
  obtain ⟨fd, F, hfd, hF0, hFconv, hFpar, -⟩ := hroot0 hr0 hlt
  obtain ⟨hsp, hspConv, hspPar, -⟩ := splitCriticalEdges_func hF0
  have hF : a.front.lowered.program.funcs[fn]? = some F.splitCriticalEdges := by
    rw [hsplit]; exact hsp
  obtain ⟨G, hG, hGconv, hGpar, -⟩ := checkOptPart_func ho hF
  obtain ⟨xf, hxf, hxc, hxp⟩ := Backend.xl_func hs hv hG
  refine ⟨xf, hxf, hxc.trans (hGconv.trans (hspConv.trans hFconv)), ?_, ?_⟩
  · rw [hxp, hGpar, hspPar, hFpar]
    show fd.params.length = ((a.front.cfg.fun? fn).map (·.params.length)).getD 0
    rw [hfd]; rfl
  · rw [hsplit]; dsimp only; rw [hinitEq]; exact Nat.ne_of_lt hlt

/-- **Zero-`natOverflow` guarantee for `BigNatReplay.run`**: lifts `runFront_noNatOverflow`
to `BigNatArtifact`, proving both `LirProgramNoOvf` and `Lir.eval ≠ .resource .natOverflow`
at every entry `g` of `a.front.lowered.program` (and of `a.finalLir` when unoptimized). -/
theorem run_noNatOverflow {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {a : BigNatArtifact}
    (h : run cfg lib P cert = .ok a)
    (hlib : ∀ fn ∈ lib.funcs, Rt.BigNat.LirFuncNoOvf fn) :
    Rt.BigNat.LirProgramNoOvf a.front.lowered.program ∧
    BigNat.Bootstrap.checkLirHasNoNatOverflow a.front.lowered.program = [] ∧
    (∀ g k args mem ctx,
      Lir.eval { a.front.lowered.program with main := g } k args mem ctx ≠ .resource .natOverflow) ∧
    (cert.optLir = none →
      Rt.BigNat.LirProgramNoOvf a.finalLir ∧
      ∀ g k args mem ctx,
        Lir.eval { a.finalLir with main := g } k args mem ctx ≠ .resource .natOverflow) := by
  obtain ⟨hf, ho, -, -, -, -⟩ := run_parts h
  obtain ⟨-, h1, hchk, hev⟩ := runFront_noNatOverflow hf hlib
  refine ⟨h1, hchk, hev, fun hnone => ?_⟩
  rcases checkOptPart_spec ho with ⟨-, -, hq⟩ | ⟨_, hsome, -⟩
  · rw [hq]; exact ⟨h1, hev⟩
  · rw [hnone] at hsome; cases hsome

/-- **Backend call simulation for `BigNatReplay.run`**: for ANY exported function `g`
(`cx_init` or any root), calling `sym` in the emitted x86-64 ELF64 object simulates
the lowered arbitrary-precision BigNat LIR program `a.front.lowered.program` at `g`
(composing optional `OptReplay.checkOptCert_sim_at` with `Backend.call_sim_export`). -/
theorem call_sim_export {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {a : BigNatArtifact}
    (h : run cfg lib P cert = .ok a) {g : Lir.FunId} {f : Xv.Func Xv.Loc} {sym : String}
    (hf : a.xl.funcs[g]? = some f)
    (hconv : f.conv = .sysvExport sym)
    (args : List X86.Word) (mem : X86.Memory) (ctx : X86.Word)
    (core₀ : X86.Core) (base retAddr : X86.Word) (flags : X86.ByteEval.Flags)
    (inv : EntryInv { a.xl with main := g } (bigNatBackendConfig cfg a.front cert).reps
      core₀ retAddr args mem ctx)
    (hout : a.backend.encoded.text.size ≤ (retAddr - base).toNat) :
    Sim (Lifted Backend.StackFinal) (fun k => (a.blocks + 1) * (k + 1))
      (fun k => Lir.eval { a.front.lowered.program with main := g } k args mem ctx)
      (call a.object sym base core₀ flags) := by
  obtain ⟨-, ho, hs, hv, he, hapart⟩ := run_parts h
  have hv' : Xv.Validate.run (bigNatBackendConfig cfg a.front cert).env a.xv cert.base.alloc =
      .ok a.xl := hv
  have h1 := checkOptPart_sim_at ho g args mem ctx
  have h2 := Backend.call_sim_export hs hv' he hapart hf hconv args mem ctx core₀ base retAddr flags inv hout
  exact (h1.comp (call_mono a.object sym base core₀ flags) h2).mono fun _ _ ⟨_, heq, hr⟩ => heq ▸ hr

/-- **`BigNatReplay.run_sound`**: top-level compositional soundness theorem for
certified `--bignat` replay. For any accepted `BigNatReplay.run cfg lib P cert = .ok a`:
1. **Library digest binding**: `bigNatLibDigest lib = cert.bigNatLibDigest`.
2. **Certified provenance**: whenever `cfg.provenance = none`,
   `Recheck.provenanceCovered (bigNatProvenance cfg a.front cert.optLir.isSome) = true`
   (ZERO `uncertifiedPolicyBit`).
3. **Driver existence**: `∃ D : X86.Driver, D.Ok a.backend.encoded.text.size`.
4. **Source-to-Fir refinement (`Recheck.front_fir` / `Fir.Proof.lowerArr_refines`)**:
   whenever `cert.rep.hasArrays = false`,
   `Sem.RefinesOn (a.front.Covered cert.base) ⟨a.front.src, a.front.checked⟩ a.front.fir`
   AND `Fir.Rep.check a.front.fir cert.rep = true`.
5. **Zero-`natOverflow` arbitrary-precision LIR (`Rt.BigNat.LowerBigProof`)**:
   `a.front.lowered.program.wellFormed = true`, and whenever `∀ fn ∈ lib.funcs, LirFuncNoOvf fn`,
   `Rt.BigNat.LirProgramNoOvf a.front.lowered.program` and for EVERY entry `g`, clock `k`,
   `Lir.eval { a.front.lowered.program with main := g } k args mem ctx ≠ .resource .natOverflow`.
6. **Certified LIR-to-ELF64 call simulation (`Backend.call_sim_export` + optional `OptReplay`)**:
   for every exported function `g` (`cx_init` or any root `fn`), calling `sym` in
   `a.object` simulates `Lir.eval { a.front.lowered.program with main := g }`. -/
theorem run_sound {cfg : Config} {lib : Rt.BigNat.CompiledBigNatLib}
    {P : Src.Program} {cert : BigNatReplayCert} {a : BigNatArtifact}
    (h : run cfg lib P cert = .ok a) :
    bigNatLibDigest lib = cert.bigNatLibDigest ∧
    (cfg.provenance = none →
      Recheck.provenanceCovered (bigNatProvenance cfg a.front cert.optLir.isSome) = true) ∧
    (∃ D : Driver, D.Ok a.backend.encoded.text.size) ∧
    (cert.rep.hasArrays = false →
      Sem.RefinesOn (a.front.Covered cert.base) (⟨a.front.src, a.front.checked⟩ : CheckedProgram) a.front.fir ∧
      Fir.Rep.check a.front.fir cert.rep = true) ∧
    a.front.lowered.program.wellFormed = true ∧
    ((∀ fn ∈ lib.funcs, Rt.BigNat.LirFuncNoOvf fn) →
      Rt.BigNat.LirProgramNoOvf a.front.lowered.program ∧
      ∀ g k args mem ctx,
        Lir.eval { a.front.lowered.program with main := g } k args mem ctx ≠ .resource .natOverflow) ∧
    (∀ (g : Lir.FunId) (f : Xv.Func Xv.Loc) (sym : String)
        (args : List X86.Word) (mem : X86.Memory) (ctx : X86.Word)
        (core₀ : X86.Core) (base retAddr : X86.Word) (flags : X86.ByteEval.Flags),
      a.xl.funcs[g]? = some f →
      f.conv = .sysvExport sym →
      EntryInv { a.xl with main := g } (bigNatBackendConfig cfg a.front cert).reps
        core₀ retAddr args mem ctx →
      a.backend.encoded.text.size ≤ (retAddr - base).toNat →
      Sim (Lifted Backend.StackFinal) (fun k => (a.blocks + 1) * (k + 1))
        (fun k => Lir.eval { a.front.lowered.program with main := g } k args mem ctx)
        (call a.object sym base core₀ flags)) := by
  obtain ⟨hf, -, -, -, -, -⟩ := run_parts h
  obtain ⟨hdig, -, -, -, -, hrep, -, -, -, -, -, -, hwf⟩ := runFront_spec hf
  refine ⟨hdig, fun hnone => bigNatProvenance_covered cfg a.front cert.optLir.isSome hnone,
    run_driver_exists h, fun hnoArr => ⟨front_fir_refines hf hnoArr, by rw [hnoArr] at hrep; exact hrep⟩,
    hwf, fun hlib => ?_,
    fun g f sym args mem ctx core₀ base retAddr flags hg hconv inv hout =>
      call_sim_export h hg hconv args mem ctx core₀ base retAddr flags inv hout⟩
  obtain ⟨-, h1, -, hev⟩ := runFront_noNatOverflow hf hlib
  exact ⟨h1, hev⟩

/-! ## Untrusted Producers (`produce`, `compile`) -/

/-- Untrusted producer for certified `--bignat` replay.
Runs the front end, DR3 array-aware erasure (falling back to standard `Lam.erase`
+ `Fir.Rep.infer` when the program lowers no native arrays so `front_fir_refines`
and `front_rep_sound` hold unconditionally), ANF pipeline, `Fir.lowerArr`,
`Rt.BigNat.lowerRepBig`, `splitCriticalEdges`, optional validated `Lir.Opt.runLocal`,
register allocation, frame stacking, block ordering, pins `bigNatLibDigest lib`,
and reads back the serialized `"ixcc/bignat-cert/1"` certificate through
`BigNatReplayCert.readBack`. -/
def produce (cfg : Config) (lib : Rt.BigNat.CompiledBigNatLib) (inp : Recheck.Input)
    (opt : Bool := false) (withPlan : Bool := true) : Except Err BigNatReplayCert := do
  let cfg := cfg.forInput inp
  let ⟨table, _, _, ann, src, checked, _⟩ ← Recheck.produceSource cfg inp
  let (lam0, _, info0) ← (Lam.Erase.Array.eraseWithArrays src checked .fixed [] none).mapError Err.ofErase
  let budgets0 := Recheck.withAssertedNoInline inp.kernel.rd src cfg.budgets
  let budgetsArr : Anf.Pipeline.Budgets :=
    { budgets0 with inline := { budgets0.inline with noInline := budgets0.inline.noInline ++ info0.noInline } }
  let trace0 ← Recheck.produceAnf budgetsArr lam0
  let (anf0, _) ← Recheck.produceClosures src trace0
  let fir0 ← (Fir.lowerArr anf0).mapError Err.ofFir
  let rep0 := Fir.Rep.inferWithArrays fir0 info0
  let (trace, fir, rep) ←
    if rep0.hasArrays then
      pure (trace0, fir0, rep0)
    else do
      let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
      let trace ← Recheck.produceAnf budgets0 lam
      let (anf, _) ← Recheck.produceClosures src trace
      let fir ← (Fir.lowerArr anf).mapError Err.ofFir
      let rep := Fir.Rep.infer fir
      pure (trace, fir, rep)
  let repOk :=
    if rep.hasArrays then Fir.Rep.checkWithArrays fir rep
    else Fir.Rep.check fir rep
  unless repOk do
    throw { stage := .fir, code := "fir.rep",
            message := "bignat.produce: inferred Fir.Rep certificate rejected" }
  let own := Own.immortal fir
  let C := Cfg.lower own
  Recheck.checkParams cfg C (C.exports.zipIdx.map fun (fn, i) => (i, fn))
  (Rt.LowerRep.checkArrayAnalyses rep C).mapError Err.ofRt
  let lowered0 ← (Rt.BigNat.lowerRepBig { names := cfg.names } lib rep C).mapError Err.ofRt
  let prog0 := lowered0.program.splitCriticalEdges
  match prog0.check with
  | .ok () => pure ()
  | .error e => throw { stage := .rt, code := "rt.lir", message := toString e }
  let lowered : Rt.Lowered := { lowered0 with program := prog0 }
  let (optLir, optPlan, finalLir) ←
    if opt then
      let q := Lir.Opt.runLocal prog0
      let plan := if withPlan then some (Lir.Opt.inferProgPlan prog0 q) else none
      let q' ← OptReplay.checkOptCert prog0 q plan
      pure (some q', plan, q')
    else
      pure (none, none, prog0)
  let (xv, _) ← (Xv.Select.run finalLir).mapError Err.ofSelect
  let allocRes ← (Xv.Alloc.runProducer cfg.env xv).mapError fun m =>
    { stage := .alloc, code := "alloc.fallback", message := m }
  let layouts := Xv.Stacking.produce allocRes.program
  let stacked ← (Xv.Stacking.run allocRes.program layouts lowered.reps cfg.env).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let builtBase : Recheck.Cert :=
    { table := Src.Table.TableCert.ofTable table
      relevance := ann
      mid := trace.cert
      alloc := allocRes.outs
      frames := layouts
      order }
  let ⟨_, base, _⟩ ← Recheck.Cert.readBack builtBase
  let cert : BigNatReplayCert :=
    { base, rep, bigNatLibDigest := bigNatLibDigest lib, optLir, optPlan }
  let ⟨_, roundTripped, _⟩ ← cert.readBack
  pure roundTripped

/-- Produce and replay a certified `--bignat` artifact. -/
def compile (cfg : Config) (lib : Rt.BigNat.CompiledBigNatLib) (inp : Recheck.Input)
    (opt : Bool := false) (withPlan : Bool := true) :
    Except Err (BigNatReplayCert × BigNatArtifact) := do
  let cfg := cfg.forInput inp
  let cert ← produce cfg lib inp opt withPlan
  let art ← run cfg lib inp.program cert
  pure (cert, art)

end IxCC.Recheck.BigNatReplay
