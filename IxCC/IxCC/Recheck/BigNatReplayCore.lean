import IxCC.Recheck.Run
import IxCC.Recheck.Produce
import IxCC.Recheck.Json
import IxCC.Recheck.DefAsserts
import IxCC.Recheck.OptReplayCore
import IxCC.Lam.Erase.Array
import IxCC.Fir.Lower
import IxCC.Fir.Rep
import IxCC.Rt.BigNat.LowerBig
import IxCC.Ixon.PureHash

/-!
# Certified `--bignat` Replay Core & JSON Codec (`Recheck.BigNatReplay`)

Pure executable definitions, JSON serialization (`"ixcc/bignat-cert/1"`),
canonical BLAKE3 library digest (`bigNatLibDigest`), certified replay entry
points (`runFront`, `run`), `DefAsserts` checking (`checkBigNatWithReading`),
and untrusted producers (`produceWith`, `produce`, `compile`) for Phase 4
arbitrary-precision `Nat` compilation (`Rt.BigNat.lowerRepBig` + optional
validated `Lir.Opt`).

Separated from the soundness proofs in `IxCC.Recheck.BigNatReplay` so production
binaries (`ixcc`, `Exe.Cert`) do not import proof modules. Every parser function
here is total (structural or fuel-bounded, zero `partial` / `unsafe` /
`implemented_by`) to satisfy the `Audit.lean` runtime closure check.
-/

set_option autoImplicit false

namespace IxCC.Recheck.BigNatReplay

open Lean (Json)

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
  | .mulAddCarry64 a b acc c => s!"mac({encArg a},{encArg b},{encArg acc},{encArg c})"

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
  relational verification plan (`Lir.Opt.ProgPlan`),
- `lib`: optional embedded pure-Lean `CompiledBigNatLib` for self-contained
  offline verification (`check-cert`, `verify-exe`). `run` always verifies
  `bigNatLibDigest lib == cert.bigNatLibDigest` against the replayed library. -/
structure BigNatReplayCert where
  base : Recheck.Cert
  rep : Fir.Rep.Cert := {}
  bigNatLibDigest : Ixon.Address := default
  optLir : Option Lir.Program := none
  optPlan : Option Lir.Opt.ProgPlan := none
  lib : Option Rt.BigNat.CompiledBigNatLib := none
  deriving Inhabited

namespace Codec

open IxCC.Recheck.CertJson (Dec str nat arr getNat getStr getBool getArr listOf nats field natKey? pair)

def formatTag : String := "ixcc/bignat-cert/1"

def compiledLibFormatTag : String := "ixcc/bignat-compiled/1"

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
  | .sar => str "sar" | .rol => str "rol" | .ror => str "ror" | .udiv => str "udiv" | .urem => str "urem"

private def binOpJson? (j : Json) : Dec Lir.BinOp := do
  match ← getStr j with
  | "add" => pure .add | "sub" => pure .sub | "and" => pure .and | "or" => pure .or
  | "xor" => pure .xor | "mul" => pure .mul | "shl" => pure .shl | "shr" => pure .shr
  | "sar" => pure .sar | "rol" => pure .rol | "ror" => pure .ror | "udiv" => pure .udiv | "urem" => pure .urem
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
  | .mulAddCarry64 a b acc c => arr [str "mac", argJson a, argJson b, argJson acc, argJson c]

private def limbOpJson? (j : Json) : Dec Lir.LimbOp := do
  match ← getArr j with
  | [.str "mw", a, b] => return .mulWide64 (← argJson? a) (← argJson? b)
  | [.str "dw", hi, lo, d] => return .divWide64 (← argJson? hi) (← argJson? lo) (← argJson? d)
  | [.str "ac", a, b, c] => return .addCarry64 (← argJson? a) (← argJson? b) (← argJson? c)
  | [.str "sb", a, b, c] => return .subBorrow64 (← argJson? a) (← argJson? b) (← argJson? c)
  | [.str "mac", a, b, acc, c] =>
    return .mulAddCarry64 (← argJson? a) (← argJson? b) (← argJson? acc) (← argJson? c)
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

/-! ### `CompiledBigNatLib` JSON -/

private def slowPathOpJson (op : BigNat.Bootstrap.SlowPathOp) : Json :=
  str op.key

private def slowPathOpJson? (j : Json) : Dec BigNat.Bootstrap.SlowPathOp := do
  let s ← getStr j
  match BigNat.Bootstrap.SlowPathOp.ofKey? s with
  | some op => pure op
  | none => throw s!"bad SlowPathOp: {s}"

def compiledLibJson (lib : Rt.BigNat.CompiledBigNatLib) : Json :=
  Json.mkObj [
    ("funcs", arr (lib.funcs.map funcJson)),
    ("entries", arr (lib.entries.map fun (op, fid) => arr [slowPathOpJson op, nat fid])),
    ("smallTag", nat lib.smallTag),
    ("bigTag", nat lib.bigTag),
    ("smallFieldRep", firRepJson lib.smallFieldRep),
    ("optNoneTag", nat lib.optNoneTag),
    ("optSomeTag", nat lib.optSomeTag),
    ("boolFalseTag", nat lib.boolFalseTag),
    ("boolTrueTag", nat lib.boolTrueTag)]

def compiledLibJson? (j : Json) : Dec Rt.BigNat.CompiledBigNatLib := do
  let funcs ← listOf funcJson? (← field j "funcs")
  let entries ← listOf (pair slowPathOpJson? getNat) (← field j "entries")
  let smallTag ← getNat (← field j "smallTag")
  let bigTag ← getNat (← field j "bigTag")
  let smallFieldRep ← firRepJson? (← field j "smallFieldRep")
  let optNoneTag ← getNat (← field j "optNoneTag")
  let optSomeTag ← getNat (← field j "optSomeTag")
  let boolFalseTag ← getNat (← field j "boolFalseTag")
  let boolTrueTag ← getNat (← field j "boolTrueTag")
  return { funcs, entries, smallTag, bigTag, smallFieldRep,
           optNoneTag, optSomeTag, boolFalseTag, boolTrueTag,
           rawNatOverflowCount := 0 }

/-- Standalone tagged JSON file for a pre-compiled `CompiledBigNatLib`
(`"format": "ixcc/bignat-compiled/1"`), accepted by `--bignat-lib`. -/
def compiledLibFileJson (lib : Rt.BigNat.CompiledBigNatLib) : Json :=
  Json.mkObj [
    ("format", str compiledLibFormatTag),
    ("lib", compiledLibJson lib)]

def compiledLibFileJson? (j : Json) : Dec Rt.BigNat.CompiledBigNatLib := do
  let fmt ← getStr (← field j "format")
  unless fmt == compiledLibFormatTag do
    throw s!"bignat.lib: unsupported format {fmt}"
  compiledLibJson? (← field j "lib")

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

private def memFactJson (m : Lir.Opt.MemFact) : Json :=
  arr [widthJson m.width, symExprJson m.addr, symExprJson m.val]

private def memFactJson? (j : Json) : Dec Lir.Opt.MemFact := do
  match ← getArr j with
  | [w, addr, val] =>
    return { width := ← widthJson? w
             addr := ← symExprJson? maxDecodeDepth addr
             val := ← symExprJson? maxDecodeDepth val }
  | _ => throw s!"bad MemFact: {j.compress}"

private def blockInvJson (inv : Lir.Opt.BlockInv) : Json :=
  let base :=
    [arr (inv.srcDef.map nat),
     arr (inv.tgtOf.map fun (y, e) => arr [nat y, symExprJson e]),
     arr (inv.srcEq.map fun (x, e) => arr [nat x, symExprJson e]),
     arr (inv.facts.map pfactJson)]
  arr (if inv.memEq.isEmpty then base else base ++ [arr (inv.memEq.map memFactJson)])

private def blockInvJson? (j : Json) : Dec Lir.Opt.BlockInv := do
  match ← getArr j with
  | [sd, to_, se, fs] =>
    return { srcDef := ← nats sd
             tgtOf := ← listOf (pair getNat (symExprJson? maxDecodeDepth)) to_
             srcEq := ← listOf (pair getNat (symExprJson? maxDecodeDepth)) se
             facts := ← listOf pfactJson? fs
             memEq := [] }
  | [sd, to_, se, fs, me] =>
    return { srcDef := ← nats sd
             tgtOf := ← listOf (pair getNat (symExprJson? maxDecodeDepth)) to_
             srcEq := ← listOf (pair getNat (symExprJson? maxDecodeDepth)) se
             facts := ← listOf pfactJson? fs
             memEq := ← listOf memFactJson? me }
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
  let baseFields : List (String × Json) := [
    ("format", str formatTag),
    ("base", CertJson.cert c.base),
    ("rep", repCertJson c.rep),
    ("bigNatLibDigest", str c.bigNatLibDigest.toHex),
    ("optLir", optJson lirProgramJson c.optLir),
    ("optPlan", optJson progPlanJson c.optPlan)]
  Json.mkObj (match c.lib with
    | some lib => baseFields ++ [("lib", compiledLibJson lib)]
    | none => baseFields)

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
  let lib ← match j.getObjVal? "lib" with
    | .ok .null => pure none
    | .ok lj => some <$> compiledLibJson? lj
    | .error _ => pure none
  pure { base, rep, bigNatLibDigest, optLir, optPlan, lib }

end Codec

/-- Whether `text` is a `"ixcc/bignat-cert/1"` JSON object certificate.
Always validates and parses the JSON object and checks the top-level `"format"`
field (never trusting raw substring matches that could appear in nested fields). -/
def isBigNatCertText (text : String) : Bool :=
  let t := text.trimAscii.toString
  if !t.startsWith "{" then false
  else if (t.splitOn "\"format\"").length > 1 then
    match CertJson.checkJsonText text >>= fun () => Json.parse text with
    | .ok j =>
      match j.getObjVal? "format" with
      | .ok (.str s) => s == Codec.formatTag
      | _ => false
    | .error _ => false
  else false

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

/-- Project a `BigNatArtifact` to `Recheck.Artifact` for CLI reporting, `DefAsserts`,
and standalone executable building (`Exe.build`). -/
def BigNatArtifact.toRecheckArtifact (a : BigNatArtifact) : Recheck.Artifact :=
  { src := a.front.src
    checked := a.front.checked
    lam := a.front.lam
    anf := a.front.anf
    fir := a.front.fir
    own := a.front.own
    cfg := a.front.cfg
    lowered := { a.front.lowered with program := a.finalLir }
    xv := a.xv
    xl := a.xl
    backend := a.backend
    roots := a.roots }

/-- **`--bignat` partial-replay provenance** (lowering `bigNatLowering = 4`, pass policy
`(1 | uncertifiedPolicyBit)` or `(optPassPolicy | uncertifiedPolicyBit)`): sets
`uncertifiedPolicyBit` (`provenanceCovered = false`) because `Fir/Cfg → Lir` semantic
refinement through `Rt.BigNat.lowerRepBig` (and `SlowPathEnv`) is not yet proved end-to-end.
Front-half (`Src → Fir`, `Fir.Rep`) and back-half (`Lir → ELF64` + zero-`natOverflow`) are
replayed and proved, and the `CompiledBigNatLib` digest must be verifier-pinned. -/
def bigNatProvenance (cfg : Config) (f : BigNatFront) (hasOpt : Bool) : X86.ELF.Provenance :=
  cfg.provenance.getD
    (Recheck.uncertifiedProvenance ((f.src.roots.head?.map (·.1)).getD default)
      Recheck.bigNatLowering (if hasOpt then Recheck.optPassPolicy else 1))

/-- Executable check that a LIR terminator is not `.fail .natOverflow`. -/
def checkLirTermNoOvf : Lir.Term → Bool
  | .fail .natOverflow => false
  | _ => true

/-- Executable check that a LIR block contains no `.fail .natOverflow` terminator. -/
def checkLirBlockNoOvf (b : Lir.Block) : Bool :=
  checkLirTermNoOvf b.term

/-- Executable check that a LIR function contains no `.fail .natOverflow` terminator
(discharging `Rt.BigNat.LirFuncNoOvf` during `BigNatReplay.runFront`). -/
def checkLirFuncNoOvf (fn : Lir.Func) : Bool :=
  fn.blocks.toList.all checkLirBlockNoOvf

/-- Executable check that every function in `lib.funcs` satisfies `LirFuncNoOvf`. -/
def checkBigNatLibNoOvf (lib : Rt.BigNat.CompiledBigNatLib) : Bool :=
  lib.funcs.all checkLirFuncNoOvf

/-- Backend configuration for certified `--bignat` replay (replaying `cert.base.allowRbp`
via `Recheck.replayEnv`). -/
def bigNatBackendConfig (cfg : Config) (f : BigNatFront) (cert : BigNatReplayCert) : Backend.Config :=
  { f.lowered.config (bigNatProvenance cfg f cert.optLir.isSome) with
    layouts := some cert.base.frames
    order := some cert.base.order
    env := Recheck.replayEnv cfg cert.base }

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
  let anf ← Recheck.anfOf cert.base src lam cfg.maxBackWork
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
  unless checkBigNatLibNoOvf lib do
    throw { stage := .cert, code := "bignat.no_ovf",
            message := "bignat.replay: compiled BigNat library contains .fail .natOverflow" }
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
allocation (honoring `cert.base.allowRbp`), lays out & validates the typed x86-64
program, checks symbol distinctness, and finishes the checked ELF64 object with
certified provenance (`bigNatProvenance`). -/
def run (cfg : Config) (lib : Rt.BigNat.CompiledBigNatLib) (P : Src.Program)
    (cert : BigNatReplayCert) : Except Err BigNatArtifact := do
  let f ← runFront cfg lib P cert
  let finalLir ← checkOptPart f.lowered.program cert.optLir cert.optPlan
  let xv ← (Xv.Select.select finalLir).mapError Err.ofSelect
  (Xv.Validate.program (Recheck.replayEnv cfg cert.base) xv cert.base.alloc).mapError Err.ofValidate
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

/-- Offsets inside `Rt.Rc.Array.extendedArrayRuntimeFuncs` (installed at `arrBase = cfg.size + 3`
when `cert.rep.hasArrays = true`) that perform RC operations (`fnInc`, `fnDec`, `fnIncVal`, and
all mutating/COW/boxed-list array operations). -/
def bigNatArrayRcOffsets : List Lir.FunId :=
  [ Rt.Rc.Array.fnInc, Rt.Rc.Array.fnDec, Rt.Rc.Array.fnIncVal
  , Rt.Rc.Array.fnSetBoxed, Rt.Rc.Array.fnSetLimbs
  , Rt.Rc.Array.fnPushBoxed, Rt.Rc.Array.fnPushLimbs
  , Rt.Rc.Array.fnPopBoxed, Rt.Rc.Array.fnPopLimbs
  , Rt.Rc.Array.fnExtractBoxed
  , Rt.Rc.Array.fnCopySliceBoxed, Rt.Rc.Array.fnCopySliceLimbs
  , Rt.Rc.Array.fnByteSet, Rt.Rc.Array.fnBytePush, Rt.Rc.Array.fnBytePop
  , Rt.Rc.Array.fnByteCopySlice
  , Rt.Rc.Array.fnSwapBoxed, Rt.Rc.Array.fnSwapLimbs
  , Rt.Rc.Array.fnArrOfListBoxed, Rt.Rc.Array.fnArrToListBoxed ]

/-- Offsets inside `Rt.Rc.Array.extendedArrayRuntimeFuncs` that perform heap allocation
(every array runtime helper except pure read-only `fnClassFor`, `fnClassWords`, `fnSize`,
`fnCap`, `fnGetWord`, `fnByteGet`). -/
def bigNatArrayAllocOffsets : List Lir.FunId :=
  [ Rt.Rc.Array.fnAllocCell
  , Rt.Rc.Array.fnEmptyCapBoxed, Rt.Rc.Array.fnEmptyCapLimbs, Rt.Rc.Array.fnByteEmptyCap
  , Rt.Rc.Array.fnSetBoxed, Rt.Rc.Array.fnSetLimbs
  , Rt.Rc.Array.fnPushBoxed, Rt.Rc.Array.fnPushLimbs
  , Rt.Rc.Array.fnPopBoxed, Rt.Rc.Array.fnPopLimbs
  , Rt.Rc.Array.fnExtractBoxed, Rt.Rc.Array.fnExtractLimbs
  , Rt.Rc.Array.fnCopySliceBoxed, Rt.Rc.Array.fnCopySliceLimbs
  , Rt.Rc.Array.fnByteSet, Rt.Rc.Array.fnBytePush, Rt.Rc.Array.fnBytePop
  , Rt.Rc.Array.fnByteExtract, Rt.Rc.Array.fnByteCopySlice
  , Rt.Rc.Array.fnSwapBoxed, Rt.Rc.Array.fnSwapLimbs
  , Rt.Rc.Array.fnArrOfListBoxed, Rt.Rc.Array.fnArrToListBoxed
  , Rt.Rc.Array.fnArrOfListLimbs, Rt.Rc.Array.fnArrToListLimbs
  , Rt.Rc.Array.fnByteArrOfArr, Rt.Rc.Array.fnByteArrToArr ]

/-- Known BigNat / embedded array runtime helper names that perform RC or dynamic RC promotion
(`compactLimbsFunc`, `mkLoopCommitStageFunc`, slow-path wrappers using `emitNatValToSlowNat` /
`emitSlowNatToNatVal*`, and relocated `rt_arr_{inc,dec,inc_val}`). -/
def bigNatRcHelperNames : List String :=
  [ "rt_bignat_compact_limbs"
  , "rt_bignat_loop_commit_stage"
  , "rt_bignat_pred", "rt_bignat_mul", "rt_bignat_div", "rt_bignat_mod"
  , "rt_bignat_pow_slow", "rt_bignat_gcd_slow", "rt_bignat_shl"
  , "rt_bignat_to_decimal", "rt_bignat_of_decimal"
  , "rt_arr_inc", "rt_arr_dec", "rt_arr_inc_val" ]

/-- Known BigNat / embedded array runtime helper names that perform heap allocation. -/
def bigNatAllocHelperNames : List String :=
  [ "rt_bignat_compact_limbs"
  , "rt_bignat_loop_commit_stage"
  , "rt_bignat_add", "rt_bignat_sub", "rt_bignat_pred", "rt_bignat_mul"
  , "rt_bignat_div", "rt_bignat_mod", "rt_bignat_pow_slow", "rt_bignat_gcd_slow"
  , "rt_bignat_land", "rt_bignat_lor", "rt_bignat_xor", "rt_bignat_shl", "rt_bignat_shr"
  , "rt_bignat_to_decimal", "rt_bignat_of_decimal"
  , "rt_arr_alloc_cell", "rt_arr_empty_cap_boxed", "rt_arr_empty_cap_limbs"
  , "rt_byte_arr_empty_cap" ]

/-- Read-only or non-RC array runtime helper names (used when classifying relocated
`rt_arr_*` / `rt_byte_arr_*` procedures inside `CompiledBigNatLib`). -/
private def bigNatNonRcArrNames : List String :=
  [ "rt_arr_class_for", "rt_arr_class_words", "rt_arr_size", "rt_arr_cap"
  , "rt_arr_get_word", "rt_byte_arr_get"
  , "rt_arr_alloc_cell", "rt_arr_empty_cap_boxed", "rt_arr_empty_cap_limbs"
  , "rt_byte_arr_empty_cap"
  , "rt_arr_extract_limbs", "rt_byte_arr_extract"
  , "rt_arr_of_list_limbs", "rt_arr_to_list_limbs"
  , "rt_byte_arr_of_arr", "rt_byte_arr_to_arr" ]

/-- Compute `(rcProcs, allocProcs)` for a `--bignat` `BigNatFront` from its deterministic
pre-opt lowered program `front.lowered.program` (Finding 50):
* when `cert.rep.hasArrays = true`, includes all RC/allocating `extendedArrayRuntimeFuncs`
  at `arrBase = front.cfg.size + 3` (including `fnIncVal`, `fnInc`, `fnDec`, and COW ops),
* always includes `front.lowered.natPow` and `front.lowered.natGcd` (slow-path wrappers),
* scans every runtime procedure `fid ≥ front.cfg.size` in pre-opt `front.lowered.program`
  for BigNat RC helpers (`compactLimbsFunc`, slow-path wrappers, relocated `rt_arr_*` RC ops,
  and any inline RC header or dynamic `0 → 1` RC promotion store) and BigNat alloc helpers
  (`rt_bignat_*`, `rt_bignat_lit_*`, `rt_str_lit_*`, `.fail .heap`, or `stmtWritesBump`). -/
def bigNatProcIds (front : BigNatFront) (cert : BigNatReplayCert) :
    List Lir.FunId × List Lir.FunId := Id.run do
  let userCount := front.cfg.size
  let arrBase := userCount + 3
  let mut rcProcs : List Lir.FunId :=
    [front.lowered.natPow, front.lowered.natGcd] ++
    (if cert.rep.hasArrays then bigNatArrayRcOffsets.map (arrBase + ·) else [])
  let mut allocProcs : List Lir.FunId :=
    [front.lowered.natPow, front.lowered.natGcd] ++
    (if cert.rep.hasArrays then bigNatArrayAllocOffsets.map (arrBase + ·) else [])
  let funcs := front.lowered.program.funcs
  for fid in [userCount:funcs.size] do
    let some fn := funcs[fid]? | continue
    let isArrHelper := fn.name.startsWith "rt_arr_" || fn.name.startsWith "rt_byte_arr_"
    let isRc :=
      bigNatRcHelperNames.contains fn.name ||
      (isArrHelper && !bigNatNonRcArrNames.contains fn.name) ||
      DefAsserts.lirHasInlineRcStore fn
    let isAlloc :=
      bigNatAllocHelperNames.contains fn.name ||
      fn.name.startsWith "rt_bignat_lit_" ||
      fn.name.startsWith "rt_str_lit_" ||
      DefAsserts.lirHasAlloc [] fn
    if isRc && !rcProcs.contains fid then
      rcProcs := rcProcs ++ [fid]
    if isAlloc && !allocProcs.contains fid then
      allocProcs := allocProcs ++ [fid]
  return (rcProcs, allocProcs)

/-- Build a `DefAsserts.CheckCtx` for a `--bignat` `BigNatFront` paired with a target
`Lir.Program` (pre-opt `front.lowered.program` or post-opt `finalLir`) and frame layouts,
populating `rcProcs` and `allocProcs` via `bigNatProcIds`. -/
def ctxOfBigNatFront (front : BigNatFront) (cert : BigNatReplayCert) (lir : Lir.Program)
    (frames : List Xv.Stacking.FrameLayout) : DefAsserts.CheckCtx :=
  let (rcProcs, allocProcs) := bigNatProcIds front cert
  { cfg := front.cfg
    rcActions := none
    rcProcs
    allocProcs
    lir
    frames
    lam := some front.lam }

/-- Enforce decoded Ixon v5 `Definition.asserts` on a certified `--bignat` `BigNatArtifact`
against BOTH its deterministic pre-opt `art.front.lowered.program` (blocking untrusted
`cert.optLir` address-folding bypasses of `stmtWritesRcHeader` and `stmtWritesBump`, Finding 50)
AND its post-opt `art.finalLir` (with frame layouts `cert.base.frames` for `@[bounded_stack]`),
using `ctxOfBigNatFront` with full BigNat RC and allocation `rcProcs`/`allocProcs`. -/
def checkBigNatWithReading (rd : Src.KernelFront.Reading) (art : BigNatArtifact)
    (cert : BigNatReplayCert) (witness? : Option DefAsserts.StackWitness := none) : Except Err Unit := do
  let asserts := rd.assertsMap art.front.src
  DefAsserts.checkMidNoUnsafeInline asserts art.front.src art.front.lam cert.base.mid
  let ctxPre := ctxOfBigNatFront art.front cert art.front.lowered.program []
  let ctxPost := ctxOfBigNatFront art.front cert art.finalLir cert.base.frames
  DefAsserts.checkAllocOnly ctxPre asserts
  DefAsserts.check ctxPost asserts witness?

/-! ## Untrusted Producers (`produceWith`, `produce`, `compile`) -/

/-- Produced certified `--bignat` certificate together with its read-back text,
allocator outcomes, and word hints for the CLI. -/
structure ProducedBigNat where
  cert : BigNatReplayCert
  text : String
  read : BigNatReplayCert.parse text = .ok cert
  alloc : List Xv.Alloc.Outcome
  wordHints : Array Src.Diag

/-- Read back `BigNatReplayCert` through its JSON parser, falling back to `optPlan := none`
if an explicit optimization plan exceeds JSON text or depth limits (replay still runs
`Lir.Opt.validateCert`). -/
private def readBackBigNatCert (cert : BigNatReplayCert) : Except Err BigNatReplayCert.Read :=
  match BigNatReplayCert.readBack cert with
  | .ok r => .ok r
  | .error e =>
    if cert.optPlan.isSome then BigNatReplayCert.readBack { cert with optPlan := none }
    else .error e

/-- Untrusted producer for certified `--bignat` replay, returning the read-back
`"ixcc/bignat-cert/1"` certificate text, allocator outcomes, and word hints.
When `embedLib = true` (CLI default), embeds `lib` inside the JSON certificate
so `check-cert` and `verify-exe` can replay offline with zero external `--bignat-lib`. -/
def produceWith (cfg : Config) (lib : Rt.BigNat.CompiledBigNatLib) (inp : Recheck.Input)
    (opt : Bool := false) (withPlan : Bool := true) (embedLib : Bool := true) :
    Except Err ProducedBigNat := do
  let cfg := cfg.forInput inp
  let ps ← Recheck.produceSource cfg inp
  let src := ps.src
  let checked := ps.checked
  let (lam0, _, info0) ← (Lam.Erase.Array.eraseWithArrays src checked .fixed [] none).mapError Err.ofErase
  let budgets0 := Recheck.withAssertedNoInline inp.kernel.rd src cfg.budgets
  let hasAnyArrInfo := !info0.ops.isEmpty || info0.arrayMkKey.isSome || info0.byteArrayMkKey.isSome
  let arrRes ←
    if hasAnyArrInfo then do
      let (trace0, _, fir0, rep0) ← Recheck.produceArrayFir src lam0 info0 budgets0 Fir.lowerArr
      pure (if rep0.hasArrays then some (trace0, fir0, rep0) else none)
    else
      pure none
  let (trace, fir, rep) ←
    match arrRes with
    | some r => pure r
    | none => do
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
    { table := Src.Table.TableCert.ofTable ps.table
      relevance := ps.ann
      mid := trace.cert
      alloc := allocRes.outs
      frames := layouts
      order
      allowRbp := cfg.env.allowRbp }
  let cert : BigNatReplayCert :=
    { base := builtBase
      rep
      bigNatLibDigest := bigNatLibDigest lib
      optLir
      optPlan
      lib := if embedLib then some lib else none }
  let ⟨text, roundTripped, read⟩ ← readBackBigNatCert cert
  pure { cert := roundTripped, text, read, alloc := allocRes.outcomes, wordHints := ps.wordHints }

/-- Untrusted producer for certified `--bignat` replay.
Defaults `embedLib := false` for compact library-external certs; pass `embedLib := true`
(or call `produceWith`) for self-contained certificates. -/
def produce (cfg : Config) (lib : Rt.BigNat.CompiledBigNatLib) (inp : Recheck.Input)
    (opt : Bool := false) (withPlan : Bool := true) (embedLib : Bool := false) :
    Except Err BigNatReplayCert :=
  (·.cert) <$> produceWith cfg lib inp opt withPlan embedLib

/-- Produce and replay a certified `--bignat` artifact. -/
def compile (cfg : Config) (lib : Rt.BigNat.CompiledBigNatLib) (inp : Recheck.Input)
    (opt : Bool := false) (withPlan : Bool := true) (embedLib : Bool := false) :
    Except Err (BigNatReplayCert × BigNatArtifact) := do
  let cfg := cfg.forInput inp
  let cert ← produce cfg lib inp opt withPlan embedLib
  let art ← run cfg lib inp.program cert
  pure (cert, art)

end IxCC.Recheck.BigNatReplay
