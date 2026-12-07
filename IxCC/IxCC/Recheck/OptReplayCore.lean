import IxCC.Recheck
import IxCC.Recheck.Rc.Replay
import IxCC.Recheck.Rc.Produce
import IxCC.Lir.Opt.Driver

/-!
# Certified `--opt` Replay Core & JSON Codec (`Recheck.OptReplay`)

Executable definitions, JSON serialization (`"ixcc/opt-cert/1"` and
`"ixcc/rc-opt-cert/1"`), certified replay entry points (`runOpt`,
`runOptWithContracts`, `runOptRc`), `DefAsserts` checkers, and untrusted
producers (`produceOpt`, `produceOptWith`, `produceOptRc`, `produceOptRcWith`)
for validated `Lir` SSA optimization.

Separated from the simulation and soundness proofs in `IxCC.Recheck.OptReplay`
so production binaries (`ixcc`, `Exe.Cert`, `CompileClaim`) do not import proof
modules. Every parser function here is total (structural or fuel-bounded, zero
`partial` / `unsafe` / `implemented_by`) to satisfy the `Audit.lean` runtime
closure check.
-/

set_option autoImplicit false

namespace IxCC.Recheck.OptReplay

/-! ## Certificates and Lir SSA optimization certificate validation -/

/-- Certified `--opt` replay certificate for the zero-RC / immortal route:
front-half and post-opt backend decisions (`base`), the externally supplied
optimized `Lir.Program` (`optLir`), and an optional explicit verification plan
(`optPlan`). When `optPlan = none`, replay runs `Lir.Opt.validateCert`; when
`optPlan = some plan`, replay checks `Lir.Opt.checkProgramWithPlan` directly. -/
structure OptReplayCert where
  base : Recheck.Cert
  optLir : Lir.Program
  optPlan : Option Lir.Opt.ProgPlan := none
  deriving Inhabited

/-- Certified `--opt` replay certificate for the plain-RC route. -/
structure RcOptReplayCert where
  rc : RcReplay.Cert
  optLir : Lir.Program
  optPlan : Option Lir.Opt.ProgPlan := none

/-- Validate an externally supplied optimized `Lir.Program` (and optional
explicit proof plan) against lowered program `p`. -/
def checkOptCert (p optLir : Lir.Program) (optPlan : Option Lir.Opt.ProgPlan) :
    Except Err Lir.Program :=
  match optPlan with
  | none =>
      (Lir.Opt.validateCert p optLir).mapError fun msg =>
        { stage := .select, code := "lir.opt", message := msg }
  | some plan =>
      if !Lir.Opt.checkProgramWithPlan p optLir plan then
        .error { stage := .select, code := "lir.opt",
                 message := "lir.opt: translation validator rejected optimized program plan" }
      else
        match optLir.check with
        | .error msg =>
            .error { stage := .select, code := "lir.opt",
                     message := s!"lir.opt: optimized program not well-formed: {msg}" }
        | .ok () => .ok optLir

/-! ## JSON Codec (`"ixcc/opt-cert/1"`, `"ixcc/rc-opt-cert/1"`) -/

namespace OptJson

open Lean (Json)
open IxCC.Recheck.CertJson (Dec str nat arr getNat getStr getBool getArr listOf nats pair)

/-- Format tag for certified zero-RC / immortal `--opt` certificates. -/
def optCertFormat : String := "ixcc/opt-cert/1"

/-- Format tag for certified plain-RC `--opt` certificates. -/
def rcOptCertFormat : String := "ixcc/rc-opt-cert/1"

/-- Maximum nesting depth allowed when decoding `Lir.Opt.SymExpr`. -/
def maxSymExprDepth : Nat := 256

def getInt (j : Json) : Dec Int := j.getInt?

def intJson (i : Int) : Json := Json.num (Lean.JsonNumber.fromInt i)

def wordJson (w : Lir.Word) : Json := nat w.toNat

def word? (j : Json) : Dec Lir.Word := do
  let n ← getNat j
  if n < 2 ^ 64 then pure (UInt64.ofNat n)
  else throw s!"word literal {n} exceeds 2^64"

def widthJson : Lir.Width → Json
  | .w8 => nat 0
  | .w16 => nat 1
  | .w32 => nat 2
  | .w64 => nat 3

def width? (j : Json) : Dec Lir.Width := do
  match ← getNat j with
  | 0 => pure .w8
  | 1 => pure .w16
  | 2 => pure .w32
  | 3 => pure .w64
  | n => throw s!"bad Lir.Width {n}"

def extJson : Lir.Ext → Json
  | .zero => nat 0
  | .sign => nat 1

def ext? (j : Json) : Dec Lir.Ext := do
  match ← getNat j with
  | 0 => pure .zero
  | 1 => pure .sign
  | n => throw s!"bad Lir.Ext {n}"

def scaleJson : X86.Scale → Json
  | .one => nat 1
  | .two => nat 2
  | .four => nat 4
  | .eight => nat 8

def scale? (j : Json) : Dec X86.Scale := do
  match ← getNat j with
  | 1 => pure .one
  | 2 => pure .two
  | 4 => pure .four
  | 8 => pure .eight
  | n => throw s!"bad X86.Scale {n}"

def baseJson : Lir.Base → Json
  | .v x => nat x
  | .ctx => str "c"

def base? (j : Json) : Dec Lir.Base :=
  match j with
  | .str "c" => pure .ctx
  | _ => .v <$> getNat j

def optJson {α : Type} (f : α → Json) : Option α → Json
  | none => Json.null
  | some a => f a

def opt? {α : Type} (f : Json → Dec α) (j : Json) : Dec (Option α) :=
  match j with
  | .null => pure none
  | _ => some <$> f j

def addrJson (m : Lir.Addr) : Json :=
  arr [optJson baseJson m.base,
       optJson (fun (x, s) => arr [nat x, scaleJson s]) m.index,
       intJson m.disp]

def addr? (j : Json) : Dec Lir.Addr := do
  match ← getArr j with
  | [b, idx, d] =>
    return { base := ← opt? base? b
             index := ← opt? (pair getNat scale?) idx
             disp := ← getInt d }
  | _ => throw s!"bad Lir.Addr {j.compress}"

def argJson : Lir.Arg → Json
  | .v x => nat x
  | .imm w => arr [str "i", wordJson w]

def arg? (j : Json) : Dec Lir.Arg :=
  match j with
  | .arr _ => do
    match ← getArr j with
    | [.str "i", w] => .imm <$> word? w
    | _ => throw s!"bad Lir.Arg {j.compress}"
  | _ => .v <$> getNat j

def condJson : Lir.Cond → Json
  | .eq => str "eq" | .ne => str "ne"
  | .ult => str "ult" | .ule => str "ule" | .ugt => str "ugt" | .uge => str "uge"
  | .slt => str "slt" | .sle => str "sle" | .sgt => str "sgt" | .sge => str "sge"
  | .tz => str "tz" | .tnz => str "tnz"

def cond? (j : Json) : Dec Lir.Cond := do
  match ← getStr j with
  | "eq" => pure .eq | "ne" => pure .ne
  | "ult" => pure .ult | "ule" => pure .ule | "ugt" => pure .ugt | "uge" => pure .uge
  | "slt" => pure .slt | "sle" => pure .sle | "sgt" => pure .sgt | "sge" => pure .sge
  | "tz" => pure .tz | "tnz" => pure .tnz
  | s => throw s!"bad Lir.Cond {s}"

def binOpJson : Lir.BinOp → Json
  | .add => str "add" | .sub => str "sub" | .and => str "and" | .or => str "or"
  | .xor => str "xor" | .mul => str "mul" | .shl => str "shl" | .shr => str "shr"
  | .sar => str "sar" | .rol => str "rol" | .ror => str "ror"
  | .udiv => str "udiv" | .urem => str "urem"

def binOp? (j : Json) : Dec Lir.BinOp := do
  match ← getStr j with
  | "add" => pure .add | "sub" => pure .sub | "and" => pure .and | "or" => pure .or
  | "xor" => pure .xor | "mul" => pure .mul | "shl" => pure .shl | "shr" => pure .shr
  | "sar" => pure .sar | "rol" => pure .rol | "ror" => pure .ror
  | "udiv" => pure .udiv | "urem" => pure .urem
  | s => throw s!"bad Lir.BinOp {s}"

def ovfJson : Lir.Ovf → Json
  | .addC => str "addC"
  | .subB => str "subB"
  | .mulOvf => str "mulOvf"

def ovf? (j : Json) : Dec Lir.Ovf := do
  match ← getStr j with
  | "addC" => pure .addC
  | "subB" => pure .subB
  | "mulOvf" => pure .mulOvf
  | s => throw s!"bad Lir.Ovf {s}"

def limbOpJson : Lir.LimbOp → Json
  | .mulWide64 a b => arr [str "mw", argJson a, argJson b]
  | .divWide64 hi lo d => arr [str "dw", argJson hi, argJson lo, argJson d]
  | .addCarry64 a b c => arr [str "ac", argJson a, argJson b, argJson c]
  | .subBorrow64 a b c => arr [str "sb", argJson a, argJson b, argJson c]
  | .mulAddCarry64 a b acc carry => arr [str "mac", argJson a, argJson b, argJson acc, argJson carry]

def limbOp? (j : Json) : Dec Lir.LimbOp := do
  match ← getArr j with
  | [.str "mw", a, b] => return .mulWide64 (← arg? a) (← arg? b)
  | [.str "dw", hi, lo, d] => return .divWide64 (← arg? hi) (← arg? lo) (← arg? d)
  | [.str "ac", a, b, c] => return .addCarry64 (← arg? a) (← arg? b) (← arg? c)
  | [.str "sb", a, b, c] => return .subBorrow64 (← arg? a) (← arg? b) (← arg? c)
  | [.str "mac", a, b, acc, carry] =>
      return .mulAddCarry64 (← arg? a) (← arg? b) (← arg? acc) (← arg? carry)
  | _ => throw s!"bad Lir.LimbOp {j.compress}"

def rhsJson : Lir.Rhs → Json
  | .arg a => arr [str "a", argJson a]
  | .bin o w a b => arr [str "b", binOpJson o, widthJson w, argJson a, argJson b]
  | .load w e m => arr [str "l", widthJson w, extJson e, addrJson m]
  | .addr m => arr [str "m", addrJson m]
  | .select c w a b t f =>
    arr [str "s", condJson c, widthJson w, argJson a, argJson b, argJson t, argJson f]
  | .test c w a b => arr [str "t", condJson c, widthJson w, argJson a, argJson b]
  | .bsr64 a => arr [str "r", argJson a]

def rhs? (j : Json) : Dec Lir.Rhs := do
  match ← getArr j with
  | [.str "a", a] => .arg <$> arg? a
  | [.str "b", o, w, a, b] => return .bin (← binOp? o) (← width? w) (← arg? a) (← arg? b)
  | [.str "l", w, e, m] => return .load (← width? w) (← ext? e) (← addr? m)
  | [.str "m", m] => .addr <$> addr? m
  | [.str "s", c, w, a, b, t, f] =>
    return .select (← cond? c) (← width? w) (← arg? a) (← arg? b) (← arg? t) (← arg? f)
  | [.str "t", c, w, a, b] => return .test (← cond? c) (← width? w) (← arg? a) (← arg? b)
  | [.str "r", a] => .bsr64 <$> arg? a
  | _ => throw s!"bad Lir.Rhs {j.compress}"

def stmtJson : Lir.Stmt → Json
  | .assign x r => arr [str "a", nat x, rhsJson r]
  | .limb r1 r2 op => arr [str "l", nat r1, nat r2, limbOpJson op]
  | .store w m a => arr [str "s", widthJson w, addrJson m, argJson a]
  | .call rs f as => arr [str "c", arr (rs.map nat), nat f, arr (as.map argJson)]

def stmt? (j : Json) : Dec Lir.Stmt := do
  match ← getArr j with
  | [.str "a", x, r] => return .assign (← getNat x) (← rhs? r)
  | [.str "l", r1, r2, op] => return .limb (← getNat r1) (← getNat r2) (← limbOp? op)
  | [.str "s", w, m, a] => return .store (← width? w) (← addr? m) (← arg? a)
  | [.str "c", rs, f, as] => return .call (← nats rs) (← getNat f) (← listOf arg? as)
  | _ => throw s!"bad Lir.Stmt {j.compress}"

def edgeJson (e : Lir.Edge) : Json :=
  arr [nat e.target, arr (e.args.map argJson)]

def edge? (j : Json) : Dec Lir.Edge := do
  match ← getArr j with
  | [target, args] => return { target := ← getNat target, args := ← listOf arg? args }
  | _ => throw s!"bad Lir.Edge {j.compress}"

def resourceJson : Sem.Resource → Json
  | .heap => str "h"
  | .stack => str "s"
  | .natOverflow => str "n"

def resource? (j : Json) : Dec Sem.Resource := do
  match ← getStr j with
  | "h" => pure .heap
  | "s" => pure .stack
  | "n" => pure .natOverflow
  | s => throw s!"bad Sem.Resource {s}"

def termJson : Lir.Term → Json
  | .jump e => arr [str "j", edgeJson e]
  | .br c w a b t f => arr [str "b", condJson c, widthJson w, argJson a, argJson b, edgeJson t, edgeJson f]
  | .brOvf o x a b ok ovf => arr [str "o", ovfJson o, nat x, argJson a, argJson b, edgeJson ok, edgeJson ovf]
  | .ret as => arr [str "r", arr (as.map argJson)]
  | .tail f as => arr [str "t", nat f, arr (as.map argJson)]
  | .fail r => arr [str "f", resourceJson r]
  | .trap => arr [str "x"]

def term? (j : Json) : Dec Lir.Term := do
  match ← getArr j with
  | [.str "j", e] => .jump <$> edge? e
  | [.str "b", c, w, a, b, t, f] =>
    return .br (← cond? c) (← width? w) (← arg? a) (← arg? b) (← edge? t) (← edge? f)
  | [.str "o", o, x, a, b, ok, ovf] =>
    return .brOvf (← ovf? o) (← getNat x) (← arg? a) (← arg? b) (← edge? ok) (← edge? ovf)
  | [.str "r", as] => .ret <$> listOf arg? as
  | [.str "t", f, as] => return .tail (← getNat f) (← listOf arg? as)
  | [.str "f", r] => .fail <$> resource? r
  | [.str "x"] => pure .trap
  | _ => throw s!"bad Lir.Term {j.compress}"

def blockJson (b : Lir.Block) : Json :=
  arr [arr (b.params.map nat), arr (b.body.toList.map stmtJson), termJson b.term, Json.bool b.cold]

def block? (j : Json) : Dec Lir.Block := do
  match ← getArr j with
  | [params, body, term, cold] =>
    return { params := ← nats params
             body := (← listOf stmt? body).toArray
             term := ← term? term
             cold := ← getBool cold }
  | _ => throw s!"bad Lir.Block {j.compress}"

def convJson : Lir.Conv → Json
  | .internal => Json.null
  | .sysvExport sym => str sym

def conv? (j : Json) : Dec Lir.Conv :=
  match j with
  | .null => pure .internal
  | _ => .sysvExport <$> getStr j

def funcJson (f : Lir.Func) : Json :=
  arr [str f.name, arr (f.params.map nat), nat f.results, arr (f.blocks.toList.map blockJson), convJson f.conv]

def func? (j : Json) : Dec Lir.Func := do
  match ← getArr j with
  | [name, params, results, blocks, conv] =>
    return { name := ← getStr name
             params := ← nats params
             results := ← getNat results
             blocks := (← listOf block? blocks).toArray
             conv := ← conv? conv }
  | _ => throw s!"bad Lir.Func {j.compress}"

def programJson (p : Lir.Program) : Json :=
  arr [nat p.main, arr (p.funcs.toList.map funcJson)]

def program? (j : Json) : Dec Lir.Program := do
  match ← getArr j with
  | [main, funcs] =>
    return { main := ← getNat main, funcs := (← listOf func? funcs).toArray }
  | _ => throw s!"bad Lir.Program {j.compress}"

/-! ### `Lir.Opt.ProgPlan` codec (total, fuel-bounded) -/

def symExprJson : Lir.Opt.SymExpr → Json
  | .reg x => nat x
  | .imm w => arr [str "i", wordJson w]
  | .ctx => str "c"
  | .bin o w a b => arr [str "b", binOpJson o, widthJson w, symExprJson a, symExprJson b]
  | .select c w a b t f =>
    arr [str "s", condJson c, widthJson w, symExprJson a, symExprJson b, symExprJson t, symExprJson f]
  | .test c w a b => arr [str "t", condJson c, widthJson w, symExprJson a, symExprJson b]
  | .bsr64 a => arr [str "r", symExprJson a]
  | .mulHi a b => arr [str "mh", symExprJson a, symExprJson b]
  | .divQ hi lo d => arr [str "dq", symExprJson hi, symExprJson lo, symExprJson d]
  | .divR hi lo d => arr [str "dr", symExprJson hi, symExprJson lo, symExprJson d]
  | .addCLo a b c => arr [str "acl", symExprJson a, symExprJson b, symExprJson c]
  | .addCHi a b c => arr [str "ach", symExprJson a, symExprJson b, symExprJson c]
  | .subBLo a b c => arr [str "sbl", symExprJson a, symExprJson b, symExprJson c]
  | .subBHi a b c => arr [str "sbh", symExprJson a, symExprJson b, symExprJson c]
  | .load snap w e addr => arr [str "l", nat snap, widthJson w, extJson e, symExprJson addr]

def symExprFuel? : Nat → Json → Dec Lir.Opt.SymExpr
  | 0, _ => throw s!"SymExpr nesting depth exceeds maximum {maxSymExprDepth}"
  | fuel + 1, j =>
    match j with
    | .str "c" => pure .ctx
    | .arr _ => do
      match ← getArr j with
      | [.str "i", w] => .imm <$> word? w
      | [.str "b", o, w, a, b] =>
        return .bin (← binOp? o) (← width? w) (← symExprFuel? fuel a) (← symExprFuel? fuel b)
      | [.str "s", c, w, a, b, t, f] =>
        return .select (← cond? c) (← width? w) (← symExprFuel? fuel a) (← symExprFuel? fuel b)
          (← symExprFuel? fuel t) (← symExprFuel? fuel f)
      | [.str "t", c, w, a, b] =>
        return .test (← cond? c) (← width? w) (← symExprFuel? fuel a) (← symExprFuel? fuel b)
      | [.str "r", a] => .bsr64 <$> symExprFuel? fuel a
      | [.str "mh", a, b] => return .mulHi (← symExprFuel? fuel a) (← symExprFuel? fuel b)
      | [.str "dq", hi, lo, d] =>
        return .divQ (← symExprFuel? fuel hi) (← symExprFuel? fuel lo) (← symExprFuel? fuel d)
      | [.str "dr", hi, lo, d] =>
        return .divR (← symExprFuel? fuel hi) (← symExprFuel? fuel lo) (← symExprFuel? fuel d)
      | [.str "acl", a, b, c] =>
        return .addCLo (← symExprFuel? fuel a) (← symExprFuel? fuel b) (← symExprFuel? fuel c)
      | [.str "ach", a, b, c] =>
        return .addCHi (← symExprFuel? fuel a) (← symExprFuel? fuel b) (← symExprFuel? fuel c)
      | [.str "sbl", a, b, c] =>
        return .subBLo (← symExprFuel? fuel a) (← symExprFuel? fuel b) (← symExprFuel? fuel c)
      | [.str "sbh", a, b, c] =>
        return .subBHi (← symExprFuel? fuel a) (← symExprFuel? fuel b) (← symExprFuel? fuel c)
      | [.str "l", snap, w, e, a] =>
        return .load (← getNat snap) (← width? w) (← ext? e) (← symExprFuel? fuel a)
      | _ => throw s!"bad Lir.Opt.SymExpr {j.compress}"
    | _ => .reg <$> getNat j

def symExpr? (j : Json) : Dec Lir.Opt.SymExpr := symExprFuel? maxSymExprDepth j

def pfactJson (f : Lir.Opt.PFact) : Json :=
  arr [condJson f.cond, widthJson f.width, symExprJson f.lhs, symExprJson f.rhs, Json.bool f.result]

def pfact? (j : Json) : Dec Lir.Opt.PFact := do
  match ← getArr j with
  | [c, w, lhs, rhs, res] =>
    return { cond := ← cond? c, width := ← width? w, lhs := ← symExpr? lhs, rhs := ← symExpr? rhs,
             result := ← getBool res }
  | _ => throw s!"bad Lir.Opt.PFact {j.compress}"

def memFactJson (m : Lir.Opt.MemFact) : Json :=
  arr [widthJson m.width, symExprJson m.addr, symExprJson m.val]

def memFact? (j : Json) : Dec Lir.Opt.MemFact := do
  match ← getArr j with
  | [w, addr, val] =>
    return { width := ← width? w, addr := ← symExpr? addr, val := ← symExpr? val }
  | _ => throw s!"bad Lir.Opt.MemFact {j.compress}"

def blockInvJson (inv : Lir.Opt.BlockInv) : Json :=
  let base :=
    [arr (inv.srcDef.map nat),
     arr (inv.tgtOf.map fun (y, e) => arr [nat y, symExprJson e]),
     arr (inv.srcEq.map fun (x, e) => arr [nat x, symExprJson e]),
     arr (inv.facts.map pfactJson)]
  arr (if inv.memEq.isEmpty then base else base ++ [arr (inv.memEq.map memFactJson)])

def blockInv? (j : Json) : Dec Lir.Opt.BlockInv := do
  match ← getArr j with
  | [srcDef, tgtOf, srcEq, facts] =>
    return { srcDef := ← nats srcDef
             tgtOf := ← listOf (pair getNat symExpr?) tgtOf
             srcEq := ← listOf (pair getNat symExpr?) srcEq
             facts := ← listOf pfact? facts
             memEq := [] }
  | [srcDef, tgtOf, srcEq, facts, memEq] =>
    return { srcDef := ← nats srcDef
             tgtOf := ← listOf (pair getNat symExpr?) tgtOf
             srcEq := ← listOf (pair getNat symExpr?) srcEq
             facts := ← listOf pfact? facts
             memEq := ← listOf memFact? memEq }
  | _ => throw s!"bad Lir.Opt.BlockInv {j.compress}"

def blockPlanJson (bp : Lir.Opt.BlockPlan) : Json :=
  arr [nat bp.target, blockInvJson bp.entryInv, arr (bp.afterCalls.map blockInvJson)]

def blockPlan? (j : Json) : Dec Lir.Opt.BlockPlan := do
  match ← getArr j with
  | [target, entryInv, afterCalls] =>
    return { target := ← getNat target
             entryInv := ← blockInv? entryInv
             afterCalls := ← listOf blockInv? afterCalls }
  | _ => throw s!"bad Lir.Opt.BlockPlan {j.compress}"

def funcPlanJson (fp : Lir.Opt.FuncPlan) : Json :=
  let blocksJ := arr (fp.blocks.toList.map (optJson blockPlanJson))
  if fp.extra.isEmpty then blocksJ
  else
    let extraJ := arr (fp.extra.map fun (lbl, bp) => arr [nat lbl, blockPlanJson bp])
    arr [str "v2", blocksJ, extraJ]

def funcPlan? (j : Json) : Dec Lir.Opt.FuncPlan := do
  match ← getArr j with
  | [.str "v2", blocksJ, extraJ] =>
    return { blocks := (← listOf (opt? blockPlan?) blocksJ).toArray
             extra := ← listOf (pair getNat blockPlan?) extraJ }
  | _ =>
    return { blocks := (← listOf (opt? blockPlan?) j).toArray }

def progPlanJson (pp : Lir.Opt.ProgPlan) : Json :=
  arr (pp.funcs.toList.map (optJson funcPlanJson))

def progPlan? (j : Json) : Dec Lir.Opt.ProgPlan := do
  return { funcs := (← listOf (opt? funcPlan?) j).toArray }

def optCertJson (c : OptReplayCert) : Json :=
  Json.arr #[str optCertFormat, CertJson.cert c.base, programJson c.optLir, optJson progPlanJson c.optPlan]

def optCert? (j : Json) : Dec OptReplayCert := do
  match ← getArr j with
  | [.str f, base, optLir, optPlan] =>
    unless f == optCertFormat do throw s!"opt.cert: unsupported format {f}"
    return { base := ← CertJson.cert? base
             optLir := ← program? optLir
             optPlan := ← opt? progPlan? optPlan }
  | _ => throw "opt.cert: unsupported certificate envelope"

def rcOptCertJson (c : RcOptReplayCert) : Json :=
  Json.arr #[str rcOptCertFormat, CertJson.cert c.rc.base, c.rc.own, programJson c.optLir,
    optJson progPlanJson c.optPlan]

def rcOptCert? (j : Json) : Dec RcOptReplayCert := do
  match ← getArr j with
  | [.str f, base, own, optLir, optPlan] =>
    unless f == rcOptCertFormat do throw s!"rc.opt.cert: unsupported format {f}"
    return { rc := { base := ← CertJson.cert? base, own }
             optLir := ← program? optLir
             optPlan := ← opt? progPlan? optPlan }
  | _ => throw "rc.opt.cert: unsupported certificate envelope"

end OptJson

/-- Whether `text` begins with the `"ixcc/opt-cert/1"` JSON envelope tag. -/
def isOptCertText (text : String) : Bool :=
  text.trimAscii.toString.startsWith "[\"ixcc/opt-cert/1\""

/-- Whether `text` begins with the `"ixcc/rc-opt-cert/1"` JSON envelope tag. -/
def isRcOptCertText (text : String) : Bool :=
  text.trimAscii.toString.startsWith "[\"ixcc/rc-opt-cert/1\""

def OptReplayCert.toText (c : OptReplayCert) : String :=
  (OptJson.optCertJson c).compress

def OptReplayCert.ofText (text : String) : Except String OptReplayCert := do
  CertJson.checkJsonText text
  let j ← Lean.Json.parse text
  OptJson.optCert? j

def OptReplayCert.parse (text : String) : Except Err OptReplayCert :=
  (OptReplayCert.ofText text).mapError fun message =>
    { stage := .cert, code := "cert.parse", message }

def OptReplayCert.toFile (c : OptReplayCert) : String := c.toText ++ "\n"

structure OptReplayCert.Read where
  text : String
  cert : OptReplayCert
  read : OptReplayCert.parse text = .ok cert

def OptReplayCert.readBack (c : OptReplayCert) : Except Err OptReplayCert.Read :=
  let text := c.toFile
  match h : OptReplayCert.parse text with
  | .ok d => .ok ⟨text, d, h⟩
  | .error e => .error e

def RcOptReplayCert.toText (c : RcOptReplayCert) : String :=
  (OptJson.rcOptCertJson c).compress

def RcOptReplayCert.ofText (text : String) : Except String RcOptReplayCert := do
  CertJson.checkJsonText text
  let j ← Lean.Json.parse text
  OptJson.rcOptCert? j

def RcOptReplayCert.parse (text : String) : Except Err RcOptReplayCert :=
  (RcOptReplayCert.ofText text).mapError fun message =>
    { stage := .cert, code := "cert.parse", message }

def RcOptReplayCert.toFile (c : RcOptReplayCert) : String := c.toText ++ "\n"

structure RcOptReplayCert.Read where
  text : String
  cert : RcOptReplayCert
  read : RcOptReplayCert.parse text = .ok cert

def RcOptReplayCert.readBack (c : RcOptReplayCert) : Except Err RcOptReplayCert.Read :=
  let text := c.toFile
  match h : RcOptReplayCert.parse text with
  | .ok d => .ok ⟨text, d, h⟩
  | .error e => .error e

/-! ## Zero-RC / Immortal Certified `--opt` Replay -/

/-- Artifact produced by certified `--opt` replay (`runOpt`). -/
structure OptArtifact where
  front : Recheck.Front
  optLir : Lir.Program
  xv : Xv.VProgram
  xl : Xv.LProgram
  backend : Backend.Artifact
  roots : List Recheck.Root

def OptArtifact.object (a : OptArtifact) : ByteArray := a.backend.object
def OptArtifact.bytes (a : OptArtifact) : List UInt8 := a.object.data.toList
abbrev OptArtifact.blocks (a : OptArtifact) : Nat := a.backend.stacked.program.blocks.size

/-- Project an `OptArtifact` to `Recheck.Artifact` for CLI reporting, `DefAsserts`,
and standalone executable building (`Exe.build` / `Exe.buildMachine`). -/
def OptArtifact.toRecheckArtifact (a : OptArtifact) : Recheck.Artifact :=
  { src := a.front.src
    checked := a.front.checked
    lam := a.front.lam
    anf := a.front.anf
    fir := a.front.fir
    own := a.front.own
    cfg := a.front.cfg
    lowered := { a.front.lowered with program := a.optLir }
    xv := a.xv
    xl := a.xl
    backend := a.backend
    roots := a.roots }

/-- Certified `--opt` provenance for zero-RC (lowering 1, pass policy 2, covered). -/
def optProvenance (cfg : Config) (f : Recheck.Front) : X86.ELF.Provenance :=
  cfg.provenance.getD (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 1 Recheck.optPassPolicy)

/-- Backend configuration for certified `--opt` replay. -/
def optBackendConfig (cfg : Config) (f : Recheck.Front) (c : Recheck.Cert) : Backend.Config :=
  { f.lowered.config (optProvenance cfg f) with
    layouts := some c.frames, order := some c.order, env := Recheck.replayEnv cfg c }

/-- **Certified `--opt` replay (zero-RC / immortal)**: replays `Recheck.runLir`,
applies the formally verified `Lir.Opt.run` pipeline (validated local SSA opt +
all 6 structural passes: `inlineTailLoop`, `inlineHelpersLoop`, `versionOddLoop`,
`ifConvLoop`, `inlineSelfLoop`, `unrollLoop`), validates the `OptReplayCert`
against that optimized program via `checkOptCert` (`Lir.Opt.validateCert` /
`checkProgramWithPlan`), selects Xv, validates and applies the post-opt allocation
certificate, and emits the checked ELF64 object. -/
def runOpt (cfg : Config) (P : Src.Program) (cert : OptReplayCert) : Except Err OptArtifact := do
  let f ← Recheck.runLir cfg P cert.base
  let structLir := Lir.Opt.run f.lowered.program
  let optLir ← checkOptCert structLir cert.optLir cert.optPlan
  let xv ← (Xv.Select.select optLir).mapError Err.ofSelect
  (Xv.Validate.program (Recheck.replayEnv cfg cert.base) xv cert.base.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv cert.base.alloc).mapError fun msg =>
    { stage := .alloc, code := "alloc.apply", message := msg }
  let bcfg := optBackendConfig cfg f cert.base
  let (stacked, program, exports) ← (Backend.lay xl bcfg).mapError Err.ofBackend
  Recheck.checkSymbols stacked.exports
  let backend ← (Backend.finish xl.main stacked program exports (optProvenance cfg f)).mapError
    Err.ofBackend
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.exports.zip f.lowered.roots))
  let roots := Recheck.rootsOf cfg f.src f.cfg f.lowered rows
  pure { front := f, optLir, xv, xl, backend, roots }

/-- Run `runOpt` and verify contract-aware `Own.Plain` canonical acceptance
(mirroring `Recheck.runWithContracts` for the `.zeroRc` policy). -/
def runOptWithContracts (cfg : Config) (P : Src.Program) (cert : OptReplayCert)
    (params : Nat := Anf.maxParamTotal) : Except Err OptArtifact := do
  let a ← runOpt cfg P cert
  (Own.Plain.Certificate.checkParamTotal params a.front.fir).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  if a.toRecheckArtifact.checkContractOwn then
    pure a
  else
    throw { stage := .cert, code := "own.plain", message := "contract ownership domain check failed" }

/-- Enforce decoded Ixon v5 `Definition.asserts` on an optimized zero-RC / immortal
`OptArtifact` against both pre-`Lir.Opt` `art.front.lowered.program` and post-`Lir.Opt`
`art.optLir` (with post-opt frame layouts `cert.base.frames`). -/
def checkOptWithReading (rd : Src.KernelFront.Reading) (art : OptArtifact)
    (cert : OptReplayCert) (witness? : Option DefAsserts.StackWitness := none) : Except Err Unit := do
  let asserts := rd.assertsMap art.front.src
  DefAsserts.checkMidNoUnsafeInline asserts art.front.src art.front.lam cert.base.mid
  let preCtx : DefAsserts.CheckCtx :=
    { cfg := art.front.cfg, lir := art.front.lowered.program,
      frames := cert.base.frames, lam := some art.front.lam }
  DefAsserts.check preCtx asserts none
  let postCtx : DefAsserts.CheckCtx :=
    { cfg := art.front.cfg, lir := art.optLir,
      frames := cert.base.frames, lam := some art.front.lam }
  DefAsserts.check postCtx asserts witness?

/-- Direct replay calling `Recheck.runLir`, `Lir.Opt.run`, and `Backend.compileWithOptCert`
(using `Backend.compile`'s validated allocator and `cert.base` frame/order hints). -/
def runOptWithBackend (cfg : Config) (P : Src.Program) (cert : OptReplayCert) :
    Except Err (Recheck.Front × Backend.Artifact) := do
  let f ← Recheck.runLir cfg P cert.base
  let bcfg := optBackendConfig cfg f cert.base
  let art ← (Backend.compileWithOptCert cert.optLir (Lir.Opt.run f.lowered.program) bcfg).mapError Err.ofBackend
  pure (f, art)

/-! ## Plain-RC Certified `--opt` Replay -/

/-- Artifact produced by plain-RC certified `--opt` replay (`runOptRc`). -/
structure RcOptArtifact where
  front : RcReplay.Front
  optLir : Lir.Program
  xv : Xv.VProgram
  xl : Xv.LProgram
  backend : Backend.Artifact
  roots : List Recheck.Root

def RcOptArtifact.object (a : RcOptArtifact) : ByteArray := a.backend.object
def RcOptArtifact.bytes (a : RcOptArtifact) : List UInt8 := a.object.data.toList
abbrev RcOptArtifact.blocks (a : RcOptArtifact) : Nat := a.backend.stacked.program.blocks.size

/-- Project an `RcOptArtifact` to `Recheck.Artifact` for CLI reporting and executable building. -/
def RcOptArtifact.toRecheckArtifact (a : RcOptArtifact) : Recheck.Artifact :=
  { src := a.front.src
    checked := a.front.checked
    lam := a.front.lam
    anf := a.front.anf
    fir := a.front.fir
    own := Own.immortal a.front.fir
    cfg := a.front.cfg.base
    lowered := { a.front.lowered with program := a.optLir }
    xv := a.xv
    xl := a.xl
    backend := a.backend
    roots := a.roots }

/-- Plain-RC unified clobber environment applying `c.allowRbp` (`envUnified`: tight per-proc
`layout.arrEnv` on array-using programs, `layout.env` on array-free programs). -/
def rcOptEnv (cfg : Config) (f : RcReplay.Front) (c : Recheck.Cert) : Xv.Xl.Env :=
  { f.envUnified cfg.env with allowRbp := c.allowRbp }

/-- Certified `--opt` provenance for plain-RC (lowering 3, pass policy 2, covered). -/
def rcOptProvenance (cfg : Config) (f : RcReplay.Front) : X86.ELF.Provenance :=
  cfg.provenance.getD (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 3 Recheck.optPassPolicy)

/-- Backend configuration for plain-RC certified `--opt` replay. -/
def rcOptBackendConfig (cfg : Config) (f : RcReplay.Front) (c : Recheck.Cert) : Backend.Config :=
  { f.lowered.config (rcOptProvenance cfg f) with
    layouts := some c.frames, order := some c.order, reps := f.reps, env := rcOptEnv cfg f c }

/-- **Certified `--opt` replay (plain-RC, unified 12/12 array semantics)**: replays
`RcReplay.runFrontUnified`, applies the formally verified `Lir.Opt.run` pipeline,
validates `cert.optLir` against that optimized program via `checkOptCert`, selects
Xv, validates and applies the post-opt allocation certificate under `rcOptEnv`,
and emits the checked ELF64 object. -/
def runOptRc (cfg : Config) (P : Src.Program) (cert : RcOptReplayCert) :
    Except Err RcOptArtifact := do
  let f ← RcReplay.runFrontUnified cfg P cert.rc
  let structLir := Lir.Opt.run f.lowered.program
  let optLir ← checkOptCert structLir cert.optLir cert.optPlan
  let rcEnv := rcOptEnv cfg f cert.rc.base
  let xv ← (Xv.Select.select optLir).mapError Err.ofSelect
  (Xv.Validate.program rcEnv xv cert.rc.base.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv cert.rc.base.alloc).mapError fun msg =>
    { stage := .alloc, code := "alloc.apply", message := msg }
  let bcfg := rcOptBackendConfig cfg f cert.rc.base
  let (stacked, program, exports) ← (Backend.lay xl bcfg).mapError Err.ofBackend
  Recheck.checkSymbols stacked.exports
  let backend ← (Backend.finish xl.main stacked program exports (rcOptProvenance cfg f)).mapError
    Err.ofBackend
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.roots))
  let roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered rows
  pure { front := f, optLir, xv, xl, backend, roots }

/-- Enforce decoded Ixon v5 `Definition.asserts` on an optimized plain-RC
`RcOptArtifact` against **both** pre-`Lir.Opt` `art.front.lowered.program`
(preserving pre-inlining `Cfg` call-graph reachability so an inlined helper
cannot erase a call edge) **and** post-`Lir.Opt` `art.optLir` (and post-opt
frame layouts), using `DefAsserts.ctxOfRcFront` so array-using programs resolve
exact `Cfg.Rc.ArrayNative` RC/allocation `FunId`s. -/
def checkRcOptWithReading (rd : Src.KernelFront.Reading) (art : RcOptArtifact)
    (cert : RcOptReplayCert) (witness? : Option DefAsserts.StackWitness := none) : Except Err Unit := do
  let asserts := rd.assertsMap art.front.src
  DefAsserts.checkMidNoUnsafeInline asserts art.front.src art.front.lam cert.rc.base.mid
  let preCtx := DefAsserts.ctxOfRcFront art.front art.front.lowered.program cert.rc.base.frames
  DefAsserts.check preCtx asserts none
  let postCtx := DefAsserts.ctxOfRcFront art.front art.optLir cert.rc.base.frames
  DefAsserts.check postCtx asserts witness?

/-- Direct plain-RC replay calling `RcReplay.runFrontUnified`, `Lir.Opt.run`,
and `Backend.compileWithOptCert`. -/
def runOptRcWithBackend (cfg : Config) (P : Src.Program) (cert : RcOptReplayCert) :
    Except Err (RcReplay.Front × Backend.Artifact) := do
  let f ← RcReplay.runFrontUnified cfg P cert.rc
  let bcfg := rcOptBackendConfig cfg f cert.rc.base
  let art ← (Backend.compileWithOptCert cert.optLir (Lir.Opt.run f.lowered.program) bcfg).mapError Err.ofBackend
  pure (f, art)

/-! ## Untrusted Producers (`produceOpt`, `produceOptWith`, `produceOptRc`, `produceOptRcWith`) -/

/-- What `produceOptWith` / `finishZeroRcOptCert` produced beside the certificate. -/
structure ProducedOpt where
  cert : OptReplayCert
  text : String
  read : OptReplayCert.parse text = .ok cert
  alloc : List Xv.Alloc.Outcome
  wordHints : Array Src.Diag

/-- What `produceOptRcWith` produced beside the certificate. -/
structure ProducedOptRc where
  cert : RcOptReplayCert
  text : String
  read : RcOptReplayCert.parse text = .ok cert
  front : RcReplay.ProducedFir
  alloc : List Xv.Alloc.Outcome

/-- Read back `OptReplayCert` through its JSON parser, falling back to `optPlan := none`
if an explicit plan exceeds JSON text or depth limits (replay still runs `Lir.Opt.validateCert`). -/
private def readBackOptCert (base : Recheck.Cert) (optLir : Lir.Program)
    (optPlan : Option Lir.Opt.ProgPlan) : Except Err OptReplayCert.Read :=
  match OptReplayCert.readBack { base, optLir, optPlan } with
  | .ok r => .ok r
  | .error e =>
    if optPlan.isSome then OptReplayCert.readBack { base, optLir, optPlan := none }
    else .error e

/-- Read back `RcOptReplayCert` through its JSON parser, falling back to `optPlan := none`
if an explicit plan exceeds JSON text or depth limits. -/
private def readBackRcOptCert (rc : RcReplay.Cert) (optLir : Lir.Program)
    (optPlan : Option Lir.Opt.ProgPlan) : Except Err RcOptReplayCert.Read :=
  match RcOptReplayCert.readBack { rc, optLir, optPlan } with
  | .ok r => .ok r
  | .error e =>
    if optPlan.isSome then RcOptReplayCert.readBack { rc, optLir, optPlan := none }
    else .error e

/-- Finish a zero-RC / immortal certified `--opt` certificate from an already-produced
`RcReplay.ProducedFir` (using `front.rawFir`, matching `RcReplay.finishZeroRcCert`). -/
def finishZeroRcOptCert (cfg : Config) (front : RcReplay.ProducedFir) (withPlan : Bool := true) :
    Except Err ProducedOpt := do
  let C := Cfg.lower (Own.immortal front.rawFir)
  Recheck.checkParams cfg C (C.exports.zipIdx.map fun (f, i) => (i, f))
  if !(Rt.lowerStrs C).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the immortal Rt.lower path" }
  let lowered ← (Rt.lower { names := cfg.names } C).mapError Err.ofRt
  let structLir := Lir.Opt.run lowered.program
  let optLir := structLir
  let optPlan := if withPlan then some (Lir.Opt.inferProgPlan structLir optLir) else none
  let _ ← checkOptCert structLir optLir optPlan
  let (xv, _) ← (Xv.Select.run optLir).mapError Err.ofSelect
  let r ← (Xv.Alloc.runProducer cfg.env xv).mapError fun m =>
    { stage := .alloc, code := "alloc.fallback", message := m }
  let layouts := Xv.Stacking.produce r.program
  let stacked ← (Xv.Stacking.run r.program layouts lowered.reps cfg.env).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let built : Recheck.Cert :=
    { table := front.tableCert, relevance := front.relevance, mid := front.mid,
      alloc := r.outs, frames := layouts, order, allowRbp := cfg.env.allowRbp }
  let ⟨text, cert, read⟩ ← readBackOptCert built optLir optPlan
  pure { cert, text, read, alloc := r.outcomes, wordHints := front.wordHints }

/-- Untrusted producer for zero-RC / immortal certified `--opt` replay, returning
the read-back certificate text, outcomes, and word hints for the CLI. -/
def produceOptWith (cfg : Config) (inp : Recheck.Input) (withPlan : Bool := true) :
    Except Err ProducedOpt := do
  let cfg := cfg.forInput inp
  let ps ← Recheck.produceSource cfg inp
  let (lam, _) ← (Lam.erase ps.src ps.checked).mapError Err.ofErase
  let trace ← Recheck.produceAnf (Recheck.withAssertedNoInline inp.kernel.rd ps.src cfg.budgets) lam
  let (anf, _) ← Recheck.produceClosures ps.src trace
  let fir ← (Fir.lower anf).mapError Err.ofFir
  let C := Cfg.lower (Own.immortal fir)
  Recheck.checkParams cfg C (C.exports.zipIdx.map fun (f, i) => (i, f))
  if !(Rt.lowerStrs C).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the immortal Rt.lower path" }
  let lowered ← (Rt.lower { names := cfg.names } C).mapError Err.ofRt
  let structLir := Lir.Opt.run lowered.program
  let optLir := structLir
  let optPlan := if withPlan then some (Lir.Opt.inferProgPlan structLir optLir) else none
  let _ ← checkOptCert structLir optLir optPlan
  let (xv, _) ← (Xv.Select.run optLir).mapError Err.ofSelect
  let r ← (Xv.Alloc.runProducer cfg.env xv).mapError fun m =>
    { stage := .alloc, code := "alloc.fallback", message := m }
  let layouts := Xv.Stacking.produce r.program
  let stacked ← (Xv.Stacking.run r.program layouts lowered.reps cfg.env).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let built : Recheck.Cert :=
    { table := Src.Table.TableCert.ofTable ps.table, relevance := ps.ann, mid := trace.cert,
      alloc := r.outs, frames := layouts, order, allowRbp := cfg.env.allowRbp }
  let ⟨text, cert, read⟩ ← readBackOptCert built optLir optPlan
  pure { cert, text, read, alloc := r.outcomes, wordHints := ps.wordHints }

/-- Untrusted producer for zero-RC / immortal certified `--opt` replay.
Runs the front end, lowers to `Lir`, runs formally verified `Lir.Opt.run`
(local SSA opt + all 6 structural passes), allocates registers under `cfg.env`
(using 14 GPRs when `cfg.env.allowRbp`), computes frame layouts and block order,
and returns the `OptReplayCert`. -/
def produceOpt (cfg : Config) (inp : Recheck.Input) (withPlan : Bool := true) :
    Except Err OptReplayCert :=
  (·.cert) <$> produceOptWith cfg inp withPlan

/-- Produce and replay a zero-RC certified `--opt` artifact. -/
def compileOpt (cfg : Config) (inp : Recheck.Input) (withPlan : Bool := true) :
    Except Err (OptReplayCert × OptArtifact) := do
  let cfg := cfg.forInput inp
  let cert ← produceOpt cfg inp withPlan
  let art ← runOpt cfg inp.program cert
  pure (cert, art)

private def finishPlainRcOptWith (cfg : Config) (front : RcReplay.ProducedFir)
    (own : Own.Plain.Program) (encoded? : Option Lean.Json) (withPlan : Bool) :
    Except Err ProducedOptRc := do
  let ownJson := encoded?.getD (Own.Plain.Certificate.encodeWith own.bodies own.borrows)
  let admittedOwn ← (Own.Plain.Certificate.admit front.fir ownJson).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  (Own.Plain.writtenHonouredE front.enrichedFir admittedOwn.borrows admittedOwn.uniqs).mapError
    fun message => { stage := .cert, code := "assert.contract.written", message }
  let some candidate₀ := Cfg.Rc.generate front.fir admittedOwn.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  let candidate := if front.fir.hasArrPrim then candidate₀ else Cfg.Rc.Raw.withLayout front.fir candidate₀
  unless Cfg.Rc.checkScopedProgramAuto front.fir admittedOwn.bodies candidate admittedOwn.borrows admittedOwn.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  Recheck.checkParams cfg candidate.base (candidate.base.exports.zipIdx.map fun (f, i) => (i, f))
  if !(Rt.lowerStrs candidate.base).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the plain-RC path" }
  let lowered ← (Cfg.Rc.Public.lowerUnifiedAuto { names := cfg.names } front.fir admittedOwn.bodies
      candidate admittedOwn.borrows admittedOwn.uniqs).mapError fun message =>
    { stage := .rt, code := "rc.lower", message }
  let structLir := Lir.Opt.run lowered.runtime.program
  let optLir := structLir
  let optPlan := if withPlan then some (Lir.Opt.inferProgPlan structLir optLir) else none
  let _ ← checkOptCert structLir optLir optPlan
  let reps : Lir.FunId → Option (List Xv.Stacking.ArgRep) :=
    (⟨lowered.runtime, lowered.drop⟩ : Cfg.Rc.Public.Lowered).reps
  let layout : Cfg.Rc.Native.Layout :=
    ⟨candidate.base.size, candidate.base.ctors.filter (fun c => c.arity > 0)⟩
  let rcEnv : Xv.Xl.Env :=
    if front.fir.hasArrPrim then { layout.arrEnv cfg.env with allowRbp := cfg.env.allowRbp }
    else { layout.env cfg.env with allowRbp := cfg.env.allowRbp }
  let (xv, _) ← (Xv.Select.run optLir).mapError Err.ofSelect
  let allocated ← (Xv.Alloc.runProducer rcEnv xv).mapError fun message =>
    { stage := .alloc, code := "alloc.fallback", message }
  let frames := Xv.Stacking.produce allocated.program
  let stacked ← (Xv.Stacking.run allocated.program frames reps rcEnv).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let base : Recheck.Cert :=
    { table := front.tableCert, relevance := front.relevance, mid := front.mid,
      alloc := allocated.outs, frames, order, allowRbp := cfg.env.allowRbp }
  let ⟨text, cert, read⟩ ← readBackRcOptCert { base, own := ownJson } optLir optPlan
  pure { cert, text, read, front, alloc := allocated.outcomes }

/-- Finish a plain-RC certified `--opt` certificate from an already-produced `ProducedFir`
(unified 12/12 array-aware dispatch). -/
def finishPlainRcOptCert (cfg : Config) (front : RcReplay.ProducedFir) (withPlan : Bool := true) :
    Except Err ProducedOptRc := do
  (Own.Plain.Certificate.checkParamTotal Anf.maxParamTotal front.fir).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  unless Own.Plain.contractProgramDomain front.fir && Own.Plain.checkBoolPins front.fir do
    throw { stage := .cert, code := "own.plain",
            message := "own.cert.check: ownership proposal or source domain refused" }
  let enriched := front.enrichedFir
  if front.fir.hasArrPrim then
    let (arrBodies, arrBorrows, arrUniqs) := Own.Plain.Live.liveMapArr enriched
    let fullOwn : Own.Plain.Program :=
      { source := enriched, bodies := arrBodies, borrows := arrBorrows, uniqs := arrUniqs }
    let fullAttempt : Except Err ProducedOptRc := do
      (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork arrBodies).mapError fun message =>
        { stage := .cert, code := "own.plain", message }
      let ownJson := Own.Plain.Certificate.encodeFull front.fir arrBodies arrBorrows arrUniqs
      RcReplay.checkOwnJsonLimits ownJson
      finishPlainRcOptWith cfg front fullOwn (some ownJson) withPlan
    match fullAttempt with
    | .ok p => pure p
    | .error _ =>
      let (bBodies, bBorrows) := Own.Plain.Live.liveMapWithArr enriched
      let borrowOwn : Own.Plain.Program := { source := enriched, bodies := bBodies, borrows := bBorrows }
      let borrowAttempt : Except Err ProducedOptRc := do
        (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork bBodies).mapError fun message =>
          { stage := .cert, code := "own.plain", message }
        let ownJson := Own.Plain.Certificate.encodeWith bBodies bBorrows
        RcReplay.checkOwnJsonLimits ownJson
        finishPlainRcOptWith cfg front borrowOwn (some ownJson) withPlan
      match borrowAttempt with
      | .ok p => pure p
      | .error _ =>
        (Own.Plain.writtenHonouredE enriched .leaf .leaf).mapError fun message =>
          { stage := .cert, code := "assert.contract.written", message }
        let bodies := RcReplay.ArrLive.placeArrMap front.fir
        let arrOwn : Own.Plain.Program := { source := enriched, bodies }
        (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork bodies).mapError fun message =>
          { stage := .cert, code := "own.plain", message }
        let ownJson := Own.Plain.Certificate.encode bodies
        RcReplay.checkOwnJsonLimits ownJson
        finishPlainRcOptWith cfg front arrOwn (some ownJson) withPlan
  else
  let (deepBodies, deepBorrows, deepUniqs, _, _, _) := Own.Plain.Live.liveMapDeep enriched
  let (fbipBodies, fbipBorrows, fbipUniqs) := Own.Plain.Live.liveMapFull enriched
  let needDeep := front.hasNoRc || !Own.Plain.writtenHonoured enriched fbipBorrows fbipUniqs
  let deepAttempt : Except Err ProducedOptRc := do
    unless needDeep || RcReplay.preferDeepOverFull deepBodies fbipBodies do
      throw { stage := .cert, code := "own.plain",
              message := "deep-unique FBIP did not improve static RC cost over standard FBIP" }
    let deepOwn : Own.Plain.Program :=
      { source := enriched, bodies := deepBodies, borrows := deepBorrows, uniqs := deepUniqs }
    (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork deepOwn.bodies).mapError fun message =>
      { stage := .cert, code := "own.plain", message }
    let ownJson := Own.Plain.Certificate.encodeFull front.fir deepOwn.bodies deepOwn.borrows deepOwn.uniqs
    RcReplay.checkOwnJsonLimits ownJson
    finishPlainRcOptWith cfg front deepOwn (some ownJson) withPlan
  match deepAttempt with
  | .ok p => pure p
  | .error _ =>
  let fbipOwn : Own.Plain.Program :=
    { source := enriched, bodies := fbipBodies, borrows := fbipBorrows, uniqs := fbipUniqs }
  let fbipAttempt : Except Err ProducedOptRc := do
    (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork fbipOwn.bodies).mapError fun message =>
      { stage := .cert, code := "own.plain", message }
    let ownJson := Own.Plain.Certificate.encodeFull front.fir fbipOwn.bodies fbipOwn.borrows fbipOwn.uniqs
    RcReplay.checkOwnJsonLimits ownJson
    finishPlainRcOptWith cfg front fbipOwn (some ownJson) withPlan
  match fbipAttempt with
  | .ok p => pure p
  | .error _ =>
    let (borrowBodies, borrows) := Own.Plain.Live.liveMapWith enriched
    let borrowOwn : Own.Plain.Program := { source := enriched, bodies := borrowBodies, borrows }
    let borrowAttempt : Except Err ProducedOptRc := do
      (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork borrowOwn.bodies).mapError fun message =>
        { stage := .cert, code := "own.plain", message }
      let ownJson := Own.Plain.Certificate.encodeWith borrowOwn.bodies borrowOwn.borrows
      RcReplay.checkOwnJsonLimits ownJson
      finishPlainRcOptWith cfg front borrowOwn (some ownJson) withPlan
    match borrowAttempt with
    | .ok p => pure p
    | .error _ =>
      let liveOwn : Own.Plain.Program :=
        { source := enriched, bodies := Own.Plain.Live.liveMap enriched }
      let liveAttempt : Except Err ProducedOptRc := do
        (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork liveOwn.bodies).mapError fun message =>
          { stage := .cert, code := "own.plain", message }
        let ownJson := Own.Plain.Certificate.encode liveOwn.bodies
        RcReplay.checkOwnJsonLimits ownJson
        finishPlainRcOptWith cfg front liveOwn (some ownJson) withPlan
      match liveAttempt with
      | .ok p => pure p
      | .error _ =>
        (Own.Plain.writtenHonouredE enriched .leaf .leaf).mapError fun message =>
          { stage := .cert, code := "assert.contract.written", message }
        let canonicalOwn : Own.Plain.Program :=
          { source := enriched
            bodies := enriched.funs.map fun fd => Own.Plain.lowerCode (fd.params.map (·.1)) [] fd.body }
        (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork canonicalOwn.bodies).mapError fun message =>
          { stage := .cert, code := "own.plain", message }
        let ownJson := Own.Plain.Certificate.encode canonicalOwn.bodies
        RcReplay.checkOwnJsonLimits ownJson
        finishPlainRcOptWith cfg front canonicalOwn (some ownJson) withPlan

/-- Untrusted producer for plain-RC certified `--opt` replay, returning the read-back
certificate text, front-end witness, and allocation outcomes. -/
def produceOptRcWith (cfg : Config) (inp : Recheck.Input) (withPlan : Bool := true) :
    Except Err ProducedOptRc := do
  let cfg := cfg.forInput inp
  let front ← RcReplay.produceFir cfg inp
  finishPlainRcOptCert cfg front withPlan

/-- Produce and replay a plain-RC certified `--opt` certificate from `front`, checking
decoded `Definition.asserts` (used by `--rc auto --opt`). -/
def produceOptPlain (cfg : Config) (inp : Recheck.Input) (front : RcReplay.ProducedFir)
    (withPlan : Bool := true) : Except Err (ProducedOptRc × RcOptArtifact) := do
  let p ← finishPlainRcOptCert cfg front withPlan
  let a ← runOptRc cfg inp.program p.cert
  checkRcOptWithReading inp.kernel.rd a p.cert
  pure (p, a)

/-- Untrusted producer for plain-RC certified `--opt` replay. -/
def produceOptRc (cfg : Config) (inp : Recheck.Input) (withPlan : Bool := true) :
    Except Err RcOptReplayCert :=
  (·.cert) <$> produceOptRcWith cfg inp withPlan

/-- Produce and replay a plain-RC certified `--opt` artifact. -/
def compileOptRc (cfg : Config) (inp : Recheck.Input) (withPlan : Bool := true) :
    Except Err (RcOptReplayCert × RcOptArtifact) := do
  let cfg := cfg.forInput inp
  let cert ← produceOptRc cfg inp withPlan
  let art ← runOptRc cfg inp.program cert
  pure (cert, art)

/-! ## Codec self-checks -/

#guard
  let p : Lir.Program := {
    main := 0
    funcs := #[{
      name := "f", params := [0, 1], results := 1, conv := .sysvExport "cx_f"
      blocks := #[{
        params := [2]
        body := #[
          .assign 3 (.bin .add .w64 (.v 0) (.imm 42)),
          .assign 4 (.load .w64 .zero { base := some .ctx, index := some (1, .eight), disp := -16 }),
          .limb 5 6 (.mulWide64 (.v 3) (.v 4)),
          .store .w32 { base := some (.v 0), disp := 8 } (.v 5),
          .call [7] 0 [.v 6]
        ]
        term := .br .ult .w64 (.v 7) (.imm 10) { target := 0, args := [.v 7] } { target := 1 }
        cold := false
      }, {
        term := .ret [.v 2]
        cold := true
      }]
    }]
  }
  let plan : Lir.Opt.ProgPlan := {
    funcs := #[some {
      blocks := #[some {
        target := 0
        entryInv := {
          srcDef := [0, 1]
          tgtOf := [(0, .reg 0), (1, .bin .add .w64 (.reg 1) (.imm 1))]
          srcEq := [(2, .ctx)]
          facts := [{ cond := .ne, width := .w64, lhs := .reg 0, rhs := .imm 0, result := true }]
        }
        afterCalls := [{ srcDef := [7], tgtOf := [(7, .reg 7)] }]
      }, none]
      extra := [(1, {
        target := 2
        entryInv := {
          srcDef := [0]
          tgtOf := [(0, .reg 0)]
          facts := [{ cond := .ult, width := .w64, lhs := .reg 0, rhs := .imm 16, result := true }]
        }
      })]
    }]
  }
  let cert : OptReplayCert := { base := {}, optLir := p, optPlan := some plan }
  match OptReplayCert.ofText cert.toText with
  | .ok c => c.optLir == p && c.optPlan == some plan
  | .error _ => false

#guard (OptJson.word? (CertJson.nat (2 ^ 64))).isOk == false
#guard (OptJson.word? (CertJson.nat (2 ^ 64 - 1))).toOption == some (UInt64.ofNat (2 ^ 64 - 1))
#guard
  let fpEmpty : Lir.Opt.FuncPlan := { blocks := #[none] }
  let j := OptJson.funcPlanJson fpEmpty
  j == CertJson.arr [Lean.Json.null] && (OptJson.funcPlan? j).toOption == some fpEmpty

end IxCC.Recheck.OptReplay
