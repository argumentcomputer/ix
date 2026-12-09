import IxCC.Recheck
import IxCC.Recheck.Rc.Replay
import IxCC.Recheck.Rc.Produce
import IxCC.Lir.Opt.Producer
import IxCC.Lir.Gc

/-!
# Certified `--opt` Replay Core & JSON Codec (`Recheck.OptReplay`)

Executable definitions, JSON serialization (`"ixcc/opt-cert/3"` and
`"ixcc/rc-opt-cert/3"`), certified replay entry points (`runOpt`,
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
front-half and post-opt backend decisions (`base`) and the optimisation trace (`trace`) that
`Lir.Opt.replayTrace` checks against the lowered program. -/
structure OptReplayCert where
  base : Recheck.Cert
  trace : Lir.Opt.Trace
  deriving Inhabited

/-- Certified `--opt` replay certificate for the plain-RC route. -/
structure RcOptReplayCert where
  rc : RcReplay.Cert
  trace : Lir.Opt.Trace

/-- The optimisation stage of every `--opt` replay: check trace `t` on the lowered program `p`. -/
def optStage (p : Lir.Program) (t : Lir.Opt.Trace) : Except Err Lir.Program :=
  (Lir.Opt.replayTrace p t).mapError fun message => { stage := .select, code := "lir.opt", message }

/-- Validate an externally supplied optimized `Lir.Program` (and optional
explicit proof plan) against `p` (the `--bignat` route's library optimisation). -/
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

/-! ## JSON Codec (`"ixcc/opt-cert/3"`, `"ixcc/rc-opt-cert/3"`) -/

namespace OptJson

open Lean (Json)
open IxCC.Recheck.CertJson (Dec str nat arr getNat getStr getBool getArr listOf nats pair)

/-- Format tag for certified zero-RC / immortal `--opt` certificates. -/
def optCertFormat : String := "ixcc/opt-cert/3"

/-- Format tag for certified plain-RC `--opt` certificates. -/
def rcOptCertFormat : String := "ixcc/rc-opt-cert/3"

/-- Certificate formats this replay no longer reads; refused by name. -/
def retiredOptCertFormats : List String :=
  ["ixcc/opt-cert/1", "ixcc/rc-opt-cert/1", "ixcc/opt-cert/2", "ixcc/rc-opt-cert/2"]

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

def funcPatchJson (pt : Lir.Opt.FuncPatch) : Json :=
  arr [nat pt.size, arr (pt.blocks.map fun (l, b) => arr [nat l, blockJson b])]

def funcPatch? (j : Json) : Dec Lir.Opt.FuncPatch := do
  match ← getArr j with
  | [size, blocks] =>
    return { size := ← getNat size
             blocks := ← listOf (pair getNat block?) blocks }
  | _ => throw s!"bad Lir.Opt.FuncPatch {j.compress}"

/-- A run: a copy as `[start, len]`, an item `x` as `[x]`. -/
def runJson {α : Type} (f : α → Json) : Lir.Opt.Run α → Json
  | .copy s n => arr [nat s, nat n]
  | .lit a => arr [f a]

def run? {α : Type} (f : Json → Dec α) (j : Json) : Dec (Lir.Opt.Run α) := do
  match ← getArr j with
  | [s, n] => return .copy (← getNat s) (← getNat n)
  | [a] => return .lit (← f a)
  | _ => throw s!"bad Lir.Opt.Run {(j.compress.take 80).toString}"

def runsJson {α : Type} (f : α → Json) (rs : List (Lir.Opt.Run α)) : Json := arr (rs.map (runJson f))

def runs? {α : Type} (f : Json → Dec α) (j : Json) : Dec (List (Lir.Opt.Run α)) := listOf (run? f) j

/-- A register binding; the identity binding `(y, reg y)` as just `y`. -/
def bindJson (b : Lir.VReg × Lir.Opt.SymExpr) : Json :=
  if b.2 == .reg b.1 then nat b.1 else arr [nat b.1, symExprJson b.2]

def bind? (j : Json) : Dec (Lir.VReg × Lir.Opt.SymExpr) :=
  match j with
  | .num _ => do let y ← getNat j; return (y, .reg y)
  | _ => pair getNat symExpr? j

def invCodeJson (c : Lir.Opt.InvCode) : Json :=
  arr [optJson nat c.parent, runsJson nat c.srcDef, runsJson bindJson c.tgtOf,
    runsJson bindJson c.srcEq, runsJson pfactJson c.facts, runsJson memFactJson c.memEq]

def invCode? (j : Json) : Dec Lir.Opt.InvCode := do
  match ← getArr j with
  | [parent, srcDef, tgtOf, srcEq, facts, memEq] =>
    return { parent := ← opt? getNat parent, srcDef := ← runs? getNat srcDef
             tgtOf := ← runs? bind? tgtOf, srcEq := ← runs? bind? srcEq
             facts := ← runs? pfact? facts, memEq := ← runs? memFact? memEq }
  | _ => throw s!"bad Lir.Opt.InvCode {(j.compress.take 80).toString}"

def blockCodeJson (bc : Lir.Opt.BlockCode) : Json :=
  arr [nat bc.target, arr (bc.invs.map invCodeJson)]

def blockCode? (j : Json) : Dec Lir.Opt.BlockCode := do
  match ← getArr j with
  | [target, invs] => return { target := ← getNat target, invs := ← listOf invCode? invs }
  | _ => throw s!"bad Lir.Opt.BlockCode {(j.compress.take 80).toString}"

def planCodeJson (pc : Lir.Opt.PlanCode) : Json :=
  arr [arr (pc.blocks.toList.map (optJson blockCodeJson)),
    arr (pc.extra.map fun (l, bc) => arr [nat l, blockCodeJson bc])]

def planCode? (j : Json) : Dec Lir.Opt.PlanCode := do
  match ← getArr j with
  | [blocks, extra] =>
    return { blocks := (← listOf (opt? blockCode?) blocks).toArray
             extra := ← listOf (pair getNat blockCode?) extra }
  | _ => throw s!"bad Lir.Opt.PlanCode {(j.compress.take 80).toString}"

def boolsJson (bs : Array Bool) : Json := arr (bs.toList.map Json.bool)

def bools? (j : Json) : Dec (Array Bool) := return (← listOf getBool j).toArray

def stepJson : Lir.Opt.Step → Json
  | .inlineCall fi blk pos => arr [str "ic", nat fi, nat blk, nat pos]
  | .inlineTail fi blk => arr [str "it", nat fi, nat blk]
  | .versionOddFunc fi odd => arr [str "vf", nat fi, arr (odd.map nat)]
  | .versionOddLoop fi h idxs outers =>
      arr [str "vl", nat fi, nat h, arr (idxs.map nat), arr (outers.map nat)]
  | .ifConv fi b av => arr [str "if", nat fi, nat b, arr (av.toList.map fun rs => arr (rs.map nat))]
  | .unroll fi h U => arr [str "ur", nat fi, nat h, nat U]
  | .stripMine fi ph h b iv st => arr [str "sm", nat fi, nat ph, nat h, nat b, nat iv, nat st]
  | .mergeJump fi a b => arr [str "mj", nat fi, nat a, nat b]
  | .splitEdges fi => arr [str "se", nat fi]
  | .sinkLoad fi b pos x w ext addr t1 in1 t2? in2 =>
      arr [str "sl", nat fi, nat b, nat pos, nat x, widthJson w, extJson ext, addrJson addr, nat t1,
        boolsJson in1, optJson (fun (l, v) => arr [nat l, nat v]) t2?, boolsJson in2]
  | .check fi pt pc => arr [str "ck", nat fi, funcPatchJson pt, planCodeJson pc]

def step? (j : Json) : Dec Lir.Opt.Step := do
  match ← getArr j with
  | [.str "ic", fi, blk, pos] => return .inlineCall (← getNat fi) (← getNat blk) (← getNat pos)
  | [.str "it", fi, blk] => return .inlineTail (← getNat fi) (← getNat blk)
  | [.str "vf", fi, odd] => return .versionOddFunc (← getNat fi) (← nats odd)
  | [.str "vl", fi, h, idxs, outers] =>
      return .versionOddLoop (← getNat fi) (← getNat h) (← nats idxs) (← nats outers)
  | [.str "if", fi, b, av] => return .ifConv (← getNat fi) (← getNat b) (← listOf nats av).toArray
  | [.str "ur", fi, h, u] => return .unroll (← getNat fi) (← getNat h) (← getNat u)
  | [.str "sm", fi, ph, h, b, iv, st] =>
      return .stripMine (← getNat fi) (← getNat ph) (← getNat h) (← getNat b) (← getNat iv) (← getNat st)
  | [.str "mj", fi, a, b] => return .mergeJump (← getNat fi) (← getNat a) (← getNat b)
  | [.str "se", fi] => return .splitEdges (← getNat fi)
  | [.str "sl", fi, b, pos, x, w, ext, addr, t1, in1, t2, in2] =>
      return .sinkLoad (← getNat fi) (← getNat b) (← getNat pos) (← getNat x) (← width? w) (← ext? ext)
        (← addr? addr) (← getNat t1) (← bools? in1) (← opt? (pair getNat getNat) t2) (← bools? in2)
  | [.str "ck", fi, pt, pc] => return .check (← getNat fi) (← funcPatch? pt) (← planCode? pc)
  | _ => throw s!"bad Lir.Opt.Step {(j.compress.take 80).toString}"

def traceJson (t : Lir.Opt.Trace) : Json := arr (t.map stepJson)

def trace? (j : Json) : Dec Lir.Opt.Trace := listOf step? j

/-- `Src.Hints.checkJsonText`'s token checks without its size limit. An optimisation certificate
grows with the program it optimises, and its checker bounds what each step rebuilds against the
function the step applies to (`Lir.Opt.checkStep`), so parsing need only be linear in the text. -/
def checkCertTokens (text : String) : Except String Unit :=
  let s := Src.Hints.scanJson text
  if s.maxDepth > Src.Hints.maxJsonDepth then
    .error s!"JSON nesting depth {s.maxDepth} exceeds maximum {Src.Hints.maxJsonDepth}"
  else if s.maxDigits > Src.Hints.maxJsonDigits then
    .error s!"JSON number token of {s.maxDigits} digits exceeds maximum {Src.Hints.maxJsonDigits}"
  else if s.expOrFrac then .error "scientific or fractional number"
  else .ok ()

/-- Refuse a retired format by name, and any other format but `expected`. -/
def checkFormat (what expected f : String) : Dec Unit := do
  if retiredOptCertFormats.contains f then
    throw s!"{what}: certificate format {f} is retired; recompile to produce {expected}"
  unless f == expected do throw s!"{what}: unsupported format {f}"

def optCertJson (c : OptReplayCert) : Json :=
  Json.arr #[str optCertFormat, CertJson.cert c.base, traceJson c.trace]

def optCert? (j : Json) : Dec OptReplayCert := do
  match ← getArr j with
  | .str f :: rest =>
    checkFormat "opt.cert" optCertFormat f
    match rest with
    | [base, trace] => return { base := ← CertJson.cert? base, trace := ← trace? trace }
    | _ => throw "opt.cert: unsupported certificate envelope"
  | _ => throw "opt.cert: unsupported certificate envelope"

def rcOptCertJson (c : RcOptReplayCert) : Json :=
  Json.arr #[str rcOptCertFormat, CertJson.cert c.rc.base, c.rc.own, traceJson c.trace]

def rcOptCert? (j : Json) : Dec RcOptReplayCert := do
  match ← getArr j with
  | .str f :: rest =>
    checkFormat "rc.opt.cert" rcOptCertFormat f
    match rest with
    | [base, own, trace] =>
      return { rc := { base := ← CertJson.cert? base, own }, trace := ← trace? trace }
    | _ => throw "rc.opt.cert: unsupported certificate envelope"
  | _ => throw "rc.opt.cert: unsupported certificate envelope"

end OptJson

/-- Whether `text` begins with an `"ixcc/opt-cert/…"` JSON envelope tag (retired versions
included, so that their parser refuses them by name). -/
def isOptCertText (text : String) : Bool :=
  text.trimAscii.toString.startsWith "[\"ixcc/opt-cert/"

/-- Whether `text` begins with an `"ixcc/rc-opt-cert/…"` JSON envelope tag. -/
def isRcOptCertText (text : String) : Bool :=
  text.trimAscii.toString.startsWith "[\"ixcc/rc-opt-cert/"

def OptReplayCert.toText (c : OptReplayCert) : String :=
  (OptJson.optCertJson c).compress

def OptReplayCert.ofText (text : String) : Except String OptReplayCert := do
  OptJson.checkCertTokens text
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
  OptJson.checkCertTokens text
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

/-- Pull back an `Xv.Xl.Env` clobber table across a `Lir.Gc` compaction map,
preserving `allowRbp` and using the conservative SysV caller-saved fallback. -/
def remapXlEnv (gcMap : Array (Option Lir.FunId)) (env : Xv.Xl.Env) : Xv.Xl.Env :=
  { clobbers := Lir.Gc.remapEnv gcMap X86.SysV.callerSaved.toList env.clobbers
    allowRbp := env.allowRbp }

/-- Backend configuration for certified `--opt` replay. -/
def optBackendConfig (cfg : Config) (f : Recheck.Front) (c : Recheck.Cert) : Backend.Config :=
  { f.lowered.config (optProvenance cfg f) with
    layouts := some c.frames, order := some c.order, env := Recheck.replayEnv cfg c }

/-- Backend configuration for certified `--opt` replay after `Lir.Gc.compactExports`. -/
def optCompactBackendConfig (cfg : Config) (f : Recheck.Front) (c : Recheck.Cert)
    (gcMap : Array (Option Lir.FunId)) : Backend.Config :=
  let base := optBackendConfig cfg f c
  { base with
    reps := Lir.Gc.remapReps gcMap base.reps
    env := remapXlEnv gcMap base.env }

/-- **Certified `--opt` replay (zero-RC / immortal)**: replays `Recheck.runLir`,
checks the certificate's optimisation trace with `optStage` (`Lir.Opt.replayTrace`: proved site
transforms at the shipped sites and validated replacements under their shipped plans; no search),
compacts unreachable functions via `Lir.Gc.compactExports`, selects Xv, validates and applies the
post-opt allocation certificate, and emits the checked ELF64 object. -/
def runOpt (cfg : Config) (P : Src.Program) (cert : OptReplayCert) : Except Err OptArtifact := do
  let f ← Recheck.runLir cfg P cert.base
  let optLir ← optStage f.lowered.program cert.trace
  let (compactLir, gcMap) := Lir.Gc.compactExports optLir
  let bcfg := optCompactBackendConfig cfg f cert.base gcMap
  let xv ← (Xv.Select.selectFor cfg.isa compactLir).mapError Err.ofSelect
  (Xv.Validate.program bcfg.env xv cert.base.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv cert.base.alloc).mapError fun msg =>
    { stage := .alloc, code := "alloc.apply", message := msg }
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
`art.optLir` (lifting post-GC `cert.base.frames` back to pre-GC indices via `gcMap`). -/
def checkOptWithReading (rd : Src.KernelFront.Reading) (art : OptArtifact)
    (cert : OptReplayCert) (witness? : Option DefAsserts.StackWitness := none) : Except Err Unit := do
  let asserts := rd.assertsMap art.front.src
  DefAsserts.checkMidNoUnsafeInline asserts art.front.src art.front.lam cert.base.mid
  let wFir := Own.Plain.enrichWrittenContractsFrom art.front.src art.front.anf art.front.fir
  let wOrigins := DefAsserts.writtenContractOrigins art.front.src
  let gcMap := (Lir.Gc.compactExports art.optLir).2
  let preGcFrames := Lir.Gc.unmapList gcMap default cert.base.frames
  let preCtx : DefAsserts.CheckCtx :=
    { cfg := art.front.cfg, lir := art.front.lowered.program,
      frames := preGcFrames, lam := some art.front.lam,
      writtenFir := some wFir, writtenOrigins := wOrigins }
  DefAsserts.check preCtx asserts none
  let postCtx : DefAsserts.CheckCtx :=
    { cfg := art.front.cfg, lir := art.optLir,
      frames := preGcFrames, lam := some art.front.lam,
      writtenFir := some wFir, writtenOrigins := wOrigins }
  DefAsserts.check postCtx asserts witness?

/-- **Verifier-side zero-RC written-contract guarantee for `OptReplay.checkOptWithReading`**:
any `ixcc/opt-cert/3` accepted by `checkOptWithReading` carries no enforced written
`@borrowed`/`@unique` contract in its contract-enriched FIR. -/
theorem checkOptWithReading_writtenHonoured_zeroRc {rd : Src.KernelFront.Reading}
    {art : OptArtifact} {cert : OptReplayCert} {witness? : Option DefAsserts.StackWitness}
    (h : checkOptWithReading rd art cert witness? = .ok ()) :
    Own.Plain.writtenHonoured
      (Own.Plain.enrichWrittenContractsFrom art.front.src art.front.anf art.front.fir)
      .leaf .leaf = true := by
  unfold checkOptWithReading at h
  simp only [bind, Except.bind] at h
  cases hm : DefAsserts.checkMidNoUnsafeInline (rd.assertsMap art.front.src)
      art.front.src art.front.lam cert.base.mid with
  | error e => simp [hm] at h
  | ok u =>
    cases u
    simp only [hm] at h
    cases hp : DefAsserts.check
        { cfg := art.front.cfg, lir := art.front.lowered.program,
          frames := Lir.Gc.unmapList (Lir.Gc.compactExports art.optLir).2 default cert.base.frames,
          lam := some art.front.lam,
          writtenFir := some (Own.Plain.enrichWrittenContractsFrom art.front.src art.front.anf art.front.fir),
          writtenOrigins := DefAsserts.writtenContractOrigins art.front.src }
        (rd.assertsMap art.front.src) none with
    | error e => simp [hp] at h
    | ok u2 =>
      cases u2
      exact DefAsserts.check_writtenHonoured_zeroRc hp rfl rfl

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

/-- Backend configuration for plain-RC certified `--opt` replay after `Lir.Gc.compactExports`. -/
def rcOptCompactBackendConfig (cfg : Config) (f : RcReplay.Front) (c : Recheck.Cert)
    (gcMap : Array (Option Lir.FunId)) : Backend.Config :=
  let base := rcOptBackendConfig cfg f c
  { base with
    reps := Lir.Gc.remapReps gcMap base.reps
    env := remapXlEnv gcMap base.env }

/-- **Certified `--opt` replay (plain-RC, unified 12/12 array semantics)**: replays
`RcReplay.runFrontUnified`, checks the certificate's optimisation trace with `optStage`, compacts
unreachable functions via `Lir.Gc.compactExports`, selects Xv, validates and applies
the post-opt allocation certificate under the remapped `rcOptEnv`, and emits the
checked ELF64 object. -/
def runOptRc (cfg : Config) (P : Src.Program) (cert : RcOptReplayCert) :
    Except Err RcOptArtifact := do
  let f ← RcReplay.runFrontUnified cfg P cert.rc
  let optLir ← optStage f.lowered.program cert.trace
  let (compactLir, gcMap) := Lir.Gc.compactExports optLir
  let bcfg := rcOptCompactBackendConfig cfg f cert.rc.base gcMap
  let xv ← (Xv.Select.selectFor cfg.isa compactLir).mapError Err.ofSelect
  (Xv.Validate.program bcfg.env xv cert.rc.base.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv cert.rc.base.alloc).mapError fun msg =>
    { stage := .alloc, code := "alloc.apply", message := msg }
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
cannot erase a call edge) **and** post-`Lir.Opt` `art.optLir` (lifting post-GC
frame layouts back to pre-GC indices via `gcMap`), using `DefAsserts.ctxOfRcFront`
so array-using programs resolve exact `Cfg.Rc.ArrayNative` RC/allocation `FunId`s. -/
def checkRcOptWithReading (rd : Src.KernelFront.Reading) (art : RcOptArtifact)
    (cert : RcOptReplayCert) (witness? : Option DefAsserts.StackWitness := none) : Except Err Unit := do
  let asserts := rd.assertsMap art.front.src
  DefAsserts.checkMidNoUnsafeInline asserts art.front.src art.front.lam cert.rc.base.mid
  let gcMap := (Lir.Gc.compactExports art.optLir).2
  let preGcFrames := Lir.Gc.unmapList gcMap default cert.rc.base.frames
  let preCtx := DefAsserts.ctxOfRcFront art.front art.front.lowered.program preGcFrames
  DefAsserts.check preCtx asserts none
  let postCtx := DefAsserts.ctxOfRcFront art.front art.optLir preGcFrames
  DefAsserts.check postCtx asserts witness?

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

/-- Finish a zero-RC / immortal certified `--opt` certificate from an already-produced
`RcReplay.ProducedFir` (using `front.rawFir`, matching `RcReplay.finishZeroRcCert`),
refusing fail-closed (`assert.contract.written`) whenever `front` carries enforced written
`@borrowed`/`@unique` contracts. -/
def finishZeroRcOptCert (cfg : Config) (front : RcReplay.ProducedFir) :
    Except Err ProducedOpt := do
  RcReplay.verifyWrittenContractsForZeroRc front
  let C := Cfg.lower (Own.immortal front.rawFir)
  Recheck.checkParams cfg C (C.exports.zipIdx.map fun (f, i) => (i, f))
  if !(Rt.lowerStrs C).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the immortal Rt.lower path" }
  let lowered ← (Rt.lower { names := cfg.names } C).mapError Err.ofRt
  let (optLir, optTrace) := Lir.Opt.runTraced lowered.program
  let (compactLir, gcMap) := Lir.Gc.compactExports optLir
  let compactEnv := remapXlEnv gcMap cfg.env
  let compactReps := Lir.Gc.remapReps gcMap lowered.reps
  let (xv, _) ← (Xv.Select.runFor cfg.isa compactLir).mapError Err.ofSelect
  let r ← (Xv.Alloc.runProducer compactEnv xv).mapError fun m =>
    { stage := .alloc, code := "alloc.fallback", message := m }
  let layouts := Xv.Stacking.produce r.program
  let stacked ← (Xv.Stacking.run r.program layouts compactReps compactEnv).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let built : Recheck.Cert :=
    { table := front.tableCert, relevance := front.relevance, mid := front.mid,
      alloc := r.outs, frames := layouts, order, allowRbp := cfg.env.allowRbp }
  let ⟨text, cert, read⟩ ← OptReplayCert.readBack { base := built, trace := optTrace }
  pure { cert, text, read, alloc := r.outcomes, wordHints := front.wordHints }

/-- Untrusted producer for zero-RC / immortal certified `--opt` replay, returning
the read-back certificate text, outcomes, and word hints for the CLI. -/
def produceOptWith (cfg : Config) (inp : Recheck.Input) :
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
  let (optLir, optTrace) := Lir.Opt.runTraced lowered.program
  let (compactLir, gcMap) := Lir.Gc.compactExports optLir
  let compactEnv := remapXlEnv gcMap cfg.env
  let compactReps := Lir.Gc.remapReps gcMap lowered.reps
  let (xv, _) ← (Xv.Select.runFor cfg.isa compactLir).mapError Err.ofSelect
  let r ← (Xv.Alloc.runProducer compactEnv xv).mapError fun m =>
    { stage := .alloc, code := "alloc.fallback", message := m }
  let layouts := Xv.Stacking.produce r.program
  let stacked ← (Xv.Stacking.run r.program layouts compactReps compactEnv).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let built : Recheck.Cert :=
    { table := Src.Table.TableCert.ofTable ps.table, relevance := ps.ann, mid := trace.cert,
      alloc := r.outs, frames := layouts, order, allowRbp := cfg.env.allowRbp }
  let ⟨text, cert, read⟩ ← OptReplayCert.readBack { base := built, trace := optTrace }
  pure { cert, text, read, alloc := r.outcomes, wordHints := ps.wordHints }

/-- Untrusted producer for zero-RC / immortal certified `--opt` replay.
Runs the front end, lowers to `Lir`, runs the traced optimiser `Lir.Opt.runTraced`
(local SSA opt + all 6 structural passes), allocates registers under `cfg.env`
(using 14 GPRs when `cfg.env.allowRbp`), computes frame layouts and block order,
and returns the `OptReplayCert`. -/
def produceOpt (cfg : Config) (inp : Recheck.Input) :
    Except Err OptReplayCert :=
  (·.cert) <$> produceOptWith cfg inp

/-- Produce and replay a zero-RC certified `--opt` artifact. -/
def compileOpt (cfg : Config) (inp : Recheck.Input) :
    Except Err (OptReplayCert × OptArtifact) := do
  let cfg := cfg.forInput inp
  let cert ← produceOpt cfg inp
  let art ← runOpt cfg inp.program cert
  pure (cert, art)

private def finishPlainRcOptWith (cfg : Config) (front : RcReplay.ProducedFir)
    (own : Own.Plain.Program) (encoded? : Option Lean.Json) :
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
  let (optLir, optTrace) := Lir.Opt.runTraced lowered.runtime.program
  let (compactLir, gcMap) := Lir.Gc.compactExports optLir
  let reps : Lir.FunId → Option (List Xv.Stacking.ArgRep) :=
    Lir.Gc.remapReps gcMap (⟨lowered.runtime, lowered.drop⟩ : Cfg.Rc.Public.Lowered).reps
  let layout : Cfg.Rc.Native.Layout :=
    ⟨candidate.base.size, candidate.base.ctors.filter (fun c => c.arity > 0)⟩
  let rcEnv0 : Xv.Xl.Env :=
    if front.fir.hasArrPrim then { layout.arrEnv cfg.env with allowRbp := cfg.env.allowRbp }
    else { layout.env cfg.env with allowRbp := cfg.env.allowRbp }
  let rcEnv := remapXlEnv gcMap rcEnv0
  let (xv, _) ← (Xv.Select.runFor cfg.isa compactLir).mapError Err.ofSelect
  let allocated ← (Xv.Alloc.runProducer rcEnv xv).mapError fun message =>
    { stage := .alloc, code := "alloc.fallback", message }
  let frames := Xv.Stacking.produce allocated.program
  let stacked ← (Xv.Stacking.run allocated.program frames reps rcEnv).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let base : Recheck.Cert :=
    { table := front.tableCert, relevance := front.relevance, mid := front.mid,
      alloc := allocated.outs, frames, order, allowRbp := cfg.env.allowRbp }
  let ⟨text, cert, read⟩ ← RcOptReplayCert.readBack { rc := { base, own := ownJson }, trace := optTrace }
  pure { cert, text, read, front, alloc := allocated.outcomes }

/-- Finish a plain-RC certified `--opt` certificate from an already-produced `ProducedFir`
(unified 12/12 array-aware dispatch, sharing `RcReplay.withPlainRcProposal`). -/
def finishPlainRcOptCert (cfg : Config) (front : RcReplay.ProducedFir) :
    Except Err ProducedOptRc :=
  RcReplay.withPlainRcProposal front fun own ownJson =>
    finishPlainRcOptWith cfg front own (some ownJson)

/-- Untrusted producer for plain-RC certified `--opt` replay, returning the read-back
certificate text, front-end witness, and allocation outcomes. -/
def produceOptRcWith (cfg : Config) (inp : Recheck.Input) :
    Except Err ProducedOptRc := do
  let cfg := cfg.forInput inp
  let front ← RcReplay.produceFir cfg inp
  finishPlainRcOptCert cfg front

/-- Produce and replay a plain-RC certified `--opt` certificate from `front`, checking
decoded `Definition.asserts` (used by `--rc auto --opt`). -/
def produceOptPlain (cfg : Config) (inp : Recheck.Input) (front : RcReplay.ProducedFir)
    : Except Err (ProducedOptRc × RcOptArtifact) := do
  let p ← finishPlainRcOptCert cfg front
  let a ← runOptRc cfg inp.program p.cert
  checkRcOptWithReading inp.kernel.rd a p.cert
  pure (p, a)

/-- Untrusted producer for plain-RC certified `--opt` replay. -/
def produceOptRc (cfg : Config) (inp : Recheck.Input) :
    Except Err RcOptReplayCert :=
  (·.cert) <$> produceOptRcWith cfg inp

/-- Produce and replay a plain-RC certified `--opt` artifact. -/
def compileOptRc (cfg : Config) (inp : Recheck.Input) :
    Except Err (RcOptReplayCert × RcOptArtifact) := do
  let cfg := cfg.forInput inp
  let cert ← produceOptRc cfg inp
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
  let F := p.funcs[0]!
  let pt := Lir.Opt.FuncPatch.diff F { F with blocks := F.blocks.push { term := .ret [.v 0] } }
  let fp := plan.funcs[0]!.get!
  let trace : Lir.Opt.Trace :=
    [.inlineCall 0 1 2, .inlineTail 0 3, .versionOddFunc 0 [1, 2], .versionOddLoop 0 1 [0] [3],
     .ifConv 0 4 #[[0], [1, 2]], .unroll 0 1 3, .stripMine 0 1 2 3 4 5, .mergeJump 0 1 2, .splitEdges 0,
     .sinkLoad 0 1 2 3 .w32 .zero { base := some (.v 0), disp := 8 } 4 #[true, false] (some (5, 6))
       #[false], .check 0 pt (Lir.Opt.PlanCode.literal fp)]
  let cert : OptReplayCert := { base := {}, trace }
  match OptReplayCert.ofText cert.toText with
  | .ok c => c.trace == trace
  | .error _ => false

#guard
  match OptReplayCert.ofText "[\"ixcc/opt-cert/1\",{},[],null]" with
  | .error e => (e.splitOn "retired").length == 2
  | .ok _ => false

#guard (OptJson.word? (CertJson.nat (2 ^ 64))).isOk == false
#guard (OptJson.word? (CertJson.nat (2 ^ 64 - 1))).toOption == some (UInt64.ofNat (2 ^ 64 - 1))
#guard
  let fpEmpty : Lir.Opt.FuncPlan := { blocks := #[none] }
  let j := OptJson.funcPlanJson fpEmpty
  j == CertJson.arr [Lean.Json.null] && (OptJson.funcPlan? j).toOption == some fpEmpty

end IxCC.Recheck.OptReplay
