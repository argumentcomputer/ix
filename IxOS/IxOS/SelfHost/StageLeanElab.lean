import IxOS.SelfHost.WireBuf
import IxOS.SelfHost.LiteWire
import Ix.Frontend.Elab.CorePure
import Ix.Frontend.Circuit.Wire
import Ix.Frontend.Circuit.IxonLite

/-!
# Self-Hosted Lean Frontend Stage F1: Pure-Ix Elaborator & IxonLite Compiler (`StageLeanElab`)

Decodes canonical `Stx` wire bytes from `StageLeanParse`, runs the 100% first-order
deterministic Lean elaborator (`Ix.Frontend.Elab.elabModuleSyntaxCorePure`), normalizes
`.recOn` calls definitionally to `.rec`, compiles all elaborated constants into canonical
`IxonLite` wire records (`compileClosedEnvLiteWith b2m16HashWords`), and emits compact
`LiteWire.LiteEnvWire` bytes for Stage F2 (`StageIxeEmit`).

Zero `IxCK.Ixon.Codec` (`EStateM`/`StateM`) dependencies — 100% first-order closure!

Request wire format (output payload of `StageLeanParse`):
  `[flags:u8] || [mainNameLen:u16 LE] || [mainNameUtf8] || [stxWireBytes...]`
  - `flags` bit 0 (`0x01`): `seedPrelude` (`1` = seed core prelude)

Response payload wire format (`WireBuf.encodeResponse 0 msg liteWireBytes`):
  Encoded `LiteWire.LiteEnvWire` bytes ready for `StageIxeEmit`.
-/

set_option autoImplicit false

namespace IxOS.SelfHost.StageLeanElab

open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.LiteWire
open Ix.Frontend
open Ix.Frontend.Elab
open Ix.Frontend.Circuit.Wire
open Ix.Frontend.Circuit.IxonLite

/-- Pre-seed `Bool`, `Nat`, and computable `Nat.rec`-based `Nat.pred`, `Nat.add`, `Nat.sub`,
`Nat.mul`, `Nat.pow`, `Nat.beq`, `Nat.ble` so `seedCorePrimAxioms` never introduces axioms
for core arithmetic and `IxCC` lowers them directly to unboxed native machine primitives. -/
private def seedComputableNatOps : IxElabEnv :=
  let emptyMod : ModuleIndex := {}
  let env := seedCoreBoolNat IxElabEnv.empty emptyMod
  let lvl1 := Level.mkSucc Level.mkZero
  let natC := Expr.mkConst (Name.simple (str% "Nat")) #[]
  let boolC := Expr.mkConst (Name.simple (str% "Bool")) #[]
  let natZero := Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "zero")) #[]
  let natSucc := Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "succ")) #[]
  let natRec1 := Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "rec")) #[lvl1]
  let boolTrue := Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "true")) #[]
  let boolFalse := Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "false")) #[]
  let nmPred := Name.mkStr2 (str% "Nat") (str% "pred")
  let nmAdd := Name.mkStr2 (str% "Nat") (str% "add")
  let nmSub := Name.mkStr2 (str% "Nat") (str% "sub")
  let nmMul := Name.mkStr2 (str% "Nat") (str% "mul")
  let nmPow := Name.mkStr2 (str% "Nat") (str% "pow")
  let nmBeq := Name.mkStr2 (str% "Nat") (str% "beq")
  let nmBle := Name.mkStr2 (str% "Nat") (str% "ble")
  let natToNat := Expr.mkForallE (Name.simple (str% "n")) natC natC .default
  let natBinTy :=
    Expr.mkForallE (Name.simple (str% "a")) natC
      (Expr.mkForallE (Name.simple (str% "b")) natC natC .default) .default
  let natCmpTy :=
    Expr.mkForallE (Name.simple (str% "a")) natC
      (Expr.mkForallE (Name.simple (str% "b")) natC boolC .default) .default
  let natToBool := Expr.mkForallE (Name.simple (str% "m")) natC boolC .default
  let motiveNat := Expr.mkLam (Name.simple (str% "_")) natC natC .default
  let motiveBool := Expr.mkLam (Name.simple (str% "_")) natC boolC .default
  let motiveNatToBool := Expr.mkLam (Name.simple (str% "_")) natC natToBool .default
  let addDef (e : IxElabEnv) (nm : Ix.Name) (ty val : Ix.Expr) : IxElabEnv :=
    e.addConst (.defnInfo {
      cnst := { name := nm, levelParams := #[], type := ty }
      value := val, hints := .regular 1, safety := .safe, all := #[nm]
    })
  -- Nat.pred (n : Nat) : Nat := Nat.rec (fun _ => Nat) 0 (fun k _ => k) n
  let predVal :=
    Expr.mkLam (Name.simple (str% "n")) natC
      (Expr.mkAppN natRec1 #[
        motiveNat, natZero,
        Expr.mkLam (Name.simple (str% "k")) natC
          (Expr.mkLam (Name.simple (str% "_")) natC (Expr.mkBVar 1) .default) .default,
        Expr.mkBVar 0]) .default
  -- Nat.add (a b : Nat) : Nat := Nat.rec (fun _ => Nat) a (fun _ ih => Nat.succ ih) b
  let addVal :=
    Expr.mkLam (Name.simple (str% "a")) natC
      (Expr.mkLam (Name.simple (str% "b")) natC
        (Expr.mkAppN natRec1 #[
          motiveNat, Expr.mkBVar 1,
          Expr.mkLam (Name.simple (str% "_")) natC
            (Expr.mkLam (Name.simple (str% "ih")) natC
              (Expr.mkApp natSucc (Expr.mkBVar 0)) .default) .default,
          Expr.mkBVar 0]) .default) .default
  -- Nat.sub (a b : Nat) : Nat := Nat.rec (fun _ => Nat) a (fun _ ih => Nat.pred ih) b
  let subVal :=
    Expr.mkLam (Name.simple (str% "a")) natC
      (Expr.mkLam (Name.simple (str% "b")) natC
        (Expr.mkAppN natRec1 #[
          motiveNat, Expr.mkBVar 1,
          Expr.mkLam (Name.simple (str% "_")) natC
            (Expr.mkLam (Name.simple (str% "ih")) natC
              (Expr.mkApp (Expr.mkConst nmPred #[]) (Expr.mkBVar 0)) .default) .default,
          Expr.mkBVar 0]) .default) .default
  -- Nat.mul (a b : Nat) : Nat := Nat.rec (fun _ => Nat) 0 (fun _ ih => Nat.add ih a) b
  let mulVal :=
    Expr.mkLam (Name.simple (str% "a")) natC
      (Expr.mkLam (Name.simple (str% "b")) natC
        (Expr.mkAppN natRec1 #[
          motiveNat, natZero,
          Expr.mkLam (Name.simple (str% "_")) natC
            (Expr.mkLam (Name.simple (str% "ih")) natC
              (Expr.mkAppN (Expr.mkConst nmAdd #[]) #[Expr.mkBVar 0, Expr.mkBVar 3]) .default) .default,
          Expr.mkBVar 0]) .default) .default
  -- Nat.pow (a b : Nat) : Nat := Nat.rec (fun _ => Nat) 1 (fun _ ih => Nat.mul ih a) b
  let powVal :=
    Expr.mkLam (Name.simple (str% "a")) natC
      (Expr.mkLam (Name.simple (str% "b")) natC
        (Expr.mkAppN natRec1 #[
          motiveNat, Expr.mkApp natSucc natZero,
          Expr.mkLam (Name.simple (str% "_")) natC
            (Expr.mkLam (Name.simple (str% "ih")) natC
              (Expr.mkAppN (Expr.mkConst nmMul #[]) #[Expr.mkBVar 0, Expr.mkBVar 3]) .default) .default,
          Expr.mkBVar 0]) .default) .default
  -- Nat.beq (a b : Nat) : Bool :=
  --   Nat.rec (fun _ => Nat -> Bool)
  --     (fun m => Nat.rec (fun _ => Bool) true (fun _ _ => false) m)
  --     (fun _ ih m => Nat.rec (fun _ => Bool) false (fun k _ => ih k) m) a b
  let beqZeroCase :=
    Expr.mkLam (Name.simple (str% "m")) natC
      (Expr.mkAppN natRec1 #[
        motiveBool, boolTrue,
        Expr.mkLam (Name.simple (str% "_")) natC
          (Expr.mkLam (Name.simple (str% "_")) boolC boolFalse .default) .default,
        Expr.mkBVar 0]) .default
  let cmpSuccCase :=
    Expr.mkLam (Name.simple (str% "_")) natC
      (Expr.mkLam (Name.simple (str% "ih")) natToBool
        (Expr.mkLam (Name.simple (str% "m")) natC
          (Expr.mkAppN natRec1 #[
            motiveBool, boolFalse,
            Expr.mkLam (Name.simple (str% "k")) natC
              (Expr.mkLam (Name.simple (str% "_")) boolC
                (Expr.mkApp (Expr.mkBVar 3) (Expr.mkBVar 1)) .default) .default,
            Expr.mkBVar 0]) .default) .default) .default
  let beqVal :=
    Expr.mkLam (Name.simple (str% "a")) natC
      (Expr.mkLam (Name.simple (str% "b")) natC
        (Expr.mkAppN natRec1 #[motiveNatToBool, beqZeroCase, cmpSuccCase, Expr.mkBVar 1, Expr.mkBVar 0])
        .default) .default
  -- Nat.ble (a b : Nat) : Bool :=
  --   Nat.rec (fun _ => Nat -> Bool) (fun _ => true)
  --     (fun _ ih m => Nat.rec (fun _ => Bool) false (fun k _ => ih k) m) a b
  let bleZeroCase := Expr.mkLam (Name.simple (str% "m")) natC boolTrue .default
  let bleVal :=
    Expr.mkLam (Name.simple (str% "a")) natC
      (Expr.mkLam (Name.simple (str% "b")) natC
        (Expr.mkAppN natRec1 #[motiveNatToBool, bleZeroCase, cmpSuccCase, Expr.mkBVar 1, Expr.mkBVar 0])
        .default) .default
  let env := addDef env nmPred natToNat predVal
  let env := addDef env nmAdd natBinTy addVal
  let env := addDef env nmSub natBinTy subVal
  let env := addDef env nmMul natBinTy mulVal
  let env := addDef env nmPow natBinTy powVal
  let env := addDef env nmBeq natCmpTy beqVal
  addDef env nmBle natCmpTy bleVal

/-! ## Definitional `.recOn` → `.rec` Normalization (1 δ+β step for IxCC S25) -/

private def sliceArgs (args : Array Ix.Expr) (lo hi : Nat) : Array Ix.Expr :=
  let rec go : Nat → Nat → Array Ix.Expr → Array Ix.Expr
    | 0, _, acc => acc
    | rem + 1, i, acc => go rem (i + 1) (acc.push args[i]!)
  if hi ≤ lo || lo ≥ args.size then #[]
  else
    let hi' := if hi ≤ args.size then hi else args.size
    go (hi' - lo) lo (Array.mkEmpty (hi' - lo))

private def appendArgs (dst src : Array Ix.Expr) : Array Ix.Expr :=
  let rec go : Nat → Nat → Array Ix.Expr → Array Ix.Expr
    | 0, _, acc => acc
    | rem + 1, i, acc => go rem (i + 1) (acc.push src[i]!)
  go src.size 0 dst

private def collectAppSpineRev : Ix.Expr → List Ix.Expr → Ix.Expr × List Ix.Expr
  | .app f a _, revArgs => collectAppSpineRev f (a :: revArgs)
  | e, revArgs => (e, revArgs)

private def isRecOnName : Ix.Name → Option Ix.Name
  | .str parent s _ => if s == "recOn" then some parent else none
  | _ => none

private def tryRewriteRecOn (env : IxElabEnv) (e : Ix.Expr) : Ix.Expr :=
  let (head, argsList) := collectAppSpineRev e []
  match head with
  | .const nm us _ =>
    match isRecOnName nm with
    | some indNm =>
      let recNm := Name.mkStr indNm (str% "rec")
      match env.find? recNm with
      | some (.recInfo rv) =>
        let acSize := rv.numParams + rv.numMotives
        let indMajSize := rv.numIndices + 1
        let nMinors := rv.numMinors
        let total := acSize + indMajSize + nMinors
        let args := argsList.toArray
        if args.size == total then
          let pfx := sliceArgs args 0 acSize
          let indMaj := sliceArgs args acSize (acSize + indMajSize)
          let minors := sliceArgs args (acSize + indMajSize) total
          let reordered := appendArgs (appendArgs pfx minors) indMaj
          Expr.mkAppN (Expr.mkConst rv.cnst.name us) reordered
        else e
      | _ => e
    | none => e
  | _ => e

private def inlineRecOnExpr (env : IxElabEnv) : Ix.Expr → Ix.Expr
  | .app f a _ =>
    tryRewriteRecOn env (Expr.mkApp (inlineRecOnExpr env f) (inlineRecOnExpr env a))
  | .lam n t b bi _ => Expr.mkLam n (inlineRecOnExpr env t) (inlineRecOnExpr env b) bi
  | .forallE n t b bi _ => Expr.mkForallE n (inlineRecOnExpr env t) (inlineRecOnExpr env b) bi
  | .letE n t v b nd _ =>
    Expr.mkLetE n (inlineRecOnExpr env t) (inlineRecOnExpr env v) (inlineRecOnExpr env b) nd
  | .proj s i e _ => Expr.mkProj s i (inlineRecOnExpr env e)
  | .mdata md e _ => Expr.mkMData md (inlineRecOnExpr env e)
  | e => e

private def inlineRecOnEnv (env : IxElabEnv) : IxElabEnv :=
  let rec go : List Ix.Name → IxElabEnv → IxElabEnv
    | [], acc => acc
    | nm :: rest, acc =>
      match env.find? nm with
      | some (.defnInfo d) =>
        match isRecOnName d.cnst.name with
        | some _ => go rest acc
        | none =>
          let d' := { d with value := inlineRecOnExpr env d.value }
          go rest { acc with consts := acc.consts.insert nm (.defnInfo d') }
      | _ => go rest acc
  go env.constOrder env

private def packLiteEntries :
    List (DigestWords × Ix.Frontend.Circuit.Wire.ByteList) → Array LiteEntry → Array LiteEntry
  | [], acc => acc
  | (d, bl) :: rest, acc =>
    packLiteEntries rest (acc.push { addr := ixAddrOfDigestWords d, bytes := byteListToPacked bl })

private def packLiteNamed :
    List (Ix.Name × DigestWords) → Array (LiteName × V3EnvCodec.IxAddr) → Array (LiteName × V3EnvCodec.IxAddr)
  | [], acc => acc
  | (nm, d) :: rest, acc =>
    packLiteNamed rest (acc.push (liteNameOfIx nm, ixAddrOfDigestWords d))

def stageLeanElabRun (req : ByteArray) : ByteArray :=
  if req.size < 3 then
    encodeError 2 "lean-elab: request too short"
  else
    let flags := req.get! 0
    let seedPrelude := (flags &&& 1) != 0
    match readU16LE req 1 with
    | none => encodeError 2 "lean-elab: truncated main name length"
    | some mainLen =>
      let stxOff := 3 + mainLen
      if stxOff > req.size then
        encodeError 2 "lean-elab: truncated main name"
      else
        let mainNameRes : Except String (Option String) :=
          if mainLen == 0 then .ok none
          else match String.fromUTF8? (req.extract 3 stxOff) with
            | some s => .ok (some s)
            | none => .error "lean-elab: invalid UTF-8 in --main name"
        match mainNameRes with
        | .error e => encodeError 2 e
        | .ok mainName? =>
          let stxList := byteArraySliceToByteList req stxOff (req.size - stxOff)
          match decodeSyntax stxList with
          | none => encodeError 1 "lean-elab: failed to decode canonical Stx wire stream"
          | some stx =>
            let initEnv := if seedPrelude then seedComputableNatOps else IxElabEnv.empty
            match elabModuleSyntaxCorePure stx initEnv seedPrelude with
            | .error err => encodeError 1 s!"lean-elab: {err}"
            | .ok elabEnv =>
              let normEnv := inlineRecOnEnv elabEnv
              match compileClosedEnvLiteWith b2m16HashWords normEnv with
              | .error err => encodeError 1 s!"lean-ixon: {err}"
              | .ok liteEnv =>
                let blobs := packLiteEntries liteEnv.blobs (Array.mkEmpty 16)
                let consts := packLiteEntries liteEnv.consts (Array.mkEmpty 256)
                let named := packLiteNamed liteEnv.named (Array.mkEmpty 256)
                let wireBytes := encodeLiteEnvWire { mainName?, blobs, consts, named }
                encodeResponse 0
                  s!"leanElab: consts={consts.size} blobs={blobs.size} named={named.size} wire={wireBytes.size}B"
                  wireBytes

end IxOS.SelfHost.StageLeanElab
