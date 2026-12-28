import IxOS.PreIxon
import IxOS.SelfHost.LiteWire
import IxOS.SelfHost.IxeEmit
import IxOS.SelfHost.LeanToPreIxon
import IxOS.SelfHost.StageLeanToPreIxon
import IxOS.SelfHost.PreIxonToElab
import IxOS.SelfHost.StagePreIxonElab
import IxOS.SelfHost.StageIxeEmit
import IxCK.Kernel.Ixon.RoleTable
import IxCC.Ixon.V3.Env

/-!
# Self-Hosted Lean → `PreIxon` → `Ixon` Frontend Verification & Axiom Fences (`LeanFrontendTest.lean`)

Verifies:
1. Every core role index emitted by `IxeEmit` matches `Ix.Kernel.Role.idx` (`specVersion = 4`).
2. End-to-end `StageLeanToPreIxon → StagePreIxonElab → StageIxeEmit` produces a canonical
   `.ixe` format-5 (`0xE5`) envelope accepted by BOTH `IxCC.Ixon.V3.decodeAnonymousEnv` AND
   `Ix.Kernel.RoleTable.ofBytes` + `Ix.Kernel.RoleTable.check`.
3. Printing `PreIxon` to readable S-expr (`--show-pre`) and re-elaborating directly from
   S-expr (`--from-pre-sexpr`, bypassing the Lean parser) produces a byte-identical `.ixe`.
4. α-stripping all local binder names (`stripPreDecls`) produces a byte-identical `.ixe`
   proving end-to-end α-invariance from `PreIxon` through elaboration to Ixon!
5. Hand-authored pure `PreIxon` S-expr (zero Lean syntax) elaborates cleanly to a
   `RoleTable.check`-verified `.ixe`.
6. Every self-hosted frontend module and theorem depends exclusively on standard Lean
   axioms (`[propext, Classical.choice, Quot.sound]` or none).
-/

set_option autoImplicit false

namespace IxOS.SelfHost.LeanFrontendTest

open IxOS.PreIxon
open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.LiteWire
open IxOS.SelfHost.IxeEmit
open IxOS.SelfHost.LeanToPreIxon
open IxOS.SelfHost.StageLeanToPreIxon
open IxOS.SelfHost.PreIxonToElab
open IxOS.SelfHost.StagePreIxonElab
open IxOS.SelfHost.StageIxeEmit

/-! ## 1. Compile-Time `IxCK` Role-Index Pin Guards -/

#guard Ix.Kernel.specVersion == 4
#guard Ix.Kernel.Role.nat.idx == 0
#guard Ix.Kernel.Role.natZero.idx == 1
#guard Ix.Kernel.Role.natSucc.idx == 2
#guard Ix.Kernel.Role.natRec.idx == 3
#guard Ix.Kernel.Role.bool.idx == 4
#guard Ix.Kernel.Role.boolFalse.idx == 5
#guard Ix.Kernel.Role.boolTrue.idx == 6
#guard Ix.Kernel.Role.boolRec.idx == 7
#guard Ix.Kernel.Role.eq.idx == 8
#guard Ix.Kernel.Role.eqRefl.idx == 9
#guard Ix.Kernel.Role.eqRec.idx == 10
#guard Ix.Kernel.Role.punit.idx == 11
#guard Ix.Kernel.Role.punitUnit.idx == 12
#guard Ix.Kernel.Role.punitRec.idx == 13
#guard Ix.Kernel.Role.empty.idx == 14
#guard Ix.Kernel.Role.emptyRec.idx == 15
#guard Ix.Kernel.Role.false.idx == 16
#guard Ix.Kernel.Role.falseRec.idx == 17
#guard Ix.Kernel.Role.true.idx == 18
#guard Ix.Kernel.Role.trueIntro.idx == 19
#guard Ix.Kernel.Role.and.idx == 20
#guard Ix.Kernel.Role.andIntro.idx == 21
#guard Ix.Kernel.Role.andRec.idx == 22
#guard Ix.Kernel.Role.iff.idx == 23
#guard Ix.Kernel.Role.iffIntro.idx == 24
#guard Ix.Kernel.Role.iffRec.idx == 25
#guard Ix.Kernel.Role.list.idx == 29
#guard Ix.Kernel.Role.listNil.idx == 30
#guard Ix.Kernel.Role.listCons.idx == 31
#guard Ix.Kernel.Role.natPred.idx == 41
#guard Ix.Kernel.Role.natAdd.idx == 42
#guard Ix.Kernel.Role.natSub.idx == 43
#guard Ix.Kernel.Role.natMul.idx == 44
#guard Ix.Kernel.Role.natPow.idx == 45
#guard Ix.Kernel.Role.natBeq.idx == 46
#guard Ix.Kernel.Role.natBle.idx == 47

/-! ## 2. Axiom Fences (Standard Axioms Only) -/

/--
info: 'IxOS.SelfHost.IxeEmit.digestWordsOfIxAddr_ixAddrOfDigestWords_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.SelfHost.IxeEmit.digestWordsOfIxAddr_ixAddrOfDigestWords_zero

/--
info: 'IxOS.SelfHost.IxeEmit.pushTagN0_small_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.SelfHost.IxeEmit.pushTagN0_small_size

/--
info: 'IxOS.SelfHost.LiteWire.encodeLiteEnvWire' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.SelfHost.LiteWire.encodeLiteEnvWire

/--
info: 'IxOS.SelfHost.LiteWire.decodeLiteEnvWire' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.SelfHost.LiteWire.decodeLiteEnvWire

/--
info: 'IxOS.SelfHost.LeanToPreIxon.leanStxToPreModule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.SelfHost.LeanToPreIxon.leanStxToPreModule

/--
info: 'IxOS.SelfHost.StageLeanToPreIxon.stageLeanToPreIxonRun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.SelfHost.StageLeanToPreIxon.stageLeanToPreIxonRun

/--
info: 'IxOS.SelfHost.PreIxonToElab.elabPreModule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.SelfHost.PreIxonToElab.elabPreModule

/--
info: 'IxOS.SelfHost.StagePreIxonElab.stagePreIxonElabRun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.SelfHost.StagePreIxonElab.stagePreIxonElabRun

/--
info: 'IxOS.SelfHost.StageIxeEmit.stageIxeEmitRun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.SelfHost.StageIxeEmit.stageIxeEmitRun

/-! ## 3. Runtime `IxCC.Ixon.V3` + `IxCK.Kernel.RoleTable.check` + `PreIxon` Integration Checks -/

private def parseStageResp (b : ByteArray) : Except String (Nat × String × ByteArray) := do
  if b.size < 5 then throw "short stage response"
  let rc := (b.get! 0).toNat
  let some mLen := readU32LE b 1 | throw "bad msgLen"
  let msg := (String.fromUTF8? (b.extract 5 (5 + mLen))).getD ""
  pure (rc, msg, b.extract (5 + mLen) b.size)

private def mkStageReq (flags : UInt8) (mainName : String) (body : ByteArray) : ByteArray :=
  let mainNm := mainName.toUTF8
  let req := (wEmpty (3 + mainNm.size + body.size)).push flags
  let req := (req.push (UInt8.ofNat (mainNm.size % 256))).push (UInt8.ofNat (mainNm.size / 256))
  wAppend (wAppend req mainNm) body

private def checkIxeRoleTable (label : String) (ixeBytes : ByteArray) : IO Unit := do
  let env ← IO.ofExcept (IxCC.Ixon.V3.decodeAnonymousEnv ixeBytes)
  let some bd := env.binding
    | throw (IO.userError s!"{label}: expected role-bound 0xE5 .ixe envelope")
  let some rt := Ix.Kernel.RoleTable.ofBytes bd.bytes
    | throw (IO.userError s!"{label}: IxCK RoleTable.ofBytes rejected emitted role binding")
  match rt.check with
  | .error e => throw (IO.userError s!"{label}: IxCK RoleTable.check rejected emitted role binding: {e}")
  | .ok () =>
    IO.println s!"  PASS {label}: ixe={ixeBytes.size}B RoleTable.check OK (roles={rt.bound.size}, evs={rt.evidence.size})"

def runCheck : IO Unit := do
  let src :=
    "inductive ExprTree where\n" ++
    "  | lit (n : Nat) : ExprTree\n" ++
    "  | add (l : ExprTree) (r : ExprTree) : ExprTree\n" ++
    "  | mul (l : ExprTree) (r : ExprTree) : ExprTree\n\n" ++
    "structure Stats where\n" ++
    "  evalVal : Nat\n" ++
    "  fibVal  : Nat\n\n" ++
    "def evalTree : ExprTree → Nat\n" ++
    "  | ExprTree.lit n => n\n" ++
    "  | ExprTree.add l r => evalTree l + evalTree r\n" ++
    "  | ExprTree.mul l r => evalTree l * evalTree r\n\n" ++
    "def fibAcc (n a b : Nat) : Nat :=\n" ++
    "  match n with\n" ++
    "  | Nat.zero => a\n" ++
    "  | Nat.succ k => fibAcc k b (a + b)\n\n" ++
    "theorem add_ok : Eq (2 + 3) 5 := by rfl\n\n" ++
    "def entry : Nat :=\n" ++
    "  let lhs := ExprTree.add (ExprTree.lit 3) (ExprTree.lit 4)\n" ++
    "  let rhs := ExprTree.add (ExprTree.lit 5) (ExprTree.lit 3)\n" ++
    "  let e := ExprTree.add (ExprTree.mul lhs rhs) (ExprTree.lit 4)\n" ++
    "  let s := Stats.mk (evalTree e) (fibAcc 10 0 1)\n" ++
    "  match s.evalVal == 60 with\n" ++
    "  | Bool.true => s.evalVal + s.fibVal\n" ++
    "  | Bool.false => 0\n"
  let srcBytes := src.toUTF8

  -- 1. Full Lean -> binary PreIxon (.ixp) -> Ixon (.ixe)
  let (rc0, msg0, prePay) ← IO.ofExcept (parseStageResp (stageLeanToPreIxonRun (mkStageReq 3 "entry" srcBytes)))
  if rc0 != 0 then throw (IO.userError s!"F0 (Lean->PreIxon) failed: {msg0}")
  let (rc1, msg1, litePay) ← IO.ofExcept (parseStageResp (stagePreIxonElabRun prePay))
  if rc1 != 0 then throw (IO.userError s!"F1 (PreIxon->IxonLite) failed: {msg1}")
  let (rc2, msg2, ixeBin) ← IO.ofExcept (parseStageResp (stageIxeEmitRun litePay))
  if rc2 != 0 then throw (IO.userError s!"F2 (IxonLite->.ixe) failed: {msg2}")
  checkIxeRoleTable s!"Lean->PreIxon(.ixp)->Ixon ({msg0} | {msg1} | {msg2})" ixeBin

  -- 2. Lean -> readable PreIxon S-expr (--show-pre) -> S-expr reader (F0 --from-pre-sexpr) -> F1 -> F2 -> .ixe
  let (rcS, msgS, sexprBytes) ← IO.ofExcept (parseStageResp (stageLeanToPreIxonRun (mkStageReq 11 "entry" srcBytes)))
  if rcS != 0 then throw (IO.userError s!"F0 (--show-pre) failed: {msgS}")
  let (rc0S, msg0S, prePayS) ← IO.ofExcept (parseStageResp (stageLeanToPreIxonRun (mkStageReq 17 "entry" sexprBytes)))
  if rc0S != 0 then throw (IO.userError s!"F0 (--from-pre-sexpr) failed: {msg0S}")
  let (rc1S, msg1S, litePayS) ← IO.ofExcept (parseStageResp (stagePreIxonElabRun prePayS))
  if rc1S != 0 then throw (IO.userError s!"F1 (--from-pre-sexpr) failed: {msg1S}")
  let (rc2S, msg2S, ixeSexpr) ← IO.ofExcept (parseStageResp (stageIxeEmitRun litePayS))
  if rc2S != 0 then throw (IO.userError s!"F2 (S-expr) failed: {msg2S}")
  if ixeBin != ixeSexpr then
    throw (IO.userError s!"PreIxon binary vs S-expr .ixe mismatch! bin={ixeBin.size}B sexpr={ixeSexpr.size}B")
  IO.println s!"  PASS Lean->S-expr->Ixon bit-for-bit identical ({ixeSexpr.size}B)"

  -- 3. End-to-end α-invariance: strip ALL local binder names in PreIxon -> elaborate -> bit-for-bit identical .ixe!
  let (rcRaw, msgRaw, rawIxp) ← IO.ofExcept (parseStageResp (stageLeanToPreIxonRun (mkStageReq 7 "entry" srcBytes)))
  if rcRaw != 0 then throw (IO.userError s!"F0 (--emit-pre) failed: {msgRaw}")
  let some preMod := decodePreModule rawIxp
    | throw (IO.userError "decodePreModule failed on F0 --emit-pre output")
  let strippedMod : PreModule := { imports := preMod.imports, decls := stripPreDecls preMod.decls }
  let strippedIxp := encodePreModule strippedMod
  let (rc1A, msg1A, litePayA) ← IO.ofExcept (parseStageResp (stagePreIxonElabRun (mkStageReq 1 "entry" strippedIxp)))
  if rc1A != 0 then throw (IO.userError s!"F1 (alpha-stripped) failed: {msg1A}")
  let (rc2A, msg2A, ixeAlpha) ← IO.ofExcept (parseStageResp (stageIxeEmitRun litePayA))
  if rc2A != 0 then throw (IO.userError s!"F2 (alpha-stripped) failed: {msg2A}")
  if ixeBin != ixeAlpha then
    throw (IO.userError s!"alpha-stripped PreIxon .ixe mismatch! orig={ixeBin.size}B stripped={ixeAlpha.size}B")
  IO.println s!"  PASS end-to-end alpha-invariance: stripPreDecls -> identical .ixe ({ixeAlpha.size}B, ixp={rawIxp.size}B)"

  -- 4. Direct hand-authored PreIxon S-expr (ZERO Lean surface syntax!) -> Ixon (.ixe)
  let handPre :=
    "(def double ((x : Nat)) : Nat\n" ++
    "  (Nat.add x x))\n\n" ++
    "(theorem double_ok () : (Eq (double 3) 6)\n" ++
    "  (form Core.by (seq (form Tactic.rfl))))\n\n" ++
    "(def entry () : Nat\n" ++
    "  (Nat.add (double 21) 7))\n"
  let (rc0H, msg0H, prePayH) ← IO.ofExcept (parseStageResp (stageLeanToPreIxonRun (mkStageReq 17 "entry" handPre.toUTF8)))
  if rc0H != 0 then throw (IO.userError s!"F0 (hand PreIxon) failed: {msg0H}")
  let (rc1H, msg1H, litePayH) ← IO.ofExcept (parseStageResp (stagePreIxonElabRun prePayH))
  if rc1H != 0 then throw (IO.userError s!"F1 (hand PreIxon) failed: {msg1H}")
  let (rc2H, msg2H, ixeHand) ← IO.ofExcept (parseStageResp (stageIxeEmitRun litePayH))
  if rc2H != 0 then throw (IO.userError s!"F2 (hand PreIxon) failed: {msg2H}")
  checkIxeRoleTable s!"Hand-authored pure PreIxon S-expr ({msg0H} | {msg1H} | {msg2H})" ixeHand
  IO.println "PASS ALL LeanFrontendTest PreIxon checks!"

end IxOS.SelfHost.LeanFrontendTest

def main : IO Unit := IxOS.SelfHost.LeanFrontendTest.runCheck
