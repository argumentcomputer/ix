import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCK.Ixon.Codec
import IxCK.Fixtures.IxonFixtures
import IxCC.Ixon.PureHash

/-! # Real Fixture Equivalence & Negative-Control `#guard` Suite (`IxCCAiur.IxVM.Fixtures`)

Exercises `IxCCAiur.IxVM.{Wire, IxonWire, ClaimVerify}` end-to-end against real
`IxCK.Fixtures.IxonFixtures` constants serialized via `IxCK.Ixon.Codec.serConstant`
and authenticated with real pure-Lean `Blake3.Pure.hash` (`IxCC.Ixon.Address.blake3Pure`),
checking every accepted stream through the **unmodified** certified kernel
`Ix.Kernel.checkDeclsPure .verified`:

1. `IxonFixtures.identity` (polymorphic `id`) — accepted (`some env`).
2. `IxonFixtures.sharedIdentity` (chained sharing table `.share 2 -> .share 1`) — accepted.
3. `IxonFixtures.aliasIdentity` (cross-constant reference to `identity`) — accepted.
4. `IxonFixtures.falseBlock` + `iPrj` + `rPrj` (0-constructor inductive + large eliminator
   in one `muts` block) — accepted.
5. `IxonFixtures.separatedFalse` (separate `falseFamily` `muts` + standalone `recr`) — accepted.
6. **Negative control — forged proof of `False`** (authentic BLAKE3 + valid Ixon v5,
   ill-typed theorem claiming `False`) — **rejected** (`none`).
7. **Negative control — tampered constant bytes** (BLAKE3 authentication mismatch) — **rejected** (`none`).
8. **Real BLAKE3 `AssumptionTree` / `Contains`** (valid leaf accepted, non-member & tampered root rejected).
9. **Real BLAKE3 `Reveal`** (valid `Defn` kind/safety/lvls/`expr_addr` accepted, tampered `expr_addr` rejected).
10. **Negative control — retired Variant 9 claim** — **rejected**. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.Fixtures

open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify
open Tests.Ix.Kernel.IxonFixtures

/-- Real pure-Lean 32-byte BLAKE3 hash over `Wire.ByteList`. -/
def realBlake3 (bs : ByteList) : ByteList :=
  byteListOfByteArray (IxCC.Ixon.Address.blake3Pure (byteArrayOfByteList bs)).hash

/-- Real pure-Lean BLAKE3 `IxCK.Address` of an `Ixon.Constant`. -/
def realConstAddr (c : Ixon.Constant) : Address :=
  ⟨(IxCC.Ixon.Address.blake3Pure (Ixon.serConstant c)).hash⟩

/-- Real pure-Lean BLAKE3 `ByteList` address and raw bytes of an `Ixon.Constant`. -/
def sealConst (c : Ixon.Constant) : ByteList × ByteList :=
  let raw := byteListOfByteArray (Ixon.serConstant c)
  (realBlake3 raw, raw)

/-- Empty v4 canonical `RoleTable` (`0xE8 0x03 0x04 0x00 0x00`), sealed under real BLAKE3. -/
def emptyRoleBytes : ByteList := byteListOfNatList [0xE8, 0x03, 4, 0, 0]
def emptyRoleAddr : ByteList := realBlake3 emptyRoleBytes

/-- Build a `PureStore` containing the empty v4 `RoleTable` and the given sealed constants. -/
def mkStore (consts : List (ByteList × ByteList)) : PureStore :=
  { roles := [(emptyRoleAddr, emptyRoleBytes)], consts := consts }

/-! ## 1. Real `IxCK.Fixtures.IxonFixtures` Sealed Under Real BLAKE3 -/

private def sealedId := sealConst identity
private def sealedSharedId := sealConst sharedIdentity

private def aliasIdRekeyed : Ixon.Constant :=
  { identity with
    info := .defn ⟨.defn, .safe, {}, 1, idType, .ref 0 #[0]⟩
    refs := #[realConstAddr identity] }
private def sealedAliasId := sealConst aliasIdRekeyed

private def falseBlkAddr : Address := realConstAddr falseBlock
private def falseProjRekeyed : Ixon.Constant := ⟨.iPrj ⟨0, falseBlkAddr⟩, #[], #[], #[], #[]⟩
private def recProjRekeyed : Ixon.Constant := ⟨.rPrj ⟨1, falseBlkAddr⟩, #[], #[], #[], #[]⟩
private def sealedFalseBlk := sealConst falseBlock
private def sealedFalseProj := sealConst falseProjRekeyed
private def sealedRecProj := sealConst recProjRekeyed

private def falseFamAddr : Address := realConstAddr falseFamily
private def sepFalseProj : Ixon.Constant := ⟨.iPrj ⟨0, falseFamAddr⟩, #[], #[], #[], #[]⟩
private def sepFalseRec : Ixon.Constant :=
  let falseType := Ixon.Expr.ref 0 #[]
  let motive := Ixon.Expr.leanAll falseType (.sort 1)
  let r : Ixon.Recursor :=
    ⟨false, false, 1, 0, 0, 1, 0,
      .leanAll motive (.leanAll falseType (.app (.var 1) (.var 0))), #[]⟩
  ⟨.recr r, #[], #[realConstAddr sepFalseProj], #[.zero, .var 0], #[]⟩
private def sealedFalseFam := sealConst falseFamily
private def sealedSepProj := sealConst sepFalseProj
private def sealedSepRec := sealConst sepFalseRec

/-- Negative control: authentic BLAKE3 + canonical Ixon v5 theorem claiming `False`
with forged proof `Sort 0`. -/
private def forgedFalseThm : Ixon.Constant :=
  ⟨.defn ⟨.thm, .safe, {}, 0, .ref 0 #[], .sort 0⟩,
    #[], #[realConstAddr falseProjRekeyed], #[.zero], #[]⟩
private def sealedForgedFalse := sealConst forgedFalseThm

/-- Negative control: 1-byte tampered payload under `identity`'s real BLAKE3 address. -/
private def tamperedIdEntry : ByteList × ByteList :=
  (sealedId.1, .cons 0xFF sealedId.2)

/-! ## 2. `#guard` Equivalence & Negative-Control Assertions -/

-- 1. `IxonFixtures.identity` accepted by unmodified `Ix.Kernel.checkDeclsPure`
#guard (verifyCheckPure (mkStore [sealedId]) realBlake3 emptyRoleAddr sealedId.1).isSome

-- 2. `IxonFixtures.sharedIdentity` accepted
#guard (verifyCheckPure (mkStore [sealedSharedId]) realBlake3 emptyRoleAddr sealedSharedId.1).isSome

-- 3. `IxonFixtures.aliasIdentity` (transitively referencing `identity`) accepted
#guard (verifyCheckPure (mkStore [sealedId, sealedAliasId]) realBlake3 emptyRoleAddr sealedAliasId.1).isSome

-- 4. `IxonFixtures.falseBlock` + `iPrj` + `rPrj` accepted
#guard (verifyCheckPure (mkStore [sealedFalseBlk, sealedFalseProj, sealedRecProj])
  realBlake3 emptyRoleAddr sealedFalseProj.1).isSome
#guard (verifyCheckPure (mkStore [sealedFalseBlk, sealedFalseProj, sealedRecProj])
  realBlake3 emptyRoleAddr sealedRecProj.1).isSome

-- 5. `IxonFixtures.separatedFalse` (separate `muts` + standalone `recr`) accepted
#guard (verifyCheckPure (mkStore [sealedFalseFam, sealedSepProj, sealedSepRec])
  realBlake3 emptyRoleAddr sealedSepRec.1).isSome

-- 6. Negative control: forged proof of `False` MUST be rejected
#guard (verifyCheckPure (mkStore [sealedFalseBlk, sealedFalseProj, sealedRecProj, sealedForgedFalse])
  realBlake3 emptyRoleAddr sealedForgedFalse.1).isNone

-- 7. Negative control: tampered constant bytes (BLAKE3 mismatch) MUST be rejected
#guard (verifyCheckPure (mkStore [tamperedIdEntry]) realBlake3 emptyRoleAddr sealedId.1).isNone

-- 8. Real BLAKE3 `AssumptionTree` / `Contains` positive & negative controls
private def leaf1 : ByteList := sealedId.1
private def leaf2 : ByteList := sealedSharedId.1
private def leafMissing : ByteList := sealedAliasId.1
private def treeBody : ByteList :=
  -- Internal node (2) with left = leaf(leaf1) and right = internal(leaf(leaf2), pad(1))
  .cons 2 (.cons 0 (byteListAppend leaf1 (.cons 2 (.cons 0 (byteListAppend leaf2 (.cons 1 .nil))))))
private def treeBytes : ByteList := .cons 226 treeBody
private def treeRoot : ByteList :=
  let h1 := realBlake3 (.cons 0 leaf1)
  let h2 := realBlake3 (.cons 0 leaf2)
  let hRight := realBlake3 (.cons 1 (byteListAppend h2 zeroAddr32))
  realBlake3 (.cons 1 (byteListAppend h1 hRight))

#guard match verifyAssumptionTreeWith realBlake3 treeRoot treeBytes with
  | some leaves => byteListInList leaf1 leaves && byteListInList leaf2 leaves && !byteListInList leafMissing leaves
  | none => false
#guard (verifyAssumptionTreeWith realBlake3 leafMissing treeBytes).isNone

-- 9. Real BLAKE3 `Reveal` positive & negative controls on `IxonFixtures.identity`
#guard match parseWConstantExact sealedId.2 with
  | none => false
  | some c =>
    match c.info with
    | .defn d =>
      let typDigest := realBlake3 (serWExpr d.typ)
      let valDigest := realBlake3 (serWExpr d.value)
      let goodInfo : RevealInfo := .defn (.some .defn) (.some .safe) (.some 1) (.some typDigest) (.some valDigest) (.some 0)
      let badInfo : RevealInfo := .defn (.some .defn) (.some .safe) (.some 1) (.some leafMissing) (.some valDigest) (.some 0)
      checkRevealConstant realBlake3 c goodInfo false .nil &&
      !checkRevealConstant realBlake3 c badInfo false .nil
    | _ => false

-- 10. Negative control: Variant 9 (retired resource-v1) MUST be rejected
#guard (parseClaimHeader (byteListOfNatList [0xE8, 0x01, 4, 2])).ok == false

-- 11. `CheckEnv` (`verifyCheckEnvPure`) positive & negative controls
private def checkEnvStore : PureStore :=
  { roles := [(emptyRoleAddr, emptyRoleBytes)]
    trees := [(treeRoot, treeBytes)]
    consts := [sealedId, sealedSharedId, sealedAliasId] }

#guard (verifyCheckEnvPure checkEnvStore realBlake3 emptyRoleAddr treeRoot).isSome

-- Negative control: owned tree contains `aliasIdentity` without its dependency `identity`
private def badEnvTreeBody : ByteList := .cons 0 sealedAliasId.1
private def badEnvTreeBytes : ByteList := .cons 226 badEnvTreeBody
private def badEnvTreeRoot : ByteList := realBlake3 (.cons 0 sealedAliasId.1)
private def badEnvStore : PureStore :=
  { roles := [(emptyRoleAddr, emptyRoleBytes)]
    trees := [(badEnvTreeRoot, badEnvTreeBytes)]
    consts := [sealedId, sealedAliasId] }

#guard (verifyCheckEnvPure badEnvStore realBlake3 emptyRoleAddr badEnvTreeRoot).isNone

-- 12. `Eval` (`verifyEvalPure`) positive (δ/β normal-form reduction `aliasIdentity ↦ identity`)
--     and negative control (non-normal output `identity ↦ aliasIdentity` rejected)
#guard (verifyEvalPure (mkStore [sealedId, sealedAliasId]) realBlake3 emptyRoleAddr
  sealedAliasId.1 sealedId.1).isSome
#guard (verifyEvalPure (mkStore [sealedId, sealedAliasId]) realBlake3 emptyRoleAddr
  sealedId.1 sealedAliasId.1).isNone

-- 13. `Binding` (`verifyBindingPure`) positive (valid v4 role table) & negative (bad version)
#guard (verifyBindingPure (mkStore []) realBlake3 emptyRoleAddr).isSome

private def badRoleBytes : ByteList := byteListOfNatList [0xE8, 0x03, 99, 0, 0]
private def badRoleAddr : ByteList := realBlake3 badRoleBytes
#guard (verifyBindingPure { roles := [(badRoleAddr, badRoleBytes)] } realBlake3 badRoleAddr).isNone

-- 14. Channel-3 `hintOfTag` matches `IxVM` encoding (`0 = opaque`, `0xFFFFFFFF = abbrev`, `n+1 = regular n`)
#guard hintOfTag 0 == .opaque
#guard hintOfTag 1 == .regular 0
#guard hintOfTag 2 == .regular 1
#guard hintOfTag 4294967295 == .abbrev

-- 15. Recursor-less 1-ctor structure `Box.{u}` + `.proj` (`unbox`) accepted by
--     unmodified `Ix.Kernel.checkDeclsPure` via `synthRecIfMissing` + `checkNativeTable`
private def boxBlock : Ixon.Constant :=
  let boxTyp : Ixon.Expr := .leanAll (.sort 1) (.sort 1)
  let mkTyp : Ixon.Expr := .leanAll (.sort 1) (.leanAll (.var 0) (.app (.recur 0 #[0]) (.var 1)))
  ⟨.muts #[.indc ⟨false, 1, 1, 0, boxTyp, #[⟨false, 1, 0, 1, 1, .inherited, mkTyp⟩]⟩],
    #[], #[], #[.var 0, .succ (.var 0)], #[]⟩
private def boxIPrj : Ixon.Constant := ⟨.iPrj ⟨0, realConstAddr boxBlock⟩, #[], #[], #[], #[]⟩
private def unboxDef : Ixon.Constant :=
  let ty : Ixon.Expr := .leanAll (.sort 1) (.leanAll (.app (.ref 0 #[0]) (.var 0)) (.var 1))
  let vl : Ixon.Expr := .leanLam (.sort 1) (.leanLam (.app (.ref 0 #[0]) (.var 0)) (.prj 0 0 (.var 0)))
  ⟨.defn ⟨.defn, .safe, {}, 1, ty, vl⟩, #[], #[realConstAddr boxIPrj], #[.var 0, .succ (.var 0)], #[]⟩
private def sealedBoxBlk := sealConst boxBlock
private def sealedBoxProj := sealConst boxIPrj
private def sealedUnbox := sealConst unboxDef

#guard (verifyCheckPure (mkStore [sealedBoxBlk, sealedBoxProj, sealedUnbox])
  realBlake3 emptyRoleAddr sealedUnbox.1).isSome

-- 16. Recursor-less `PUnit` basis block (roles 11/12/13 bound, `PUnit.rec` absent from store)
private def punitBlock : Ixon.Constant :=
  ⟨.muts #[.indc ⟨false, 1, 0, 0, .sort 0, #[⟨false, 1, 0, 0, 0, .inherited, .recur 0 #[0]⟩]⟩],
    #[], #[], #[.var 0], #[]⟩
private def punitIPrj : Ixon.Constant := ⟨.iPrj ⟨0, realConstAddr punitBlock⟩, #[], #[], #[], #[]⟩
private def punitCPrj : Ixon.Constant := ⟨.cPrj ⟨0, 0, realConstAddr punitBlock⟩, #[], #[], #[], #[]⟩
private def sealedPUnitBlk := sealConst punitBlock
private def sealedPUnitIPrj := sealConst punitIPrj
private def sealedPUnitCPrj := sealConst punitCPrj
private def punitRoleBytes : ByteList :=
  -- v4 RoleTable binding PUnit(11), PUnit.unit(12), PUnit.rec(13, unreferenced dummy addr), 0 evidence
  byteListAppend (byteListOfNatList [0xE8, 0x03, 4, 3, 11]) <|
  byteListAppend sealedPUnitIPrj.1 <|
  .cons 12 <|
  byteListAppend sealedPUnitCPrj.1 <|
  .cons 13 <|
  byteListAppend sealedId.1 (.cons 0 .nil)
private def punitRoleAddr : ByteList := realBlake3 punitRoleBytes
private def punitStore : PureStore :=
  { roles := [(punitRoleAddr, punitRoleBytes)]
    consts := [sealedPUnitBlk, sealedPUnitIPrj, sealedPUnitCPrj] }

#guard (verifyCheckPure punitStore realBlake3 punitRoleAddr sealedPUnitCPrj.1).isSome

-- 17. `CheckEnv` rejects an owned leaf that is also in its assumption tree (Case 4 parity)
private def idLeafTreeBytes : ByteList := .cons 226 (.cons 0 sealedId.1)
private def idLeafTreeRoot : ByteList := realBlake3 (.cons 0 sealedId.1)
private def overlapEnvStore : PureStore :=
  { roles := [(emptyRoleAddr, emptyRoleBytes)]
    trees := [(idLeafTreeRoot, idLeafTreeBytes)]
    consts := [sealedId] }

#guard (verifyCheckEnvWithAsmPure overlapEnvStore realBlake3 emptyRoleAddr
  idLeafTreeRoot (some idLeafTreeRoot)).isNone

-- 18. `CheckEnv` frontier-asm accepts when direct deps are in `asm` and still loads &
--     checks them with `Ix.Kernel.checkDeclsPure .verified`, and rejects missing frontier deps (Case 15 parity)
private def sharedLeafTreeBytes : ByteList := .cons 226 (.cons 0 sealedSharedId.1)
private def sharedLeafTreeRoot : ByteList := realBlake3 (.cons 0 sealedSharedId.1)
private def frontierEnvStore : PureStore :=
  { roles := [(emptyRoleAddr, emptyRoleBytes)]
    trees := [(badEnvTreeRoot, badEnvTreeBytes),
              (idLeafTreeRoot, idLeafTreeBytes),
              (sharedLeafTreeRoot, sharedLeafTreeBytes)]
    consts := [sealedId, sealedSharedId, sealedAliasId] }

#guard (verifyCheckEnvWithAsmPure frontierEnvStore realBlake3 emptyRoleAddr
  badEnvTreeRoot (some idLeafTreeRoot)).isSome
#guard (verifyCheckEnvWithAsmPure frontierEnvStore realBlake3 emptyRoleAddr
  badEnvTreeRoot (some sharedLeafTreeRoot)).isNone

-- 19. `Eval` beta normal form (exact mirror of `Tests/FormalAiur.lean:evalCases` Cases 0 & 1)
private def evalTy0 : Ixon.Expr := .leanAll (.sort 0) (.leanAll (.var 0) (.var 1))
private def evalVal0 : Ixon.Expr := .leanLam (.sort 0) (.leanLam (.var 0) (.var 0))
private def evalBeta0 : Ixon.Expr := .app (.leanLam evalTy0 (.var 0)) evalVal0
private def evalInConst : Ixon.Constant :=
  ⟨.defn ⟨.defn, .safe, {}, 0, evalTy0, evalBeta0⟩, #[], #[], #[.zero], #[]⟩
private def evalOutConst : Ixon.Constant :=
  ⟨.defn ⟨.defn, .safe, {}, 0, evalTy0, evalVal0⟩, #[], #[], #[.zero], #[]⟩
private def sealedEvalIn := sealConst evalInConst
private def sealedEvalOut := sealConst evalOutConst

#guard (verifyEvalPure (mkStore [sealedEvalIn, sealedEvalOut]) realBlake3 emptyRoleAddr
  sealedEvalIn.1 sealedEvalOut.1).isSome
#guard (verifyEvalPure (mkStore [sealedEvalIn, sealedEvalOut]) realBlake3 emptyRoleAddr
  sealedEvalIn.1 sealedEvalIn.1).isNone

-- 20. `Reveal` bit 8 (`natBit m 8`) for recursor `rules` mask = 256
#guard natBit 256 8 == 1
#guard natBit 255 8 == 0
#guard match parseWConstantExact sealedSepRec.2 with
  | none => false
  | some c =>
    let goodInfo : RevealInfo :=
      .recr .none .none .none .none .none .none .none .none (.some [])
    let badInfo : RevealInfo :=
      .recr .none .none .none .none .none .none .none .none
        (.some [{ ruleIdx := 0, fields := 0, rhsAddr := sealedId.1 }])
    checkRevealConstant realBlake3 c goodInfo false .nil &&
    !checkRevealConstant realBlake3 c badInfo false .nil

-- 21. `Quot` + `Eq` + `Nat` divmod + `propext`/`choice` implicit deps & `basisRecFallback?`
#guard roleImplicitRoles .quot == [.eq]
#guard roleImplicitRoles .quotSound == [.eq, .quot]
#guard roleImplicitRoles .natGcd == [.nat, .natBle, .natMod, .bool, .boolTrue, .boolFalse, .eq]
#guard roleImplicitRoles .natDiv == [.nat, .natPred, .natSub, .natBle, .bool, .boolTrue, .boolFalse, .eq]
#guard roleImplicitRoles .natShiftLeft == [.nat, .natSub, .natMul, .natBle, .bool, .boolTrue, .boolFalse, .eq]
#guard roleImplicitRoles .natShiftRight == [.nat, .natSub, .natBle, .natDiv, .bool, .boolTrue, .boolFalse, .eq]
#guard roleImplicitRoles .propext == [.iff, .iffIntro, .iffRec, .eq]
#guard roleImplicitRoles .choice == [.nonempty, .nonemptyIntro, .nonemptyRec]
#guard roleImplicitRoles .nat == []
#guard isNatDivModRole .natDiv == true
#guard isNatDivModRole .natShiftRight == true
#guard isNatDivModRole .natBle == false
#guard isNatDivModRole .propext == false
#guard (basisRecFallback? (.role .nat)).isSome
#guard (basisRecFallback? (.role .eq)).isSome
#guard (basisRecFallback? (.role .punit)).isSome
#guard (basisRecFallback? (.role .empty)).isSome
#guard (basisRecFallback? (.role .false)).isSome
#guard (basisRecFallback? (.role .bool)).isNone

end IxCCAiur.IxVM.Fixtures
