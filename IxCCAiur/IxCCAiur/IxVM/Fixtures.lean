import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.PureVerify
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

/-- Real pure-Lean 8-word BLAKE3 digest over `Wire.ByteList`. -/
def realBlake3Words (bs : ByteList) : DigestWords :=
  digestWordsOfByteList (realBlake3 bs)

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
--    (cross-checking zero-allocation `verifyRevealStreamWith` against `parseWConstantExact + checkRevealConstant`)
#guard match parseWConstantExact sealedId.2 with
  | none => false
  | some c =>
    match c.info with
    | .defn d =>
      let typDigest := realBlake3Words (serWExpr d.typ)
      let valDigest := realBlake3Words (serWExpr d.value)
      let badDigest := digestWordsOfByteList leafMissing
      let goodInfo : RevealInfo := .defn (.some .defn) (.some .safe) (.some 1) (.some typDigest) (.some valDigest) (.some 0)
      let badInfo : RevealInfo := .defn (.some .defn) (.some .safe) (.some 1) (.some badDigest) (.some valDigest) (.some 0)
      checkRevealConstant realBlake3Words c goodInfo false zeroDigestWords &&
      !checkRevealConstant realBlake3Words c badInfo false zeroDigestWords &&
      verifyRevealStreamWith realBlake3Words sealedId.2 goodInfo false zeroDigestWords &&
      !verifyRevealStreamWith realBlake3Words sealedId.2 badInfo false zeroDigestWords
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

-- 13. `Binding` (`verifyBindingPure`) negative controls: D5 rejects empty (0-role) table,
--     partial (< 108 roles) table, and bad role-table version
#guard (verifyBindingPure (mkStore []) realBlake3 emptyRoleAddr).isNone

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

-- 20. `Reveal` bit 8 (`unpackBits9` & `natBit m 8`) for recursor `rules` mask = 256
#guard natBit 256 8 == 1
#guard natBit 255 8 == 0
#guard (unpackBits9 256).b8 == true && (unpackBits9 255).b8 == false
#guard match parseWConstantExact sealedSepRec.2 with
  | none => false
  | some c =>
    let goodInfo : RevealInfo :=
      .recr .none .none .none .none .none .none .none .none (.some [])
    let badInfo : RevealInfo :=
      .recr .none .none .none .none .none .none .none .none
        (.some [{ ruleIdx := 0, fields := 0, rhsAddr := digestWordsOfByteList sealedId.1 }])
    checkRevealConstant realBlake3Words c goodInfo false zeroDigestWords &&
    !checkRevealConstant realBlake3Words c badInfo false zeroDigestWords &&
    verifyRevealStreamWith realBlake3Words sealedSepRec.2 goodInfo false zeroDigestWords &&
    !verifyRevealStreamWith realBlake3Words sealedSepRec.2 badInfo false zeroDigestWords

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

-- 22. Zero-allocation streaming `Reveal` (`verifyRevealStreamWith`) across `sharedIdentity`,
--     `falseBlock` (out-of-order & duplicate mut indices + OOB negative), `variedBlock`,
--     binders-section raw-slice hash, trailing bytes, and malformed binder byte
private def emptyBindersDigest : DigestWords := realBlake3Words (.cons 0 .nil)
private def sealedVaried := sealConst variedBlock

#guard verifyRevealStreamWith realBlake3Words sealedId.2
  (.defn (.some .defn) (.some .safe) (.some 1) .none .none (.some 0)) true emptyBindersDigest
#guard !verifyRevealStreamWith realBlake3Words sealedId.2
  (.defn (.some .defn) (.some .safe) (.some 1) .none .none (.some 0)) true specDigestWords
#guard verifyRevealStreamWith realBlake3Words sealedSharedId.2
  (.defn (.some .defn) (.some .safe) (.some 1) .none .none .none) true emptyBindersDigest
-- Out-of-order & duplicate `muts` indices on `falseBlock`, plus OOB rejection
#guard verifyRevealStreamWith realBlake3Words sealedFalseBlk.2
  (.muts [(1, .recr (.some false) (.some false) (.some 1) .none .none (.some 1) (.some 0) .none (.some [])),
          (0, .indc (.some false) (.some 0) (.some 0) (.some 0) .none (.some [])),
          (0, .indc .none (.some 0) .none .none .none .none)])
  false zeroDigestWords
#guard !verifyRevealStreamWith realBlake3Words sealedFalseBlk.2
  (.muts [(2, .indc .none .none .none .none .none .none)]) false zeroDigestWords
-- `variedBlock` (non-empty sharing/refs/univs, 3 muts components; revealing only component 1 skips 0 & 2)
#guard verifyRevealStreamWith realBlake3Words sealedVaried.2
  (.muts [(1, .indc (.some true) (.some 3) (.some 4) (.some 5) .none
    (.some [(0, { optUnsafe := .some true, optLvls := .some 6, optCidx := .some 0,
                  optParams := .some 7, optFields := .some 8, optTyp := .none, optFieldModes := .none })]))])
  true emptyBindersDigest
-- Negative controls: trailing byte after binders & invalid binder section rejected
#guard !verifyRevealStreamWith realBlake3Words (byteListAppend sealedId.2 (.cons 0 .nil))
  (.defn .none .none .none .none .none .none) false zeroDigestWords
#guard !verifyRevealStreamWith realBlake3Words (byteListAppend sealedId.2 (.cons 11 .nil))
  (.defn .none .none .none .none .none .none) false zeroDigestWords

-- 23. Radix `WRoleTable` duplicate-address detection (O(R) `AddrNatTrie` replaces O(R^2) `nodupByteLists`)
private def dupRoleBytes : ByteList :=
  byteListAppend (byteListOfNatList [0xE8, 0x03, 4, 2, 11]) <|
  byteListAppend sealedPUnitIPrj.1 <|
  .cons 12 <|
  byteListAppend sealedPUnitIPrj.1 (.cons 0 .nil)
#guard match parseWRoleTableExact dupRoleBytes with
  | some t => t.hasDupAddr && !checkWRoleTable t
  | none => false

-- 24. `ConstTrie` & `RecsTrie` forced 12-bit `w0` collision bucket parity
private def triA : DigestWords := { w0 := 0x00000ABC, w1 := 1, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
private def triB : DigestWords := { w0 := 0x00001ABC, w1 := 2, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
private def triC : DigestWords := { w0 := 0x00002ABC, w1 := 3, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
private def lcA : LoadedConst := { addr := triA, c := default, hintTag := 10 }
private def lcB : LoadedConst := { addr := triB, c := default, hintTag := 20 }
private def lcC : LoadedConst := { addr := triC, c := default, hintTag := 30 }
#guard let ct := constTrieInsert (constTrieInsert (constTrieInsert .empty triA lcA) triB lcB) triC lcC
       (constTrieLookup ct triA).map (·.hintTag) == some 10 &&
       (constTrieLookup ct triB).map (·.hintTag) == some 20 &&
       (constTrieLookup ct triC).map (·.hintTag) == some 30 &&
       (constTrieLookup ct specDigestWords).isNone
#guard let rt := recsTrieCons (recsTrieCons (recsTrieCons .empty triA lcA) triB lcB) triA lcC
       (recsTrieLookup rt triA).length == 2 && (recsTrieLookup rt triB).length == 1 &&
       (recsTrieLookup rt triC).isEmpty

-- 25. `unpackBits9` agrees with `natBit` & `unpackBits9Check` for all 512 masks `0..511`
#guard (List.range 512).all fun m =>
  let u := unpackBits9 m
  unpackBits9Check m u &&
  (bitVal1 u.b0 == natBit m 0) && (bitVal1 u.b1 == natBit m 1) && (bitVal1 u.b2 == natBit m 2) &&
  (bitVal1 u.b3 == natBit m 3) && (bitVal1 u.b4 == natBit m 4) && (bitVal1 u.b5 == natBit m 5) &&
  (bitVal1 u.b6 == natBit m 6) && (bitVal1 u.b7 == natBit m 7) && (bitVal1 u.b8 == natBit m 8)

-- 26. Ixon v5 `BinderBlock` pre-annotation (`3.4`) + `TrieCheck` (`checkDeclsTrieWithFinal true`)
--     positive & negative controls (`Sort u` `.ifAllZero [0]`, `Sort (u+1)` `.never`,
--     and `Prop`-valued `False -> False` with `.zero` vs wrong `.never`)
private def preIdSortUWConst : WConstant :=
  { info := .defn {
      kind := .defn, safety := .safe, assertsCode := 0, lvls := 1,
      typ := .all (.sort 0) (.all (.var 0) (.var 1)),
      value := .lam (.sort 0) (.lam (.var 0) (.var 0))
    }
    sharing := [], refs := [], univs := [.var 0],
    binders := [
      { shared := false, index := 0, variant := 0,
        nodes := [.ifAllZero (.cons 0 .nil) 0, .ifAllZero (.cons 0 .nil) 0] },
      { shared := false, index := 1, variant := 0,
        nodes := [.ifAllZero (.cons 0 .nil) 0, .ifAllZero (.cons 0 .nil) 0] }
    ] }
private def preIdTypeUWConst : WConstant :=
  { info := .defn {
      kind := .defn, safety := .safe, assertsCode := 0, lvls := 1,
      typ := .all (.sort 0) (.all (.var 0) (.var 1)),
      value := .lam (.sort 0) (.lam (.var 0) (.var 0))
    }
    sharing := [], refs := [], univs := [.succ (.var 0)],
    binders := [
      { shared := false, index := 0, variant := 0, nodes := [.never 0, .never 0] },
      { shared := false, index := 1, variant := 0, nodes := [.never 0, .never 0] }
    ] }
#guard match wSingletonToDeclPre default specDigestWords preIdSortUWConst (.regular 1) .empty,
             wSingletonToDeclPre default specDigestWords preIdTypeUWConst (.regular 1) .empty with
  | some (d1, p1), some (d2, p2) =>
    p1 && p2 && (runCertifiedKernelTrie true [] [d1]).isSome && (runCertifiedKernelTrie true [] [d2]).isSome
  | _, _ => false

private def preFalseImpOkConst : WConstant :=
  { info := .defn {
      kind := .thm, safety := .safe, assertsCode := 0, lvls := 0,
      typ := .all (.ref 0 .nil) (.ref 0 .nil),
      value := .lam (.ref 0 .nil) (.var 0)
    }
    sharing := [], refs := [digestWordsOfByteList sealedFalseProj.1], univs := [],
    binders := [
      { shared := false, index := 0, variant := 0, nodes := [.zero 0] },
      { shared := false, index := 1, variant := 0, nodes := [.zero 0] }
    ] }
private def preFalseImpBadConst : WConstant :=
  { preFalseImpOkConst with
    binders := [
      { shared := false, index := 0, variant := 0, nodes := [.zero 0] },
      { shared := false, index := 1, variant := 0, nodes := [.never 0] }
    ] }
-- `False` basis + `False -> False`: `.zero` (`always`) accepted with `pre = true`,
-- while wrong `.never` on `Prop`-valued `lam` is rejected by `inferFast`!
#guard let falseAddrW := digestWordsOfByteList sealedFalseProj.1
       let rt : WRoleTable :=
         { version := 3,
           bound := [{ roleIdx := Ix.Kernel.Role.false.toIdx, addr := falseAddrW }],
           evidence := [],
           byAddr := addrNatInsert .empty falseAddrW (Nat.succ Ix.Kernel.Role.false.toIdx),
           byRole := idxDigestInsert .empty Ix.Kernel.Role.false.toIdx falseAddrW,
           hasDupAddr := false }
       match wSingletonToDeclPre rt specDigestWords preFalseImpOkConst (.regular 1) .empty,
             wSingletonToDeclPre rt specDigestWords preFalseImpBadConst (.regular 1) .empty with
       | some (dOk, pOk), some (dBad, pBad) =>
         pOk && pBad &&
         (runCertifiedKernelTrie true [] [.basisDecl .falseK, dOk]).isSome &&
         (runCertifiedKernelTrie true [] [.basisDecl .falseK, dBad]).isNone
       | _, _ => false

-- Suite 27: C3b pure-recursor `muts` detection + C2 channel-7 model payload parser
-- (all 4 witness kinds `0, 1, 2, 3`) + large-eliminator `wSingletonToDeclPreWith` remapping!
private def dummyWRec : WRec :=
  { k := false, isUnsafe := false, lvls := 1, params := 0, indices := 0,
    motives := 1, minors := 1, typ := .sort 0, rules := [] }
#guard mutsAllRecr [.recr dummyWRec, .recr dummyWRec, .recr dummyWRec] == true
#guard mutsAllRecr [] == false
#guard mutsAllRecr [.defn { kind := .defn, safety := .safe, assertsCode := 0, lvls := 0, typ := .sort 0, value := .sort 0 }] == false

private def mkTestAddr (tag : Nat) : DigestWords :=
  { w0 := tag, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }

private def sampleModelPayloadBytes : ByteList :=
  let recB := mkTestAddr 10
  let adv1 := mkTestAddr 11
  let adv2 := mkTestAddr 12
  let wit0 := mkTestAddr 20
  let wit1 := mkTestAddr 21
  let wit2 := mkTestAddr 22
  let wit3 := mkTestAddr 23
  let tm0 := mkTestAddr 30
  let cm0 := mkTestAddr 31
  let rm0 := mkTestAddr 32
  let io0 := mkTestAddr 33
  -- Build in reverse via prepend helpers (`prependDigestWords`, `prependTagN0`):
  -- trailing projModels (0 bytes)
  let b := prependDigestWords io0 .nil
  let b := prependDigestWords rm0 b
  let b := prependDigestWords cm0 b
  let b := prependDigestWords tm0 b
  -- witness 3: kind=3, steps=[2], extra=[0, 1] -> nSteps=1, step0=2, idx=0, c1=1
  let b := prependDigestWords wit3 (.cons 3 (.cons 1 (.cons 2 (.cons 0 (.cons 1 b)))))
  -- witness 2: kind=2, steps=[1, 3]
  let b := prependDigestWords wit2 (.cons 2 (.cons 2 (.cons 1 (.cons 3 b))))
  -- witness 1: kind=1, steps=[0]
  let b := prependDigestWords wit1 (.cons 1 (.cons 1 (.cons 0 b)))
  -- witness 0: kind=0 (no steps, no extra)
  let b := prependDigestWords wit0 (.cons 0 b)
  -- nW = 4
  let b := .cons 4 b
  -- advice[0..1]
  let b := prependDigestWords adv1 (prependDigestWords adv2 b)
  -- nA = 2
  let b := .cons 2 b
  -- recBlock
  prependDigestWords recB b

#guard let ph := parseModelPayloadHead sampleModelPayloadBytes
       let pt := parseModelPayloadTail 1 1 1 1 ph.tail
       ph.ok && ph.recBlock == mkTestAddr 10 &&
       ph.advice == [mkTestAddr 11, mkTestAddr 12] &&
       pt.ok && pt.typeModels == [mkTestAddr 30] &&
       pt.ctorModels == [mkTestAddr 31] &&
       pt.recModels == [mkTestAddr 32] &&
       pt.iotas == [mkTestAddr 33]

#guard let rmAddr := mkTestAddr 42
       let rKey : Ix.Kernel.Key .anon := .id (addressOfDigestWords (mkTestAddr 41))
       let mk := addrModelInsert .empty rmAddr
         { key := Ix.Kernel.auxKey rKey .model, remapLarge := true, indLvls := 1 }
       let recModelC : WConstant :=
         { info := .defn {
             kind := .defn, safety := .safe, assertsCode := 0, lvls := 2,
             typ := .all (.sort 0) (.sort 1),
             value := .lam (.sort 0) (.sort 1)
           }
           sharing := [], refs := [], univs := [.var 0, .var 1],
           binders := [
             { shared := false, index := 0, variant := 0, nodes := [.ifAllZero (.cons 0 .nil) 0] },
             { shared := false, index := 1, variant := 0, nodes := [.ifAllZero (.cons 0 .nil) 0] }
           ] }
       match wSingletonToDeclPreWith default mk rmAddr recModelC (.regular 1) .empty with
       | some (.defnDecl cv _ _, true) =>
         cv.name == Ix.Kernel.auxKey rKey .model &&
         cv.levelParams == [1, 0] &&
         cv.type == .forallE (.sort (.param 1)) (.sort (.param 0)) { pw := Ix.Kernel.PropWhen.ifAllZero [1] }
       | _ => false

-- Suite 28: Compositional `asmSet` frontier (`verifyCheckEnvWithAsmPure` + `runCertifiedKernelTrieFrom`),
-- assumed `.thm` proof-body skipping (`usedRefIdxsOfAssumedWConst`), and syntactic zeta-elimination!
private def mkSingleLeafTree (leaf : ByteList) : ByteList × ByteList :=
  let bytes : ByteList := .cons 226 (.cons 0 leaf)
  let root := realBlake3 (.cons 0 leaf)
  (root, bytes)

-- 28a. Owned `aliasIdentity` checked compositionally on top of assumed `identity` (`env₀`):
#guard let ownedT := mkSingleLeafTree sealedAliasId.1
       let asmT := mkSingleLeafTree sealedId.1
       let store : PureStore :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           trees := [ownedT, asmT]
           consts := [sealedId, sealedAliasId] }
       (verifyCheckEnvWithAsmPure store realBlake3 emptyRoleAddr ownedT.1 (some asmT.1)).isSome

-- 28b. Negative control: forged proof of `False` STILL rejected even when `False` is assumed in `env₀`!
#guard let ownedT := mkSingleLeafTree sealedForgedFalse.1
       let asmT := mkSingleLeafTree sealedFalseProj.1
       let store : PureStore :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           trees := [ownedT, asmT]
           consts := [sealedFalseBlk, sealedFalseProj, sealedRecProj, sealedForgedFalse] }
       (verifyCheckEnvWithAsmPure store realBlake3 emptyRoleAddr ownedT.1 (some asmT.1)).isNone

-- 28c. Assumed `.thm` inspects ONLY `d.typ` + reachable sharing, skipping `d.value` proof refs!
private def dummyMissingAddr : Address :=
  ⟨(IxCC.Ixon.Address.blake3Pure "missing-proof-helper".toUTF8).hash⟩
private def assumedThmConst : Ixon.Constant :=
  -- `thmAssumed : False → False`, proof body references `dummyMissingAddr` (absent from store!)
  ⟨.defn ⟨.thm, .safe, {}, 0,
      .leanAll (.ref 0 #[]) (.ref 0 #[]),
      .app (.ref 1 #[]) (.ref 0 #[])⟩,
    #[], #[realConstAddr falseProjRekeyed, dummyMissingAddr], #[.zero], #[]⟩
private def sealedAssumedThm := sealConst assumedThmConst
private def ownedUsesAssumedThm : Ixon.Constant :=
  -- `thmOwned : False → False := thmAssumed`
  ⟨.defn ⟨.thm, .safe, {}, 0,
      .leanAll (.ref 0 #[]) (.ref 0 #[]),
      .ref 1 #[]⟩,
    #[], #[realConstAddr falseProjRekeyed, realConstAddr assumedThmConst], #[.zero], #[]⟩
private def sealedOwnedUsesAssumed := sealConst ownedUsesAssumedThm

#guard match parseWConstantExact sealedAssumedThm.2 with
       | some wc => (usedRefIdxsOfAssumedWConst wc).constRefs == [0]
       | none => false

-- `ownedUsesAssumedThm` verified on top of assumed `assumedThmConst` + `False` WITHOUT
-- `dummyMissingAddr` in `store.consts` (proves assumed `.thm` proof bodies are never walked)!
#guard let ownedT := mkSingleLeafTree sealedOwnedUsesAssumed.1
       let asmBody : ByteList :=
         .cons 2 (.cons 0 (byteListAppend sealedFalseProj.1 (.cons 0 sealedAssumedThm.1)))
       let asmBytes : ByteList := .cons 226 asmBody
       let hL := realBlake3 (.cons 0 sealedFalseProj.1)
       let hR := realBlake3 (.cons 0 sealedAssumedThm.1)
       let asmRoot : ByteList := realBlake3 (.cons 1 (byteListAppend hL hR))
       let store : PureStore :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           trees := [ownedT, (asmRoot, asmBytes)]
           consts := [sealedFalseBlk, sealedFalseProj, sealedRecProj,
                      sealedAssumedThm, sealedOwnedUsesAssumed] }
       (verifyCheckEnvWithAsmPure store realBlake3 emptyRoleAddr ownedT.1 (some asmRoot)).isSome

-- 28d. Syntactic zeta-elimination removes `.letE` while preserving `BinderMeta.pw`:
#guard zetaElimAssumedFuel 16
         (.letE (.sort .zero) (.sort .zero)
           (.forallE (.bvar 0) (.bvar 1) Ix.Kernel.BinderMeta.leanAlways) default) ==
       .forallE (.sort .zero) (.sort .zero) Ix.Kernel.BinderMeta.leanAlways

-- Suite 29: Unified interleaved topological post-order for non-convex shards (`C → B → A`
-- where `A, C ∈ owned`, `B ∈ asm`) + Blocker 2B `resolveEvItems` v5 `BinderBlock` preservation!
private def mkTwoLeafTree (leafL leafR : ByteList) : ByteList × ByteList :=
  let body : ByteList := .cons 2 (.cons 0 (byteListAppend leafL (.cons 0 leafR)))
  let bytes : ByteList := .cons 226 body
  let hL := realBlake3 (.cons 0 leafL)
  let hR := realBlake3 (.cons 0 leafR)
  let root := realBlake3 (.cons 1 (byteListAppend hL hR))
  (root, bytes)

-- `C (aliasOfAlias) → B (aliasIdentity) → A (identity)`
private def aliasOfAliasRekeyed : Ixon.Constant :=
  { identity with
    info := .defn ⟨.defn, .safe, {}, 1, idType, .ref 0 #[0]⟩
    refs := #[realConstAddr aliasIdRekeyed] }
private def sealedAliasOfAlias := sealConst aliasOfAliasRekeyed

-- 29a. Non-convex shard `{C, A}` owned (with `C` visited FIRST!), `{B}` assumed: ACCEPTED!
#guard let ownedT := mkTwoLeafTree sealedAliasOfAlias.1 sealedId.1
       let asmT := mkSingleLeafTree sealedAliasId.1
       let store : PureStore :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           trees := [ownedT, asmT]
           consts := [sealedId, sealedAliasId, sealedAliasOfAlias] }
       (verifyCheckEnvWithAsmPure store realBlake3 emptyRoleAddr ownedT.1 (some asmT.1)).isSome

-- 29b. Exact interleaved topological post-order `[A (owned), B (asm), C (owned)]`:
#guard let aW := digestWordsOfByteList sealedId.1
       let bW := digestWordsOfByteList sealedAliasId.1
       let cW := digestWordsOfByteList sealedAliasOfAlias.1
       let ownedSet := addrSetOfDigestList .empty [cW, aW]
       let asmSet := addrSetOfDigestList .empty [bW]
       let store : PureStore :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           consts := [sealedId, sealedAliasId, sealedAliasOfAlias] }
       match collectPureFuel store (hashWordsOfFn realBlake3) default true true asmSet ownedSet
               claimWalkFuel (mkWorkItems true [cW, aW]) .empty default with
       | some st =>
         addrSetContains st.assumedSet bW &&
         !addrSetContains st.assumedSet aW &&
         !addrSetContains st.assumedSet cW &&
         st.order == [aW, bW, cW]
       | none => false

-- 29c. Non-convex soundness negative control: `C_bad (owned) → B_asm (asm) → A_forged (owned)`:
-- `A_forged` behind assumed `B_asm` is STILL kernel-checked and REJECTED!
private def asmUsesForged : Ixon.Constant :=
  ⟨.defn ⟨.defn, .safe, {}, 0, .ref 0 #[], .ref 1 #[]⟩,
    #[], #[realConstAddr falseProjRekeyed, realConstAddr forgedFalseThm], #[.zero], #[]⟩
private def sealedAsmUsesForged := sealConst asmUsesForged
private def ownedUsesAsmForged : Ixon.Constant :=
  ⟨.defn ⟨.thm, .safe, {}, 0, .ref 0 #[], .ref 1 #[]⟩,
    #[], #[realConstAddr falseProjRekeyed, realConstAddr asmUsesForged], #[.zero], #[]⟩
private def sealedOwnedUsesAsmForged := sealConst ownedUsesAsmForged

#guard let ownedT := mkTwoLeafTree sealedOwnedUsesAsmForged.1 sealedForgedFalse.1
       let asmT := mkTwoLeafTree sealedFalseProj.1 sealedAsmUsesForged.1
       let store : PureStore :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           trees := [ownedT, asmT]
           consts := [sealedFalseBlk, sealedFalseProj, sealedRecProj,
                      sealedForgedFalse, sealedAsmUsesForged, sealedOwnedUsesAsmForged] }
       (verifyCheckEnvWithAsmPure store realBlake3 emptyRoleAddr ownedT.1 (some asmT.1)).isNone

-- 29d. Blocker 2B: `resolveEvItems` preserves Ixon v5 `BinderBlock`s on `.proof` evidence (`evPreOk = true`)!
#guard let evAddr := mkTestAddr 77
       let st : LoadedEnv :=
         recordLoadedConst { addr := evAddr, c := preIdSortUWConst, hintTag := 0 } default
       match resolveEvItems default (hashWordsOfFn realBlake3) st [.proof evAddr] with
       | ([.proof (_, .lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 0) m2) m1)], true) =>
         m1.pw == Ix.Kernel.PropWhen.ifAllZero [0] && m2.pw == Ix.Kernel.PropWhen.ifAllZero [0]
       | _ => false

-- 29e. Regression test (`shard 2`): `zetaElimAssumedFuel` uses capture-avoiding `instantiate1Lift`
-- so open `.letE` values referencing an outer binder are properly lifted under inner binders!
#guard let m := Ix.Kernel.BinderMeta.leanAlways
       zetaElimAssumedFuel 16
         (.lam (.sort .zero)
           (.letE (.sort .zero) (.bvar 0)
             (.lam (.sort .zero) (.app (.bvar 1) (.bvar 0)) m) default) m) ==
       .lam (.sort .zero) (.lam (.sort .zero) (.app (.bvar 1) (.bvar 0)) m) m

-- Bottom-up `zetaElimAssumedFuel` guards:
-- (1a) Unused `let` shifts loose outer `bvar 1` down to `bvar 0`:
#guard let m := Ix.Kernel.BinderMeta.leanAlways
       let s0 : Ix.Kernel.Expr .anon := .sort .zero
       let s1 : Ix.Kernel.Expr .anon := .sort (.succ .zero)
       zetaElimAssumedFuel 16
         (.lam s0 (.letE s0 s1 (.bvar 1) default) m) ==
       .lam s0 (.bvar 0) m

-- (1b) Unused `let` shifts loose outer `bvar 2` down to `bvar 1` under an inner `lam`:
#guard let m := Ix.Kernel.BinderMeta.leanAlways
       let s0 : Ix.Kernel.Expr .anon := .sort .zero
       let s1 : Ix.Kernel.Expr .anon := .sort (.succ .zero)
       zetaElimAssumedFuel 16
         (.lam s0 (.letE s0 s1 (.lam s0 (.app (.bvar 2) (.bvar 0)) m) default) m) ==
       .lam s0 (.lam s0 (.app (.bvar 1) (.bvar 0)) m) m

-- (2) Nested dependent `let` tower (`let x := s0; let y := app x s1; app y x`):
#guard let s0 : Ix.Kernel.Expr .anon := .sort .zero
       let s1 : Ix.Kernel.Expr .anon := .sort (.succ .zero)
       zetaElimAssumedFuel 16
         (.letE s1 s0
           (.letE s1 (.app (.bvar 0) s1) (.app (.bvar 0) (.bvar 1)) default) default) ==
       .app (.app s0 s1) s0

-- (3) `let` nested inside a `let` value (`let x := (let y := s0; app y s1); app x x`):
#guard let s0 : Ix.Kernel.Expr .anon := .sort .zero
       let s1 : Ix.Kernel.Expr .anon := .sort (.succ .zero)
       zetaElimAssumedFuel 16
         (.letE s1 (.letE s1 s0 (.app (.bvar 0) s1) default)
           (.app (.bvar 0) (.bvar 0)) default) ==
       .app (.app s0 s1) (.app s0 s1)

-- 29f. 108/108 bit-exact parity of first-order `roleEqnsSpec?` against `Role.spec`
private def eqnEqTest (a b : Ix.Kernel.Equation .anon) : Bool :=
  Ix.Kernel.exprListEqFO a.vars b.vars &&
  Ix.Kernel.exprListEqFO a.hyps b.hyps &&
  Ix.Kernel.levelEqFO a.level b.level &&
  Ix.Kernel.exprEqFO a.carrier b.carrier &&
  Ix.Kernel.exprEqFO a.lhs b.lhs &&
  Ix.Kernel.exprEqFO a.rhs b.rhs

private def eqnListEqTest : List (Ix.Kernel.Equation .anon) → List (Ix.Kernel.Equation .anon) → Bool
  | [], [] => true
  | a :: as, b :: bs => eqnEqTest a b && eqnListEqTest as bs
  | _, _ => false

#guard Ix.Kernel.Role.all.all fun r =>
  match roleEqnsSpec? (roleIdx r), r.spec (md := .anon) with
  | some (l1, eqs1), .eqns l2 _ eqs2 => l1 == l2 && eqnListEqTest eqs1 eqs2
  | none, .eqns .. => false
  | some _, _ => false
  | none, _ => true

-- Suite 30: Stage 1 soundness controls (`D2′`, `D2`, `V1–V4`, `D5`, `D6`, `K2`)

-- 30a (`D2′`): owned standalone `.recr` over an assumed major inductive block is NEVER installed
-- unchecked: the major block is promoted to owned and kernel-checked together with the recursor
-- by `IxCK.checkNativeFast` — honest `sepFalseRec` is ACCEPTED, forged `forgedSepFalseRec` is REJECTED!
private def forgedSepFalseRec : Ixon.Constant :=
  let falseType := Ixon.Expr.ref 0 #[]
  let motive := Ixon.Expr.leanAll falseType (.sort 1)
  let r : Ixon.Recursor :=
    ⟨false, false, 1, 0, 0, 1, 0,
      .leanAll motive (.leanAll falseType falseType), #[]⟩
  ⟨.recr r, #[], #[realConstAddr sepFalseProj], #[.zero, .var 0], #[]⟩
private def sealedForgedSepRec := sealConst forgedSepFalseRec

#guard let ownedOkT := mkSingleLeafTree sealedSepRec.1
       let ownedBadT := mkSingleLeafTree sealedForgedSepRec.1
       let asmT := mkTwoLeafTree sealedFalseFam.1 sealedSepProj.1
       let storeOk : PureStore :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           trees := [ownedOkT, asmT]
           consts := [sealedFalseFam, sealedSepProj, sealedSepRec] }
       let storeBad : PureStore :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           trees := [ownedBadT, asmT]
           consts := [sealedFalseFam, sealedSepProj, sealedForgedSepRec] }
       (verifyCheckEnvWithAsmPure storeOk realBlake3 emptyRoleAddr ownedOkT.1 (some asmT.1)).isSome &&
       (verifyCheckEnvWithAsmPure storeBad realBlake3 emptyRoleAddr ownedBadT.1 (some asmT.1)).isNone

-- 30b (`D2`): unattached standalone `.recr` (no inductive block picks it up) as `Check` seed
-- MUST be rejected, while non-empty `.muts` blocks (`falseBlock`, `boxBlock`) as seeds are accepted!
private def unattachedRec : Ixon.Constant :=
  let r : Ixon.Recursor :=
    ⟨false, false, 1, 0, 0, 1, 0, .sort 1, #[]⟩
  ⟨.recr r, #[], #[realConstAddr identity], #[.zero, .var 0], #[]⟩
private def sealedUnattachedRec := sealConst unattachedRec

#guard (verifyCheckPure (mkStore [sealedId, sealedUnattachedRec])
  realBlake3 emptyRoleAddr sealedUnattachedRec.1).isNone
#guard (verifyCheckPure (mkStore [sealedFalseBlk, sealedFalseProj, sealedRecProj])
  realBlake3 emptyRoleAddr sealedFalseBlk.1).isSome
#guard (verifyCheckPure (mkStore [sealedBoxBlk, sealedBoxProj])
  realBlake3 emptyRoleAddr sealedBoxBlk.1).isSome

-- 30c (`V1` & `V2–V4`): Property-P `fromAssumed` enforcement — an owned-class edge (`fromAssumed = false`)
-- targeting a constant outside `ownedSet ∪ adviceSet ∪ asmSet` is NEVER classified assumed!
private def forgedAx0 : Ixon.Constant := ⟨.axio ⟨false, 0, .sort 0⟩, #[], #[], #[.zero], #[]⟩
private def forgedAx1 : Ixon.Constant := ⟨.axio ⟨false, 0, .sort 1⟩, #[], #[], #[.zero, .succ .zero], #[]⟩
private def forgedAx2 : Ixon.Constant := ⟨.axio ⟨false, 1, .sort 0⟩, #[], #[], #[.zero], #[]⟩
private def forgedAx3 : Ixon.Constant := ⟨.axio ⟨false, 1, .sort 1⟩, #[], #[], #[.zero, .succ .zero], #[]⟩
private def sealedForgedAx0 := sealConst forgedAx0
private def sealedForgedAx1 := sealConst forgedAx1
private def sealedForgedAx2 := sealConst forgedAx2
private def sealedForgedAx3 := sealConst forgedAx3

private def natOneBlobBytes : ByteList := .cons 1 .nil
private def natOneBlobAddr : ByteList := realBlake3 natOneBlobBytes
private def natOneBlobIxonAddr : Address := ⟨(byteArrayOfByteList natOneBlobAddr)⟩

-- RoleTable binding Nat(0), Nat.zero(1), Nat.succ(2), Nat.rec(3) to 4 distinct forged axioms
private def forgedNatRoleBytes : ByteList :=
  byteListAppend (byteListOfNatList [0xE8, 0x03, 4, 4, 0]) <|
  byteListAppend sealedForgedAx0.1 <|
  .cons 1 <| byteListAppend sealedForgedAx1.1 <|
  .cons 2 <| byteListAppend sealedForgedAx2.1 <|
  .cons 3 <| byteListAppend sealedForgedAx3.1 (.cons 0 .nil)
private def forgedNatRoleAddr : ByteList := realBlake3 forgedNatRoleBytes

private def usesNatLitConst : Ixon.Constant :=
  ⟨.defn ⟨.defn, .safe, {}, 0, .ref 1 #[], .nat 0⟩,
    #[], #[natOneBlobIxonAddr, realConstAddr forgedAx0], #[.zero], #[]⟩
private def sealedUsesNatLit := sealConst usesNatLitConst

-- `forgedAx0` is NOT in `owned` and NOT in `asm` (`asm = {sealedId}`):
-- V1 (`implDeps`) + strict `cDeps` MUST reject `usesNatLitConst`, and even an unenforced
-- owned-class `.enter forgedAx0 false false` (V1/V2/V3/V4 edge) classifies `forgedAx0` as OWNED (not assumed)!
#guard let ownedT := mkSingleLeafTree sealedUsesNatLit.1
       let asmT := mkSingleLeafTree sealedId.1
       let store : PureStore :=
         { roles := [(forgedNatRoleAddr, forgedNatRoleBytes)]
           trees := [ownedT, asmT]
           blobs := [(natOneBlobAddr, natOneBlobBytes)]
           consts := [sealedId, sealedForgedAx0, sealedForgedAx1, sealedForgedAx2,
                      sealedForgedAx3, sealedUsesNatLit] }
       (verifyCheckEnvWithAsmPure store realBlake3 forgedNatRoleAddr ownedT.1 (some asmT.1)).isNone

#guard let axW := digestWordsOfByteList sealedForgedAx0.1
       let idW := digestWordsOfByteList sealedId.1
       let aliasW := digestWordsOfByteList sealedAliasId.1
       let ownedSet := addrSetOfDigestList .empty [aliasW]
       let asmSet := addrSetOfDigestList .empty [idW]
       let store : PureStore :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           consts := [sealedId, sealedAliasId, sealedForgedAx0] }
       match collectPureFuel store (hashWordsOfFn realBlake3) default true true asmSet ownedSet
               claimWalkFuel [.enter axW false false, .enter idW false false] .empty default with
       | some st => !addrSetContains st.assumedSet axW && addrSetContains st.assumedSet idW
       | none => false

-- 30d (`D5`): partial role table (`punitRoleAddr`, 3 roles < 108) rejected by `verifyBindingPure` & `allRolesBoundB`
#guard (verifyBindingPure punitStore realBlake3 punitRoleAddr).isNone
#guard match parseWRoleTableExact emptyRoleBytes, parseWRoleTableExact punitRoleBytes with
       | some t0, some t3 => !allRolesBoundB t0 && !allRolesBoundB t3
       | _, _ => false

-- 30e (`D6`): `checkEvalEnvPair` uses exact `exprEqFO` and rejects binder `PropWhen` mismatch
-- even when `exprErasePwEqFO` returns `true`!
#guard let kIn : Ix.Kernel.Key .anon := .id (addressOfDigestWords (mkTestAddr 101))
       let kOut : Ix.Kernel.Key .anon := .id (addressOfDigestWords (mkTestAddr 102))
       let ty : Ix.Kernel.Expr .anon := .forallE (.sort .zero) (.sort .zero) { pw := .never }
       let vNever : Ix.Kernel.Expr .anon := .lam (.sort .zero) (.bvar 0) { pw := .never }
       let vAlways : Ix.Kernel.Expr .anon := .lam (.sort .zero) (.bvar 0) { pw := .ifAllZero [] }
       let ciIn : Ix.Kernel.ConstantInfo .anon := .defnInfo ⟨kIn, [], ty⟩ vNever (.regular 1)
       let ciOut : Ix.Kernel.ConstantInfo .anon := .defnInfo ⟨kOut, [], ty⟩ vAlways (.regular 1)
       let ctx := Ix.Kernel.mkFinalEnv (Ix.Kernel.mkFinalTrie [ciIn, ciOut]) 0
       Ix.Kernel.exprErasePwEqFO vNever vAlways &&
       !Ix.Kernel.exprEqFO vNever vAlways &&
       checkEvalEnvPair ctx kIn kOut == 0 &&
       checkEvalEnvPair ctx kIn kIn == 1

-- 30f (`K2`): assumed 0-ctor `Type 0` (`Sort 1`) inductive block stores default `{}` caps
-- (`sortZ = .ifAllZero []`, NOT `.never`), matching `nativeCapsAtFO` & `k2_nativeCaps_multiCtor_default`!
private def emptyTypeBlk : Ixon.Constant :=
  ⟨.muts #[.indc ⟨false, 0, 0, 0, .sort 0, #[]⟩], #[], #[], #[.succ .zero], #[]⟩
private def sealedEmptyTypeBlk := sealConst emptyTypeBlk

#guard match parseWConstantExact sealedEmptyTypeBlk.2 with
       | some wc =>
         match wc.info with
         | .muts ms =>
           let blkW := digestWordsOfByteList sealedEmptyTypeBlk.1
           let st : LoadedEnv := recordLoadedConst { addr := blkW, c := wc, hintTag := 0 } default
           match buildAssumedMutsIndCis default (hashWordsOfFn realBlake3) st blkW wc ms .empty with
           | some (.indInfo _ caps :: _) => Ix.Kernel.indCapsEqFO caps {}
           | _ => false
         | _ => false
       | none => false

-- 30g: Order-independent `collectOwnedSetEnv*Fuel` for `CheckEnv` (`V1–V4` + lazy-assumed):
-- even when an earlier owned constant reaches `subX` (`∉ origOwned ∪ asm`) behind an assumed
-- frontier node `asmNode ∈ asm` (`fromAssumed = true`), if another owned constant reaches `subX`
-- via `V1` (`implDeps`), `collectOwnedSetEnvPureFuel` pre-classifies `subX` as OWNED in BOTH
-- visitation orders (`[asmUser, litUser]` and `[litUser, asmUser]`), so `subX` can never flip
-- between assumed (Pass 1) and owned (Pass 2) when Channel 8 skips `asmNode`.
private def natLitRoleIdBytes : ByteList :=
  byteListAppend (byteListOfNatList [0xE8, 0x03, 4, 1, 0]) <|
  byteListAppend sealedId.1 (.cons 0 .nil)

private def litOnlyConst : Ixon.Constant :=
  ⟨.defn ⟨.defn, .safe, {}, 0, .sort 0, .nat 0⟩,
    #[], #[natOneBlobIxonAddr], #[.zero], #[]⟩
private def sealedLitOnly := sealConst litOnlyConst

#guard match parseWRoleTableExact natLitRoleIdBytes with
       | none => false
       | some rt =>
         let idW := digestWordsOfByteList sealedId.1
         let asmW := digestWordsOfByteList sealedAliasId.1
         let litW := digestWordsOfByteList sealedLitOnly.1
         let origOwned := addrSetOfDigestList .empty [litW]
         let asmSet := addrSetOfDigestList .empty [asmW]
         let store : PureStore :=
           { blobs := [(natOneBlobAddr, natOneBlobBytes)]
             consts := [sealedId, sealedAliasId, sealedLitOnly] }
         match collectOwnedSetEnvPureFuel store (hashWordsOfFn realBlake3) rt true asmSet origOwned
                 claimWalkFuel [.enter litW true] .empty default with
         | none => false
         | some (ownedSet, stPre) =>
           let stInit : LoadedEnv :=
             { (default : LoadedEnv) with
               consts := stPre.consts, blobs := stPre.blobs, recsByMajor := stPre.recsByMajor }
           let checkOrder (ws : List WorkItem) : Bool :=
             match collectPureFuel store (hashWordsOfFn realBlake3) rt true true asmSet ownedSet
                     claimWalkFuel ws .empty stInit with
             | some st => !addrSetContains st.assumedSet idW && addrSetContains st.assumedSet asmW
             | none => false
           addrSetContains ownedSet idW &&
           checkOrder [.enter asmW false true, .enter litW true false] &&
           checkOrder [.enter litW true false, .enter asmW false true]

-- Suite 31: Pure `VerifyParams` unified verifier (`IxCCAiur.IxVM.verify`) across ALL 6 claim variants
-- (`Contains`, `Reveal`, `Check`, `CheckEnv` self-contained & compositional with `Store.absent`,
-- `Eval`, `Binding` D5 reject), retired Variant 9 reject, tampered digest reject, and `D2′`/`D2`/`V1`!
private def runVerifyOn (p : IxCCAiur.IxVM.VerifyParams) : Nat :=
  let d := IxCCAiur.IxVM.blake3PureWords p.claim
  IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7

private def wordEntry (kv : ByteList × ByteList) : DigestWords × ByteList :=
  (digestWordsOfByteList kv.1, kv.2)

private def mkClaimCtxBytes (bindingAddr : ByteList) : ByteList :=
  prependDigestWords specDigestWords (byteListAppend bindingAddr (.cons 0 .nil))

-- 31a. `Contains` (Variant 7, validator 0): positive & negative
#guard let claimOk := byteListAppend (byteListOfNatList [231, 4, 0])
         (byteListAppend treeRoot leaf1)
       let claimBad := byteListAppend (byteListOfNatList [231, 4, 0])
         (byteListAppend treeRoot leafMissing)
       let pOk : IxCCAiur.IxVM.VerifyParams :=
         { claim := claimOk, trees := [wordEntry (treeRoot, treeBytes)] }
       let pBad : IxCCAiur.IxVM.VerifyParams :=
         { pOk with claim := claimBad }
       runVerifyOn pOk == 1 && runVerifyOn pBad == 0 &&
       -- Tampered digest rejected:
       IxCCAiur.IxVM.verify pOk 0 0 0 0 0 0 0 0 == 0

-- 31b. `Reveal` (Variant 6, validator 0): `Defn` kind=0 (`defn`) accepted, kind=2 (`thm`) rejected
#guard let claimOk := byteListAppend (byteListOfNatList [230, 4, 0])
         (byteListAppend sealedId.1 (byteListOfNatList [0, 1, 0, 0]))
       let claimBad := byteListAppend (byteListOfNatList [230, 4, 0])
         (byteListAppend sealedId.1 (byteListOfNatList [0, 1, 2, 0]))
       let pOk : IxCCAiur.IxVM.VerifyParams :=
         { claim := claimOk, consts := [wordEntry sealedId] }
       let pBad : IxCCAiur.IxVM.VerifyParams :=
         { pOk with claim := claimBad }
       runVerifyOn pOk == 1 && runVerifyOn pBad == 0

-- 31c. `Check` (Variant 4, validator 4): positive (`aliasIdentity`), negative (`forgedFalseThm`),
-- and `D2` negative (`unattachedRec`)
#guard let mkCheckClaim (target : ByteList) : ByteList :=
         byteListAppend (byteListOfNatList [228, 4, 4])
           (byteListAppend (mkClaimCtxBytes emptyRoleAddr)
             (byteListAppend target (.cons 0 .nil)))
       let base : IxCCAiur.IxVM.VerifyParams :=
         { claim := .nil
           roles := [wordEntry (emptyRoleAddr, emptyRoleBytes)]
           consts := [wordEntry sealedId, wordEntry sealedAliasId,
                      wordEntry sealedFalseBlk, wordEntry sealedFalseProj,
                      wordEntry sealedRecProj, wordEntry sealedForgedFalse,
                      wordEntry sealedUnattachedRec] }
       runVerifyOn { base with claim := mkCheckClaim sealedAliasId.1 } == 1 &&
       runVerifyOn { base with claim := mkCheckClaim sealedForgedFalse.1 } == 0 &&
       runVerifyOn { base with claim := mkCheckClaim sealedUnattachedRec.1 } == 0

-- 31d. `CheckEnv` (Variant 5, validator 4): self-contained, compositional with `Store.absent`,
-- and `D2′` standalone `.recr` over assumed block (honest accepted via `IxCK`, forged rejected!)
#guard let mkCheckEnvClaim (ownedR : ByteList) (asmR? : Option ByteList) : ByteList :=
         let asmTail := match asmR? with
           | none => .cons 0 .nil
           | some a => .cons 1 a
         byteListAppend (byteListOfNatList [229, 4, 4])
           (byteListAppend (mkClaimCtxBytes emptyRoleAddr)
             (byteListAppend ownedR asmTail))
       let ownedT := mkSingleLeafTree sealedAliasId.1
       let asmT := mkSingleLeafTree sealedId.1
       let recOkOwnedT := mkSingleLeafTree sealedSepRec.1
       let recBadOwnedT := mkSingleLeafTree sealedForgedSepRec.1
       let recAsmT := mkTwoLeafTree sealedFalseFam.1 sealedSepProj.1
       let pSelf : IxCCAiur.IxVM.VerifyParams :=
         { claim := mkCheckEnvClaim treeRoot none
           roles := [wordEntry (emptyRoleAddr, emptyRoleBytes)]
           trees := [wordEntry (treeRoot, treeBytes)]
           consts := [wordEntry sealedId, wordEntry sealedSharedId] }
       let pComp : IxCCAiur.IxVM.VerifyParams :=
         { claim := mkCheckEnvClaim ownedT.1 (some asmT.1)
           roles := [wordEntry (emptyRoleAddr, emptyRoleBytes)]
           trees := [wordEntry ownedT, wordEntry asmT]
           consts := [wordEntry sealedId, wordEntry sealedAliasId] }
       let pRecOk : IxCCAiur.IxVM.VerifyParams :=
         { claim := mkCheckEnvClaim recOkOwnedT.1 (some recAsmT.1)
           roles := [wordEntry (emptyRoleAddr, emptyRoleBytes)]
           trees := [wordEntry recOkOwnedT, wordEntry recAsmT]
           consts := [wordEntry sealedFalseFam, wordEntry sealedSepProj, wordEntry sealedSepRec] }
       let pRecBad : IxCCAiur.IxVM.VerifyParams :=
         { claim := mkCheckEnvClaim recBadOwnedT.1 (some recAsmT.1)
           roles := [wordEntry (emptyRoleAddr, emptyRoleBytes)]
           trees := [wordEntry recBadOwnedT, wordEntry recAsmT]
           consts := [wordEntry sealedFalseFam, wordEntry sealedSepProj, wordEntry sealedForgedSepRec] }
       runVerifyOn pSelf == 1 &&
       runVerifyOn pComp == 1 &&
       runVerifyOn pRecOk == 1 &&
       runVerifyOn pRecBad == 0

-- 31e. `Eval` (Variant 3, validator 3): positive (`evalInConst ↦ evalOutConst`) & negative
#guard let mkEvalClaim (inA outA : ByteList) : ByteList :=
         byteListAppend (byteListOfNatList [227, 4, 3])
           (byteListAppend (mkClaimCtxBytes emptyRoleAddr)
             (byteListAppend inA (byteListAppend outA (.cons 0 .nil))))
       let pOk : IxCCAiur.IxVM.VerifyParams :=
         { claim := mkEvalClaim sealedEvalIn.1 sealedEvalOut.1
           roles := [wordEntry (emptyRoleAddr, emptyRoleBytes)]
           consts := [wordEntry sealedEvalIn, wordEntry sealedEvalOut] }
       let pBad : IxCCAiur.IxVM.VerifyParams :=
         { pOk with claim := mkEvalClaim sealedEvalIn.1 sealedEvalIn.1 }
       runVerifyOn pOk == 1 && runVerifyOn pBad == 0

-- 31f. `Binding` (Variant 10, validator 3) `D5` rejects empty table & Variant 9 retired rejected
#guard let bindingClaim :=
         byteListAppend (byteListOfNatList [232, 2, 4, 3])
           (prependDigestWords specDigestWords emptyRoleAddr)
       let retiredClaim := byteListOfNatList [232, 1, 4, 2]
       let pBind : IxCCAiur.IxVM.VerifyParams :=
         { claim := bindingClaim, roles := [wordEntry (emptyRoleAddr, emptyRoleBytes)] }
       let pRet : IxCCAiur.IxVM.VerifyParams := { claim := retiredClaim }
       runVerifyOn pBind == 0 && runVerifyOn pRet == 0

-- Suite 32: Mathlib completeness controls (`synthRecIfMissingFallback` via `whnfTelescopeFast`
-- and `normCtorValFast`, `selectStandaloneRecsForInd`, and multi-type `insertProjModelsIfPresent`)

-- 32a: `def`-hidden inductive return type (`ObjectProperty`-style `ObjProp D := D → Prop`),
-- with NO recursor in the witness — positive accepted in self-contained, compositional, AND
-- pure `IxCCAiur.IxVM.verify`, negative (ill-typed ctor return) rejected!
private def objPropDef : Ixon.Constant :=
  ⟨.defn ⟨.defn, .safe, {}, 0,
    .leanAll (.sort 1) (.sort 1),
    .leanLam (.sort 1) (.leanAll (.var 0) (.sort 0))⟩,
   #[], #[], #[.zero, .succ .zero], #[]⟩
private def sealedObjProp := sealConst objPropDef

private def strictMapBlk : Ixon.Constant :=
  let ctor : Ixon.Constructor :=
    ⟨false, 0, 0, 1, 1, .inherited,
      .leanAll (.sort 1) (.leanAll (.var 0)
        (.app (.app (.recur 0 #[]) (.var 1)) (.var 0)))⟩
  ⟨.muts #[.indc ⟨false, 0, 1, 1,
    .leanAll (.sort 1) (.app (.ref 0 #[]) (.var 0)), #[ctor]⟩],
   #[], #[realConstAddr objPropDef], #[.zero, .succ .zero], #[]⟩
private def strictMapIPrj : Ixon.Constant := ⟨.iPrj ⟨0, realConstAddr strictMapBlk⟩, #[], #[], #[], #[]⟩
private def strictMapCPrj : Ixon.Constant := ⟨.cPrj ⟨0, 0, realConstAddr strictMapBlk⟩, #[], #[], #[], #[]⟩
private def sealedStrictMapBlk := sealConst strictMapBlk
private def sealedStrictMapIPrj := sealConst strictMapIPrj
private def sealedStrictMapCPrj := sealConst strictMapCPrj

private def strictMapBadBlk : Ixon.Constant :=
  let badCtor : Ixon.Constructor :=
    ⟨false, 0, 0, 1, 1, .inherited,
      .leanAll (.sort 1) (.leanAll (.var 0) (.sort 0))⟩
  ⟨.muts #[.indc ⟨false, 0, 1, 1,
    .leanAll (.sort 1) (.app (.ref 0 #[]) (.var 0)), #[badCtor]⟩],
   #[], #[realConstAddr objPropDef], #[.zero, .succ .zero], #[]⟩
private def sealedStrictMapBadBlk := sealConst strictMapBadBlk

#guard let storeSelf : PureStore :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           tags := [(sealedObjProp.1, 2)]
           consts := [sealedObjProp, sealedStrictMapBlk, sealedStrictMapIPrj,
                      sealedStrictMapCPrj, sealedStrictMapBadBlk] }
       let ownedOkT := mkTwoLeafTree sealedStrictMapBlk.1 sealedStrictMapIPrj.1
       let ownedBadT := mkSingleLeafTree sealedStrictMapBadBlk.1
       let asmT := mkSingleLeafTree sealedObjProp.1
       let storeComp : PureStore :=
         { storeSelf with trees := [ownedOkT, ownedBadT, asmT] }
       let mkCheckEnvClaim (ownedR asmR : ByteList) : ByteList :=
         byteListAppend (byteListOfNatList [229, 4, 4])
           (byteListAppend (mkClaimCtxBytes emptyRoleAddr)
             (byteListAppend ownedR (.cons 1 asmR)))
       let pOk : IxCCAiur.IxVM.VerifyParams :=
         { claim := mkCheckEnvClaim ownedOkT.1 asmT.1
           roles := [wordEntry (emptyRoleAddr, emptyRoleBytes)]
           trees := [wordEntry ownedOkT, wordEntry asmT]
           hints := [(digestWordsOfByteList sealedObjProp.1, 2)]
           consts := [wordEntry sealedObjProp, wordEntry sealedStrictMapBlk,
                      wordEntry sealedStrictMapIPrj, wordEntry sealedStrictMapCPrj] }
       let pBad : IxCCAiur.IxVM.VerifyParams :=
         { pOk with
           claim := mkCheckEnvClaim ownedBadT.1 asmT.1
           trees := [wordEntry ownedBadT, wordEntry asmT]
           consts := [wordEntry sealedObjProp, wordEntry sealedStrictMapBadBlk] }
       (verifyCheckPure storeSelf realBlake3 emptyRoleAddr sealedStrictMapBlk.1).isSome &&
       (verifyCheckPure storeSelf realBlake3 emptyRoleAddr sealedStrictMapBadBlk.1).isNone &&
       (verifyCheckEnvWithAsmPure storeComp realBlake3 emptyRoleAddr ownedOkT.1 (some asmT.1)).isSome &&
       (verifyCheckEnvWithAsmPure storeComp realBlake3 emptyRoleAddr ownedBadT.1 (some asmT.1)).isNone &&
       runVerifyOn pOk == 1 &&
       runVerifyOn pBad == 0

-- 32b: `def`-hidden recursive constructor field domain (`WrapFn X := Prop → X`),
-- with NO recursor in witness — normalized via `normCtorValFast` in `synthRecIfMissingFallback`!
private def wrapFnDef : Ixon.Constant :=
  ⟨.defn ⟨.defn, .safe, {}, 0,
    .leanAll (.sort 1) (.sort 1),
    .leanLam (.sort 1) (.leanAll (.sort 0) (.var 1))⟩,
   #[], #[], #[.zero, .succ .zero], #[]⟩
private def sealedWrapFn := sealConst wrapFnDef

private def wrapTreeBlk : Ixon.Constant :=
  let leafCtor : Ixon.Constructor := ⟨false, 0, 0, 0, 0, .inherited, .recur 0 #[]⟩
  let nodeCtor : Ixon.Constructor :=
    ⟨false, 0, 1, 0, 1, .inherited,
      .leanAll (.app (.ref 0 #[]) (.recur 0 #[])) (.recur 0 #[])⟩
  ⟨.muts #[.indc ⟨false, 0, 0, 0, .sort 1, #[leafCtor, nodeCtor]⟩],
   #[], #[realConstAddr wrapFnDef], #[.zero, .succ .zero], #[]⟩
private def sealedWrapTreeBlk := sealConst wrapTreeBlk

#guard let ownedT := mkSingleLeafTree sealedWrapTreeBlk.1
       let asmT := mkSingleLeafTree sealedWrapFn.1
       let store : PureStore :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           trees := [ownedT, asmT]
           tags := [(sealedWrapFn.1, 2)]
           consts := [sealedWrapFn, sealedWrapTreeBlk] }
       (verifyCheckPure store realBlake3 emptyRoleAddr sealedWrapTreeBlk.1).isSome &&
       (verifyCheckEnvWithAsmPure store realBlake3 emptyRoleAddr ownedT.1 (some asmT.1)).isSome

-- 32c: `selectStandaloneRecsForInd` ignores assumed mismatched multi-motive auxiliary recursors
-- targeting `T`, while always retaining owned standalone recursors (`D2′`).
#guard let auxRecC : WConstant :=
         { info := .recr { k := false, isUnsafe := false, lvls := 0, params := 0, indices := 0,
                           motives := 2, minors := 1, typ := .sort 0, rules := [] }
           sharing := [], refs := [], univs := [], binders := [] }
       let canonRecC : WConstant :=
         { info := .recr { k := false, isUnsafe := false, lvls := 0, params := 0, indices := 0,
                           motives := 1, minors := 0, typ := .sort 0, rules := [] }
           sharing := [], refs := [], univs := [], binders := [] }
       let aAux := mkTestAddr 201
       let aCanon := mkTestAddr 202
       let aOwnedBad := mkTestAddr 203
       let lcAux : LoadedConst := { addr := aAux, c := auxRecC, hintTag := 0 }
       let lcCanon : LoadedConst := { addr := aCanon, c := canonRecC, hintTag := 0 }
       let lcOwnedBad : LoadedConst := { addr := aOwnedBad, c := auxRecC, hintTag := 0 }
       let asmSet := addrSetOfDigestList .empty [aAux, aCanon]
       let selAssumed := selectStandaloneRecsForInd asmSet false 0 0 0 0 [lcAux, lcCanon]
       let selOwned := selectStandaloneRecsForInd asmSet false 0 0 0 0 [lcAux, lcOwnedBad, lcCanon]
       selAssumed.length == 1 &&
       (match selAssumed with | [x] => digestWordsEq x.addr aCanon | _ => false) &&
       selOwned.length == 1 &&
       (match selOwned with | [x] => digestWordsEq x.addr aOwnedBad | _ => false)

-- 32d: Multi-type `insertProjModelsIfPresent` (`typeKeys.length = 2`):
-- skips non-eligible `Prop` member and maps `(proj_i, iota_i)` for every eligible `Type` member.
#guard let mkInd (sortIdx nFields : Nat) : WMutConst :=
         .indc { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort sortIdx,
                 ctors := [{ isUnsafe := false, lvls := 0, cidx := 0, params := 0,
                             fields := nFields, listedModes := false, fieldModes := .nil,
                             typ := .recur 0 .nil }] }
       let dummyC : WConstant :=
         { info := .muts [], sharing := [], refs := [], univs := [.zero, .succ .zero], binders := [] }
       let tKey1 : Ix.Kernel.Key .anon := .id (addressOfDigestWords (mkTestAddr 210))
       let tKey2 : Ix.Kernel.Key .anon := .id (addressOfDigestWords (mkTestAddr 211))
       let p0 := mkTestAddr 212; let i0 := mkTestAddr 213
       let p1 := mkTestAddr 214; let i1 := mkTestAddr 215
       let tailBytes :=
         prependDigestWords p0 (prependDigestWords i0
           (prependDigestWords p1 (digestWordsToByteList i1)))
       let emptyRT : WRoleTable :=
         { version := 1, bound := [], evidence := [], byAddr := .empty }
       let okPropPlusType :=
         match insertProjModelsIfPresent emptyRT dummyC .empty [tKey1, tKey2]
                 [mkInd 0 1, mkInd 1 2] tailBytes with
         | some mk =>
           match addrModelLookup mk p0, addrModelLookup mk i0,
                 addrModelLookup mk p1, addrModelLookup mk i1 with
           | some e0, some ei0, some e1, some ei1 =>
             Ix.Kernel.keyEqFO e0.key (Ix.Kernel.projModelName tKey2 0) &&
             Ix.Kernel.keyEqFO ei0.key (Ix.Kernel.auxKey (Ix.Kernel.projModelName tKey2 0) .projIota) &&
             Ix.Kernel.keyEqFO e1.key (Ix.Kernel.projModelName tKey2 1) &&
             Ix.Kernel.keyEqFO ei1.key (Ix.Kernel.auxKey (Ix.Kernel.projModelName tKey2 1) .projIota)
           | _, _, _, _ => false
         | none => false
       let okTwoTypes :=
         match insertProjModelsIfPresent emptyRT dummyC .empty [tKey1, tKey2]
                 [mkInd 1 1, mkInd 1 1] tailBytes with
         | some mk =>
           match addrModelLookup mk p0, addrModelLookup mk p1 with
           | some e0, some e1 =>
             Ix.Kernel.keyEqFO e0.key (Ix.Kernel.projModelName tKey1 0) &&
             Ix.Kernel.keyEqFO e1.key (Ix.Kernel.projModelName tKey2 0)
           | _, _ => false
         | none => false
       okPropPlusType && okTwoTypes

/-! ## Suite 33: 108-Role Binding Never-Installed Roles, Modeled `ProjRec` Rewrite & Channel-7 Witnesses -/

-- 33a: All 6 never-installed roles (`58 = sorryAx`, `103..107 = trustCompiler/reduceBool/reduceNat/
-- ofReduceBool/ofReduceNat`) are skipped by `nonInertBindingAddrs` and rejected by `addrIsInertRole`,
-- while all 102 installed roles (`0..57`, `59..102`) are retained.
#guard let allIdxs : List Nat := List.range 108
       let bindings : List WRoleBinding :=
         allIdxs.map fun i => { roleIdx := i, addr := mkTestAddr (300 + i) }
       let byAddr : AddrNatTrie :=
         bindings.foldl (fun acc b => addrNatInsert acc b.addr (Nat.succ b.roleIdx)) .empty
       let rt : WRoleTable := { version := 1, bound := bindings, evidence := [], byAddr := byAddr }
       let neverList : List Nat := [58, 103, 104, 105, 106, 107]
       let installedList : List Nat := allIdxs.filter fun i => !(neverList.contains i)
       let nonInert := nonInertBindingAddrs rt.bound
       let neverOk := neverList.all fun i =>
         roleIdxIsNeverInstalled i &&
         addrIsInertRole rt (mkTestAddr (300 + i)) &&
         !(nonInert.any fun a => digestWordsEq a (mkTestAddr (300 + i)))
       let instOk := installedList.all fun i =>
         !roleIdxIsNeverInstalled i &&
         !addrIsInertRole rt (mkTestAddr (300 + i)) &&
         nonInert.any fun a => digestWordsEq a (mkTestAddr (300 + i))
       nonInert.length == 102 && neverOk && instOk

-- 33b: `wProjDefnTarget?` (direct fast path + `.share` path + negative controls) and
-- `projRecValueFO` on a mutual 1-ctor structure with both a `Type` field and a dependent `Prop` field.
#guard let tAddr := mkTestAddr 420
       let defnDirect : WDef :=
         { kind := .defn, safety := .safe, assertsCode := 0, lvls := 0,
           typ := .sort 0,
           value := .lam (.ref 0 .nil) (.prj 0 (.prjTail 1 (.var 0))) }
       let cDirect : WConstant :=
         { info := .defn defnDirect, sharing := [], refs := [tAddr], univs := [.zero], binders := [] }
       let defnShared : WDef :=
         { kind := .defn, safety := .safe, assertsCode := 0, lvls := 0,
           typ := .sort 0,
           value := .lam (.ref 0 .nil) (.share 1) }
       let cShared : WConstant :=
         { info := .defn defnShared,
           sharing := [.var 0, .prj 0 (.prjTail 0 (.share 0))],
           refs := [tAddr], univs := [.zero], binders := [] }
       let defnThm : WDef := { defnDirect with kind := .thm }
       let defnUnsaf : WDef := { defnDirect with safety := .unsaf }
       let defnBadVar : WDef :=
         { defnDirect with value := .lam (.ref 0 .nil) (.prj 0 (.prjTail 0 (.var 1))) }
       let okTargets :=
         (match wProjDefnTarget? cDirect defnDirect with
          | some (a, i) => digestWordsEq a tAddr && i == 1
          | none => false) &&
         (match wProjDefnTarget? cShared defnShared with
          | some (a, i) => digestWordsEq a tAddr && i == 0
          | none => false) &&
         (wProjDefnTarget? { cDirect with info := .defn defnThm } defnThm).isNone &&
         (wProjDefnTarget? { cDirect with info := .defn defnUnsaf } defnUnsaf).isNone &&
         (wProjDefnTarget? { cDirect with info := .defn defnBadVar } defnBadVar).isNone
       let kA : Ix.Kernel.Key .anon := .id (addressOfDigestWords (mkTestAddr 421))
       let kB : Ix.Kernel.Key .anon := .id (addressOfDigestWords (mkTestAddr 422))
       let kCtorA : Ix.Kernel.Key .anon := .id (addressOfDigestWords (mkTestAddr 423))
       let kCtorB : Ix.Kernel.Key .anon := .id (addressOfDigestWords (mkTestAddr 424))
       let kRecA : Ix.Kernel.Key .anon := .id (addressOfDigestWords (mkTestAddr 425))
       let l0 : Ix.Kernel.LevelParam := 0
       let u0 : Ix.Kernel.Level := .param l0
       let tA : Ix.Kernel.Expr .anon := .const kA []
       let tB : Ix.Kernel.Expr .anon := .const kB []
       let tNat : Ix.Kernel.Expr .anon := .const Ix.Kernel.natName []
       let recTy : Ix.Kernel.Expr .anon :=
         .forallE (.forallE tA (.sort u0) default)
           (.forallE (.forallE tB (.sort u0) default)
             (.forallE
               (.forallE tNat
                 (.forallE (.app (.app (.app (.const Ix.Kernel.eqName [.succ .zero]) tNat) (.bvar 0)) (.bvar 0))
                   (.app (.bvar 3) (.app (.app (.const kCtorA []) (.bvar 1)) (.bvar 0))) default) default)
               (.forallE (.app (.bvar 1) (.const kCtorB []))
                 (.forallE tA (.app (.bvar 4) (.bvar 0)) default) default) default) default) default
       let tyF0 : Ix.Kernel.Expr .anon := .forallE tA tNat default
       let valF0 : Ix.Kernel.Expr .anon := .lam tA (.proj kA 0 (.bvar 0)) default
       let tyF1 : Ix.Kernel.Expr .anon :=
         .forallE tA (.app (.app (.app (.const Ix.Kernel.eqName [.succ .zero]) tNat) (.bvar 0)) (.bvar 0)) default
       let valF1 : Ix.Kernel.Expr .anon := .lam tA (.proj kA 1 (.bvar 0)) default
       let rw0 := projRecValueFO kA [] 0 kCtorA 2 kRecA [l0] recTy 2 2 (.succ .zero) tyF0 valF0 0
       let rw1 := projRecValueFO kA [] 0 kCtorA 2 kRecA [l0] recTy 2 2 .zero tyF1 valF1 1
       let rwBadIdx := projRecValueFO kA [] 0 kCtorA 2 kRecA [l0] recTy 2 2 .zero tyF1 valF1 2
       let rwBadBody := projRecValueFO kA [] 0 kCtorA 2 kRecA [l0] recTy 2 2 (.succ .zero) tyF0 (.lam tA (.bvar 0) default) 0
       okTargets && rw0.isSome && rw1.isSome && rwBadIdx.isNone && rwBadBody.isNone

-- 33c: Channel-7 `W[nW]` witness parser round-trip + positive/negative verification controls.
#guard let wBlk := digestWordsOfByteList sealedStrictMapBlk.1
       let wObj := digestWordsOfByteList sealedObjProp.1
       let wIPrj := digestWordsOfByteList sealedStrictMapIPrj.1
       let wFake := mkTestAddr 450
       let storeW : PureStore :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           consts := [sealedObjProp, sealedStrictMapBlk, sealedStrictMapIPrj, sealedStrictMapCPrj] }
       let rtW : WRoleTable :=
         { version := 1, bound := [{ roleIdx := 0, addr := wObj }, { roleIdx := 42, addr := wFake }]
           evidence := []
           byAddr := addrNatInsert (addrNatInsert .empty wObj 1) wFake 43 }
       let payloadHeadBytes : ByteList :=
         prependDigestWords wFake
           (.cons 0                                             -- nA = 0
             (.cons 3                                           -- nW = 3
               (prependDigestWords wObj
                 (.cons 0                                       -- kind = 0 (basisRole)
                   (prependDigestWords wObj
                     (.cons 1 (.cons 1 (.cons 1                 -- kind = 1 (depPath [1])
                       (prependDigestWords wIPrj
                         (.cons 3 (.cons 1 (.cons 0             -- kind = 3 (memberProj [0] 0 0)
                           (.cons 0 (.cons 0 .nil))))))))))))))
       let pH := parseModelPayloadWitnessHead payloadHeadBytes
       let okParse := pH.ok && pH.witnesses.length == 3
       let okDepPos :=
         match verifyOneModelWitnessPure storeW (hashWordsOfFn realBlake3) rtW wBlk .empty .empty
                 (.depPath wObj [1]) with
         | some (asm', _) => addrSetContains asm' wObj
         | none => false
       let okDepNegTarget :=
         (verifyOneModelWitnessPure storeW (hashWordsOfFn realBlake3) rtW wBlk .empty .empty
           (.depPath wFake [1])).isNone
       let okDepNegEmpty :=
         (verifyOneModelWitnessPure storeW (hashWordsOfFn realBlake3) rtW wBlk .empty .empty
           (.depPath wObj [])).isNone
       let okBasisPos :=
         match verifyOneModelWitnessPure storeW (hashWordsOfFn realBlake3) rtW wBlk .empty .empty
                 (.basisRole wObj) with
         | some (asm', _) => addrSetContains asm' wObj
         | none => false
       let okBasisNegNonBasis :=
         (verifyOneModelWitnessPure storeW (hashWordsOfFn realBlake3) rtW wBlk .empty .empty
           (.basisRole wFake)).isNone
       let okMemPos :=
         match verifyOneModelWitnessPure storeW (hashWordsOfFn realBlake3) rtW wIPrj .empty .empty
                 (.memberProj wIPrj [0] 0 0) with
         | some (asm', _) => addrSetContains asm' wIPrj && addrSetContains asm' wBlk
         | none => false
       let okMemNegForged :=
         (verifyOneModelWitnessPure storeW (hashWordsOfFn realBlake3) rtW wIPrj .empty .empty
           (.memberProj wFake [0] 0 0)).isNone
       okParse && okDepPos && okDepNegTarget && okDepNegEmpty &&
       okBasisPos && okBasisNegNonBasis && okMemPos && okMemNegForged

/-! ## Suite 34: Square 8 Negative Controls (`S8-07` Role-Table Advice Guard & `S8-08` `eval_root` Auth) -/

-- 34a (`S8-07`): Channel-7 model advice insertion (`insertSimpleModels`, `insertOneRecIotas`,
-- `insertRecAndIotaModels`, `insertProjModelPairsAux`, `insertProjModelsIfPresent`) rejects (`none`)
-- ANY advice address bound in `rt` (here `falseAddr` bound to `Role.false`, `roleIdx = 16`),
-- while accepting unbound addresses.
#guard let falseAddr := mkTestAddr 500
       let okAddr1 := mkTestAddr 501
       let okAddr2 := mkTestAddr 502
       let rtFalse : WRoleTable :=
         { version := 1
           bound := [{ roleIdx := 16, addr := falseAddr }]
           evidence := []
           byAddr := addrNatInsert .empty falseAddr 17 }
       let k0 : Ix.Kernel.Key .anon := .id (addressOfDigestWords (mkTestAddr 510))
       let meta0 : ModelRecMeta := { key := k0, numRules := 1, isLarge := false }
       let okSimplePos := (insertSimpleModels rtFalse .empty [k0] [okAddr1]).isSome
       let okSimpleNeg := (insertSimpleModels rtFalse .empty [k0] [falseAddr]).isNone
       let okIotaPos := (insertOneRecIotas rtFalse .empty k0 false 0 0 1 [okAddr1]).isSome
       let okIotaNeg := (insertOneRecIotas rtFalse .empty k0 false 0 0 1 [falseAddr]).isNone
       let okRecPos := (insertRecAndIotaModels rtFalse .empty 0 [meta0] [okAddr1] [okAddr2]).isSome
       let okRecNegRm := (insertRecAndIotaModels rtFalse .empty 0 [meta0] [falseAddr] [okAddr2]).isNone
       let okRecNegIo := (insertRecAndIotaModels rtFalse .empty 0 [meta0] [okAddr1] [falseAddr]).isNone
       let okProjPos := (insertProjModelPairsAux rtFalse .empty k0 0 [okAddr1, okAddr2]).isSome
       let okProjNegP := (insertProjModelPairsAux rtFalse .empty k0 0 [falseAddr, okAddr2]).isNone
       let okProjNegIo := (insertProjModelPairsAux rtFalse .empty k0 0 [okAddr1, falseAddr]).isNone
       okSimplePos && okSimpleNeg && okIotaPos && okIotaNeg &&
       okRecPos && okRecNegRm && okRecNegIo &&
       okProjPos && okProjNegP && okProjNegIo

-- 34b (`S8-08`): `evalRootOkStore` on validators `10`/`11` accepts `zeroDigestWords` and a
-- Merkle-authenticated tree root present in `p.trees`, and rejects an unauthenticated non-zero
-- `eval_root` (while validators `3`/`4` remain vacuously accepted).
#guard let pTrees : IxCCAiur.IxVM.VerifyParams :=
         { claim := .nil, trees := [wordEntry (treeRoot, treeBytes)] }
       let s := pTrees.index
       let zeroBytes := digestWordsToByteList zeroDigestWords
       let unauthBytes := digestWordsToByteList (mkTestAddr 555)
       let okZero10 := IxCCAiur.IxVM.evalRootOkStore s 10 zeroBytes
       let okZero11 := IxCCAiur.IxVM.evalRootOkStore s 11 zeroBytes
       let okAuth10 := IxCCAiur.IxVM.evalRootOkStore s 10 treeRoot
       let okAuth11 := IxCCAiur.IxVM.evalRootOkStore s 11 treeRoot
       let negUnauth10 := !IxCCAiur.IxVM.evalRootOkStore s 10 unauthBytes
       let negUnauth11 := !IxCCAiur.IxVM.evalRootOkStore s 11 unauthBytes
       let negTrunc10 := !IxCCAiur.IxVM.evalRootOkStore s 10 (.cons 1 .nil)
       let okV3 := IxCCAiur.IxVM.evalRootOkStore s 3 .nil
       let okV4 := IxCCAiur.IxVM.evalRootOkStore s 4 .nil
       okZero10 && okZero11 && okAuth10 && okAuth11 &&
       negUnauth10 && negUnauth11 && negTrunc10 && okV3 && okV4

end IxCCAiur.IxVM.Fixtures
