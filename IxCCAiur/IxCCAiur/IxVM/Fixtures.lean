import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.PureVerify
import IxCK.Ixon.Codec
import IxCK.Fixtures.IxonFixtures
import IxCK.Kernel.Model.PartitionCoherence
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

/-- Prover frames keyed by raw 32-byte BLAKE3 addresses: assumption trees, constants, blobs,
role tables, definition-hint tags, and channel-7 model advice. -/
structure Frames where
  trees : List (ByteList × ByteList) := []
  consts : List (ByteList × ByteList) := []
  blobs : List (ByteList × ByteList) := []
  roles : List (ByteList × ByteList) := []
  tags : List (ByteList × Nat) := []
  models : List (ByteList × ByteList) := []

def wordEntry (kv : ByteList × ByteList) : DigestWords × ByteList :=
  (digestWordsOfByteList kv.1, kv.2)

/-- The `VerifyParams` carrying `claim` together with the frames of `f`. -/
def Frames.params (f : Frames) (claim : ByteList) : IxCCAiur.IxVM.VerifyParams :=
  { claim
    consts := f.consts.map wordEntry
    blobs := f.blobs.map wordEntry
    roles := f.roles.map wordEntry
    trees := f.trees.map wordEntry
    hints := f.tags.map (fun kv => (digestWordsOfByteList kv.1, kv.2))
    advice := f.models.map wordEntry }

/-- The indexed `Store` of `f` with an empty claim, for the loader-level `*Store` functions. -/
def Frames.store (f : Frames) : IxCCAiur.IxVM.Store :=
  (f.params .nil).index

/-- Build `Frames` containing the empty v4 `RoleTable` and the given sealed constants. -/
def mkStore (consts : List (ByteList × ByteList)) : Frames :=
  { roles := [(emptyRoleAddr, emptyRoleBytes)], consts := consts }

/-- Run the shipped verifier `IxCCAiur.IxVM.verify` on `p` against the BLAKE3 digest of `p.claim`. -/
def runVerifyOn (p : IxCCAiur.IxVM.VerifyParams) : Nat :=
  let d := IxCCAiur.IxVM.blake3PureWords p.claim
  IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7

/-- Claim context: the specification digest, the binding `RoleTable` address, and no axioms tree. -/
def mkClaimCtxBytes (bindingAddr : ByteList) : ByteList :=
  prependDigestWords specDigestWords (byteListAppend bindingAddr (.cons 0 .nil))

/-- Variant 4 (`Check`) claim bytes for `target` with no assumption tree. -/
def checkClaim (validator : Nat) (bindingAddr target : ByteList) : ByteList :=
  byteListAppend (byteListOfNatList [228, 4, validator])
    (byteListAppend (mkClaimCtxBytes bindingAddr) (byteListAppend target (.cons 0 .nil)))

/-- Variant 5 (`CheckEnv`) claim bytes for owned tree `ownedR` and optional assumption tree. -/
def checkEnvClaim (validator : Nat) (bindingAddr ownedR : ByteList) (asmR? : Option ByteList) :
    ByteList :=
  let asmTail : ByteList := match asmR? with
    | none => .cons 0 .nil
    | some a => .cons 1 a
  byteListAppend (byteListOfNatList [229, 4, validator])
    (byteListAppend (mkClaimCtxBytes bindingAddr) (byteListAppend ownedR asmTail))

/-- Variant 3 (`Eval`) claim bytes `inA ↦ outA` with no assumption tree. -/
def evalClaim (validator : Nat) (bindingAddr inA outA : ByteList) : ByteList :=
  byteListAppend (byteListOfNatList [227, 4, validator])
    (byteListAppend (mkClaimCtxBytes bindingAddr)
      (byteListAppend inA (byteListAppend outA (.cons 0 .nil))))

/-- Variant 10 (`Binding`) claim bytes for the `RoleTable` at `bindingAddr`. -/
def bindingClaim (bindingAddr : ByteList) : ByteList :=
  byteListAppend (byteListOfNatList [232, 2, 4, 3])
    (prependDigestWords specDigestWords bindingAddr)

/-- `IxCCAiur.IxVM.verify` accepts the validated (`validator = 3`) `Check` claim for `target`. -/
def acceptsCheck (f : Frames) (bindingAddr target : ByteList) : Bool :=
  runVerifyOn (f.params (checkClaim 3 bindingAddr target)) == 1

/-- `IxCCAiur.IxVM.verify` accepts the validated (`validator = 3`) `CheckEnv` claim for owned
tree `ownedR` over the optional assumption tree `asmR?`. -/
def acceptsCheckEnv (f : Frames) (bindingAddr ownedR : ByteList) (asmR? : Option ByteList := none) :
    Bool :=
  runVerifyOn (f.params (checkEnvClaim 3 bindingAddr ownedR asmR?)) == 1

/-- `IxCCAiur.IxVM.verify` accepts the `Eval` claim `inA ↦ outA`. -/
def acceptsEval (f : Frames) (bindingAddr inA outA : ByteList) : Bool :=
  runVerifyOn (f.params (evalClaim 3 bindingAddr inA outA)) == 1

/-- `IxCCAiur.IxVM.verify` accepts the `Binding` claim for the `RoleTable` at `bindingAddr`. -/
def acceptsBinding (f : Frames) (bindingAddr : ByteList) : Bool :=
  runVerifyOn (f.params (bindingClaim bindingAddr)) == 1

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
#guard acceptsCheck (mkStore [sealedId]) emptyRoleAddr sealedId.1

-- 2. `IxonFixtures.sharedIdentity` accepted
#guard acceptsCheck (mkStore [sealedSharedId]) emptyRoleAddr sealedSharedId.1

-- 3. `IxonFixtures.aliasIdentity` (transitively referencing `identity`) accepted
#guard acceptsCheck (mkStore [sealedId, sealedAliasId]) emptyRoleAddr sealedAliasId.1

-- 4. `IxonFixtures.falseBlock` + `iPrj` + `rPrj` accepted
#guard acceptsCheck (mkStore [sealedFalseBlk, sealedFalseProj, sealedRecProj]) emptyRoleAddr sealedFalseProj.1
#guard acceptsCheck (mkStore [sealedFalseBlk, sealedFalseProj, sealedRecProj]) emptyRoleAddr sealedRecProj.1

-- 5. `IxonFixtures.separatedFalse` (separate `muts` + standalone `recr`) accepted
#guard acceptsCheck (mkStore [sealedFalseFam, sealedSepProj, sealedSepRec]) emptyRoleAddr sealedSepRec.1

-- 6. Negative control: forged proof of `False` MUST be rejected
#guard !acceptsCheck (mkStore [sealedFalseBlk, sealedFalseProj, sealedRecProj, sealedForgedFalse]) emptyRoleAddr sealedForgedFalse.1

-- 7. Negative control: tampered constant bytes (BLAKE3 mismatch) MUST be rejected
#guard !acceptsCheck (mkStore [tamperedIdEntry]) emptyRoleAddr sealedId.1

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

-- 11. `CheckEnv` (`IxCCAiur.IxVM.verify`) positive & negative controls
private def checkEnvStore : Frames :=
  { roles := [(emptyRoleAddr, emptyRoleBytes)]
    trees := [(treeRoot, treeBytes)]
    consts := [sealedId, sealedSharedId, sealedAliasId] }

#guard acceptsCheckEnv checkEnvStore emptyRoleAddr treeRoot

-- Owned tree containing `aliasIdentity` without its dependency `identity`, with no assumption
-- tree. `W1 S9` enforces strict owned-set containment unconditionally for `CheckEnv`: an unowned
-- dependency MUST be rejected even when its record is supplied in the store (it is accepted only
-- when listed in the owned tree or in an explicit assumption tree).
private def badEnvTreeBody : ByteList := .cons 0 sealedAliasId.1
private def badEnvTreeBytes : ByteList := .cons 226 badEnvTreeBody
private def badEnvTreeRoot : ByteList := realBlake3 (.cons 0 sealedAliasId.1)
private def unownedDepStore : Frames :=
  { roles := [(emptyRoleAddr, emptyRoleBytes)]
    trees := [(badEnvTreeRoot, badEnvTreeBytes)]
    consts := [sealedId, sealedAliasId] }
private def missingDepStore : Frames :=
  { roles := [(emptyRoleAddr, emptyRoleBytes)]
    trees := [(badEnvTreeRoot, badEnvTreeBytes)]
    consts := [sealedAliasId] }

#guard !acceptsCheckEnv unownedDepStore emptyRoleAddr badEnvTreeRoot
#guard !acceptsCheckEnv missingDepStore emptyRoleAddr badEnvTreeRoot

-- 12. `Eval` (`IxCCAiur.IxVM.verify`) positive (δ/β normal-form reduction `aliasIdentity ↦ identity`)
--     and negative control (non-normal output `identity ↦ aliasIdentity` rejected)
#guard acceptsEval (mkStore [sealedId, sealedAliasId]) emptyRoleAddr sealedAliasId.1 sealedId.1
#guard !acceptsEval (mkStore [sealedId, sealedAliasId]) emptyRoleAddr sealedId.1 sealedAliasId.1

-- 13. `Binding` (`IxCCAiur.IxVM.verify`) negative controls: D5 rejects empty (0-role) table,
--     partial (< 108 roles) table, and bad role-table version
#guard !acceptsBinding (mkStore []) emptyRoleAddr

private def badRoleBytes : ByteList := byteListOfNatList [0xE8, 0x03, 99, 0, 0]
private def badRoleAddr : ByteList := realBlake3 badRoleBytes
#guard !acceptsBinding { roles := [(badRoleAddr, badRoleBytes)] } badRoleAddr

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

#guard acceptsCheck (mkStore [sealedBoxBlk, sealedBoxProj, sealedUnbox]) emptyRoleAddr sealedUnbox.1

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
private def punitStore : Frames :=
  { roles := [(punitRoleAddr, punitRoleBytes)]
    consts := [sealedPUnitBlk, sealedPUnitIPrj, sealedPUnitCPrj] }

#guard acceptsCheck punitStore punitRoleAddr sealedPUnitCPrj.1

-- 17. `CheckEnv` rejects an owned leaf that is also in its assumption tree (Case 4 parity)
private def idLeafTreeBytes : ByteList := .cons 226 (.cons 0 sealedId.1)
private def idLeafTreeRoot : ByteList := realBlake3 (.cons 0 sealedId.1)
private def overlapEnvStore : Frames :=
  { roles := [(emptyRoleAddr, emptyRoleBytes)]
    trees := [(idLeafTreeRoot, idLeafTreeBytes)]
    consts := [sealedId] }

#guard !acceptsCheckEnv overlapEnvStore emptyRoleAddr idLeafTreeRoot (some idLeafTreeRoot)

-- 18. `CheckEnv` frontier-asm accepts when direct deps are in `asm` and still loads &
--     checks them with `Ix.Kernel.checkDeclsPure .verified`, and rejects missing frontier deps (Case 15 parity)
private def sharedLeafTreeBytes : ByteList := .cons 226 (.cons 0 sealedSharedId.1)
private def sharedLeafTreeRoot : ByteList := realBlake3 (.cons 0 sealedSharedId.1)
private def frontierEnvStore : Frames :=
  { roles := [(emptyRoleAddr, emptyRoleBytes)]
    trees := [(badEnvTreeRoot, badEnvTreeBytes),
              (idLeafTreeRoot, idLeafTreeBytes),
              (sharedLeafTreeRoot, sharedLeafTreeBytes)]
    consts := [sealedId, sealedSharedId, sealedAliasId] }

#guard acceptsCheckEnv frontierEnvStore emptyRoleAddr badEnvTreeRoot (some idLeafTreeRoot)
#guard !acceptsCheckEnv frontierEnvStore emptyRoleAddr badEnvTreeRoot (some sharedLeafTreeRoot)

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

#guard acceptsEval (mkStore [sealedEvalIn, sealedEvalOut]) emptyRoleAddr sealedEvalIn.1 sealedEvalOut.1
#guard !acceptsEval (mkStore [sealedEvalIn, sealedEvalOut]) emptyRoleAddr sealedEvalIn.1 sealedEvalIn.1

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

-- Suite 28: Compositional `asmSet` frontier (`IxCCAiur.IxVM.verify` + `runInterleavedWith`),
-- assumed `.thm` proof-body skipping (`usedRefIdxsOfAssumedWConst`), and syntactic zeta-elimination!
private def mkSingleLeafTree (leaf : ByteList) : ByteList × ByteList :=
  let bytes : ByteList := .cons 226 (.cons 0 leaf)
  let root := realBlake3 (.cons 0 leaf)
  (root, bytes)

-- 28a. Owned `aliasIdentity` checked compositionally on top of assumed `identity` (`env₀`):
#guard let ownedT := mkSingleLeafTree sealedAliasId.1
       let asmT := mkSingleLeafTree sealedId.1
       let store : Frames :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           trees := [ownedT, asmT]
           consts := [sealedId, sealedAliasId] }
       acceptsCheckEnv store emptyRoleAddr ownedT.1 (some asmT.1)

-- 28b. Negative control: forged proof of `False` STILL rejected even when `False` is assumed in `env₀`!
#guard let ownedT := mkSingleLeafTree sealedForgedFalse.1
       let asmT := mkSingleLeafTree sealedFalseProj.1
       let store : Frames :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           trees := [ownedT, asmT]
           consts := [sealedFalseBlk, sealedFalseProj, sealedRecProj, sealedForgedFalse] }
       !acceptsCheckEnv store emptyRoleAddr ownedT.1 (some asmT.1)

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
       let store : Frames :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           trees := [ownedT, (asmRoot, asmBytes)]
           consts := [sealedFalseBlk, sealedFalseProj, sealedRecProj,
                      sealedAssumedThm, sealedOwnedUsesAssumed] }
       acceptsCheckEnv store emptyRoleAddr ownedT.1 (some asmRoot)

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
       let store : Frames :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           trees := [ownedT, asmT]
           consts := [sealedId, sealedAliasId, sealedAliasOfAlias] }
       acceptsCheckEnv store emptyRoleAddr ownedT.1 (some asmT.1)

-- 29b. Exact interleaved topological post-order `[A (owned), B (asm), C (owned)]`:
#guard let aW := digestWordsOfByteList sealedId.1
       let bW := digestWordsOfByteList sealedAliasId.1
       let cW := digestWordsOfByteList sealedAliasOfAlias.1
       let ownedSet := addrSetOfDigestList .empty [cW, aW]
       let asmSet := addrSetOfDigestList .empty [bW]
       let store : Frames :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           consts := [sealedId, sealedAliasId, sealedAliasOfAlias] }
       match IxCCAiur.IxVM.collectStoreFuel store.store default true true asmSet ownedSet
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
       let store : Frames :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           trees := [ownedT, asmT]
           consts := [sealedFalseBlk, sealedFalseProj, sealedRecProj,
                      sealedForgedFalse, sealedAsmUsesForged, sealedOwnedUsesAsmForged] }
       !acceptsCheckEnv store emptyRoleAddr ownedT.1 (some asmT.1)

-- 29d. Blocker 2B: `resolveEvItems` preserves Ixon v5 `BinderBlock`s on `.proof` evidence (`evPreOk = true`)!
#guard let evAddr := mkTestAddr 77
       let st : LoadedEnv :=
         recordLoadedConst { addr := evAddr, c := preIdSortUWConst, hintTag := 0 } default
       match resolveEvItems default realBlake3Words st [.proof evAddr] with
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
       let storeOk : Frames :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           trees := [ownedOkT, asmT]
           consts := [sealedFalseFam, sealedSepProj, sealedSepRec] }
       let storeBad : Frames :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           trees := [ownedBadT, asmT]
           consts := [sealedFalseFam, sealedSepProj, sealedForgedSepRec] }
       acceptsCheckEnv storeOk emptyRoleAddr ownedOkT.1 (some asmT.1) &&
       !acceptsCheckEnv storeBad emptyRoleAddr ownedBadT.1 (some asmT.1)

-- 30b (`D2`): unattached standalone `.recr` (no inductive block picks it up) as `Check` seed
-- MUST be rejected, while non-empty `.muts` blocks (`falseBlock`, `boxBlock`) as seeds are accepted!
private def unattachedRec : Ixon.Constant :=
  let r : Ixon.Recursor :=
    ⟨false, false, 1, 0, 0, 1, 0, .sort 1, #[]⟩
  ⟨.recr r, #[], #[realConstAddr identity], #[.zero, .var 0], #[]⟩
private def sealedUnattachedRec := sealConst unattachedRec

#guard !acceptsCheck (mkStore [sealedId, sealedUnattachedRec]) emptyRoleAddr sealedUnattachedRec.1
#guard acceptsCheck (mkStore [sealedFalseBlk, sealedFalseProj, sealedRecProj]) emptyRoleAddr sealedFalseBlk.1
#guard acceptsCheck (mkStore [sealedBoxBlk, sealedBoxProj]) emptyRoleAddr sealedBoxBlk.1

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
       let store : Frames :=
         { roles := [(forgedNatRoleAddr, forgedNatRoleBytes)]
           trees := [ownedT, asmT]
           blobs := [(natOneBlobAddr, natOneBlobBytes)]
           consts := [sealedId, sealedForgedAx0, sealedForgedAx1, sealedForgedAx2,
                      sealedForgedAx3, sealedUsesNatLit] }
       !acceptsCheckEnv store forgedNatRoleAddr ownedT.1 (some asmT.1)

#guard let axW := digestWordsOfByteList sealedForgedAx0.1
       let idW := digestWordsOfByteList sealedId.1
       let aliasW := digestWordsOfByteList sealedAliasId.1
       let ownedSet := addrSetOfDigestList .empty [aliasW]
       let asmSet := addrSetOfDigestList .empty [idW]
       let store : Frames :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           consts := [sealedId, sealedAliasId, sealedForgedAx0] }
       match IxCCAiur.IxVM.collectStoreFuel store.store default true true asmSet ownedSet
               claimWalkFuel [.enter axW false false, .enter idW false false] .empty default with
       | some st => !addrSetContains st.assumedSet axW && addrSetContains st.assumedSet idW
       | none => false

-- 30d (`D5`): partial role table (`punitRoleAddr`, 3 roles < 108) rejected by `IxCCAiur.IxVM.verify` & `allRolesBoundB`
#guard !acceptsBinding punitStore punitRoleAddr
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
           match buildAssumedMutsIndCis default realBlake3Words st blkW wc ms .empty with
           | some (.indInfo _ caps :: _) => Ix.Kernel.indCapsEqFO caps {}
           | _ => false
         | _ => false
       | none => false

-- 30g: Order-independent `collectOwnedSetEnv*Fuel` for `CheckEnv` (`V1–V4` + lazy-assumed):
-- even when an earlier owned constant reaches `subX` (`∉ origOwned ∪ asm`) behind an assumed
-- frontier node `asmNode ∈ asm` (`fromAssumed = true`), if another owned constant reaches `subX`
-- via `V1` (`implDeps`), `collectOwnedSetEnvStoreFuel` pre-classifies `subX` as OWNED in BOTH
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
         let store : Frames :=
           { blobs := [(natOneBlobAddr, natOneBlobBytes)]
             consts := [sealedId, sealedAliasId, sealedLitOnly] }
         match IxCCAiur.IxVM.collectOwnedSetEnvStoreFuel store.store rt true asmSet origOwned
                 claimWalkFuel [.enter litW true] .empty default with
         | none => false
         | some (ownedSet, stPre) =>
           let stInit : LoadedEnv :=
             { (default : LoadedEnv) with
               consts := stPre.consts, blobs := stPre.blobs, recsByMajor := stPre.recsByMajor }
           let checkOrder (ws : List WorkItem) : Bool :=
             match IxCCAiur.IxVM.collectStoreFuel store.store rt true true asmSet ownedSet
                     claimWalkFuel ws .empty stInit with
             | some st => !addrSetContains st.assumedSet idW && addrSetContains st.assumedSet asmW
             | none => false
           addrSetContains ownedSet idW &&
           checkOrder [.enter asmW false true, .enter litW true false] &&
           checkOrder [.enter litW true false, .enter asmW false true]

-- Suite 31: Pure `VerifyParams` unified verifier (`IxCCAiur.IxVM.verify`) across ALL 6 claim variants
-- (`Contains`, `Reveal`, `Check`, `CheckEnv` self-contained & compositional with `Store.absent`,
-- `Eval`, `Binding` D5 reject), retired Variant 9 reject, tampered digest reject, and `D2′`/`D2`/`V1`!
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

#guard let storeSelf : Frames :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           tags := [(sealedObjProp.1, 2)]
           consts := [sealedObjProp, sealedStrictMapBlk, sealedStrictMapIPrj,
                      sealedStrictMapCPrj, sealedStrictMapBadBlk] }
       let ownedOkT := mkTwoLeafTree sealedStrictMapBlk.1 sealedStrictMapIPrj.1
       let ownedBadT := mkSingleLeafTree sealedStrictMapBadBlk.1
       let asmT := mkSingleLeafTree sealedObjProp.1
       let storeComp : Frames :=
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
       acceptsCheck storeSelf emptyRoleAddr sealedStrictMapBlk.1 &&
       !acceptsCheck storeSelf emptyRoleAddr sealedStrictMapBadBlk.1 &&
       acceptsCheckEnv storeComp emptyRoleAddr ownedOkT.1 (some asmT.1) &&
       !acceptsCheckEnv storeComp emptyRoleAddr ownedBadT.1 (some asmT.1) &&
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
       let store : Frames :=
         { roles := [(emptyRoleAddr, emptyRoleBytes)]
           trees := [ownedT, asmT]
           tags := [(sealedWrapFn.1, 2)]
           consts := [sealedWrapFn, sealedWrapTreeBlk] }
       acceptsCheck store emptyRoleAddr sealedWrapTreeBlk.1 &&
       acceptsCheckEnv store emptyRoleAddr ownedT.1 (some asmT.1)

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
       let advSet := addrSetInsertList .empty [p0, i0, p1, i1]
       let blkA := mkTestAddr 210; let recA := mkTestAddr 211
       let tailBytes :=
         prependDigestWords p0 (prependDigestWords i0
           (prependDigestWords p1 (digestWordsToByteList i1)))
       let okPropPlusType :=
         match insertProjModelsIfPresent advSet .empty blkA recA dummyC .empty [tKey1, tKey2]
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
         match insertProjModelsIfPresent advSet .empty blkA recA dummyC .empty [tKey1, tKey2]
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
       let storeW : Frames :=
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
         match IxCCAiur.IxVM.verifyOneModelWitnessStore storeW.store rtW wBlk .empty .empty
                 (.depPath wObj [1]) with
         | some (asm', _) => addrSetContains asm' wObj
         | none => false
       let okDepNegTarget :=
         (IxCCAiur.IxVM.verifyOneModelWitnessStore storeW.store rtW wBlk .empty .empty
           (.depPath wFake [1])).isNone
       let okDepNegEmpty :=
         (IxCCAiur.IxVM.verifyOneModelWitnessStore storeW.store rtW wBlk .empty .empty
           (.depPath wObj [])).isNone
       let okBasisPos :=
         match IxCCAiur.IxVM.verifyOneModelWitnessStore storeW.store rtW wBlk .empty .empty
                 (.basisRole wObj) with
         | some (asm', _) => addrSetContains asm' wObj
         | none => false
       let okBasisNegNonBasis :=
         (IxCCAiur.IxVM.verifyOneModelWitnessStore storeW.store rtW wBlk .empty .empty
           (.basisRole wFake)).isNone
       let okMemPos :=
         match IxCCAiur.IxVM.verifyOneModelWitnessStore storeW.store rtW wIPrj .empty .empty
                 (.memberProj wIPrj [0] 0 0) with
         | some (asm', _) => addrSetContains asm' wIPrj && addrSetContains asm' wBlk
         | none => false
       let okMemNegForged :=
         (IxCCAiur.IxVM.verifyOneModelWitnessStore storeW.store rtW wIPrj .empty .empty
           (.memberProj wFake [0] 0 0)).isNone
       okParse && okDepPos && okDepNegTarget && okDepNegEmpty &&
       okBasisPos && okBasisNegNonBasis && okMemPos && okMemNegForged

/-! ## 34. Wave 18 Positive Witnesses (F44) & Negative Controls (F42, F43-Binding, F51, F57) -/

-- 34a (F44 Gap 1 — Positive witness): Real non-`Prop` structure `Prod.{u, v}` where the owning leaf's
-- `runCertifiedKernelTrie` stores real field-sort guards `[u + 1, v + 1]` while the assuming leaf's
-- `buildAssumedMutsIndCis` stores dummy `[.zero, .zero]` guards — proved `Ix.Kernel.ConstCoherent`
-- via `Ix.Kernel.k2c_projInfo_nonProp_guards_coherent`!
private def wProdBlock : WConstant :=
  -- univs: 0 = u, 1 = v, 2 = u+1, 3 = v+1, 4 = max (u+1) (v+1)
  let tyProd : WExpr := .all (.sort 2) (.all (.sort 3) (.sort 4))
  let tyMk : WExpr :=
    .all (.sort 2) (.all (.sort 3)
      (.all (.var 1) (.all (.var 1)
        (.app (.app (.recur 0 (.cons 0 (.cons 1 .nil))) (.var 3)) (.var 2)))))
  { info := .muts [.indc { isUnsafe := false, lvls := 2, params := 2, indices := 0,
                           typ := tyProd,
                           ctors := [{ isUnsafe := false, lvls := 2, cidx := 0, params := 2,
                                       fields := 2, listedModes := false, fieldModes := .nil,
                                       typ := tyMk }] }]
    sharing := []
    refs := []
    univs := [.var 0, .var 1, .succ (.var 0), .succ (.var 1), .max (.succ (.var 0)) (.succ (.var 1))]
    binders := [] }

private def wProdAddr : DigestWords := mkTestAddr 501
private def wProdKey : Ix.Kernel.Key .anon :=
  keyOfAddr default (mutMemberProjAddr realBlake3Words wProdAddr 0
    (.indc { isUnsafe := false, lvls := 2, params := 2, indices := 0, typ := .sort 0, ctors := [] }))
private def wProdLoaded : LoadedEnv :=
  recordLoadedConst { addr := wProdAddr, c := wProdBlock, hintTag := 0 } default

private def wProdOwnedProj? : Option (Ix.Kernel.ProjTable .anon) :=
  match convertMutsIndBlock default realBlake3Words wProdLoaded none wProdAddr wProdBlock
          (match wProdBlock.info with | .muts ms => ms | _ => []) with
  | some d =>
    match runCertifiedKernelTrie false [] [d] with
    | some (_, env) =>
      match env.find? (Ix.Kernel.projTableName wProdKey) with
      | some (.projInfo tbl) => some tbl
      | _ => none
    | none => none
  | none => none

private def wProdAssumedProj? : Option (Ix.Kernel.ProjTable .anon) :=
  match buildAssumedMutsIndCis default realBlake3Words wProdLoaded wProdAddr wProdBlock
          (match wProdBlock.info with | .muts ms => ms | _ => []) Ix.Kernel.KeyTrie.empty with
  | some cis =>
    match cis.find? (fun ci => match ci with | .projInfo _ => true | _ => false) with
    | some (.projInfo tbl) => some tbl
    | _ => none
  | none => none

#guard match wProdOwnedProj?, wProdAssumedProj? with
  | some tblO, some tblA =>
    tblA.guards == [.zero, .zero] &&
    tblO.guards != [.zero, .zero] &&
    tblO.structSort.evalOne != 0 &&
    tblA.canonNonPropGuards == tblO.canonNonPropGuards
  | _, _ => false

private def wProdOwnedTblConcrete : Ix.Kernel.ProjTable .anon :=
  let u0 : Ix.Kernel.Level := .param 0
  let u1 : Ix.Kernel.Level := .param 1
  let ctorKey : Ix.Kernel.Key .anon := keyOfAddr default (mutCtorProjAddr realBlake3Words wProdAddr 0 0)
  { structName := wProdKey
    levelParams := [0, 1]
    numParams := 2
    ctor := ctorKey
    numFields := 2
    structSort := .max (.succ u0) (.succ u1)
    bodies := #[Ix.Kernel.Expr.bvar 2, Ix.Kernel.Expr.bvar 1]
    guards := [.succ u0, .succ u1]
    off := 1 }

private def wProdAssumedTblConcrete : Ix.Kernel.ProjTable .anon :=
  { wProdOwnedTblConcrete with guards := [.zero, .zero] }

-- Verify concrete `wProdOwnedTblConcrete` / `wProdAssumedTblConcrete` match live kernel & assumed builder!
#guard match wProdOwnedProj? with
  | some t =>
    t.structName == wProdOwnedTblConcrete.structName &&
    t.levelParams == wProdOwnedTblConcrete.levelParams &&
    t.numParams == wProdOwnedTblConcrete.numParams &&
    t.ctor == wProdOwnedTblConcrete.ctor &&
    t.numFields == wProdOwnedTblConcrete.numFields &&
    t.structSort == wProdOwnedTblConcrete.structSort &&
    t.bodies == wProdOwnedTblConcrete.bodies &&
    t.guards == wProdOwnedTblConcrete.guards &&
    t.off == wProdOwnedTblConcrete.off
  | none => false
#guard match wProdAssumedProj? with
  | some t =>
    t.guards == [.zero, .zero] &&
    t.canonNonPropGuards == wProdAssumedTblConcrete.canonNonPropGuards
  | none => false

theorem posControl_prod_nonProp_ixvm_coherent :
    wProdAssumedTblConcrete.guards = [.zero, .zero] ∧
    wProdOwnedTblConcrete.guards ≠ [.zero, .zero] ∧
    Ix.Kernel.ConstCoherent (.projInfo wProdAssumedTblConcrete) (.projInfo wProdOwnedTblConcrete) := by
  refine ⟨rfl, by decide, ?_⟩
  exact Ix.Kernel.k2c_projInfo_nonProp_guards_coherent
    wProdOwnedTblConcrete [.zero, .zero] wProdOwnedTblConcrete.guards (by decide)

/--
info: 'IxCCAiur.IxVM.Fixtures.posControl_prod_nonProp_ixvm_coherent' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms posControl_prod_nonProp_ixvm_coherent

-- 34b (F44 Gaps 2–4 — Positive witness): `def`-aliased inductive (`def MySort := Sort 1;
-- inductive AliasedWrap : MySort | mk : AliasedWrap`) + standalone recursor `AliasedWrap.rec`.
-- `stripPisFO` misses the `def`-aliased tail `.const mySortKey []`, so `normAssumedIndType` falls
-- back to `checkSumTeleFast` and `buildAssumedStandaloneRecCis` canonicalizes via
-- `buildAssumedNativeRecCi` — agreeing verbatim (`constantInfoEqFO`) with the owning leaf!
private def wMySortAddr : DigestWords := mkTestAddr 510
private def wMySortConst : WConstant :=
  { info := .defn { kind := .defn, safety := .safe, assertsCode := 0, lvls := 0, typ := .sort 1, value := .sort 0 }
    sharing := [], refs := [], univs := [.succ .zero, .succ (.succ .zero)], binders := [] }
private def wAliasedIndAddr : DigestWords := mkTestAddr 511
private def wAliasedIndBlock : WConstant :=
  let ind : WInd :=
    { isUnsafe := false, lvls := 0, params := 0, indices := 0,
      typ := .ref 0 .nil,
      ctors := [{ isUnsafe := false, lvls := 0, cidx := 0, params := 0, fields := 0,
                  listedModes := false, fieldModes := .nil, typ := .recur 0 .nil }] }
  { info := .muts [.indc ind], sharing := [], refs := [wMySortAddr], univs := [], binders := [] }
private def wAliasedIPrjAddr : DigestWords :=
  mutMemberProjAddr realBlake3Words wAliasedIndAddr 0
    (.indc { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .ref 0 .nil, ctors := [] })
private def wAliasedIPrjConst : WConstant :=
  { info := .iPrj 0 wAliasedIndAddr, sharing := [], refs := [], univs := [], binders := [] }
private def wAliasedRecAddr : DigestWords := mkTestAddr 512
private def wAliasedRecConst : WConstant :=
  let motiveTy : WExpr := .all (.ref 0 .nil) (.sort 0)
  let recTy : WExpr :=
    .all motiveTy (.all (.app (.var 0) (.ref 1 .nil)) (.all (.ref 0 .nil) (.app (.var 2) (.var 0))))
  let r : WRec :=
    { k := false, isUnsafe := false, lvls := 1, params := 0, indices := 0,
      motives := 1, minors := 1, typ := recTy,
      rules := [{ fields := 0, rhs := .lam motiveTy (.lam (.app (.var 0) (.ref 1 .nil)) (.var 0)) }] }
  let cPrjAddr := mutCtorProjAddr realBlake3Words wAliasedIndAddr 0 0
  { info := .recr r, sharing := [], refs := [wAliasedIPrjAddr, cPrjAddr], univs := [.var 0], binders := [] }

#guard
  let stBase := recordLoadedConst { addr := wAliasedRecAddr, c := wAliasedRecConst, hintTag := 0 } <|
    recordLoadedConst { addr := wAliasedIPrjAddr, c := wAliasedIPrjConst, hintTag := 0 } <|
    recordLoadedConst { addr := wAliasedIndAddr, c := wAliasedIndBlock, hintTag := 0 } <|
    recordLoadedConst { addr := wMySortAddr, c := wMySortConst, hintTag := 1 } default
  let st0 : LoadedEnv :=
    { stBase with
      recsByMajor := recsTrieCons .empty wAliasedIPrjAddr
        { addr := wAliasedRecAddr, c := wAliasedRecConst, hintTag := 0 } }
  let mySortDecl? := wSingletonToDeclPreWith default .empty wMySortAddr wMySortConst (.regular 0) .empty
  let indMs := match wAliasedIndBlock.info with | .muts ms => ms | _ => []
  match mySortDecl? with
  | none => false
  | some (dSort, _) =>
    match runCertifiedKernelTrie false [] [dSort] with
    | none => false
    | some (_, envSort) =>
      let mySortKey := keyOfAddr default wMySortAddr
      match envSort.find? mySortKey with
      | none => false
      | some ciSort =>
        let t0 : Ix.Kernel.FinalTrie .anon := Ix.Kernel.FinalTrie.overlay Ix.Kernel.KeyTrie.empty ciSort
        match convertMutsIndBlock default realBlake3Words st0 (some t0) wAliasedIndAddr wAliasedIndBlock indMs with
        | none => false
        | some dInd =>
          match runCertifiedKernelTrie false [] [dSort, dInd] with
          | none => false
          | some (_, envOwned) =>
            match buildAssumedMutsIndCis default realBlake3Words st0 wAliasedIndAddr wAliasedIndBlock indMs t0 with
            | none => false
            | some cisInd =>
              let t1 := cisInd.foldl (fun t ci => Ix.Kernel.FinalTrie.overlay t ci) t0
              let indMatch := cisInd.all fun ci =>
                match envOwned.find? ci.name with
                | some ciO => ci.canonCoherent == ciO.canonCoherent
                | none => false
              match wAliasedRecConst.info with
              | .recr r =>
                match buildAssumedStandaloneRecCis default realBlake3Words st0 wAliasedRecAddr wAliasedRecConst r t1 with
                | none => false
                | some cisRec =>
                  let recMatch := cisRec.all fun ci =>
                    match envOwned.find? ci.name with
                    | some ciO => Ix.Kernel.constantInfoEqFO ci ciO
                    | none => false
                  indMatch && recMatch && !cisInd.isEmpty && !cisRec.isEmpty
              | _ => false


-- 34c (F42 — Negative control): Forged `.never` binder tag on a `Prop`-codomain binder (`h : P` in
-- `∀ (P : Prop), P → P`) with mixed `rt.isPre ≠ rv.isPre` (slot 0 pre-annotated, slot 1 unannotated,
-- forcing `effPre = false`) is REJECTED by `planInterleavedLoop` & `buildDeclsFromLoaded`, while
-- honest `[.zero 0, .zero 0]` passes!
private def wF42Addr : DigestWords := mkTestAddr 520
private def mkF42Const (b1 : WBinderNode) : WConstant :=
  let ty : WExpr := .all (.sort 0) (.all (.var 0) (.var 1))
  let vl : WExpr := .lam (.sort 0) (.lam (.var 0) (.var 0))
  -- Only root slot 0 (type) carries a `WBinderBlock`; slot 1 (value) is unannotated (`rt.isPre ≠ rv.isPre`),
  -- forcing `effPre = false` on the declaration!
  let bs : List WBinderBlock :=
    [{ shared := false, index := 0, variant := 0, nodes := [.zero 0, b1] }]
  { info := .defn { kind := .defn, safety := .safe, assertsCode := 0, lvls := 0, typ := ty, value := vl }
    sharing := [], refs := [], univs := [.zero], binders := bs }

#guard
  let cGood := mkF42Const (.zero 0)
  let cBad := mkF42Const (.never 0)
  let stGood : LoadedEnv :=
    { recordLoadedConst { addr := wF42Addr, c := cGood, hintTag := 0 } default with
      order := [wF42Addr], orderSet := addrSetInsert .empty wF42Addr }
  let stBad : LoadedEnv :=
    { recordLoadedConst { addr := wF42Addr, c := cBad, hintTag := 0 } default with
      order := [wF42Addr], orderSet := addrSetInsert .empty wF42Addr }
  let initAcc : PlanAcc :=
    { trie := Ix.Kernel.KeyTrie.empty, env := Ix.Kernel.Env.empty, revPlanned := [],
      natOps := true, natAssumed := false }
  let okGoodPlan := (planInterleavedLoop default realBlake3Words stGood true .empty initAcc [] stGood.order).isSome
  let okBadPlanRej := (planInterleavedLoop default realBlake3Words stBad true .empty initAcc [] stBad.order).isNone
  let okGoodBuild := (buildDeclsFromLoaded default realBlake3Words stGood).isSome
  let okBadBuildRej := (buildDeclsFromLoaded default realBlake3Words stBad).isNone
  okGoodPlan && okBadPlanRej && okGoodBuild && okBadBuildRej

-- 34d (F43-Binding — Negative controls): `planDeclCisFinal`, `checkBindingAnchorsFinalFO`, and
-- `roleBindingKindOk` reject compiler-trust roles (`103..107`), `sorryAx` (`58`), forged `propext`
-- (`56`), forged `True` (`18`), and forged standalone basis recursor `Nat.rec` (`3`).
#guard
  let initAcc : PlanAcc := { trie := Ix.Kernel.KeyTrie.empty, env := Ix.Kernel.Env.empty, revPlanned := [] }
  let rejCT := (planDeclCisFinal false initAcc (.axiomDecl ⟨.role .trustCompiler, [], .sort .zero⟩)).isNone
  let rejSorryDef := (planDeclCisFinal false initAcc (.defnDecl ⟨.role .sorryAx, [], .sort .zero⟩ (.sort .zero) .opaque)).isNone
  let rejForgedTrue := (planDeclCisFinal false initAcc (.defnDecl ⟨.role .and, [], .sort .zero⟩ (.sort .zero) .opaque)).isNone
  let ctxEmpty := Ix.Kernel.mkFinalEnv Ix.Kernel.KeyTrie.empty 0
  let rejEmpty := !checkBindingAnchorsFinalFO ctxEmpty
  let ctxSorry := Ix.Kernel.mkFinalEnv (Ix.Kernel.mkFinalTrie [.axiomInfo ⟨Ix.Kernel.sorryAxName, [0], .sort .zero⟩]) 1
  let rejCtxSorry := !checkBindingAnchorsFinalFO ctxSorry
  let ctxCT := Ix.Kernel.mkFinalEnv (Ix.Kernel.mkFinalTrie [.axiomInfo ⟨.role .trustCompiler, [], .sort .zero⟩]) 1
  let rejCtxCT := !checkBindingAnchorsFinalFO ctxCT
  let ctxBadPropext := Ix.Kernel.mkFinalEnv (Ix.Kernel.mkFinalTrie [.axiomInfo ⟨Ix.Kernel.propextName, [], .sort .zero⟩]) 1
  let rejCtxPropext := !checkBindingAnchorsFinalFO ctxBadPropext
  let ctxBadTrue := Ix.Kernel.mkFinalEnv (Ix.Kernel.mkFinalTrie [.indInfo ⟨.role .true, [], .sort (.succ .zero)⟩ {}]) 1
  let rejCtxTrue := !checkBindingAnchorsFinalFO ctxBadTrue
  -- Positive control on 1-based `mkFinalTrie` counters (`#639` regression guard):
  let goodAnchorCis : List (Ix.Kernel.ConstantInfo .anon) := [
    Ix.Kernel.eqA,
    Ix.Kernel.iffA, Ix.Kernel.iffIntroA, Ix.Kernel.iffRecA,
    Ix.Kernel.nonemptyA, Ix.Kernel.nonemptyIntroA, Ix.Kernel.nonemptyRecA,
    .axiomInfo Ix.Kernel.propextA,
    .axiomInfo Ix.Kernel.choiceA,
    .indInfo Ix.Kernel.trueCvA {},
    .ctorInfo Ix.Kernel.trueIntroCvA 0 0,
    .indInfo { name := .role .and, levelParams := [], type := Ix.Kernel.andSpecTy } {},
    .ctorInfo { name := .role .andIntro, levelParams := [], type := Ix.Kernel.andIntroSpecTy } 2 2,
    .recInfo { name := .role .andRec, levelParams := [0], type := Ix.Kernel.andRecSpecTy } 4 4 [],
    .recInfo { name := .role .boolRec, levelParams := [0], type := Ix.Kernel.boolRecSpecTy } 3 3 []
  ]
  let ctxGoodAnchors := Ix.Kernel.mkFinalEnv (Ix.Kernel.mkFinalTrie goodAnchorCis) 15
  let okGoodAnchors := checkBindingAnchorsFinalFO ctxGoodAnchors
  let ctxGoodPlusSorry := Ix.Kernel.mkFinalEnv
    (Ix.Kernel.mkFinalTrie (.axiomInfo ⟨Ix.Kernel.sorryAxName, [0], .sort .zero⟩ :: goodAnchorCis)) 16
  let rejGoodPlusSorry := !checkBindingAnchorsFinalFO ctxGoodPlusSorry
  let dummyDef : WConstant :=
    { info := .defn { kind := .defn, safety := .safe, assertsCode := 0, lvls := 0, typ := .sort 0, value := .sort 0 }
      sharing := [], refs := [], univs := [.zero], binders := [] }
  let badAddr := mkTestAddr 530
  let badRec : WConstant :=
    { info := .recr { k := false, isUnsafe := false, lvls := 1, params := 0, indices := 0,
                      motives := 1, minors := 2, typ := .sort 0, rules := [] }
      sharing := [], refs := [], univs := [.zero], binders := [] }
  let badRecAddr := mkTestAddr 531
  let stBind := recordLoadedConst { addr := badRecAddr, c := badRec, hintTag := 0 } <|
    recordLoadedConst { addr := badAddr, c := dummyDef, hintTag := 0 } default
  let rejRoleSorry := !roleBindingKindOk default realBlake3Words stBind { roleIdx := 58, addr := badAddr }
  let rejRoleCT := !roleBindingKindOk default realBlake3Words stBind { roleIdx := 103, addr := badAddr }
  let rejRoleTrue := !roleBindingKindOk default realBlake3Words stBind { roleIdx := 18, addr := badAddr }
  let rejRolePropext := !roleBindingKindOk default realBlake3Words stBind { roleIdx := 56, addr := badAddr }
  let rejRoleNatRec := !roleBindingKindOk default realBlake3Words stBind { roleIdx := 3, addr := badRecAddr }
  rejCT && rejSorryDef && rejForgedTrue &&
  rejEmpty && rejCtxSorry && rejCtxCT && rejCtxPropext && rejCtxTrue &&
  okGoodAnchors && rejGoodPlusSorry &&
  rejRoleSorry && rejRoleCT && rejRoleTrue && rejRolePropext && rejRoleNatRec

-- 34e (F51 — Negative controls): Modeled 2-inductive `.muts` block carrying an inline `.recr` is
-- rejected by `convertMutsIndBlock`, `loadModelAdviceStore`,
-- `buildAssumedInlineRecCis`, `collectAssumedNodeStore`, AND
-- `verifyOneModelWitnessStore` (`.containerRec` smuggling).
private def emptyStoreForCtrl : IxCCAiur.IxVM.Store :=
  { claim := .nil, consts := .empty, blobs := .empty, roles := .empty,
    trees := .empty, advice := .empty, hints := .empty }
private def wF51BlkAddr : DigestWords := mkTestAddr 540
private def wF51RecPrjAddr : DigestWords := mkTestAddr 541
private def wF51BlkConst : WConstant :=
  let indA : WInd := { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 0, ctors := [] }
  let indB : WInd := { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 0, ctors := [] }
  let recA : WRec :=
    { k := false, isUnsafe := false, lvls := 1, params := 0, indices := 0,
      motives := 1, minors := 0, typ := .sort 0, rules := [] }
  { info := .muts [.indc indA, .indc indB, .recr recA], sharing := [], refs := [], univs := [.zero], binders := [] }
private def wF51RPrjConst : WConstant :=
  { info := .rPrj 2 wF51BlkAddr, sharing := [], refs := [], univs := [], binders := [] }
private def wF51ParentAddr : DigestWords := mkTestAddr 542
private def wF51ParentConst : WConstant :=
  { info := .muts [.indc { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 0, ctors := [] }]
    sharing := [], refs := [wF51BlkAddr], univs := [.zero], binders := [] }

#guard
  let f51Ms := match wF51BlkConst.info with | .muts ms => ms | _ => []
  let stF51Base := recordLoadedConst { addr := wF51ParentAddr, c := wF51ParentConst, hintTag := 0 } <|
    recordLoadedConst { addr := wF51RecPrjAddr, c := wF51RPrjConst, hintTag := 0 } <|
    recordLoadedConst { addr := wF51BlkAddr, c := wF51BlkConst, hintTag := 0 } default
  let stF51WithModel : LoadedEnv :=
    { stF51Base with modelRecBlocks := addrDigestInsert .empty wF51BlkAddr wF51RecPrjAddr }
  let rejConv := (convertMutsIndBlock default realBlake3Words stF51WithModel none wF51BlkAddr wF51BlkConst f51Ms).isNone
  let rejAdvStore := !(IxCCAiur.IxVM.loadModelAdviceStore emptyStoreForCtrl default wF51BlkAddr stF51Base).ok
  let rejInlineRec := (buildAssumedInlineRecCis default realBlake3Words stF51Base wF51RecPrjAddr 2 wF51BlkAddr Ix.Kernel.KeyTrie.empty).isNone
  let rPrjPC : ParsedWConst := { c := wF51RPrjConst, usedRefs := emptyWConstRefs, refsExact := true }
  let rejCollStore := !(IxCCAiur.IxVM.collectAssumedNodeStore emptyStoreForCtrl default .empty wF51RecPrjAddr rPrjPC true stF51Base []).ok
  let rejWitStore :=
    (IxCCAiur.IxVM.verifyOneModelWitnessStore emptyStoreForCtrl default wF51ParentAddr .empty stF51Base.consts
      (.containerRec wF51RecPrjAddr [1])).isNone
  rejConv && rejAdvStore && rejInlineRec && rejCollStore && rejWitStore

-- 34f (F57 — Negative controls): Non-canonical assumed basis `.muts` (`FakeEq` bound to `Role.eq`),
-- forged `.quot`, forged `Quot.sound`, and forged standalone basis `.recr` (`Nat.rec`) are ALL
-- rejected (no blind `some bKind.declsA` / `some BasisKind.quotK.declsA`!).
private def wFakeEqAddr : DigestWords := mkTestAddr 550
private def wFakeEqConst : WConstant :=
  { info := .muts [.indc { isUnsafe := false, lvls := 1, params := 2, indices := 1, typ := .sort 0, ctors := [] }]
    sharing := [], refs := [], univs := [.zero], binders := [] }
private def wFakeEqIPrjAddr : DigestWords :=
  mutMemberProjAddr realBlake3Words wFakeEqAddr 0
    (.indc { isUnsafe := false, lvls := 1, params := 2, indices := 1, typ := .sort 0, ctors := [] })
private def wFakeQuotAddr : DigestWords := mkTestAddr 551
private def wFakeQuotConst : WConstant :=
  { info := .quot { kind := .type, lvls := 1, typ := .sort 0 }, sharing := [], refs := [], univs := [.zero], binders := [] }
private def wFakeQSAddr : DigestWords := mkTestAddr 552
private def wFakeQSConst : WConstant :=
  { info := .axio { isUnsafe := false, lvls := 1, typ := .sort 0 }, sharing := [], refs := [], univs := [.zero], binders := [] }
private def wFakeNatRecAddr : DigestWords := mkTestAddr 553
private def wFakeNatRecConst : WConstant :=
  { info := .recr { k := false, isUnsafe := false, lvls := 1, params := 0, indices := 0,
                    motives := 1, minors := 2, typ := .sort 0, rules := [] }
    sharing := [], refs := [], univs := [.zero], binders := [] }

#guard
  let rtF57 : WRoleTable :=
    { version := 1
      bound := [{ roleIdx := 8, addr := wFakeEqIPrjAddr },     -- Role.eq = 8
                { roleIdx := 0, addr := wFakeQuotAddr },        -- Role.nat = 0 (wrong role for .quot!)
                { roleIdx := 36, addr := wFakeQSAddr },         -- Role.quotSound = 36
                { roleIdx := 3, addr := wFakeNatRecAddr }]      -- Role.natRec = 3
      evidence := []
      byAddr := addrNatInsert (addrNatInsert (addrNatInsert (addrNatInsert .empty
        wFakeEqIPrjAddr 9) wFakeQuotAddr 1) wFakeQSAddr 37) wFakeNatRecAddr 4 }
  let fakeEqMs := match wFakeEqConst.info with | .muts ms => ms | _ => []
  let stF57 := recordLoadedConst { addr := wFakeNatRecAddr, c := wFakeNatRecConst, hintTag := 0 } <|
    recordLoadedConst { addr := wFakeQSAddr, c := wFakeQSConst, hintTag := 0 } <|
    recordLoadedConst { addr := wFakeQuotAddr, c := wFakeQuotConst, hintTag := 0 } <|
    recordLoadedConst { addr := wFakeEqAddr, c := wFakeEqConst, hintTag := 0 } default
  let trieEqNat := Ix.Kernel.mkFinalTrie
    (Ix.Kernel.BasisKind.eqK.declsA ++ Ix.Kernel.BasisKind.natK.declsA)
  let rejPinEq := !isCanonicalBasisMutsBlock rtF57 realBlake3Words .eqK wFakeEqAddr wFakeEqConst fakeEqMs
  let rejBuildEq := (buildAssumedMutsIndCis rtF57 realBlake3Words stF57 wFakeEqAddr wFakeEqConst fakeEqMs Ix.Kernel.KeyTrie.empty).isNone
  let fakeEqPC : ParsedWConst := { c := wFakeEqConst, usedRefs := emptyWConstRefs, refsExact := true }
  let rejCollEqStore := !(IxCCAiur.IxVM.collectAssumedNodeStore emptyStoreForCtrl rtF57 .empty wFakeEqAddr fakeEqPC true stF57 []).ok
  let q := match wFakeQuotConst.info with | .quot q => q | _ => { kind := .type, lvls := 0, typ := .sort 0 }
  let rejPinQuot := !verifyAssumedQuotPin rtF57 wFakeQuotAddr wFakeQuotConst q
  let rejBuildQuot := (buildAssumedSingletonCis rtF57 realBlake3Words stF57 wFakeQuotAddr
    { addr := wFakeQuotAddr, c := wFakeQuotConst, hintTag := 0 } trieEqNat).isNone
  let qa := match wFakeQSConst.info with | .axio a => a | _ => { isUnsafe := false, lvls := 0, typ := .sort 0 }
  let rejPinQS := !verifyAssumedQuotSoundPin rtF57 wFakeQSAddr wFakeQSConst qa
  let rejBuildQS := (buildAssumedSingletonCis rtF57 realBlake3Words stF57 wFakeQSAddr
    { addr := wFakeQSAddr, c := wFakeQSConst, hintTag := 0 } trieEqNat).isNone
  let nr := match wFakeNatRecConst.info with | .recr r => r | _ => default
  let rejPinNatRec := !verifyBasisStandaloneRecPin rtF57 .natK wFakeNatRecAddr wFakeNatRecConst nr
  let rejBuildNatRec := (buildAssumedStandaloneRecCis rtF57 realBlake3Words stF57 wFakeNatRecAddr
    wFakeNatRecConst nr trieEqNat).isNone
  rejPinEq && rejBuildEq && rejCollEqStore &&
  rejPinQuot && rejBuildQuot && rejPinQS && rejBuildQS &&
  rejPinNatRec && rejBuildNatRec

-- 34g (P0-1 / F52-Ch7 — Negative & positive controls):
-- 1) 2-hop non-`asmSet` trampoline (`advTramp → helper ∉ asmSet → evil ∈ asmSet`) is REJECTED by
--    `loadModelAdviceStore` and `checkAdviceAddrsClosureStore`.
-- 2) Direct `asmSet` smuggling (`evil ∈ asmSet` placed into `pHead.advice`, OR `recBlock ∈ asmSet`)
--    is REJECTED by `loadModelAdviceStore` and `addrListDisjointFrom`.
-- 3) Honest advice (`advGood` with no external deps) is ACCEPTED by `loadModelAdviceStore`.
private def wF52BlkAddr : DigestWords := mkTestAddr 560
private def wF52RecAddr : DigestWords := mkTestAddr 561
private def wF52EvilAddr : DigestWords := mkTestAddr 562
private def wF52HelperAddr : DigestWords := mkTestAddr 563
private def wF52AdvTrampAddr : DigestWords := mkTestAddr 564
private def wF52AdvGoodAddr : DigestWords := mkTestAddr 565
private def wF52T0Addr : DigestWords := mkTestAddr 566
private def wF52T1Addr : DigestWords := mkTestAddr 567
private def wF52R0Addr : DigestWords := mkTestAddr 568
private def wF52R1Addr : DigestWords := mkTestAddr 569

private def wF52BlkConst : WConstant :=
  let ind0 : WInd := { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 0, ctors := [] }
  { info := .muts [.indc ind0, .indc ind0], sharing := [], refs := [], univs := [.zero], binders := [] }

private def wF52RecConst : WConstant :=
  let r0 : WRec :=
    { k := false, isUnsafe := false, lvls := 0, params := 0, indices := 0,
      motives := 1, minors := 0, typ := .sort 0, rules := [] }
  { info := .muts [.recr r0, .recr r0], sharing := [], refs := [], univs := [.zero], binders := [] }

private def wF52EvilConst : WConstant :=
  { info := .axio { isUnsafe := false, lvls := 0, typ := .sort 0 },
    sharing := [], refs := [], univs := [.zero], binders := [] }

private def wF52HelperConst : WConstant :=
  { info := .defn { kind := .defn, safety := .safe, assertsCode := 0, lvls := 0,
                    typ := .ref 0 .nil, value := .ref 0 .nil },
    sharing := [], refs := [wF52EvilAddr], univs := [], binders := [] }

private def wF52AdvTrampConst : WConstant :=
  { info := .defn { kind := .defn, safety := .safe, assertsCode := 0, lvls := 0,
                    typ := .ref 0 .nil, value := .ref 0 .nil },
    sharing := [], refs := [wF52HelperAddr], univs := [], binders := [] }

private def wF52AdvGoodConst : WConstant :=
  { info := .defn { kind := .defn, safety := .safe, assertsCode := 0, lvls := 0,
                    typ := .sort 0, value := .sort 0 },
    sharing := [], refs := [], univs := [.zero], binders := [] }

private def mkF52Payload (recB : DigestWords) (advList : List DigestWords)
    (t0 t1 r0 r1 : DigestWords) : ByteList :=
  let rec appendAddrs : List DigestWords → ByteList → ByteList
    | [], acc => acc
    | a :: rest, acc => prependDigestWords a (appendAddrs rest acc)
  let tail := appendAddrs [t0, t1, r0, r1] .nil
  let withW := ByteList.cons 0 tail
  let withAdv := ByteList.cons advList.length (appendAddrs advList withW)
  prependDigestWords recB withAdv

#guard
  let stF52 : LoadedEnv :=
    recordLoadedConst { addr := wF52R1Addr, c := wF52AdvGoodConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wF52AdvGoodConst, refsExact := true } <|
    recordLoadedConst { addr := wF52R0Addr, c := wF52AdvGoodConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wF52AdvGoodConst, refsExact := true } <|
    recordLoadedConst { addr := wF52T1Addr, c := wF52AdvGoodConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wF52AdvGoodConst, refsExact := true } <|
    recordLoadedConst { addr := wF52T0Addr, c := wF52AdvGoodConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wF52AdvGoodConst, refsExact := true } <|
    recordLoadedConst { addr := wF52AdvGoodAddr, c := wF52AdvGoodConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wF52AdvGoodConst, refsExact := true } <|
    recordLoadedConst { addr := wF52AdvTrampAddr, c := wF52AdvTrampConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wF52AdvTrampConst, refsExact := true } <|
    recordLoadedConst { addr := wF52HelperAddr, c := wF52HelperConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wF52HelperConst, refsExact := true } <|
    recordLoadedConst { addr := wF52EvilAddr, c := wF52EvilConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wF52EvilConst, refsExact := true } <|
    recordLoadedConst { addr := wF52RecAddr, c := wF52RecConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wF52RecConst, refsExact := true } <|
    recordLoadedConst { addr := wF52BlkAddr, c := wF52BlkConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wF52BlkConst, refsExact := true } default
  let asmEvil : AddrNatTrie := addrSetInsert .empty wF52EvilAddr
  let asmRec : AddrNatTrie := addrSetInsert .empty wF52RecAddr
  let mkStore (payload : ByteList) : IxCCAiur.IxVM.Store :=
    { emptyStoreForCtrl with advice := blobTrieInsert .empty wF52BlkAddr payload }
  let goodAdvList := [wF52AdvGoodAddr, wF52T0Addr, wF52T1Addr, wF52R0Addr, wF52R1Addr]
  -- Positive baseline: honest advice with distinct model slots and `asmSet = {evil}`
  let payGood := mkF52Payload wF52RecAddr goodAdvList
    wF52T0Addr wF52T1Addr wF52R0Addr wF52R1Addr
  let okGoodStore := (IxCCAiur.IxVM.loadModelAdviceStore (mkStore payGood) default wF52BlkAddr stF52 asmEvil).ok
  -- Exploit 1: 2-hop non-`asmSet` trampoline (`advTramp → helper ∉ asmSet → evil ∈ asmSet`)
  let payTramp := mkF52Payload wF52RecAddr [wF52AdvTrampAddr, wF52T0Addr, wF52T1Addr, wF52R0Addr, wF52R1Addr]
    wF52T0Addr wF52T1Addr wF52R0Addr wF52R1Addr
  let rejTrampStore := !(IxCCAiur.IxVM.loadModelAdviceStore (mkStore payTramp) default wF52BlkAddr stF52 asmEvil).ok
  -- Exploit 2a: direct `asmSet` smuggling via `pHead.advice` (`evil ∈ asmSet` in `advice`)
  let paySmugAdv := mkF52Payload wF52RecAddr (wF52EvilAddr :: goodAdvList)
    wF52T0Addr wF52T1Addr wF52R0Addr wF52R1Addr
  let rejSmugAdvStore := !(IxCCAiur.IxVM.loadModelAdviceStore (mkStore paySmugAdv) default wF52BlkAddr stF52 asmEvil).ok
  -- Exploit 2b: direct `asmSet` smuggling via `recBlock ∈ asmSet`
  let rejSmugRecStore := !(IxCCAiur.IxVM.loadModelAdviceStore (mkStore payGood) default wF52BlkAddr stF52 asmRec).ok
  -- Positive control 4: pure closed auxiliary advice record colliding by content hash with `asmSet`
  -- (e.g. a modeled inductive's 2-ctor tag enum hashing identically to `Bool ∈ asmSet`) is ACCEPTED
  let asmGood : AddrNatTrie := addrSetInsert .empty wF52AdvGoodAddr
  let okPureCollisionStore := (IxCCAiur.IxVM.loadModelAdviceStore (mkStore payGood) default wF52BlkAddr stF52 asmGood).ok
  -- Negative control 5: duplicate model slot address is REJECTED
  let payDupSlot := mkF52Payload wF52RecAddr goodAdvList
    wF52T0Addr wF52T0Addr wF52R0Addr wF52R1Addr
  let rejDupStore := !(IxCCAiur.IxVM.loadModelAdviceStore (mkStore payDupSlot) default wF52BlkAddr stF52 asmEvil).ok
  -- Negative control 6: model slot outside `pHead.advice` is REJECTED
  let payMissingSlot := mkF52Payload wF52RecAddr [wF52T0Addr, wF52T1Addr, wF52R0Addr]
    wF52T0Addr wF52T1Addr wF52R0Addr wF52R1Addr
  let rejMissingStore := !(IxCCAiur.IxVM.loadModelAdviceStore (mkStore payMissingSlot) default wF52BlkAddr stF52 asmEvil).ok
  -- Direct disjointness helper check
  let okDisj := addrListDisjointFrom asmEvil [wF52RecAddr, wF52AdvGoodAddr] &&
    !addrListDisjointFrom asmEvil [wF52RecAddr, wF52EvilAddr] &&
    !addrListDisjointFrom asmRec [wF52RecAddr, wF52AdvGoodAddr]
  okGoodStore && rejTrampStore && rejSmugAdvStore && rejSmugRecStore &&
  okPureCollisionStore && rejDupStore && rejMissingStore &&
  okDisj

-- 34h (P1-1 & P1-2 / F44 Gap 4 — Negative & positive controls):
-- 1) Forged large-eliminating recursor (`r.lvls = 1` on 0-level 2-ctor `Prop` inductive `MyOr`)
--    is REJECTED by `buildAssumedNativeRecCi`, `buildAssumedStandaloneRecCis`, AND
--    `buildAssumedMutsRecsCis` (singleton `.muts [.recr r]`).
-- 2) Honest small-eliminating recursor (`r.lvls = 0`, `Prop` motive) is ACCEPTED and agrees
--    bit-for-bit (`constantInfoEqFO`) across `buildAssumedNativeRecCi`, standalone `.recr`,
--    and singleton `.muts [.recr r]`.
-- 3) On `def`-aliased `AliasedWrap` (`34b`), a singleton `.muts [.recr r]` routes through
--    `buildAssumedNativeRecCi` (P1-1) and matches the owning leaf `envOwned` verbatim!
private def wMyOrAddr : DigestWords := mkTestAddr 570
private def wMyOrBlock : WConstant :=
  let ind : WInd :=
    { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 0,
      ctors := [
        { isUnsafe := false, lvls := 0, cidx := 0, params := 0, fields := 0,
          listedModes := false, fieldModes := .nil, typ := .recur 0 .nil },
        { isUnsafe := false, lvls := 0, cidx := 1, params := 0, fields := 0,
          listedModes := false, fieldModes := .nil, typ := .recur 0 .nil }
      ] }
  { info := .muts [.indc ind], sharing := [], refs := [], univs := [.zero], binders := [] }

private def wMyOrIPrjAddr : DigestWords :=
  mutMemberProjAddr realBlake3Words wMyOrAddr 0
    (.indc { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 0, ctors := [] })
private def wMyOrIPrjConst : WConstant :=
  { info := .iPrj 0 wMyOrAddr, sharing := [], refs := [], univs := [], binders := [] }
private def wMyOrC0Addr : DigestWords := mutCtorProjAddr realBlake3Words wMyOrAddr 0 0
private def wMyOrC1Addr : DigestWords := mutCtorProjAddr realBlake3Words wMyOrAddr 0 1

private def mkMyOrWRec (large : Bool) : WRec :=
  let motiveTy : WExpr := .all (.ref 0 .nil) (.sort (if large then 1 else 0))
  let recTy : WExpr :=
    .all motiveTy
      (.all (.app (.var 0) (.ref 1 .nil))
        (.all (.app (.var 1) (.ref 2 .nil))
          (.all (.ref 0 .nil) (.app (.var 3) (.var 0)))))
  { k := false, isUnsafe := false, lvls := if large then 1 else 0,
    params := 0, indices := 0, motives := 1, minors := 2, typ := recTy,
    rules := [
      { fields := 0, rhs := .lam motiveTy (.lam (.app (.var 0) (.ref 1 .nil)) (.lam (.app (.var 1) (.ref 2 .nil)) (.var 1))) },
      { fields := 0, rhs := .lam motiveTy (.lam (.app (.var 0) (.ref 1 .nil)) (.lam (.app (.var 1) (.ref 2 .nil)) (.var 0))) }
    ] }

private def wMyOrLargeRecAddr : DigestWords := mkTestAddr 571
private def wMyOrLargeRecConst : WConstant :=
  { info := .recr (mkMyOrWRec true), sharing := [],
    refs := [wMyOrIPrjAddr, wMyOrC0Addr, wMyOrC1Addr], univs := [.zero, .var 0], binders := [] }
private def wMyOrLargeMutsRecAddr : DigestWords := mkTestAddr 572
private def wMyOrLargeMutsRecConst : WConstant :=
  { info := .muts [.recr (mkMyOrWRec true)], sharing := [],
    refs := [wMyOrIPrjAddr, wMyOrC0Addr, wMyOrC1Addr], univs := [.zero, .var 0], binders := [] }
private def wMyOrSmallRecAddr : DigestWords := mkTestAddr 573
private def wMyOrSmallRecConst : WConstant :=
  { info := .recr (mkMyOrWRec false), sharing := [],
    refs := [wMyOrIPrjAddr, wMyOrC0Addr, wMyOrC1Addr], univs := [.zero], binders := [] }
private def wMyOrSmallMutsRecAddr : DigestWords := mkTestAddr 574
private def wMyOrSmallMutsRecConst : WConstant :=
  { info := .muts [.recr (mkMyOrWRec false)], sharing := [],
    refs := [wMyOrIPrjAddr, wMyOrC0Addr, wMyOrC1Addr], univs := [.zero], binders := [] }
private def wAliasedMutsRecAddr : DigestWords := mkTestAddr 575
private def wAliasedMutsRecConst : WConstant :=
  let r := match wAliasedRecConst.info with | .recr r => r | _ => default
  { wAliasedRecConst with info := .muts [.recr r] }

#guard
  let stOr : LoadedEnv :=
    recordLoadedConst { addr := wMyOrIPrjAddr, c := wMyOrIPrjConst, hintTag := 0 } <|
    recordLoadedConst { addr := wMyOrAddr, c := wMyOrBlock, hintTag := 0 } default
  let orMs := match wMyOrBlock.info with | .muts ms => ms | _ => []
  match buildAssumedMutsIndCis default realBlake3Words stOr wMyOrAddr wMyOrBlock orMs Ix.Kernel.KeyTrie.empty with
  | none => false
  | some cisOr =>
    let trieOr := cisOr.foldl (fun t ci => Ix.Kernel.FinalTrie.overlay t ci) Ix.Kernel.KeyTrie.empty
    let tKey := keyOfAddr default wMyOrIPrjAddr
    let cKeys := [keyOfAddr default wMyOrC0Addr, keyOfAddr default wMyOrC1Addr]
    let rLarge := mkMyOrWRec true
    let rSmall := mkMyOrWRec false
    let rKeyL := keyOfAddr default wMyOrLargeRecAddr
    let rKeyS := keyOfAddr default wMyOrSmallRecAddr
    -- P1-2: large elimination on 2-ctor Prop inductive MUST be rejected everywhere
    -- (including forged 2-element `.muts [.recr rLarge, .recr rLarge]` with `motives = 1`)
    let rejNativeLarge := (buildAssumedNativeRecCi trieOr tKey rKeyL 0 0 0 cKeys rLarge).isNone
    let rejStandLarge := (buildAssumedStandaloneRecCis default realBlake3Words stOr wMyOrLargeRecAddr wMyOrLargeRecConst rLarge trieOr).isNone
    let rejMutsLarge := (buildAssumedMutsRecsCis default realBlake3Words stOr wMyOrLargeMutsRecAddr wMyOrLargeMutsRecConst [.recr rLarge] trieOr).isNone
    let rejMuts2Large := (buildAssumedMutsRecsCis default realBlake3Words stOr wMyOrLargeMutsRecAddr wMyOrLargeMutsRecConst [.recr rLarge, .recr rLarge] trieOr).isNone
    -- Small elimination into Prop MUST succeed on all three routes
    let okSmall :=
      match buildAssumedNativeRecCi trieOr tKey rKeyS 0 0 0 cKeys rSmall,
            buildAssumedStandaloneRecCis default realBlake3Words stOr wMyOrSmallRecAddr wMyOrSmallRecConst rSmall trieOr,
            buildAssumedMutsRecsCis default realBlake3Words stOr wMyOrSmallMutsRecAddr wMyOrSmallMutsRecConst [.recr rSmall] trieOr with
      | some [ciN], some [ciS], some [ciM] =>
        Ix.Kernel.constantInfoEqFO ciN ciS &&
        match ciM with
        | .recInfo _ _ _ _ => true
        | _ => false
      | _, _, _ => false
    -- P1-1: singleton `.muts [.recr r]` on `def`-aliased `AliasedWrap` routes through `buildAssumedNativeRecCi`
    let okAliasedMutsRec :=
      let stAl := recordLoadedConst { addr := wAliasedMutsRecAddr, c := wAliasedMutsRecConst, hintTag := 0 } <|
        recordLoadedConst { addr := wAliasedIPrjAddr, c := wAliasedIPrjConst, hintTag := 0 } <|
        recordLoadedConst { addr := wAliasedIndAddr, c := wAliasedIndBlock, hintTag := 0 } <|
        recordLoadedConst { addr := wMySortAddr, c := wMySortConst, hintTag := 1 } default
      match wSingletonToDeclPreWith default .empty wMySortAddr wMySortConst (.regular 0) .empty with
      | none => false
      | some (dSort, _) =>
        match runCertifiedKernelTrie false [] [dSort] with
        | none => false
        | some (_, envSort) =>
          match envSort.find? (keyOfAddr default wMySortAddr) with
          | none => false
          | some ciSort =>
            let t0 := Ix.Kernel.FinalTrie.overlay Ix.Kernel.KeyTrie.empty ciSort
            let indMs := match wAliasedIndBlock.info with | .muts ms => ms | _ => []
            match buildAssumedMutsIndCis default realBlake3Words stAl wAliasedIndAddr wAliasedIndBlock indMs t0 with
            | none => false
            | some cisInd =>
              let t1 := cisInd.foldl (fun t ci => Ix.Kernel.FinalTrie.overlay t ci) t0
              let rAl := match wAliasedRecConst.info with | .recr r => r | _ => default
              let mutsRKey := keyOfAddr default (mutMemberProjAddr realBlake3Words wAliasedMutsRecAddr 0 (.recr rAl))
              let tAlKey := keyOfAddr default wAliasedIPrjAddr
              let cAlKey := keyOfAddr default (mutCtorProjAddr realBlake3Words wAliasedIndAddr 0 0)
              match buildAssumedMutsRecsCis default realBlake3Words stAl wAliasedMutsRecAddr wAliasedMutsRecConst [.recr rAl] t1,
                    buildAssumedNativeRecCi t1 tAlKey mutsRKey 0 0 0 [cAlKey] rAl with
              | some [ciM], some [ciN] => Ix.Kernel.constantInfoEqFO ciM ciN
              | _, _ => false
    rejNativeLarge && rejStandLarge && rejMutsLarge && rejMuts2Large && okSmall && okAliasedMutsRec

-- 34i (Positive & negative controls — separate pure-recursor `.rPrj` on modeled `iblock`):
-- 1) Modeled 2-inductive `iblock` with `hasRecr = false` paired with a separate pure-recursor
--    `.muts [.recr r]` block (`rBlk != iblock`) is ACCEPTED by `verifyOneModelWitnessStore`
--    (both `includeContainerRec = false` and `true`).
-- 2) A separate pure-recursor `.rPrj` targeting `wF51BlkAddr` (`hasRecr = true`) is still REJECTED,
--    preserving F51 alongside `34e`'s inline `.rPrj` rejection.
private def wModSepIBlkAddr : DigestWords := mkTestAddr 580
private def wModSepIPrjAddr : DigestWords := mkTestAddr 581
private def wModSepRBlkAddr : DigestWords := mkTestAddr 582
private def wModSepRPrjAddr : DigestWords := mkTestAddr 583
private def wModSepParentAddr : DigestWords := mkTestAddr 584
private def wModSepBadIPrjAddr : DigestWords := mkTestAddr 585
private def wModSepBadRBlkAddr : DigestWords := mkTestAddr 586
private def wModSepBadRPrjAddr : DigestWords := mkTestAddr 587

private def wModSepIBlkConst : WConstant :=
  let indA : WInd := { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 0, ctors := [] }
  let indB : WInd := { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 0, ctors := [] }
  { info := .muts [.indc indA, .indc indB], sharing := [], refs := [], univs := [.zero], binders := [] }
private def wModSepIPrjConst : WConstant :=
  { info := .iPrj 0 wModSepIBlkAddr, sharing := [], refs := [], univs := [], binders := [] }
private def wModSepRecInfo : WRec :=
  let motiveTy : WExpr := .all (.ref 0 .nil) (.sort 0)
  { k := false, isUnsafe := false, lvls := 1, params := 0, indices := 0,
    motives := 1, minors := 0,
    typ := .all motiveTy (.all (.ref 0 .nil) (.app (.var 1) (.var 0))),
    rules := [] }
private def wModSepRBlkConst : WConstant :=
  { info := .muts [.recr wModSepRecInfo], sharing := [], refs := [wModSepIPrjAddr],
    univs := [.zero], binders := [] }
private def wModSepRPrjConst : WConstant :=
  { info := .rPrj 0 wModSepRBlkAddr, sharing := [], refs := [], univs := [], binders := [] }
private def wModSepParentConst : WConstant :=
  { info := .muts [.indc { isUnsafe := false, lvls := 0, params := 0, indices := 0,
                           typ := .all (.ref 0 .nil) (.sort 0), ctors := [] }],
    sharing := [], refs := [wModSepIBlkAddr], univs := [.zero], binders := [] }
private def wModSepBadParentAddr : DigestWords := mkTestAddr 588
private def wModSepBadParentConst : WConstant :=
  { info := .muts [.indc { isUnsafe := false, lvls := 0, params := 0, indices := 0,
                           typ := .all (.ref 0 .nil) (.sort 0), ctors := [] }],
    sharing := [], refs := [wF51BlkAddr], univs := [.zero], binders := [] }
private def wModSepBadIPrjConst : WConstant :=
  { info := .iPrj 0 wF51BlkAddr, sharing := [], refs := [], univs := [], binders := [] }
private def wModSepBadRBlkConst : WConstant :=
  { info := .muts [.recr wModSepRecInfo], sharing := [], refs := [wModSepBadIPrjAddr],
    univs := [.zero], binders := [] }
private def wModSepBadRPrjConst : WConstant :=
  { info := .rPrj 0 wModSepBadRBlkAddr, sharing := [], refs := [], univs := [], binders := [] }

#guard
  let stSep : LoadedEnv :=
    recordLoadedConst { addr := wModSepBadRPrjAddr, c := wModSepBadRPrjConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wModSepBadRPrjConst, refsExact := true } <|
    recordLoadedConst { addr := wModSepBadRBlkAddr, c := wModSepBadRBlkConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wModSepBadRBlkConst, refsExact := true } <|
    recordLoadedConst { addr := wModSepBadIPrjAddr, c := wModSepBadIPrjConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wModSepBadIPrjConst, refsExact := true } <|
    recordLoadedConst { addr := wModSepBadParentAddr, c := wModSepBadParentConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wModSepBadParentConst, refsExact := true } <|
    recordLoadedConst { addr := wF51BlkAddr, c := wF51BlkConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wF51BlkConst, refsExact := true } <|
    recordLoadedConst { addr := wModSepParentAddr, c := wModSepParentConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wModSepParentConst, refsExact := true } <|
    recordLoadedConst { addr := wModSepRPrjAddr, c := wModSepRPrjConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wModSepRPrjConst, refsExact := true } <|
    recordLoadedConst { addr := wModSepRBlkAddr, c := wModSepRBlkConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wModSepRBlkConst, refsExact := true } <|
    recordLoadedConst { addr := wModSepIPrjAddr, c := wModSepIPrjConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wModSepIPrjConst, refsExact := true } <|
    recordLoadedConst { addr := wModSepIBlkAddr, c := wModSepIBlkConst, hintTag := 0,
                        usedRefs := usedRefIdxsOfWConst wModSepIBlkConst, refsExact := true } default
  let okStoreNoInc :=
    match IxCCAiur.IxVM.verifyOneModelWitnessStore emptyStoreForCtrl default wModSepParentAddr .empty stSep.consts
            (.containerRec wModSepRPrjAddr [1]) false with
    | some (asmOut, _) =>
      addrSetContains asmOut wModSepIBlkAddr && !addrSetContains asmOut wModSepRPrjAddr
    | none => false
  let okStoreInc :=
    match IxCCAiur.IxVM.verifyOneModelWitnessStore emptyStoreForCtrl default wModSepParentAddr .empty stSep.consts
            (.containerRec wModSepRPrjAddr [1]) true with
    | some (asmOut, _) =>
      addrSetContains asmOut wModSepIBlkAddr &&
      addrSetContains asmOut wModSepRPrjAddr &&
      addrSetContains asmOut wModSepRBlkAddr
    | none => false
  let rejHasRecrStore :=
    (IxCCAiur.IxVM.verifyOneModelWitnessStore emptyStoreForCtrl default wModSepBadParentAddr .empty stSep.consts
      (.containerRec wModSepBadRPrjAddr [1]) true).isNone
  let rejInlineF51Store :=
    (IxCCAiur.IxVM.verifyOneModelWitnessStore emptyStoreForCtrl default wModSepBadParentAddr .empty
      (recordLoadedConst { addr := wF51RecPrjAddr, c := wF51RPrjConst, hintTag := 0,
                           usedRefs := usedRefIdxsOfWConst wF51RPrjConst, refsExact := true } stSep).consts
      (.containerRec wF51RecPrjAddr [1]) true).isNone
  okStoreNoInc && okStoreInc && rejHasRecrStore && rejInlineF51Store

-- 34j (Positive & negative controls — assumed projection defn promotes assumed modeled structure):
-- 1) Assumed `.defn`, assumed `.dPrj`, and assumed non-inductive `.muts` projection definitions
--    targeting an assumed modeled 1-ctor zero-index structure block promote that block in both
--    `findAssumedModeledMajorsStore`.
-- 2) An assumed standalone `.recr` targeting the same assumed modeled block is NOT promoted.
private def wModProjBlkAddr : DigestWords := mkTestAddr 590
private def wModProjIPrjAddr : DigestWords := mkTestAddr 591
private def wModProjDefAddr : DigestWords := mkTestAddr 592
private def wModProjMutsAddr : DigestWords := mkTestAddr 593
private def wModProjDPrjAddr : DigestWords := mkTestAddr 594
private def wModProjRecAddr : DigestWords := mkTestAddr 595

private def wModProjBlkConst : WConstant :=
  let ctor0 : WCtor :=
    { isUnsafe := false, lvls := 0, cidx := 0, params := 0, fields := 1,
      listedModes := false, fieldModes := .nil, typ := .all (.sort 0) (.recur 0 .nil) }
  let indStruct : WInd :=
    { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 1, ctors := [ctor0] }
  let indSib : WInd :=
    { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 0, ctors := [] }
  { info := .muts [.indc indStruct, .indc indSib], sharing := [], refs := [],
    univs := [.zero, .succ .zero], binders := [] }
private def wModProjIPrjConst : WConstant :=
  { info := .iPrj 0 wModProjBlkAddr, sharing := [], refs := [], univs := [], binders := [] }
private def wModProjWDef : WDef :=
  { kind := .defn, safety := .safe, assertsCode := 0, lvls := 0,
    typ := .all (.ref 0 .nil) (.sort 0),
    value := .lam (.ref 0 .nil) (.prj 0 (.prjTail 0 (.var 0))) }
private def wModProjDefConst : WConstant :=
  { info := .defn wModProjWDef, sharing := [], refs := [wModProjIPrjAddr],
    univs := [.zero], binders := [] }
private def wModProjMutsConst : WConstant :=
  { info := .muts [.defn wModProjWDef], sharing := [], refs := [wModProjIPrjAddr],
    univs := [.zero], binders := [] }
private def wModProjDPrjConst : WConstant :=
  { info := .dPrj 0 wModProjMutsAddr, sharing := [], refs := [], univs := [], binders := [] }
private def wModProjRecConst : WConstant :=
  { info := .recr wModSepRecInfo, sharing := [], refs := [wModProjIPrjAddr],
    univs := [.zero], binders := [] }

#guard
  let stProj0 : LoadedEnv :=
    recordLoadedConst { addr := wModProjRecAddr, c := wModProjRecConst, hintTag := 0 } <|
    recordLoadedConst { addr := wModProjDPrjAddr, c := wModProjDPrjConst, hintTag := 0 } <|
    recordLoadedConst { addr := wModProjMutsAddr, c := wModProjMutsConst, hintTag := 0 } <|
    recordLoadedConst { addr := wModProjDefAddr, c := wModProjDefConst, hintTag := 0 } <|
    recordLoadedConst { addr := wModProjIPrjAddr, c := wModProjIPrjConst, hintTag := 0 } <|
    recordLoadedConst { addr := wModProjBlkAddr, c := wModProjBlkConst, hintTag := 0 } default
  let asmAll : AddrNatTrie :=
    addrSetInsert (addrSetInsert (addrSetInsert (addrSetInsert (addrSetInsert (addrSetInsert .empty
      wModProjBlkAddr) wModProjIPrjAddr) wModProjDefAddr) wModProjMutsAddr) wModProjDPrjAddr) wModProjRecAddr
  let stProj : LoadedEnv := { stProj0 with assumedSet := asmAll }
  let checkPromoted := fun (res : Option (AddrNatTrie × List DigestWords × Bool)) =>
    match res with
    | some (acc, [blk], true) => digestWordsEq blk wModProjBlkAddr && addrSetContains acc wModProjBlkAddr
    | _ => false
  let checkNoPromo := fun (res : Option (AddrNatTrie × List DigestWords × Bool)) =>
    match res with
    | some (_, [], false) => true
    | _ => false
  let okDefStore := checkPromoted (IxCCAiur.IxVM.findAssumedModeledMajorsStore emptyStoreForCtrl default stProj [wModProjDefAddr] .empty [] false)
  let okDPrjStore := checkPromoted (IxCCAiur.IxVM.findAssumedModeledMajorsStore emptyStoreForCtrl default stProj [wModProjDPrjAddr] .empty [] false)
  let okMutsStore := checkPromoted (IxCCAiur.IxVM.findAssumedModeledMajorsStore emptyStoreForCtrl default stProj [wModProjMutsAddr] .empty [] false)
  let okRecNotPromoStore := checkNoPromo (IxCCAiur.IxVM.findAssumedModeledMajorsStore emptyStoreForCtrl default stProj [wModProjRecAddr] .empty [] false)
  okDefStore && okDPrjStore && okMutsStore && okRecNotPromoStore

-- Negative control: channel-7 `modelKeys` universe-parameter collapse & native-route bypass
-- 1) `wSingletonToDeclPreWith` rejects `remapLarge = true` when `d.lvls ≠ indLvls + 1`,
--    and rejects `.axio` / `.opaq` / `.quot` entries in `modelKeys`.
#guard
  let a2 := mkTestAddr 701
  let c2 : WConstant :=
    { info := .defn { kind := .defn, safety := .safe, assertsCode := 0, lvls := 2,
                      typ := .sort 0, value := .sort 0 },
      sharing := [], refs := [], univs := [.zero, .var 0, .var 1], binders := [] }
  let mkBadLarge := addrModelInsert .empty a2
    { key := Ix.Kernel.auxKey (keyOfAddr default (mkTestAddr 702)) .model, remapLarge := true, indLvls := 0 }
  let mkGoodLarge := addrModelInsert .empty a2
    { key := Ix.Kernel.auxKey (keyOfAddr default (mkTestAddr 702)) .model, remapLarge := true, indLvls := 1 }
  let cAx : WConstant :=
    { info := .axio { isUnsafe := false, lvls := 0, typ := .sort 0 },
      sharing := [], refs := [], univs := [.zero], binders := [] }
  let cOpaq : WConstant :=
    { info := .defn { kind := .opaq, safety := .safe, assertsCode := 0, lvls := 0,
                      typ := .sort 0, value := .sort 0 },
      sharing := [], refs := [], univs := [.zero], binders := [] }
  let cQuot : WConstant :=
    { info := .quot { kind := .type, lvls := 0, typ := .sort 0 },
      sharing := [], refs := [], univs := [.zero], binders := [] }
  let mkPlain := addrModelInsert .empty a2
    { key := Ix.Kernel.auxKey (keyOfAddr default (mkTestAddr 702)) .model, remapLarge := false, indLvls := 0 }
  (wSingletonToDeclPreWith default mkBadLarge a2 c2 .opaque .empty).isNone &&
  (wSingletonToDeclPreWith default mkGoodLarge a2 c2 .opaque .empty).isSome &&
  (wSingletonToDeclPreWith default mkPlain a2 cAx .opaque .empty).isNone &&
  (wSingletonToDeclPreWith default mkPlain a2 cOpaq .opaque .empty).isNone &&
  (wSingletonToDeclPreWith default mkPlain a2 cQuot .opaque .empty).isNone

-- 2) End-to-end `IxCCAiur.IxVM.verify` rejects a false theorem `S : D.{0,1}` even when supplied
--    channel-7 advice targeting a beta-redex nested inductive `B` (`((fun _ => T) (Box T)) → T`)
--    with `recModels = [D]` (both with unloaded dummy slots and with `D` in `pHead.advice`).
private def c1EqBlk : Ixon.Constant :=
  let eqTyp : Ixon.Expr :=
    .leanAll (.sort 1) (.leanAll (.var 0) (.leanAll (.var 1) (.sort 0)))
  let reflTyp : Ixon.Expr :=
    .leanAll (.sort 1) (.leanAll (.var 0)
      (.app (.app (.app (.recur 0 #[1]) (.var 1)) (.var 0)) (.var 0)))
  ⟨.muts #[.indc ⟨false, 1, 2, 1, eqTyp, #[⟨false, 1, 0, 2, 0, .inherited, reflTyp⟩]⟩],
    #[], #[], #[.zero, .var 0], #[]⟩
private def c1EqIPrj : Ixon.Constant := ⟨.iPrj ⟨0, realConstAddr c1EqBlk⟩, #[], #[], #[], #[]⟩
private def c1DefD : Ixon.Constant :=
  let eqU : Ixon.Expr := .ref 0 #[1]
  let eqV : Ixon.Expr := .ref 0 #[2]
  let piU : Ixon.Expr :=
    .leanAll (.sort 1) (.leanAll (.var 0) (.leanAll (.var 1)
      (.app (.app (.app eqU (.var 2)) (.var 1)) (.var 0))))
  let piV : Ixon.Expr :=
    .leanAll (.sort 2) (.leanAll (.var 0) (.leanAll (.var 1)
      (.app (.app (.app eqV (.var 2)) (.var 1)) (.var 0))))
  ⟨.defn ⟨.defn, .safe, {}, 2, .sort 0, .leanAll piU piV⟩,
    #[], #[realConstAddr c1EqIPrj], #[.zero, .var 0, .var 1], #[]⟩
private def c1BetaBlk : Ixon.Constant :=
  let betaArg : Ixon.Expr :=
    .app (.leanLam (.sort 1) (.recur 0 #[])) (.app (.ref 0 #[0]) (.recur 0 #[]))
  let mkTyp : Ixon.Expr := .leanAll betaArg (.recur 0 #[])
  ⟨.muts #[.indc ⟨false, 0, 0, 0, .sort 1, #[⟨false, 0, 0, 0, 1, .inherited, mkTyp⟩]⟩],
    #[], #[realConstAddr boxIPrj], #[.zero, .succ .zero], #[]⟩
private def c1BetaIPrj : Ixon.Constant := ⟨.iPrj ⟨0, realConstAddr c1BetaBlk⟩, #[], #[], #[], #[]⟩
private def c1BetaCPrj : Ixon.Constant := ⟨.cPrj ⟨0, 0, realConstAddr c1BetaBlk⟩, #[], #[], #[], #[]⟩
private def c1BetaRec : Ixon.Constant :=
  let tRef : Ixon.Expr := .ref 0 #[]
  let mkRef : Ixon.Expr := .ref 1 #[]
  let motTy : Ixon.Expr := .leanAll tRef (.sort 0)
  let minTy : Ixon.Expr :=
    .leanAll tRef (.leanAll (.app (.var 1) (.var 0)) (.app (.var 2) (.app mkRef (.var 1))))
  let recTyp : Ixon.Expr :=
    .leanAll motTy (.leanAll minTy (.leanAll tRef (.app (.var 2) (.var 0))))
  let rhs : Ixon.Expr :=
    .leanLam motTy (.leanLam minTy (.leanLam tRef
      (.app (.app (.var 1) (.var 0))
        (.app (.app (.app (.recur 0 #[0]) (.var 2)) (.var 1)) (.var 0)))))
  ⟨.recr ⟨false, false, 1, 0, 0, 1, 1, recTyp, #[⟨1, rhs⟩]⟩,
    #[], #[realConstAddr c1BetaIPrj, realConstAddr c1BetaCPrj], #[.var 0], #[]⟩
private def c1FalseS : Ixon.Constant :=
  let pi0 : Ixon.Expr :=
    .leanAll (.sort 0) (.leanAll (.var 0) (.leanAll (.var 1)
      (.app (.app (.app (.ref 2 #[0]) (.var 2)) (.var 1)) (.var 0))))
  let d01 : Ixon.Expr := .ref 1 #[0, 1]
  let val : Ixon.Expr := .app (.leanLam (.sort 1) (.leanLam pi0 (.var 0))) (.ref 0 #[])
  ⟨.defn ⟨.thm, .safe, {}, 0, d01, val⟩,
    #[], #[realConstAddr c1BetaIPrj, realConstAddr c1DefD, realConstAddr c1EqIPrj],
    #[.zero, .succ .zero], #[]⟩

#guard
  let sEqBlk := sealConst c1EqBlk
  let sEqIPrj := sealConst c1EqIPrj
  let sD := sealConst c1DefD
  let sBBlk := sealConst c1BetaBlk
  let sBIPrj := sealConst c1BetaIPrj
  let sBCPrj := sealConst c1BetaCPrj
  let sR := sealConst c1BetaRec
  let sS := sealConst c1FalseS
  let mkWord (kv : ByteList × ByteList) := (digestWordsOfByteList kv.1, kv.2)
  let mkChk (target : ByteList) : ByteList :=
    byteListAppend (byteListOfNatList [228, 4, 4])
      (byteListAppend (prependDigestWords specDigestWords (byteListAppend emptyRoleAddr (.cons 0 .nil)))
        (byteListAppend target (.cons 0 .nil)))
  let consts := [mkWord sealedBoxBlk, mkWord sealedBoxProj, mkWord sEqBlk, mkWord sEqIPrj,
    mkWord sD, mkWord sBBlk, mkWord sBIPrj, mkWord sBCPrj, mkWord sR, mkWord sS]
  let roles := [mkWord (emptyRoleAddr, emptyRoleBytes)]
  let runV (p : IxCCAiur.IxVM.VerifyParams) : Nat :=
    let d := IxCCAiur.IxVM.blake3PureWords p.claim
    IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7
  -- Attack A: unloaded dummy type/ctor/iota slots + `recModels = [D]`
  let payA :=
    prependDigestWords (digestWordsOfByteList sR.1) <|
    ByteList.cons 0 <| ByteList.cons 0 <|
    prependDigestWords (mkTestAddr 711) <|
    prependDigestWords (mkTestAddr 712) <|
    prependDigestWords (digestWordsOfByteList sD.1) <|
    prependDigestWords (mkTestAddr 713) .nil
  -- Attack B: smuggle `D` and non-defn `sEqIPrj`/`sBIPrj`/`sBCPrj` into `pHead.advice`
  let payB :=
    prependDigestWords (digestWordsOfByteList sR.1) <|
    ByteList.cons 4 <|
    prependDigestWords (digestWordsOfByteList sEqIPrj.1) <|
    prependDigestWords (digestWordsOfByteList sBIPrj.1) <|
    prependDigestWords (digestWordsOfByteList sD.1) <|
    prependDigestWords (digestWordsOfByteList sBCPrj.1) <|
    ByteList.cons 0 <|
    prependDigestWords (digestWordsOfByteList sEqIPrj.1) <|
    prependDigestWords (digestWordsOfByteList sBIPrj.1) <|
    prependDigestWords (digestWordsOfByteList sD.1) <|
    prependDigestWords (digestWordsOfByteList sBCPrj.1) .nil
  let blkW := digestWordsOfByteList sBBlk.1
  let claimS := mkChk sS.1
  runV { claim := claimS, roles, consts } == 0 &&
  runV { claim := claimS, roles, consts, advice := [(blkW, payA)] } == 0 &&
  runV { claim := claimS, roles, consts, advice := [(blkW, payB)] } == 0 &&
  runV { claim := mkChk sD.1, roles, consts } == 1

-- Finding 39 store-loader controls: a nested 1-inductive block `B_FAKE` whose constructor mentions
-- `listAddr` MUST fail closed in `preloadBlockRefsStore` and `blockIsModeledWithPreloadStore`
-- when `listAddr` is absent from both `st.consts` and the store.
#guard
  let listAddr : DigestWords := { w0 := 302, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let bFakeAddr : DigestWords := { w0 := 303, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let boolAddr : DigestWords := { w0 := 304, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let fakeCtorTyp : WExpr :=
    .letE 0 (.letTail (.sort 1) (.letTail (.app (.ref 0 (.cons 0 .nil)) (.recur 0 .nil)) (.recur 0 .nil)))
  let fakeCtor : WCtor :=
    { isUnsafe := false, lvls := 0, cidx := 0, params := 0, fields := 0,
      listedModes := false, fieldModes := .nil, typ := fakeCtorTyp }
  let fakeInd : WInd :=
    { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 1, ctors := [fakeCtor] }
  let fakeRec : WRec :=
    { k := false, isUnsafe := false, lvls := 0, params := 0, indices := 0, motives := 0, minors := 0,
      typ := .all (.recur 0 .nil) (.ref 1 .nil), rules := [{ fields := 0, rhs := .ref 1 .nil }] }
  let bFakeMs : List WMutConst := [.indc fakeInd, .recr fakeRec]
  let bFakeC : WConstant :=
    { info := .muts bFakeMs, sharing := [], refs := [listAddr, boolAddr], univs := [.zero, .succ .zero], binders := [] }
  let fakeIPrjAddr := mutMemberProjAddr realBlake3Words bFakeAddr 0 (.indc fakeInd)
  let mkProjWC (info : WConstInfo) : WConstant :=
    { info, sharing := [], refs := [], univs := [], binders := [] }
  let stMissing : LoadedEnv :=
    recordLoadedConst { addr := bFakeAddr, c := bFakeC, hintTag := 0 }
      (recordLoadedConst { addr := fakeIPrjAddr, c := mkProjWC (.iPrj 0 bFakeAddr), hintTag := 0 }
        default)
  collectNestedContainerRefs realBlake3Words bFakeAddr bFakeC bFakeMs == some [listAddr] &&
  (IxCCAiur.IxVM.preloadBlockRefsStore default stMissing [listAddr]).isNone &&
  (IxCCAiur.IxVM.blockIsModeledWithPreloadStore default stMissing bFakeAddr).isNone

/-! ## Suite 35: Modeled-Route Soundness Controls (Self-Ref Rules, Large `Sort u` 1-Ctor, Swapped `projModels`) -/

-- 35a: Canonical modeled recursor-rule grammar (`modeledRuleCanonicalSlot?`,
-- `modeledRulesCanonicalLoop`, `modeledRecInfosCanonicalLoop`, `convertModelRecBlock`):
-- accepts canonical mutual + reflexive-indexed rules; rejects self-referential rules (`MColor`),
-- beta-redex wrappers, non-subterm closed-major IHs, motive heads, and duplicate minor slots.
#guard
  let wrapLams : Nat → Ix.Kernel.Expr .anon → Ix.Kernel.Expr .anon :=
    let rec go : Nat → Ix.Kernel.Expr .anon → Ix.Kernel.Expr .anon
      | 0, b => b
      | n + 1, b => .lam (.sort .zero) (go n b) .leanNever
    go
  let rKey1 := keyOfAddr default (mkTestAddr 800)
  let rKey2 := keyOfAddr default (mkTestAddr 801)
  let cKeyR := keyOfAddr default (mkTestAddr 802)
  let cKeyB := keyOfAddr default (mkTestAddr 803)
  let cKeyO := keyOfAddr default (mkTestAddr 804)
  let recKeys := [rKey1, rKey2]
  let rlvls : List Ix.Kernel.Level := [.param 0]
  let goodR : Ix.Kernel.RecRule .anon :=
    { ctor := cKeyR, nfields := 0, ctorParams := 0, fire := .inert, rhs := wrapLams 5 (.bvar 2) }
  let goodB : Ix.Kernel.RecRule .anon :=
    { ctor := cKeyB, nfields := 0, ctorParams := 0, fire := .inert, rhs := wrapLams 5 (.bvar 1) }
  let goodO : Ix.Kernel.RecRule .anon :=
    { ctor := cKeyO, nfields := 1, ctorParams := 0, fire := .inert,
      rhs := wrapLams 6 (Ix.Kernel.Expr.mkAppN (.bvar 1)
        [.bvar 0, Ix.Kernel.Expr.mkAppN (.const rKey1 rlvls)
          [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]]) }
  let selfRefR : Ix.Kernel.RecRule .anon :=
    { ctor := cKeyR, nfields := 0, ctorParams := 0, fire := .inert,
      rhs := wrapLams 5 (Ix.Kernel.Expr.mkAppN (.const rKey1 rlvls)
        [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0, .const cKeyR []]) }
  let redexR : Ix.Kernel.RecRule .anon :=
    { ctor := cKeyR, nfields := 0, ctorParams := 0, fire := .inert,
      rhs := wrapLams 5 (.app (.lam (.sort .zero) (.bvar 0) .leanNever)
        (Ix.Kernel.Expr.mkAppN (.const rKey1 rlvls)
          [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0, .const cKeyR []])) }
  let badIhO : Ix.Kernel.RecRule .anon :=
    { ctor := cKeyO, nfields := 1, ctorParams := 0, fire := .inert,
      rhs := wrapLams 6 (Ix.Kernel.Expr.mkAppN (.bvar 1)
        [.bvar 0, Ix.Kernel.Expr.mkAppN (.const rKey1 rlvls)
          [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1, .const cKeyR []]]) }
  let badMotiveHead : Ix.Kernel.RecRule .anon :=
    { ctor := cKeyR, nfields := 0, ctorParams := 0, fire := .inert, rhs := wrapLams 5 (.bvar 3) }
  -- Reflexive indexed IH (`Acc`-shaped: `λ α r m h x f, h x f (λ y hlt, R α r m h y (f y hlt))`)
  let rlvls2 : List Ix.Kernel.Level := [.param 1, .param 0]
  let accIh : Ix.Kernel.Expr .anon :=
    .lam (.sort .zero) (.lam (.sort .zero)
      (Ix.Kernel.Expr.mkAppN (.const rKey1 rlvls2)
        [.bvar 7, .bvar 6, .bvar 5, .bvar 4, .bvar 1,
         Ix.Kernel.Expr.mkAppN (.bvar 2) [.bvar 1, .bvar 0]]) .leanNever) .leanNever
  let accRule : Ix.Kernel.RecRule .anon :=
    { ctor := cKeyO, nfields := 2, ctorParams := 2, fire := .inert,
      rhs := wrapLams 6 (Ix.Kernel.Expr.mkAppN (.bvar 2) [.bvar 1, .bvar 0, accIh]) }
  let ciRec1Good : Ix.Kernel.ConstantInfo .anon :=
    .recInfo ⟨rKey1, [0], .sort .zero⟩ 5 5 [goodR, goodB]
  let ciRec2Good : Ix.Kernel.ConstantInfo .anon :=
    .recInfo ⟨rKey2, [0], .sort .zero⟩ 5 5 [goodO]
  let ciRec1SelfRef : Ix.Kernel.ConstantInfo .anon :=
    .recInfo ⟨rKey1, [0], .sort .zero⟩ 5 5 [selfRefR, goodB]
  -- Wire-level `convertModelRecBlock` check on forged self-ref vs canonical mutual `WRec`
  -- (with loaded major `.iPrj` and `.muts` block per `W1 S1` strict major resolution).
  let recBlkAddr := mkTestAddr 810
  let ctorRAddr := mkTestAddr 811
  let majBlkAddr := mkTestAddr 812
  let majIPrj0Addr := mkTestAddr 813
  let majIPrj1Addr := mkTestAddr 814
  let wrapWLams : Nat → WExpr → WExpr :=
    let rec goW : Nat → WExpr → WExpr
      | 0, b => b
      | n + 1, b => .lam (.sort 0) (goW n b)
    goW
  let wrapWAlls : Nat → WExpr → WExpr :=
    let rec goAll : Nat → WExpr → WExpr
      | 0, b => b
      | n + 1, b => .all (.sort 0) (goAll n b)
    goAll
  let mkAppW : WExpr → List WExpr → WExpr :=
    let rec goA : WExpr → List WExpr → WExpr
      | f, [] => f
      | f, a :: rest => goA (.app f a) rest
    goA
  let mkMajorWInd (c0 c1 : Nat) : WInd :=
    { isUnsafe := false,
      lvls := 0, params := 0, indices := 0, typ := .sort 0,
      ctors := [
        { isUnsafe := false, lvls := 0, cidx := c0, params := 0, fields := 0,
          listedModes := false, fieldModes := .nil, typ := .sort 0 },
        { isUnsafe := false, lvls := 0, cidx := c1, params := 0, fields := 0,
          listedModes := false, fieldModes := .nil, typ := .sort 0 } ] }
  let majBlkConst : WConstant :=
    { info := .muts [.indc (mkMajorWInd 0 1), .indc (mkMajorWInd 0 1)],
      sharing := [], refs := [], univs := [.zero], binders := [] }
  let majIPrj0Const : WConstant :=
    { info := .iPrj 0 majBlkAddr, sharing := [], refs := [], univs := [], binders := [] }
  let majIPrj1Const : WConstant :=
    { info := .iPrj 1 majBlkAddr, sharing := [], refs := [], univs := [], binders := [] }
  let stMajBase : LoadedEnv :=
    recordLoadedConst { addr := majIPrj1Addr, c := majIPrj1Const, hintTag := 0 } <|
    recordLoadedConst { addr := majIPrj0Addr, c := majIPrj0Const, hintTag := 0 } <|
    recordLoadedConst { addr := majBlkAddr, c := majBlkConst, hintTag := 0 } default
  let wRecSelfRef : WRec :=
    { k := false, isUnsafe := false, lvls := 1, params := 0, indices := 0, motives := 2, minors := 4,
      typ := wrapWAlls 6 (.all (.ref 1 .nil) (.sort 0)),
      rules := [
        { fields := 0,
          rhs := wrapWLams 6 (mkAppW (.recur 0 (.cons 0 .nil))
            [.var 5, .var 4, .var 3, .var 2, .var 1, .var 0, .ref 0 .nil]) },
        { fields := 0, rhs := wrapWLams 6 (.var 2) } ] }
  let wRecGood1 : WRec :=
    { wRecSelfRef with
      rules := [{ fields := 0, rhs := wrapWLams 6 (.var 3) },
                { fields := 0, rhs := wrapWLams 6 (.var 2) }] }
  let wRecGood2 : WRec :=
    { k := false, isUnsafe := false, lvls := 1, params := 0, indices := 0, motives := 2, minors := 4,
      typ := wrapWAlls 6 (.all (.ref 2 .nil) (.sort 0)),
      rules := [
        { fields := 1,
          rhs := wrapWLams 7 (mkAppW (.var 2)
            [.var 0, mkAppW (.recur 0 (.cons 0 .nil))
              [.var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0]]) },
        { fields := 0, rhs := wrapWLams 6 (.var 0) } ] }
  let mkRecConst (r1 r2 : WRec) : WConstant :=
    { info := .muts [.recr r1, .recr r2], sharing := [],
      refs := [ctorRAddr, majIPrj0Addr, majIPrj1Addr], univs := [.var 0], binders := [] }
  let stSelfRef : LoadedEnv :=
    recordLoadedConst { addr := recBlkAddr, c := mkRecConst wRecSelfRef wRecGood2, hintTag := 0 } stMajBase
  let stGood : LoadedEnv :=
    recordLoadedConst { addr := recBlkAddr, c := mkRecConst wRecGood1 wRecGood2, hintTag := 0 } stMajBase
  modeledRuleCanonicalSlot? recKeys rlvls 5 3 goodR == some 0 &&
  modeledRuleCanonicalSlot? recKeys rlvls 5 3 goodB == some 1 &&
  modeledRuleCanonicalSlot? recKeys rlvls 5 3 goodO == some 2 &&
  modeledRuleCanonicalSlot? [rKey1] rlvls2 4 1 accRule == some 0 &&
  (modeledRuleCanonicalSlot? recKeys rlvls 5 3 selfRefR).isNone &&
  (modeledRuleCanonicalSlot? recKeys rlvls 5 3 redexR).isNone &&
  (modeledRuleCanonicalSlot? recKeys rlvls 5 3 badIhO).isNone &&
  (modeledRuleCanonicalSlot? recKeys rlvls 5 3 badMotiveHead).isNone &&
  (modeledRulesCanonicalLoop recKeys rlvls 5 3 [] [goodR, goodR]).isNone &&
  modeledRecInfosCanonicalLoop recKeys 0 2 none [] [ciRec1Good, ciRec2Good] &&
  !modeledRecInfosCanonicalLoop recKeys 0 2 none [] [ciRec1SelfRef, ciRec2Good] &&
  (convertModelRecBlock default realBlake3Words stSelfRef recBlkAddr 0).isNone &&
  (convertModelRecBlock default realBlake3Words stGood recBlkAddr 0).isSome

-- 35b: Large elimination on polymorphic possibly-`Prop` sorts (`indBlockLargeElimOk` +
-- `runCertifiedKernelTrie`):
-- 1) `Foo (α : Sort u) : Sort u | mk : α → Foo α` with forged large `Foo.rec.{v,u}` is REJECTED
--    by `runCertifiedKernelTrie` (even though `checkNativeFast` alone accepted it);
-- 2) `Foo` with Lean's valid small `Foo.rec.{u}` is ACCEPTED;
-- 3) 0-field `Sort u` (`MyUnit`), 0-ctor `Sort u` (`MyEmpty`), 1-ctor `Sort u` with `Prop` field
--    (`Bar`), and 1-ctor `Sort u` with indexed field (`Baz`) all ACCEPT large `rec.{v,u}`;
-- 4) Mutual 2-type `Sort u` block with large recursor is REJECTED by `indBlockLargeElimOk`.
#guard
  let u : Ix.Kernel.Level := .param 0
  let v : Ix.Kernel.Level := .param 1
  -- (1) & (2): `Foo (α : Sort u) : Sort u | mk : α → Foo α`
  let fooK := keyOfAddr default (mkTestAddr 820)
  let fooMkK := keyOfAddr default (mkTestAddr 821)
  let fooRecK := keyOfAddr default (mkTestAddr 822)
  let fooTy : Ix.Kernel.Expr .anon := .forallE (.sort u) (.sort u) .leanNever
  let fooMkTy : Ix.Kernel.Expr .anon :=
    .forallE (.sort u) (.forallE (.bvar 0) (.app (.const fooK [u]) (.bvar 1)) .leanNever) .leanNever
  let mkFooRec (isLarge : Bool) : Ix.Kernel.ConstantInfo .anon :=
    let rlps := if isLarge then [1, 0] else [0]
    let elimS : Ix.Kernel.Level := if isLarge then v else .zero
    let motTy : Ix.Kernel.Expr .anon := .forallE (.app (.const fooK [u]) (.bvar 0)) (.sort elimS) .leanNever
    let minTy : Ix.Kernel.Expr .anon :=
      .forallE (.bvar 1) (.app (.bvar 1) (.app (.app (.const fooMkK [u]) (.bvar 2)) (.bvar 0))) .leanNever
    let recTy : Ix.Kernel.Expr .anon :=
      .forallE (.sort u) (.forallE motTy (.forallE minTy
        (.forallE (.app (.const fooK [u]) (.bvar 2)) (.app (.bvar 2) (.bvar 0)) .leanNever) .leanNever) .leanNever) .leanNever
    let rhs : Ix.Kernel.Expr .anon :=
      .lam (.sort u) (.lam motTy (.lam minTy (.lam (.bvar 2) (.app (.bvar 1) (.bvar 0)) .leanNever) .leanNever) .leanNever) .leanNever
    .recInfo ⟨fooRecK, rlps, recTy⟩ 3 3
      [{ ctor := fooMkK, nfields := 1, ctorParams := 1, fire := .inert, rhs := rhs }]
  let fooLargeDecl : Ix.Kernel.Declaration .anon :=
    .indDecl [.indInfo ⟨fooK, [0], fooTy⟩ {}, .ctorInfo ⟨fooMkK, [0], fooMkTy⟩ 1 1, mkFooRec true] 1
  let fooSmallDecl : Ix.Kernel.Declaration .anon :=
    .indDecl [.indInfo ⟨fooK, [0], fooTy⟩ {}, .ctorInfo ⟨fooMkK, [0], fooMkTy⟩ 1 1, mkFooRec false] 1
  -- (3a): `MyUnit.{u} : Sort u | mk : MyUnit` (0 fields, large `MyUnit.rec.{v,u}`)
  let uK := keyOfAddr default (mkTestAddr 823)
  let uMkK := keyOfAddr default (mkTestAddr 824)
  let uRecK := keyOfAddr default (mkTestAddr 825)
  let uMotTy : Ix.Kernel.Expr .anon := .forallE (.const uK [u]) (.sort v) .leanNever
  let uMinTy : Ix.Kernel.Expr .anon := .app (.bvar 0) (.const uMkK [u])
  let uRecTy : Ix.Kernel.Expr .anon :=
    .forallE uMotTy (.forallE uMinTy (.forallE (.const uK [u]) (.app (.bvar 2) (.bvar 0)) .leanNever) .leanNever) .leanNever
  let uRhs : Ix.Kernel.Expr .anon := .lam uMotTy (.lam uMinTy (.bvar 0) .leanNever) .leanNever
  let unitLargeDecl : Ix.Kernel.Declaration .anon :=
    .indDecl [.indInfo ⟨uK, [0], .sort u⟩ {}, .ctorInfo ⟨uMkK, [0], .const uK [u]⟩ 0 0,
              .recInfo ⟨uRecK, [1, 0], uRecTy⟩ 2 2
                [{ ctor := uMkK, nfields := 0, ctorParams := 0, fire := .inert, rhs := uRhs }]] 0
  -- (3b): `MyEmpty.{u} : Sort u` (0 ctors, large `MyEmpty.rec.{v,u}`)
  let eK := keyOfAddr default (mkTestAddr 826)
  let eRecK := keyOfAddr default (mkTestAddr 827)
  let eMotTy : Ix.Kernel.Expr .anon := .forallE (.const eK [u]) (.sort v) .leanNever
  let eRecTy : Ix.Kernel.Expr .anon :=
    .forallE eMotTy (.forallE (.const eK [u]) (.app (.bvar 1) (.bvar 0)) .leanNever) .leanNever
  let emptyLargeDecl : Ix.Kernel.Declaration .anon :=
    .indDecl [.indInfo ⟨eK, [0], .sort u⟩ {}, .recInfo ⟨eRecK, [1, 0], eRecTy⟩ 1 1 []] 0
  -- (3c): `Bar.{u} (α : Sort u) : Sort u | mk : (∀ p : Prop, p → p) → Bar α` (Prop field, large)
  let bK := keyOfAddr default (mkTestAddr 828)
  let bMkK := keyOfAddr default (mkTestAddr 829)
  let bRecK := keyOfAddr default (mkTestAddr 830)
  let propTaut : Ix.Kernel.Expr .anon :=
    .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1) .leanNever) .leanNever
  let bMkTy : Ix.Kernel.Expr .anon :=
    .forallE (.sort u) (.forallE propTaut (.app (.const bK [u]) (.bvar 1)) .leanNever) .leanNever
  let bMotTy : Ix.Kernel.Expr .anon := .forallE (.app (.const bK [u]) (.bvar 0)) (.sort v) .leanNever
  let bMinTy : Ix.Kernel.Expr .anon :=
    .forallE propTaut (.app (.bvar 1) (.app (.app (.const bMkK [u]) (.bvar 2)) (.bvar 0))) .leanNever
  let bRecTy : Ix.Kernel.Expr .anon :=
    .forallE (.sort u) (.forallE bMotTy (.forallE bMinTy
      (.forallE (.app (.const bK [u]) (.bvar 2)) (.app (.bvar 2) (.bvar 0)) .leanNever) .leanNever) .leanNever) .leanNever
  let bRhs : Ix.Kernel.Expr .anon :=
    .lam (.sort u) (.lam bMotTy (.lam bMinTy (.lam propTaut (.app (.bvar 1) (.bvar 0)) .leanNever) .leanNever) .leanNever) .leanNever
  let barLargeDecl : Ix.Kernel.Declaration .anon :=
    .indDecl [.indInfo ⟨bK, [0], fooTy⟩ {}, .ctorInfo ⟨bMkK, [0], bMkTy⟩ 1 1,
              .recInfo ⟨bRecK, [1, 0], bRecTy⟩ 3 3
                [{ ctor := bMkK, nfields := 1, ctorParams := 1, fire := .inert, rhs := bRhs }]] 1
  -- (3d): `Baz.{u} (α : Sort u) : α → Sort u | mk (a : α) : Baz α a` (indexed field, large)
  let zK := keyOfAddr default (mkTestAddr 831)
  let zMkK := keyOfAddr default (mkTestAddr 832)
  let zRecK := keyOfAddr default (mkTestAddr 833)
  let zTy : Ix.Kernel.Expr .anon :=
    .forallE (.sort u) (.forallE (.bvar 0) (.sort u) .leanNever) .leanNever
  let zMkTy : Ix.Kernel.Expr .anon :=
    .forallE (.sort u) (.forallE (.bvar 0)
      (.app (.app (.const zK [u]) (.bvar 1)) (.bvar 0)) .leanNever) .leanNever
  let zMotTy : Ix.Kernel.Expr .anon :=
    .forallE (.bvar 0) (.forallE (.app (.app (.const zK [u]) (.bvar 1)) (.bvar 0)) (.sort v) .leanNever) .leanNever
  let zMinTy : Ix.Kernel.Expr .anon :=
    .forallE (.bvar 1) (.app (.app (.bvar 1) (.bvar 0))
      (.app (.app (.const zMkK [u]) (.bvar 2)) (.bvar 0))) .leanNever
  let zRecTy : Ix.Kernel.Expr .anon :=
    .forallE (.sort u) (.forallE zMotTy (.forallE zMinTy
      (.forallE (.bvar 2) (.forallE (.app (.app (.const zK [u]) (.bvar 3)) (.bvar 0))
        (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)) .leanNever) .leanNever) .leanNever) .leanNever) .leanNever
  let zRhs : Ix.Kernel.Expr .anon :=
    .lam (.sort u) (.lam zMotTy (.lam zMinTy (.lam (.bvar 2) (.app (.bvar 1) (.bvar 0)) .leanNever) .leanNever) .leanNever) .leanNever
  let bazLargeDecl : Ix.Kernel.Declaration .anon :=
    .indDecl [.indInfo ⟨zK, [0], zTy⟩ {}, .ctorInfo ⟨zMkK, [0], zMkTy⟩ 1 1,
              .recInfo ⟨zRecK, [1, 0], zRecTy⟩ 4 3
                [{ ctor := zMkK, nfields := 1, ctorParams := 1, fire := .inert, rhs := zRhs }]] 1
  -- (4): Mutual 2-type `Sort u` block with large recursor rejected by `indBlockLargeElimOk`
  let m1K := keyOfAddr default (mkTestAddr 834)
  let m2K := keyOfAddr default (mkTestAddr 835)
  let mRec1K := keyOfAddr default (mkTestAddr 836)
  let mRec2K := keyOfAddr default (mkTestAddr 837)
  let mutLargeCis : List (Ix.Kernel.ConstantInfo .anon) :=
    [.indInfo ⟨m1K, [0], .sort u⟩ {}, .indInfo ⟨m2K, [0], .sort u⟩ {},
     .recInfo ⟨mRec1K, [1, 0], .sort .zero⟩ 2 2 [], .recInfo ⟨mRec2K, [1, 0], .sort .zero⟩ 2 2 []]
  (runCertifiedKernelTrie false [] [fooLargeDecl]).isNone &&
  (runCertifiedKernelTrie false [] [fooSmallDecl]).isSome &&
  (runCertifiedKernelTrie false [] [unitLargeDecl]).isSome &&
  (runCertifiedKernelTrie false [] [emptyLargeDecl]).isSome &&
  (runCertifiedKernelTrie false [] [barLargeDecl]).isSome &&
  (runCertifiedKernelTrie false [] [bazLargeDecl]).isSome &&
  !indBlockLargeElimOk Ix.Kernel.KeyTrie.empty true mutLargeCis

-- 35c: `projModels` channel-7 tail fail-closed (`insertProjModelsIfPresent`) AND syntactic
-- field-`i` binding (`modeledBlockProjModelsLoop`):
-- 1) `insertProjModelsIfPresent` rejects truncated tails (1 of 2 pairs; 1 of 2 eligible members),
--    extra trailing bytes after valid pairs, and non-empty tails when 0 members are eligible;
-- 2) `modeledBlockProjModelsLoop` accepts canonical `(proj_0, proj_0.iota)` + `(proj_1, proj_1.iota)`
--    and rejects swapped `projModels[0]`/`[1]`, missing half-pairs, wrong constructor heads, and
--    mismatched binder domains.
#guard
  let mkInd (sortIdx nFields : Nat) : WMutConst :=
    .indc { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort sortIdx,
            ctors := [{ isUnsafe := false, lvls := 0, cidx := 0, params := 0,
                        fields := nFields, listedModes := false, fieldModes := .nil,
                        typ := .recur 0 .nil }] }
  let dummyC : WConstant :=
    { info := .muts [], sharing := [], refs := [], univs := [.zero, .succ .zero], binders := [] }
  let tKey1 := keyOfAddr default (mkTestAddr 840)
  let tKey2 := keyOfAddr default (mkTestAddr 841)
  let p0 := mkTestAddr 842; let i0 := mkTestAddr 843
  let p1 := mkTestAddr 844; let i1 := mkTestAddr 845
  let advSet := addrSetInsertList .empty [p0, i0, p1, i1]
  let blkA := mkTestAddr 840; let recA := mkTestAddr 841
  let twoAddrs := prependDigestWords p0 (digestWordsToByteList i0)
  let fourAddrs := prependDigestWords p0 (prependDigestWords i0 (prependDigestWords p1 (digestWordsToByteList i1)))
  let extraByte := prependDigestWords p0 (prependDigestWords i0 (prependDigestWords p1 (prependDigestWords i1 (.cons 7 .nil))))
  let okEmpty := (insertProjModelsIfPresent advSet .empty blkA recA dummyC .empty [tKey1] [mkInd 1 2] .nil).isSome
  let rejTruncOne := (insertProjModelsIfPresent advSet .empty blkA recA dummyC .empty [tKey1] [mkInd 1 2] twoAddrs).isNone
  let rejTruncTwoMems := (insertProjModelsIfPresent advSet .empty blkA recA dummyC .empty [tKey1, tKey2] [mkInd 1 1, mkInd 1 1] twoAddrs).isNone
  let rejExtraTrailing := (insertProjModelsIfPresent advSet .empty blkA recA dummyC .empty [tKey1] [mkInd 1 2] extraByte).isNone
  let rejNoEligNonEmpty := (insertProjModelsIfPresent advSet .empty blkA recA dummyC .empty [tKey1] [mkInd 0 2] twoAddrs).isNone
  let okExact := (insertProjModelsIfPresent advSet .empty blkA recA dummyC .empty [tKey1] [mkInd 1 2] fourAddrs).isSome
  -- Syntactic field-`i` binding on 2-field structure `S`
  let sK := keyOfAddr default (mkTestAddr 850)
  let sMkK := keyOfAddr default (mkTestAddr 851)
  let otherMkK := keyOfAddr default (mkTestAddr 852)
  let sMkTy : Ix.Kernel.Expr .anon :=
    .forallE (.sort .zero) (.forallE (.sort .zero) (.const sK []) .leanNever) .leanNever
  let sMkModTy : Ix.Kernel.Expr .anon :=
    .forallE (.sort .zero) (.forallE (.sort .zero) (.const (Ix.Kernel.auxKey sK .model) []) .leanNever) .leanNever
  let sBlock : List (Ix.Kernel.ConstantInfo .anon) :=
    [.indInfo ⟨sK, [], .sort (.succ .zero)⟩ {}, .ctorInfo ⟨sMkK, [], sMkTy⟩ 0 2]
  let mkProjIo (pKey cModKey : Ix.Kernel.Key .anon) (dom0 : Ix.Kernel.Expr .anon) (rhsIdx : Nat) :
      Ix.Kernel.ConstantInfo .anon :=
    let spine := Ix.Kernel.Expr.mkAppN (.const cModKey []) [.bvar 1, .bvar 0]
    let lhs := .app (.const pKey []) spine
    let eqBody := Ix.Kernel.Expr.mkAppN (.const Ix.Kernel.eqName [.succ .zero])
      [.sort .zero, lhs, .bvar rhsIdx]
    .thmInfo ⟨Ix.Kernel.auxKey pKey .projIota, [],
      .forallE dom0 (.forallE (.sort .zero) eqBody .leanNever) .leanNever⟩ (.sort .zero)
  let p0K := Ix.Kernel.projModelName sK 0
  let p1K := Ix.Kernel.projModelName sK 1
  let cModCi : Ix.Kernel.ConstantInfo .anon :=
    .defnInfo ⟨Ix.Kernel.auxKey sMkK .model, [], sMkModTy⟩ (.sort .zero) .abbrev
  let p0Def : Ix.Kernel.ConstantInfo .anon := .defnInfo ⟨p0K, [], .sort .zero⟩ (.sort .zero) .abbrev
  let p1Def : Ix.Kernel.ConstantInfo .anon := .defnInfo ⟨p1K, [], .sort .zero⟩ (.sort .zero) .abbrev
  let tBase := Ix.Kernel.FinalTrie.overlay Ix.Kernel.KeyTrie.empty cModCi
  let tGood :=
    Ix.Kernel.FinalTrie.overlay
      (Ix.Kernel.FinalTrie.overlay
        (Ix.Kernel.FinalTrie.overlay
          (Ix.Kernel.FinalTrie.overlay tBase p0Def)
          (mkProjIo p0K (Ix.Kernel.auxKey sMkK .model) (.sort .zero) 1))
        p1Def)
      (mkProjIo p1K (Ix.Kernel.auxKey sMkK .model) (.sort .zero) 0)
  let tSwapped :=
    Ix.Kernel.FinalTrie.overlay
      (Ix.Kernel.FinalTrie.overlay
        (Ix.Kernel.FinalTrie.overlay
          (Ix.Kernel.FinalTrie.overlay tBase p0Def)
          (mkProjIo p0K (Ix.Kernel.auxKey sMkK .model) (.sort .zero) 0))
        p1Def)
      (mkProjIo p1K (Ix.Kernel.auxKey sMkK .model) (.sort .zero) 1)
  let tHalfPair := Ix.Kernel.FinalTrie.overlay tBase p0Def
  let tWrongCtor :=
    Ix.Kernel.FinalTrie.overlay
      (Ix.Kernel.FinalTrie.overlay tBase p0Def)
      (mkProjIo p0K (Ix.Kernel.auxKey otherMkK .model) (.sort .zero) 1)
  let tWrongDom :=
    Ix.Kernel.FinalTrie.overlay
      (Ix.Kernel.FinalTrie.overlay tBase p0Def)
      (mkProjIo p0K (Ix.Kernel.auxKey sMkK .model) (.sort (.succ .zero)) 1)
  okEmpty && rejTruncOne && rejTruncTwoMems && rejExtraTrailing && rejNoEligNonEmpty && okExact &&
  modeledBlockProjModelsLoop tBase 0 sBlock sBlock &&
  modeledBlockProjModelsLoop tGood 0 sBlock sBlock &&
  !modeledBlockProjModelsLoop tSwapped 0 sBlock sBlock &&
  !modeledBlockProjModelsLoop tHalfPair 0 sBlock sBlock &&
  !modeledBlockProjModelsLoop tWrongCtor 0 sBlock sBlock &&
  !modeledBlockProjModelsLoop tWrongDom 0 sBlock sBlock

-- 35d: Advice-free plain decoder (`plainConstsOf`, `D8 §1.1`) & shared step driver (`runSteps`, `W1 S8-a`):
-- positive controls on real sealed Ixon fixtures (`sealedId`, `sealedSharedId`, `sealedAliasId`,
-- `sealedFalseBlk`, `sealedSepRec`), confirming all decoded keys are public (`isAux = false`)
-- and `runSteps PrimEnable.none` produces the exact same `Env .anon` as `runCertifiedKernelTrie`.
#guard
  let loadList (cs : List (ByteList × ByteList)) : LoadedEnv :=
    cs.foldl (fun st sc =>
      match parseWConstantExact sc.2 with
      | some c => recordLoadedConst { addr := digestWordsOfByteList sc.1, c, hintTag := 0 } st
      | none => st) default
  let stNonInd := loadList [sealedId, sealedSharedId, sealedAliasId]
  let stFalse := loadList [sealedFalseBlk]
  let stSep := loadList [sealedFalseFam, sealedSepProj, sealedSepRec]
  let cId := plainConstsOf default realBlake3Words stNonInd.consts stNonInd.blobs (digestWordsOfByteList sealedId.1)
  let cShared := plainConstsOf default realBlake3Words stNonInd.consts stNonInd.blobs (digestWordsOfByteList sealedSharedId.1)
  let cAlias := plainConstsOf default realBlake3Words stNonInd.consts stNonInd.blobs (digestWordsOfByteList sealedAliasId.1)
  let cFalse := plainConstsOf default realBlake3Words stFalse.consts stFalse.blobs (digestWordsOfByteList sealedFalseBlk.1)
  let cSep := plainConstsOf default realBlake3Words stSep.consts stSep.blobs (digestWordsOfByteList sealedSepRec.1)
  let allPublic (cs : List (Ix.Kernel.ConstantInfo .anon)) : Bool :=
    cs.all (fun ci => !ci.name.isAux)
  let eqRunSteps (st : LoadedEnv) : Bool :=
    match buildDeclsFromLoaded default realBlake3Words st with
    | some (ds, ev, preOk) =>
      match planDeclsFinalFrom preOk Ix.Kernel.KeyTrie.empty Ix.Kernel.Env.empty ds with
      | some planned =>
        match runCertifiedKernelTrie preOk ev ds,
              runSteps Ix.Kernel.PrimEnable.none ev planned [.owned ds preOk] with
        | some (_, env1), some (_, env2) => Ix.Kernel.constantInfoListEqFO env1.consts env2.consts
        | _, _ => false
      | none => false
    | none => false
  cId.length == 1 && allPublic cId &&
  cShared.length == 1 && allPublic cShared &&
  cAlias.length == 1 && allPublic cAlias &&
  cFalse.length == 2 && allPublic cFalse &&
  cSep.length == 1 && allPublic cSep &&
  eqRunSteps stNonInd && eqRunSteps stFalse

-- Suite 36 (`W1 S1` & `W1 S9` hardening negative & positive controls):
-- 36a (`W1 S1`): `ctorKeysOfRecMajor` and `convertModelRecBlock` reject all 4 missing/malformed
-- major-inductive cases (no `fallbackCtors`) and match `plainCtorKeysOfRecMajor` on loaded majors.
#guard
  let majBlkAddr := mkTestAddr 840
  let majIPrjAddr := mkTestAddr 841
  let recBlkAddr := mkTestAddr 842
  let recNoMaj : WRec :=
    { k := false, isUnsafe := false, lvls := 1, params := 0, indices := 0, motives := 1, minors := 1,
      typ := .sort 0,
      rules := [{ fields := 0, rhs := .lam (.sort 0) (.lam (.sort 0) (.var 0)) }] }
  let recWithMaj : WRec :=
    { recNoMaj with
      typ := .all (.sort 0) (.all (.sort 0) (.all (.ref 0 .nil) (.sort 0))) }
  let recConstNoMaj : WConstant :=
    { info := .recr recNoMaj, sharing := [], refs := [], univs := [.var 0], binders := [] }
  let recConstWithMaj : WConstant :=
    { info := .recr recWithMaj, sharing := [], refs := [majIPrjAddr], univs := [.var 0], binders := [] }
  let majInd : WInd :=
    { isUnsafe := false,
      lvls := 0, params := 0, indices := 0, typ := .sort 0,
      ctors := [{ isUnsafe := false, lvls := 0, cidx := 0, params := 0, fields := 0,
                  listedModes := false, fieldModes := .nil, typ := .sort 0 }] }
  let majBlkC : WConstant :=
    { info := .muts [.indc majInd], sharing := [], refs := [], univs := [.zero], binders := [] }
  let majIPrjC : WConstant :=
    { info := .iPrj 0 majBlkAddr, sharing := [], refs := [], univs := [], binders := [] }
  let nonIPrjC : WConstant :=
    { info := .axio { isUnsafe := false, lvls := 0, typ := .sort 0 },
      sharing := [], refs := [], univs := [.zero], binders := [] }
  let stEmpty : LoadedEnv :=
    recordLoadedConst { addr := recBlkAddr, c := recConstWithMaj, hintTag := 0 } default
  let stNonIPrj : LoadedEnv :=
    recordLoadedConst { addr := majIPrjAddr, c := nonIPrjC, hintTag := 0 } stEmpty
  let stNoBlk : LoadedEnv :=
    recordLoadedConst { addr := majIPrjAddr, c := majIPrjC, hintTag := 0 } stEmpty
  let stGood : LoadedEnv :=
    recordLoadedConst { addr := majBlkAddr, c := majBlkC, hintTag := 0 } stNoBlk
  let stMajOnly : LoadedEnv :=
    recordLoadedConst { addr := majBlkAddr, c := majBlkC, hintTag := 0 } <|
    recordLoadedConst { addr := majIPrjAddr, c := majIPrjC, hintTag := 0 } default
  let stNoMaj : LoadedEnv :=
    recordLoadedConst { addr := recBlkAddr, c := recConstNoMaj, hintTag := 0 } stMajOnly
  -- All 4 failure modes reject (`none`):
  (ctorKeysOfRecMajor default realBlake3Words stGood recConstNoMaj recNoMaj).isNone &&
  (ctorKeysOfRecMajor default realBlake3Words stEmpty recConstWithMaj recWithMaj).isNone &&
  (ctorKeysOfRecMajor default realBlake3Words stNonIPrj recConstWithMaj recWithMaj).isNone &&
  (ctorKeysOfRecMajor default realBlake3Words stNoBlk recConstWithMaj recWithMaj).isNone &&
  -- `convertModelRecBlock` rejects when major is absent or non-iPrj:
  (convertModelRecBlock default realBlake3Words stNoMaj recBlkAddr 0).isNone &&
  (convertModelRecBlock default realBlake3Words stEmpty recBlkAddr 0).isNone &&
  (convertModelRecBlock default realBlake3Words stNonIPrj recBlkAddr 0).isNone &&
  (convertModelRecBlock default realBlake3Words stNoBlk recBlkAddr 0).isNone &&
  -- Positive control: loaded `.iPrj` + `.muts` resolves exact ctor key and agrees with `plainCtorKeysOfRecMajor`:
  (ctorKeysOfRecMajor default realBlake3Words stGood recConstWithMaj recWithMaj ==
    some [keyOfAddr default (mutCtorProjAddr realBlake3Words majBlkAddr 0 0)]) &&
  (ctorKeysOfRecMajor default realBlake3Words stGood recConstWithMaj recWithMaj ==
    plainCtorKeysOfRecMajor default realBlake3Words stGood.consts recConstWithMaj recWithMaj) &&
  (convertModelRecBlock default realBlake3Words stGood recBlkAddr 0).isSome

-- 36b (`W1 S9`): Strict `CheckEnv` self-contained containment rejects transitive unowned deps
-- and unowned owner `.muts` blocks, while accepting closed owned trees.
private def alias2IdRekeyed : Ixon.Constant :=
  { identity with
    info := .defn ⟨.defn, .safe, {}, 1, idType, .ref 0 #[0]⟩
    refs := #[realConstAddr aliasIdRekeyed] }
private def sealedAlias2Id := sealConst alias2IdRekeyed

private def mkTwoLeafTree36 (a b : ByteList) : ByteList × ByteList :=
  let bytes : ByteList := .cons 226 (.cons 2 (.cons 0 (byteListAppend a (.cons 0 b))))
  let root := realBlake3 (.cons 1 (byteListAppend (realBlake3 (.cons 0 a)) (realBlake3 (.cons 0 b))))
  (root, bytes)

private def mkThreeLeafTree36 (a b c : ByteList) : ByteList × ByteList :=
  let bytes : ByteList :=
    .cons 226 (.cons 2 (.cons 0 (byteListAppend a (.cons 2 (.cons 0 (byteListAppend b (.cons 0 c)))))))
  let hA := realBlake3 (.cons 0 a)
  let hB := realBlake3 (.cons 0 b)
  let hC := realBlake3 (.cons 0 c)
  let hBC := realBlake3 (.cons 1 (byteListAppend hB hC))
  let root := realBlake3 (.cons 1 (byteListAppend hA hBC))
  (root, bytes)

#guard
  -- Transitive unowned dep (`alias2Id → aliasId → identity`): `[alias2Id, aliasId]` rejected,
  -- `[alias2Id, aliasId, identity]` accepted, and `[alias2Id, aliasId]` with `asm = [identity]` accepted.
  let tMissingTrans := mkTwoLeafTree36 sealedAlias2Id.1 sealedAliasId.1
  let tClosedTrans := mkThreeLeafTree36 sealedAlias2Id.1 sealedAliasId.1 sealedId.1
  let tAsmId := mkSingleLeafTree sealedId.1
  let storeTrans : Frames :=
    { roles := [(emptyRoleAddr, emptyRoleBytes)]
      trees := [tMissingTrans, tClosedTrans, tAsmId]
      consts := [sealedId, sealedAliasId, sealedAlias2Id] }
  -- Unowned owner `.muts` block (`falseProj → falseBlock`): `[falseProj]` rejected,
  -- `[falseBlock, falseProj]` accepted.
  let tMissingOwner := mkSingleLeafTree sealedFalseProj.1
  let tClosedOwner := mkTwoLeafTree36 sealedFalseBlk.1 sealedFalseProj.1
  let storeOwner : Frames :=
    { roles := [(emptyRoleAddr, emptyRoleBytes)]
      trees := [tMissingOwner, tClosedOwner]
      consts := [sealedFalseBlk, sealedFalseProj] }
  !acceptsCheckEnv storeTrans emptyRoleAddr tMissingTrans.1 &&
  acceptsCheckEnv storeTrans emptyRoleAddr tClosedTrans.1 &&
  acceptsCheckEnv storeTrans emptyRoleAddr tMissingTrans.1 (some tAsmId.1) &&
  !acceptsCheckEnv storeOwner emptyRoleAddr tMissingOwner.1 &&
  acceptsCheckEnv storeOwner emptyRoleAddr tClosedOwner.1

end IxCCAiur.IxVM.Fixtures
