import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.Fixtures
import IxCK.Fixtures.IxonFixtures

/-! # Track G W1 Non-Superseded Semantic Regression Probes (`IxCCAiur/tests/AdversarialW1.lean`)

Semantic regression probes against the shipped pure verifier `IxCCAiur.IxVM.verify`
(plus direct probes of the three `fallbackCtors` arms in `ClaimVerify.ctorKeysOfRecMajor`
for W1 row 9 / S1), covering the non-superseded W1 rows from `plans/e2e-soundness/PLAN.md`:

1. **Positive controls**: `Check` (`identity`), `Check` (`Eq.{1} Nat 1 1`), `Check` (separated
   `False` recursor), and `Eval` (`aliasIdentity ↦ identity`).
2. **`Binding` control**: negative controls (empty 0-role table, partial 7/8-role table,
   wrong validator `4`, wrong `specDigestWords`), plus an explicit `BLOCKED` row for the
   positive 108-role `Binding` control.
   *Missing fixture inputs:* `PureVerify.verifyBindingStore` enforces `allRolesBoundB rt`
   (all 108 roles `0..107`), `checkRoleEquationsStrictFO`, `res.1.hasStr`,
   `checkBindingRoleShapesFO`, `seedsStored`, and `checkRoleBindingKinds` over canonical,
   BLAKE3-authenticated Ixon v5 records. `IxCCAiur.IxVM.Fixtures` has no 108-role Ixon
   fixture; `IxCK.Kernel.Binding.Witness` (`synthRoleTable`, `synthDecls`) operates at the
   `Declaration .anon` level with placeholder addresses and has no `Declaration .anon →
   Ixon.Constant` serializer in `IxCCAiur`. Building a live positive `Binding` witness
   requires exporting a full 108-role Lean prelude (all 6 basis blocks, 7 direct native
   inductives, `propext`/`Classical.choice`, 6 inert roles, 15 `Nat` ops, `String`/`Char`
   anchors, and 30 equation-specified definitions plus evidence proofs) through
   `Ix.IxVM.ClaimHarness.withDefaultRoleBinding` and `buildClaimWitness`.
3. **W1 Row 4**: validator `4`/`11` with an assumed `Nat.add` role (role `42`) bound to a
   wrong body (`fun _ _ : Nat => Nat.zero`). Native `Nat` reduction stays enabled
   (`validatorAllowsNativePrims`), so standalone `Check` accepts `Eq Nat (wrongNatAdd 1 1) 2`
   without checking the role equations (discharged only by a `Binding` claim at aggregation).
   Contrasted with self-contained v3/v4 and compositional v3/v10 (all reject `= 2`), plus
   compositional v3 positive control accepting `Eq Nat (wrongNatAdd 1 1) 0`.
4. **W1 Rows 5 & 28**: compositional `Eval` (validator `3`, `optAsm = some _`) over forged
   ill-typed assumed definitions (`forgedFalseDef : False := Sort 0` and
   `forgedConstProp : False → Type 0 := fun (_ : Prop) => Prop`), demonstrating why `Eval`
   cannot carry an unconditional meaning without rejecting or relativizing its compositional
   arm. Contrasted with self-contained `Eval` (`optAsm = none`), validator `4`, and direct
   `in ∈ asm` (all reject).
5. **W1 Row 9 (S1)**: recursor whose major block / projection is absent or malformed:
   - direct probes on `ClaimVerify.ctorKeysOfRecMajor` (`ClaimVerify.lean:3558-3578`) covering
     all three `some fallbackCtors` branches (lines `3562`, `3565`, `3578`) and all three
     fail-closed `none` branches (lines `3570`, `3575`, `3577`);
   - end-to-end `IxCCAiur.IxVM.verify` probes on standalone `.recr` records with absent major
     `.iPrj`, absent major block, non-`.iPrj` major, `.sort 0` major, and assumed-omitted
     (`Store.absent`) major `.iPrj` at validators `3` and `4`.
6. **W1 S9 (`CheckEnv` containment)**: exact mirror of `Fixtures.unownedDepStore`
   (`Fixtures.lean:261-274`, `private` in `Fixtures.lean`) with `optAsm = none`, where
   `prepareCheckEnvStore` sets `strictOwned = pAsm.hasAddr = false` and accepts `aliasIdentity`
   even though its dependency `identity` is outside the owned tree. Contrasted with missing
   dependency, closed owned tree, non-empty `optAsm = some {sharedIdentity}` (rejects), and
   `optAsm = some {identity}` (accepts).
7. **User axioms**: owned safe user axiom (`userAxFalse : False`) rejected both standalone and
   when listed in `ctx.axioms`, contrasted with compositional assumed `userAxFalse` proving
   `theorem boom : False := userAxFalse` under `ctx.axioms = none`, `some {userAxFalse}`,
   `some {identity}` (disjoint), and `some zeroAddr32` (empty pad tree) — because
   `PureVerify.axiomsTreeOkStore` checks Merkle authenticity only and never checks membership
   of assumed axioms — plus rejection of an assumed unsafe axiom (`isUnsafe = true`).

All hashing uses pure-Lean BLAKE3 (`Blake3.Pure` / `Blake3Linear`); no `--load-dynlib` is required.
Set `E1_DRY=1` to elaborate without executing the `#eval` runner.

Run from the repository root:

```
lake -d IxCCAiur env lean -DwarningAsError=true IxCCAiur/tests/AdversarialW1.lean
```
-/

set_option autoImplicit false

namespace AdvW1

open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify
open IxCCAiur.IxVM.Fixtures
open Tests.Ix.Kernel.IxonFixtures

/-! ## Claim & Tree Builders -/

def optAddrBytes : Option ByteList → ByteList
  | none => .cons 0 .nil
  | some a => .cons 1 a

def mkCtxWithAxioms (bindingAddr : ByteList) (axR? : Option ByteList) : ByteList :=
  prependDigestWords specDigestWords (byteListAppend bindingAddr (optAddrBytes axR?))

def checkClaimFull (validator : Nat) (bindingAddr : ByteList) (axR? : Option ByteList)
    (target : ByteList) (asmR? : Option ByteList := none) (evalR? : Option ByteList := none) :
    ByteList :=
  let tail := match evalR? with
    | none => optAddrBytes asmR?
    | some e => byteListAppend (optAddrBytes asmR?) e
  byteListAppend (byteListOfNatList [228, 4, validator])
    (byteListAppend (mkCtxWithAxioms bindingAddr axR?) (byteListAppend target tail))

def evalClaimFull (validator : Nat) (bindingAddr : ByteList) (axR? : Option ByteList)
    (inA outA : ByteList) (asmR? : Option ByteList := none) : ByteList :=
  byteListAppend (byteListOfNatList [227, 4, validator])
    (byteListAppend (mkCtxWithAxioms bindingAddr axR?)
      (byteListAppend inA (byteListAppend outA (optAddrBytes asmR?))))

def bindingClaimRaw (validator : Nat) (specBytes bindingAddr : ByteList) : ByteList :=
  byteListAppend (byteListOfNatList [232, 2, 4, validator])
    (byteListAppend specBytes bindingAddr)

def mkSingleLeafTree (leaf : ByteList) : ByteList × ByteList :=
  (realBlake3 (.cons 0 leaf), .cons 226 (.cons 0 leaf))

def mkTwoLeafTree (l1 l2 : ByteList) : ByteList × ByteList :=
  let h1 := realBlake3 (.cons 0 l1)
  let h2 := realBlake3 (.cons 0 l2)
  let root := realBlake3 (.cons 1 (byteListAppend h1 h2))
  (root, .cons 226 (.cons 2 (.cons 0 (byteListAppend l1 (.cons 0 l2)))))

def emptyPadTree : ByteList × ByteList :=
  (zeroAddr32, byteListOfNatList [226, 1])

def mkTestAddr (tag : Nat) : DigestWords :=
  { w0 := tag, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }

/-! ## Core Sealed Constants (mirroring `private` defs in `Fixtures.lean`) -/

def sealedId : ByteList × ByteList := sealConst identity
def sealedSharedId : ByteList × ByteList := sealConst sharedIdentity

def aliasIdConst : Ixon.Constant :=
  { identity with
    info := .defn ⟨.defn, .safe, {}, 1, idType, .ref 0 #[0]⟩
    refs := #[realConstAddr identity] }

def sealedAliasId : ByteList × ByteList := sealConst aliasIdConst

def falseBlkAddr : Address := realConstAddr falseBlock
def falseProjConst : Ixon.Constant := ⟨.iPrj ⟨0, falseBlkAddr⟩, #[], #[], #[], #[]⟩
def recProjConst : Ixon.Constant := ⟨.rPrj ⟨1, falseBlkAddr⟩, #[], #[], #[], #[]⟩
def sealedFalseBlk : ByteList × ByteList := sealConst falseBlock
def sealedFalseProj : ByteList × ByteList := sealConst falseProjConst
def sealedRecProj : ByteList × ByteList := sealConst recProjConst

def falseFamAddr : Address := realConstAddr falseFamily
def sepFalseProjConst : Ixon.Constant := ⟨.iPrj ⟨0, falseFamAddr⟩, #[], #[], #[], #[]⟩
def sepFalseRecConst : Ixon.Constant :=
  let falseType := Ixon.Expr.ref 0 #[]
  let motive := Ixon.Expr.leanAll falseType (.sort 1)
  let r : Ixon.Recursor :=
    ⟨false, false, 1, 0, 0, 1, 0,
      .leanAll motive (.leanAll falseType (.app (.var 1) (.var 0))), #[]⟩
  ⟨.recr r, #[], #[realConstAddr sepFalseProjConst], #[.zero, .var 0], #[]⟩

def sealedFalseFam : ByteList × ByteList := sealConst falseFamily
def sealedSepFalseProj : ByteList × ByteList := sealConst sepFalseProjConst
def sealedSepFalseRec : ByteList × ByteList := sealConst sepFalseRecConst

def idTree : ByteList × ByteList := mkSingleLeafTree sealedId.1
def sharedIdTree : ByteList × ByteList := mkSingleLeafTree sealedSharedId.1
def aliasIdTree : ByteList × ByteList := mkSingleLeafTree sealedAliasId.1
def idAndAliasTree : ByteList × ByteList := mkTwoLeafTree sealedId.1 sealedAliasId.1

/-! ## Row 4 Fixtures: `Nat` + `Eq` + Mis-Bound `Nat.add` (`fun _ _ => 0`) -/

def natBlockConst : Ixon.Constant :=
  let natT : Ixon.Expr := .recur 0 #[]
  ⟨.muts #[.indc ⟨false, 0, 0, 0, .sort 0,
      #[⟨false, 0, 0, 0, 0, .inherited, natT⟩,
        ⟨false, 0, 1, 0, 1, .inherited, .leanAll natT natT⟩]⟩],
    #[], #[], #[.succ .zero], #[]⟩

def natBlkAddr : Address := realConstAddr natBlockConst
def natIPrjConst : Ixon.Constant := ⟨.iPrj ⟨0, natBlkAddr⟩, #[], #[], #[], #[]⟩
def natZeroCPrjConst : Ixon.Constant := ⟨.cPrj ⟨0, 0, natBlkAddr⟩, #[], #[], #[], #[]⟩
def natSuccCPrjConst : Ixon.Constant := ⟨.cPrj ⟨0, 1, natBlkAddr⟩, #[], #[], #[], #[]⟩

def eqBlockConst : Ixon.Constant :=
  let eqTyp : Ixon.Expr :=
    .leanAll (.sort 1) (.leanAll (.var 0) (.leanAll (.var 1) (.sort 0)))
  let reflTyp : Ixon.Expr :=
    .leanAll (.sort 1) (.leanAll (.var 0)
      (.app (.app (.app (.recur 0 #[1]) (.var 1)) (.var 0)) (.var 0)))
  ⟨.muts #[.indc ⟨false, 1, 2, 1, eqTyp, #[⟨false, 1, 0, 2, 0, .inherited, reflTyp⟩]⟩],
    #[], #[], #[.zero, .var 0], #[]⟩

def eqBlkAddr : Address := realConstAddr eqBlockConst
def eqIPrjConst : Ixon.Constant := ⟨.iPrj ⟨0, eqBlkAddr⟩, #[], #[], #[], #[]⟩
def eqReflCPrjConst : Ixon.Constant := ⟨.cPrj ⟨0, 0, eqBlkAddr⟩, #[], #[], #[], #[]⟩

/-- Well-typed `Nat → Nat → Nat` definition returning `Nat.zero` (not addition).
Any non-additive body (such as multiplication) takes the same native-reduction path in
`CoreFast.reduceNatFastP` when bound to role `42` (`Nat.add`) and assumed. -/
def wrongNatAddConst : Ixon.Constant :=
  let natT : Ixon.Expr := .ref 0 #[]
  let n0 : Ixon.Expr := .ref 1 #[]
  ⟨.defn ⟨.defn, .safe, {}, 0,
      .leanAll natT (.leanAll natT natT),
      .leanLam natT (.leanLam natT n0)⟩,
    #[], #[realConstAddr natIPrjConst, realConstAddr natZeroCPrjConst], #[], #[]⟩

def natSuccExpr (n0 nSucc : Ixon.Expr) : Nat → Ixon.Expr
  | 0 => n0
  | k + 1 => .app nSucc (natSuccExpr n0 nSucc k)

def thmEq11ReflConst : Ixon.Constant :=
  let natT : Ixon.Expr := .ref 0 #[]
  let n0 : Ixon.Expr := .ref 1 #[]
  let nSucc : Ixon.Expr := .ref 2 #[]
  let eq1 : Ixon.Expr := .ref 3 #[0]
  let refl1 : Ixon.Expr := .ref 4 #[0]
  let n1 := natSuccExpr n0 nSucc 1
  let typ := .app (.app (.app eq1 natT) n1) n1
  let val := .app (.app refl1 natT) n1
  ⟨.defn ⟨.thm, .safe, {}, 0, typ, val⟩,
    #[],
    #[realConstAddr natIPrjConst, realConstAddr natZeroCPrjConst,
      realConstAddr natSuccCPrjConst, realConstAddr eqIPrjConst,
      realConstAddr eqReflCPrjConst],
    #[.succ .zero], #[]⟩

def mkAdd11EqThm (rhsVal : Nat) : Ixon.Constant :=
  let natT : Ixon.Expr := .ref 0 #[]
  let n0 : Ixon.Expr := .ref 1 #[]
  let nSucc : Ixon.Expr := .ref 2 #[]
  let eq1 : Ixon.Expr := .ref 3 #[0]
  let refl1 : Ixon.Expr := .ref 4 #[0]
  let addC : Ixon.Expr := .ref 5 #[]
  let n1 := natSuccExpr n0 nSucc 1
  let rhs := natSuccExpr n0 nSucc rhsVal
  let typ := .app (.app (.app eq1 natT) (.app (.app addC n1) n1)) rhs
  let val := .app (.app refl1 natT) rhs
  ⟨.defn ⟨.thm, .safe, {}, 0, typ, val⟩,
    #[],
    #[realConstAddr natIPrjConst, realConstAddr natZeroCPrjConst,
      realConstAddr natSuccCPrjConst, realConstAddr eqIPrjConst,
      realConstAddr eqReflCPrjConst, realConstAddr wrongNatAddConst],
    #[.succ .zero], #[]⟩

def sealedNatBlk : ByteList × ByteList := sealConst natBlockConst
def sealedNatIPrj : ByteList × ByteList := sealConst natIPrjConst
def sealedNatZeroCPrj : ByteList × ByteList := sealConst natZeroCPrjConst
def sealedNatSuccCPrj : ByteList × ByteList := sealConst natSuccCPrjConst
def sealedEqBlk : ByteList × ByteList := sealConst eqBlockConst
def sealedEqIPrj : ByteList × ByteList := sealConst eqIPrjConst
def sealedEqReflCPrj : ByteList × ByteList := sealConst eqReflCPrjConst
def sealedWrongNatAdd : ByteList × ByteList := sealConst wrongNatAddConst
def sealedThmEq11Refl : ByteList × ByteList := sealConst thmEq11ReflConst
def sealedThmAdd11Eq2 : ByteList × ByteList := sealConst (mkAdd11EqThm 2)
def sealedThmAdd11Eq0 : ByteList × ByteList := sealConst (mkAdd11EqThm 0)

-- v4 RoleTable binding Nat(0..3) and Eq(8..10); unreferenced rec slots use distinct dummies.
def natEqRoleBytes : ByteList :=
  byteListAppend (byteListOfNatList [0xE8, 0x03, 4, 7, 0]) <|
  byteListAppend sealedNatIPrj.1 <|
  .cons 1 <| byteListAppend sealedNatZeroCPrj.1 <|
  .cons 2 <| byteListAppend sealedNatSuccCPrj.1 <|
  .cons 3 <| byteListAppend sealedId.1 <|
  .cons 8 <| byteListAppend sealedEqIPrj.1 <|
  .cons 9 <| byteListAppend sealedEqReflCPrj.1 <|
  .cons 10 <| byteListAppend sealedSharedId.1 (.cons 0 .nil)

def natEqRoleAddr : ByteList := realBlake3 natEqRoleBytes

-- v4 RoleTable binding Nat(0..3), Eq(8..10), and Nat.add(42 -> wrongNatAdd) with [defeq, defeq].
def natEqAddRoleBytes : ByteList :=
  byteListAppend (byteListOfNatList [0xE8, 0x03, 4, 8, 0]) <|
  byteListAppend sealedNatIPrj.1 <|
  .cons 1 <| byteListAppend sealedNatZeroCPrj.1 <|
  .cons 2 <| byteListAppend sealedNatSuccCPrj.1 <|
  .cons 3 <| byteListAppend sealedId.1 <|
  .cons 8 <| byteListAppend sealedEqIPrj.1 <|
  .cons 9 <| byteListAppend sealedEqReflCPrj.1 <|
  .cons 10 <| byteListAppend sealedSharedId.1 <|
  .cons 42 <| byteListAppend sealedWrongNatAdd.1 <|
  byteListOfNatList [1, 42, 2, 0, 0]

def natEqAddRoleAddr : ByteList := realBlake3 natEqAddRoleBytes

def wrongNatAddTree : ByteList × ByteList := mkSingleLeafTree sealedWrongNatAdd.1

def natEqAddFrames : Frames :=
  { roles := [(natEqAddRoleAddr, natEqAddRoleBytes)]
    trees := [wrongNatAddTree, aliasIdTree]
    consts := [sealedNatBlk, sealedNatIPrj, sealedNatZeroCPrj, sealedNatSuccCPrj,
               sealedEqBlk, sealedEqIPrj, sealedEqReflCPrj, sealedWrongNatAdd,
               sealedThmAdd11Eq2, sealedThmAdd11Eq0]
    -- Tag 2 = `ReducibilityHint.regular 1` so v3 can unfold `wrongNatAdd` to verify `= 0`.
    tags := [(sealedWrongNatAdd.1, 2)] }

/-! ## Rows 5 & 28 Fixtures: Compositional `Eval` with Forged Assumed `def` -/

/-- Ill-typed `def`: `forgedFalseDef : False := Prop`. -/
def forgedFalseDefConst : Ixon.Constant :=
  ⟨.defn ⟨.defn, .safe, {}, 0, .ref 0 #[], .sort 0⟩,
    #[], #[realConstAddr falseProjConst], #[.zero], #[]⟩

/-- `evalInFalse : Type 0 := (fun (_ : False) => Prop) forgedFalseDef`. -/
def evalInFalseConst : Ixon.Constant :=
  let falseT : Ixon.Expr := .ref 0 #[]
  let fDef : Ixon.Expr := .ref 1 #[]
  ⟨.defn ⟨.defn, .safe, {}, 0, .sort 1, .app (.leanLam falseT (.sort 0)) fDef⟩,
    #[], #[realConstAddr falseProjConst, realConstAddr forgedFalseDefConst],
    #[.zero, .succ .zero], #[]⟩

/-- `evalOutProp : Type 0 := Prop`. -/
def evalOutPropConst : Ixon.Constant :=
  ⟨.defn ⟨.defn, .safe, {}, 0, .sort 1, .sort 0⟩,
    #[], #[], #[.zero, .succ .zero], #[]⟩

/-- Ill-typed `def` with mismatched domain: `False → Type 0 := fun (_ : Prop) => Prop`. -/
def forgedConstPropConst : Ixon.Constant :=
  let falseT : Ixon.Expr := .ref 0 #[]
  ⟨.defn ⟨.defn, .safe, {}, 0, .leanAll falseT (.sort 1), .leanLam (.sort 0) (.sort 0)⟩,
    #[], #[realConstAddr falseProjConst], #[.zero, .succ .zero], #[]⟩

/-- `evalInUnfold : Type 0 := forgedConstProp forgedFalseDef`. -/
def evalInUnfoldConst : Ixon.Constant :=
  ⟨.defn ⟨.defn, .safe, {}, 0, .sort 1, .app (.ref 0 #[]) (.ref 1 #[])⟩,
    #[], #[realConstAddr forgedConstPropConst, realConstAddr forgedFalseDefConst],
    #[.zero, .succ .zero], #[]⟩

def sealedForgedFalseDef : ByteList × ByteList := sealConst forgedFalseDefConst
def sealedEvalInFalse : ByteList × ByteList := sealConst evalInFalseConst
def sealedEvalOutProp : ByteList × ByteList := sealConst evalOutPropConst
def sealedForgedConstProp : ByteList × ByteList := sealConst forgedConstPropConst
def sealedEvalInUnfold : ByteList × ByteList := sealConst evalInUnfoldConst

def forgedFalseDefTree : ByteList × ByteList := mkSingleLeafTree sealedForgedFalseDef.1
def forgedBothTree : ByteList × ByteList :=
  mkTwoLeafTree sealedForgedFalseDef.1 sealedForgedConstProp.1

def forgedEvalFrames : Frames :=
  { roles := [(emptyRoleAddr, emptyRoleBytes)]
    trees := [forgedFalseDefTree, forgedBothTree]
    consts := [sealedFalseBlk, sealedFalseProj, sealedRecProj,
               sealedForgedFalseDef, sealedEvalInFalse, sealedEvalOutProp,
               sealedForgedConstProp, sealedEvalInUnfold]
    tags := [(sealedForgedConstProp.1, 2)] }

/-! ## Row 9 (S1) Fixtures: Malformed / Absent Recursor Major & `fallbackCtors` -/

def badRecNonIPrjConst : Ixon.Constant :=
  let notInd := Ixon.Expr.ref 0 #[]
  let motive := Ixon.Expr.leanAll notInd (.sort 1)
  let r : Ixon.Recursor :=
    ⟨false, false, 1, 0, 0, 1, 0,
      .leanAll motive (.leanAll notInd (.app (.var 1) (.var 0))), #[]⟩
  ⟨.recr r, #[], #[realConstAddr identity], #[.zero, .var 0], #[]⟩

def badRecSortConst : Ixon.Constant :=
  let r : Ixon.Recursor :=
    ⟨false, false, 0, 0, 0, 0, 0, .sort 0, #[]⟩
  ⟨.recr r, #[], #[], #[.zero], #[]⟩

def sealedBadRecNonIPrj : ByteList × ByteList := sealConst badRecNonIPrjConst
def sealedBadRecSort : ByteList × ByteList := sealConst badRecSortConst
def sepFalseProjTree : ByteList × ByteList := mkSingleLeafTree sealedSepFalseProj.1

def sentinelKey : Ix.Kernel.Key .anon :=
  .id (addressOfDigestWords (mkTestAddr 999))

/-- Encode `ctorKeysOfRecMajor` result: `0` = `none` (reject), `1` = `some (_ :: _)` (fallback
returned), `2` = `some []`. -/
def probeCtorKeys (st : LoadedEnv) (recC : WConstant) (r : WRec) : Nat :=
  match ctorKeysOfRecMajor default IxCCAiur.IxVM.blake3PureWords st recC r [sentinelKey] with
  | none => 0
  | some (_ :: _) => 1
  | some [] => 2

def mkSimpleWRec (typ : WExpr) : WRec :=
  { k := false, isUnsafe := false, lvls := 0, params := 0, indices := 0,
    motives := 0, minors := 0, typ := typ, rules := [] }

def dummyWDefConst : WConstant :=
  { info := .defn { kind := .defn, safety := .safe, assertsCode := 0, lvls := 0,
                    typ := .sort 0, value := .sort 0 }
    sharing := [], refs := [], univs := [.zero], binders := [] }

def dummyOneIndMutsConst : WConstant :=
  { info := .muts [.indc { isUnsafe := false, lvls := 0, params := 0, indices := 0,
                           typ := .sort 0, ctors := [] }]
    sharing := [], refs := [], univs := [.zero], binders := [] }

def mkProjWConst (info : WConstInfo) : WConstant :=
  { info := info, sharing := [], refs := [], univs := [], binders := [] }

/-! ## S9 (`CheckEnv` Containment) Fixtures -/

-- Exact mirror of `private def unownedDepStore` / `missingDepStore` (`Fixtures.lean:264-271`).
def unownedDepFrames : Frames :=
  { roles := [(emptyRoleAddr, emptyRoleBytes)]
    trees := [aliasIdTree]
    consts := [sealedId, sealedAliasId] }

def missingDepFrames : Frames :=
  { roles := [(emptyRoleAddr, emptyRoleBytes)]
    trees := [aliasIdTree]
    consts := [sealedAliasId] }

/-! ## User Axiom Fixtures -/

def userAxFalseConst : Ixon.Constant :=
  ⟨.axio ⟨false, 0, .ref 0 #[]⟩, #[], #[realConstAddr falseProjConst], #[], #[]⟩

def userAxUnsafeConst : Ixon.Constant :=
  ⟨.axio ⟨true, 0, .sort 0⟩, #[], #[], #[.zero], #[]⟩

def thmFromUserAxConst : Ixon.Constant :=
  ⟨.defn ⟨.thm, .safe, {}, 0, .ref 0 #[], .ref 1 #[]⟩,
    #[], #[realConstAddr falseProjConst, realConstAddr userAxFalseConst], #[], #[]⟩

def thmFromUnsafeAxConst : Ixon.Constant :=
  ⟨.defn ⟨.thm, .safe, {}, 0, .sort 0, .ref 0 #[]⟩,
    #[], #[realConstAddr userAxUnsafeConst], #[.zero], #[]⟩

def sealedUserAxFalse : ByteList × ByteList := sealConst userAxFalseConst
def sealedUserAxUnsafe : ByteList × ByteList := sealConst userAxUnsafeConst
def sealedThmFromUserAx : ByteList × ByteList := sealConst thmFromUserAxConst
def sealedThmFromUnsafeAx : ByteList × ByteList := sealConst thmFromUnsafeAxConst

def userAxFalseTree : ByteList × ByteList := mkSingleLeafTree sealedUserAxFalse.1
def userAxUnsafeTree : ByteList × ByteList := mkSingleLeafTree sealedUserAxUnsafe.1

def axiomFrames : Frames :=
  { roles := [(emptyRoleAddr, emptyRoleBytes)]
    trees := [userAxFalseTree, userAxUnsafeTree, idTree, emptyPadTree]
    consts := [sealedFalseBlk, sealedFalseProj, sealedRecProj, sealedId,
               sealedUserAxFalse, sealedUserAxUnsafe,
               sealedThmFromUserAx, sealedThmFromUnsafeAx] }

/-! ## Probe Harness -/

structure Probe where
  name : String
  expected : Nat
  preFix? : Option Nat := none
  note : String := ""
  exec : Unit → Option Nat

def probes : List Probe := [
  -- 1. Positive controls
  { name := "w1_ctrl_check_id", expected := 1
    exec := fun _ =>
      some (runVerifyOn ((mkStore [sealedId]).params (checkClaim 3 emptyRoleAddr sealedId.1))) },
  { name := "w1_ctrl_check_eq_refl_nat", expected := 1
    exec := fun _ =>
      let f : Frames :=
        { roles := [(natEqRoleAddr, natEqRoleBytes)]
          consts := [sealedNatBlk, sealedNatIPrj, sealedNatZeroCPrj, sealedNatSuccCPrj,
                     sealedEqBlk, sealedEqIPrj, sealedEqReflCPrj, sealedThmEq11Refl] }
      some (runVerifyOn (f.params (checkClaim 3 natEqRoleAddr sealedThmEq11Refl.1))) },
  { name := "w1_ctrl_check_sep_false_rec", expected := 1
    exec := fun _ =>
      let f : Frames := mkStore [sealedFalseFam, sealedSepFalseProj, sealedSepFalseRec]
      some (runVerifyOn (f.params (checkClaim 3 emptyRoleAddr sealedSepFalseRec.1))) },
  { name := "w1_ctrl_eval_alias_id", expected := 1
    exec := fun _ =>
      let f : Frames := mkStore [sealedId, sealedAliasId]
      some (runVerifyOn (f.params (evalClaim 3 emptyRoleAddr sealedAliasId.1 sealedId.1))) },

  -- 2. Binding control (negative controls + blocked 108-role positive)
  { name := "w1_ctrl_binding_108_positive", expected := 1
    note := "missing 108-role canonical Ixon v5 prelude + 30 evidence proofs fixture"
    exec := fun _ => none },
  { name := "w1_binding_empty_0roles_rejected", expected := 0
    exec := fun _ => some (runVerifyOn ((mkStore []).params (bindingClaim emptyRoleAddr))) },
  { name := "w1_binding_partial_8roles_rejected", expected := 0
    exec := fun _ => some (runVerifyOn (natEqAddFrames.params (bindingClaim natEqAddRoleAddr))) },
  { name := "w1_binding_wrong_validator_4", expected := 0
    exec := fun _ =>
      let c := bindingClaimRaw 4 (digestWordsToByteList specDigestWords) natEqAddRoleAddr
      some (runVerifyOn (natEqAddFrames.params c)) },
  { name := "w1_binding_wrong_spec_digest", expected := 0
    exec := fun _ =>
      let c := bindingClaimRaw 3 zeroAddr32 natEqAddRoleAddr
      some (runVerifyOn (natEqAddFrames.params c)) },

  -- 3. W1 Row 4: validator 4/11 assumed Nat.add role bound to wrong body (fun _ _ => 0)
  { name := "w1_row4_self_v3_wrong_natadd_eq2", expected := 0
    exec := fun _ =>
      some (runVerifyOn (natEqAddFrames.params
        (checkClaimFull 3 natEqAddRoleAddr none sealedThmAdd11Eq2.1 none none))) },
  { name := "w1_row4_self_v4_wrong_natadd_eq2", expected := 0
    exec := fun _ =>
      some (runVerifyOn (natEqAddFrames.params
        (checkClaimFull 4 natEqAddRoleAddr none sealedThmAdd11Eq2.1 none none))) },
  { name := "w1_row4_comp_v3_wrong_natadd_eq2", expected := 0
    exec := fun _ =>
      some (runVerifyOn (natEqAddFrames.params
        (checkClaimFull 3 natEqAddRoleAddr none sealedThmAdd11Eq2.1 (some wrongNatAddTree.1) none))) },
  { name := "w1_row4_comp_v3_wrong_natadd_eq0_ctrl", expected := 1
    exec := fun _ =>
      some (runVerifyOn (natEqAddFrames.params
        (checkClaimFull 3 natEqAddRoleAddr none sealedThmAdd11Eq0.1 (some wrongNatAddTree.1) none))) },
  { name := "w1_row4_comp_v4_wrong_natadd_eq2", expected := 0, preFix? := some 1
    note := "Row 4: v4 keeps native Nat.add reduction on assumed mis-bound role"
    exec := fun _ =>
      some (runVerifyOn (natEqAddFrames.params
        (checkClaimFull 4 natEqAddRoleAddr none sealedThmAdd11Eq2.1 (some wrongNatAddTree.1) none))) },
  { name := "w1_row4_comp_v10_wrong_natadd_eq2", expected := 0
    exec := fun _ =>
      some (runVerifyOn (natEqAddFrames.params
        (checkClaimFull 10 natEqAddRoleAddr none sealedThmAdd11Eq2.1
          (some wrongNatAddTree.1) (some aliasIdTree.1)))) },
  { name := "w1_row4_comp_v11_wrong_natadd_eq2", expected := 0, preFix? := some 1
    note := "Row 4: v11 keeps native Nat.add reduction on assumed mis-bound role"
    exec := fun _ =>
      some (runVerifyOn (natEqAddFrames.params
        (checkClaimFull 11 natEqAddRoleAddr none sealedThmAdd11Eq2.1
          (some wrongNatAddTree.1) (some aliasIdTree.1)))) },

  -- 4. W1 Rows 5 & 28: compositional Eval with forged assumed def
  { name := "w1_row28_eval_self_forged_def", expected := 0
    exec := fun _ =>
      some (runVerifyOn (forgedEvalFrames.params
        (evalClaimFull 3 emptyRoleAddr none sealedEvalInFalse.1 sealedEvalOutProp.1 none))) },
  { name := "w1_row28_eval_comp_forged_beta", expected := 0, preFix? := some 1
    note := "Row 28: compositional Eval accepts under ill-typed assumed def (False := Prop)"
    exec := fun _ =>
      some (runVerifyOn (forgedEvalFrames.params
        (evalClaimFull 3 emptyRoleAddr none sealedEvalInFalse.1 sealedEvalOutProp.1
          (some forgedFalseDefTree.1)))) },
  { name := "w1_row28_eval_comp_forged_unfold", expected := 0, preFix? := some 1
    note := "Row 28: compositional Eval unfolds ill-typed assumed def (False -> Type 0)"
    exec := fun _ =>
      some (runVerifyOn (forgedEvalFrames.params
        (evalClaimFull 3 emptyRoleAddr none sealedEvalInUnfold.1 sealedEvalOutProp.1
          (some forgedBothTree.1)))) },
  { name := "w1_row28_eval_comp_v4_rejected", expected := 0
    exec := fun _ =>
      some (runVerifyOn (forgedEvalFrames.params
        (evalClaimFull 4 emptyRoleAddr none sealedEvalInFalse.1 sealedEvalOutProp.1
          (some forgedFalseDefTree.1)))) },
  { name := "w1_row28_eval_comp_in_in_asm_rejected", expected := 0
    exec := fun _ =>
      let t := mkTwoLeafTree sealedForgedFalseDef.1 sealedEvalInFalse.1
      let f : Frames := { forgedEvalFrames with trees := t :: forgedEvalFrames.trees }
      some (runVerifyOn (f.params
        (evalClaimFull 3 emptyRoleAddr none sealedEvalInFalse.1 sealedEvalOutProp.1 (some t.1)))) },

  -- 5. W1 Row 9 (S1): ctorKeysOfRecMajor fallbackCtors (direct) + standalone rec (verify)
  { name := "w1_row9_ctorKeys_no_ref_major_3562", expected := 0, preFix? := some 1
    note := "ClaimVerify.ctorKeysOfRecMajor:3562 returns some fallbackCtors"
    exec := fun _ =>
      let r := mkSimpleWRec (.sort 0)
      let recC : WConstant :=
        { info := .recr r, sharing := [], refs := [], univs := [.zero], binders := [] }
      some (probeCtorKeys default recC r) },
  { name := "w1_row9_ctorKeys_absent_iprj_3565", expected := 0, preFix? := some 1
    note := "ClaimVerify.ctorKeysOfRecMajor:3565 returns some fallbackCtors"
    exec := fun _ =>
      let r := mkSimpleWRec (.all (.ref 0 .nil) (.sort 0))
      let recC : WConstant :=
        { info := .recr r, sharing := [], refs := [mkTestAddr 501], univs := [.zero], binders := [] }
      some (probeCtorKeys default recC r) },
  { name := "w1_row9_ctorKeys_non_iprj_major_3578", expected := 0, preFix? := some 1
    note := "ClaimVerify.ctorKeysOfRecMajor:3578 returns some fallbackCtors"
    exec := fun _ =>
      let defnA := mkTestAddr 502
      let r := mkSimpleWRec (.all (.ref 0 .nil) (.sort 0))
      let recC : WConstant :=
        { info := .recr r, sharing := [], refs := [defnA], univs := [.zero], binders := [] }
      let st : LoadedEnv := recordLoadedConst { addr := defnA, c := dummyWDefConst, hintTag := 0 } default
      some (probeCtorKeys st recC r) },
  { name := "w1_row9_ctorKeys_absent_mblock_3570", expected := 0
    exec := fun _ =>
      let iprjA := mkTestAddr 503
      let blkA := mkTestAddr 504
      let r := mkSimpleWRec (.all (.ref 0 .nil) (.sort 0))
      let recC : WConstant :=
        { info := .recr r, sharing := [], refs := [iprjA], univs := [.zero], binders := [] }
      let st : LoadedEnv :=
        recordLoadedConst { addr := iprjA, c := mkProjWConst (.iPrj 0 blkA), hintTag := 0 } default
      some (probeCtorKeys st recC r) },
  { name := "w1_row9_ctorKeys_non_muts_mblock_3577", expected := 0
    exec := fun _ =>
      let iprjA := mkTestAddr 505
      let blkA := mkTestAddr 506
      let r := mkSimpleWRec (.all (.ref 0 .nil) (.sort 0))
      let recC : WConstant :=
        { info := .recr r, sharing := [], refs := [iprjA], univs := [.zero], binders := [] }
      let st : LoadedEnv :=
        recordLoadedConst { addr := iprjA, c := mkProjWConst (.iPrj 0 blkA), hintTag := 0 }
          (recordLoadedConst { addr := blkA, c := dummyWDefConst, hintTag := 0 } default)
      some (probeCtorKeys st recC r) },
  { name := "w1_row9_ctorKeys_oob_mpos_3575", expected := 0
    exec := fun _ =>
      let iprjA := mkTestAddr 507
      let blkA := mkTestAddr 508
      let r := mkSimpleWRec (.all (.ref 0 .nil) (.sort 0))
      let recC : WConstant :=
        { info := .recr r, sharing := [], refs := [iprjA], univs := [.zero], binders := [] }
      let st : LoadedEnv :=
        recordLoadedConst { addr := iprjA, c := mkProjWConst (.iPrj 1 blkA), hintTag := 0 }
          (recordLoadedConst { addr := blkA, c := dummyOneIndMutsConst, hintTag := 0 } default)
      some (probeCtorKeys st recC r) },
  { name := "w1_row9_verify_rec_absent_major_iprj", expected := 0
    exec := fun _ =>
      let f : Frames := mkStore [sealedSepFalseRec]
      some (runVerifyOn (f.params (checkClaim 3 emptyRoleAddr sealedSepFalseRec.1))) },
  { name := "w1_row9_verify_rec_absent_major_block", expected := 0
    exec := fun _ =>
      let f : Frames := mkStore [sealedSepFalseProj, sealedSepFalseRec]
      some (runVerifyOn (f.params (checkClaim 3 emptyRoleAddr sealedSepFalseRec.1))) },
  { name := "w1_row9_verify_rec_non_iprj_major", expected := 0
    exec := fun _ =>
      let f : Frames := mkStore [sealedId, sealedBadRecNonIPrj]
      some (runVerifyOn (f.params (checkClaim 3 emptyRoleAddr sealedBadRecNonIPrj.1))) },
  { name := "w1_row9_verify_rec_sort_major", expected := 0
    exec := fun _ =>
      let f : Frames := mkStore [sealedBadRecSort]
      some (runVerifyOn (f.params (checkClaim 3 emptyRoleAddr sealedBadRecSort.1))) },
  { name := "w1_row9_verify_rec_assumed_absent_v3", expected := 0
    exec := fun _ =>
      let f : Frames :=
        { roles := [(emptyRoleAddr, emptyRoleBytes)]
          trees := [sepFalseProjTree]
          consts := [sealedSepFalseRec] }
      some (runVerifyOn (f.params
        (checkClaimFull 3 emptyRoleAddr none sealedSepFalseRec.1 (some sepFalseProjTree.1) none))) },
  { name := "w1_row9_verify_rec_assumed_absent_v4", expected := 0
    exec := fun _ =>
      let f : Frames :=
        { roles := [(emptyRoleAddr, emptyRoleBytes)]
          trees := [sepFalseProjTree]
          consts := [sealedSepFalseRec] }
      some (runVerifyOn (f.params
        (checkClaimFull 4 emptyRoleAddr none sealedSepFalseRec.1 (some sepFalseProjTree.1) none))) },

  -- 6. W1 S9: CheckEnv unownedDepStore control (optAsm = none vs some)
  { name := "w1_s9_checkenv_unowned_dep_optasm_none", expected := 0, preFix? := some 1
    note := "S9: prepareCheckEnvStore uses strictOwned = pAsm.hasAddr = false"
    exec := fun _ =>
      some (runVerifyOn (unownedDepFrames.params
        (checkEnvClaim 3 emptyRoleAddr aliasIdTree.1 none))) },
  { name := "w1_s9_checkenv_missing_dep_optasm_none", expected := 0
    exec := fun _ =>
      some (runVerifyOn (missingDepFrames.params
        (checkEnvClaim 3 emptyRoleAddr aliasIdTree.1 none))) },
  { name := "w1_s9_checkenv_unowned_dep_other_asm", expected := 0
    exec := fun _ =>
      let f : Frames :=
        { unownedDepFrames with
          trees := [aliasIdTree, sharedIdTree]
          consts := [sealedId, sealedSharedId, sealedAliasId] }
      some (runVerifyOn (f.params
        (checkEnvClaim 3 emptyRoleAddr aliasIdTree.1 (some sharedIdTree.1)))) },
  { name := "w1_s9_checkenv_closed_ctrl", expected := 1
    exec := fun _ =>
      let f : Frames := { unownedDepFrames with trees := [idAndAliasTree] }
      some (runVerifyOn (f.params
        (checkEnvClaim 3 emptyRoleAddr idAndAliasTree.1 none))) },
  { name := "w1_s9_checkenv_frontier_asm_ctrl", expected := 1
    exec := fun _ =>
      let f : Frames := { unownedDepFrames with trees := [aliasIdTree, idTree] }
      some (runVerifyOn (f.params
        (checkEnvClaim 3 emptyRoleAddr aliasIdTree.1 (some idTree.1)))) },

  -- 7. Owned user axiom vs compositional assumed user axiom (axioms = none vs some)
  { name := "w1_ax_owned_self_axioms_none", expected := 0
    exec := fun _ =>
      some (runVerifyOn (axiomFrames.params
        (checkClaimFull 3 emptyRoleAddr none sealedUserAxFalse.1 none none))) },
  { name := "w1_ax_owned_self_axioms_some_listed", expected := 0
    exec := fun _ =>
      some (runVerifyOn (axiomFrames.params
        (checkClaimFull 3 emptyRoleAddr (some userAxFalseTree.1) sealedUserAxFalse.1 none none))) },
  { name := "w1_ax_owned_thm_self_axioms_listed", expected := 0
    exec := fun _ =>
      some (runVerifyOn (axiomFrames.params
        (checkClaimFull 3 emptyRoleAddr (some userAxFalseTree.1) sealedThmFromUserAx.1 none none))) },
  { name := "w1_ax_self_axioms_tree_unloaded", expected := 0
    exec := fun _ =>
      let f : Frames := { axiomFrames with trees := [] }
      some (runVerifyOn (f.params
        (checkClaimFull 3 emptyRoleAddr (some userAxFalseTree.1) sealedId.1 none none))) },
  { name := "w1_ax_owned_comp_v3_axioms_none", expected := 0
    exec := fun _ =>
      some (runVerifyOn (axiomFrames.params
        (checkClaimFull 3 emptyRoleAddr none sealedThmFromUserAx.1 (some idTree.1) none))) },
  { name := "w1_ax_assumed_comp_v3_axioms_none", expected := 0, preFix? := some 1
    note := "buildAssumedSingletonCis installs assumed .axio even when ctx.axioms = none"
    exec := fun _ =>
      some (runVerifyOn (axiomFrames.params
        (checkClaimFull 3 emptyRoleAddr none sealedThmFromUserAx.1 (some userAxFalseTree.1) none))) },
  { name := "w1_ax_assumed_comp_v3_axioms_disjoint", expected := 0, preFix? := some 1
    note := "axiomsTreeOkStore authenticates axiomsAddr without checking membership"
    exec := fun _ =>
      some (runVerifyOn (axiomFrames.params
        (checkClaimFull 3 emptyRoleAddr (some idTree.1) sealedThmFromUserAx.1
          (some userAxFalseTree.1) none))) },
  { name := "w1_ax_assumed_comp_v3_axioms_empty", expected := 0, preFix? := some 1
    note := "axiomsTreeOkStore accepts empty tag-1 pad tree without checking membership"
    exec := fun _ =>
      some (runVerifyOn (axiomFrames.params
        (checkClaimFull 3 emptyRoleAddr (some emptyPadTree.1) sealedThmFromUserAx.1
          (some userAxFalseTree.1) none))) },
  { name := "w1_ax_assumed_comp_v3_axioms_listed", expected := 1
    exec := fun _ =>
      some (runVerifyOn (axiomFrames.params
        (checkClaimFull 3 emptyRoleAddr (some userAxFalseTree.1) sealedThmFromUserAx.1
          (some userAxFalseTree.1) none))) },
  { name := "w1_ax_assumed_comp_v4_axioms_none", expected := 0, preFix? := some 1
    note := "buildAssumedSingletonCis installs assumed .axio on v4 with ctx.axioms = none"
    exec := fun _ =>
      some (runVerifyOn (axiomFrames.params
        (checkClaimFull 4 emptyRoleAddr none sealedThmFromUserAx.1 (some userAxFalseTree.1) none))) },
  { name := "w1_ax_assumed_unsafe_rejected", expected := 0
    exec := fun _ =>
      some (runVerifyOn (axiomFrames.params
        (checkClaimFull 3 emptyRoleAddr none sealedThmFromUnsafeAx.1
          (some userAxUnsafeTree.1) none))) }
]

def run : IO Unit := do
  IO.println "| case | expected | actual | status |"
  IO.println "| --- | --- | --- | --- |"
  let mut passed : Nat := 0
  let mut divergences : Nat := 0
  let mut skipped : Nat := 0
  let mut hardFails : Nat := 0
  for p in probes do
    match p.exec () with
    | none =>
      skipped := skipped + 1
      let statusStr := if p.note.isEmpty then "BLOCKED" else s!"BLOCKED: {p.note}"
      IO.println s!"| {p.name} | {p.expected} | SKIP | {statusStr} |"
    | some actual =>
      let (label, isFail, isDiv) :=
        if actual == p.expected then
          match p.preFix? with
          | none => ("PASS", false, false)
          | some _ => ("PASS (fixed)", false, false)
        else
          match p.preFix? with
          | some pf =>
            if actual == pf then ("KNOWN-DIVERGENCE", false, true)
            else ("FAIL", true, false)
          | none => ("FAIL", true, false)
      if isFail then hardFails := hardFails + 1
      else if isDiv then divergences := divergences + 1
      else passed := passed + 1
      let expStr := match p.preFix? with
        | none => s!"{p.expected}"
        | some pf => s!"{p.expected} (pre-fix {pf})"
      let statusStr :=
        if !p.note.isEmpty && (isDiv || isFail) then s!"{label}: {p.note}"
        else label
      IO.println s!"| {p.name} | {expStr} | {actual} | {statusStr} |"
  IO.println ""
  IO.println s!"Summary: {passed} pass, {divergences} known-divergence, {skipped} blocked, {hardFails} fail"
  if hardFails > 0 then
    throw (IO.userError s!"AdversarialW1: {hardFails} unexpected failure(s)")

end AdvW1

#eval show IO Unit from do
  if (← IO.getEnv "E1_DRY") == some "1" then return
  AdvW1.run
