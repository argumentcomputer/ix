import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.Fixtures
import IxCK.Ixon.Codec
import IxCK.Fixtures.IxonFixtures

/-! # Track G Byte-Level & Framing Adversarial Probes (`IxCCAiur/tests/AdversarialWire.lean`)

Adversarial wire, framing, indexing, and range-precondition probes against the shipped
pure verifier `IxCCAiur.IxVM.verify`:

1. Positive controls (`Check` v3, `Check` v10 with `eval_root`, `Contains` v0, `Check` with `Nat` blob).
2. Empty, truncated, and trailing-byte claims across `Check`, `Contains`, `Eval`, and `Binding`.
3. Unknown and retired claim tags (including `0xE2` tree tag and retired variant 9 `0xE8 0x01`).
4. Unsupported claim format versions (`format ≠ 4`).
5. Invalid validators (`∉ {0, 3, 4, 10, 11}`) and cross-variant valid-elsewhere validators.
6. `optAsm` and `optAxioms` tags outside `{0, 1}`, plus truncated `optAsm` payloads.
7. Validators `10`/`11` with missing, truncated, trailing, unloaded, or empty `eval_root`.
8. Duplicate keys in `VerifyParams.{consts, blobs, roles, trees}` (probing `blobTrieInsert`
   last-write-wins behavior in `PureVerify.blobTrieOfList`).
9. Oversized, `≥ 2^32`, `≥ 2^64` overflow, invalid-code, and truncated `TagN(0)`/`TagN(2)`/`TagN(4)`
   lengths inside BLAKE3-authenticated constants and claim headers.
10. Digest words `d0..d7 ≥ 2^32` (and `≥ 2^64`), plus `VerifyParams.consts` keys with `w0 ≥ 2^32`.
11. `ByteList` elements `≥ 256` violating `PartitionGlue.ParamsByteListOk` (contrasting
    `Blake3Linear.takeWord4`'s `Nat.mod _ 256` with unchecked `Wire.packWordLE` and
    `IxonWire.takeNatChunk4`).
12. `AssumptionTree` (`0xE2`) malformed framing and depth-4097 right-spine tree exceeding
    `Ix.AssumptionTree.maxDepth = 4096` (`PureVerify.loadAssumptionTreeStore` passes
    `wireParseFuel = 2^62 - 1`).
13. `tag 1` empty `AssumptionTree` (`optAsm = some zeroDigestWords`) at validator `4`.

All hashing uses pure-Lean BLAKE3 (`Blake3.Pure` / `Blake3Linear`); no `--load-dynlib` is required.
Set `E1_DRY=1` to elaborate without executing the `#eval` runner.

Run from the repository root:

```
lake -d IxCCAiur env lean -DwarningAsError=true IxCCAiur/tests/AdversarialWire.lean
```
-/

set_option autoImplicit false

namespace AdvWire

open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify
open IxCCAiur.IxVM.Fixtures
open Tests.Ix.Kernel.IxonFixtures

/-! ## Helpers -/

def byteListTake : Nat → ByteList → ByteList
  | 0, _ => .nil
  | _, .nil => .nil
  | n + 1, .cons b rest => .cons b (byteListTake n rest)

def byteListDropLast (k : Nat) (bs : ByteList) : ByteList :=
  byteListTake (byteListLen bs - k) bs

def byteListMap (f : Nat → Nat) : ByteList → ByteList
  | .nil => .nil
  | .cons b rest => .cons (f b) (byteListMap f rest)

def byteListBumpHead (delta : Nat) : ByteList → ByteList
  | .nil => .nil
  | .cons b rest => .cons (b + delta) rest

def optAddrBytes : Option ByteList → ByteList
  | none => .cons 0 .nil
  | some a => .cons 1 a

def mkCtxWithAxioms (bindingAddr : ByteList) (axTail : ByteList) : ByteList :=
  prependDigestWords specDigestWords (byteListAppend bindingAddr axTail)

def mkCheckRaw (tagBytes : List Nat) (fmt validator : Nat) (bindingAddr : ByteList)
    (axTail target asmAndTrail : ByteList) : ByteList :=
  byteListAppend (byteListOfNatList (tagBytes ++ [fmt, validator]))
    (byteListAppend (mkCtxWithAxioms bindingAddr axTail)
      (byteListAppend target asmAndTrail))

def checkClaimV (validator : Nat) (bindingAddr target : ByteList)
    (asmR? : Option ByteList := none) (evalR? : Option ByteList := none) : ByteList :=
  let tail := match evalR? with
    | none => optAddrBytes asmR?
    | some e => byteListAppend (optAddrBytes asmR?) e
  mkCheckRaw [228] 4 validator bindingAddr (.cons 0 .nil) target tail

def checkEnvClaimV (validator : Nat) (bindingAddr ownedR : ByteList)
    (asmR? : Option ByteList := none) (evalR? : Option ByteList := none) : ByteList :=
  let tail := match evalR? with
    | none => optAddrBytes asmR?
    | some e => byteListAppend (optAddrBytes asmR?) e
  byteListAppend (byteListOfNatList [229, 4, validator])
    (byteListAppend (mkClaimCtxBytes bindingAddr) (byteListAppend ownedR tail))

def containsClaim (fmt validator : Nat) (treeRoot leaf : ByteList) : ByteList :=
  byteListAppend (byteListOfNatList [231, fmt, validator]) (byteListAppend treeRoot leaf)

def revealDefnKindClaim (validator : Nat) (constAddr : ByteList) (kindCode : Nat) : ByteList :=
  byteListAppend (byteListOfNatList [230, 4, validator])
    (byteListAppend constAddr (byteListOfNatList [0, 1, kindCode, 0]))

def bindingClaimV (validator : Nat) (specBytes bindingAddr : ByteList) : ByteList :=
  byteListAppend (byteListOfNatList [232, 2, 4, validator])
    (byteListAppend specBytes bindingAddr)

def verifyWithDigest (p : IxCCAiur.IxVM.VerifyParams) (d : DigestWords) : Nat :=
  IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7

/-- Shift 1 unit of carry from a higher byte of the first eligible LE 32-bit word into the
immediately lower byte (`b_i + 256`, `b_{i+1}` instead of `b_i`, `b_{i+1} + 1`).
Preserves `Wire.packWordLE` while changing the `mod 256` bytes hashed by `Blake3Linear`. -/
def smuggleCarryWords : ByteList → ByteList
  | .cons b0 (.cons (b1 + 1) (.cons b2 (.cons b3 rest))) =>
    .cons (b0 + 256) (.cons b1 (.cons b2 (.cons b3 rest)))
  | .cons b0 (.cons b1 (.cons (b2 + 1) (.cons b3 rest))) =>
    .cons b0 (.cons (b1 + 256) (.cons b2 (.cons b3 rest)))
  | .cons b0 (.cons b1 (.cons b2 (.cons (b3 + 1) rest))) =>
    .cons b0 (.cons b1 (.cons (b2 + 256) (.cons b3 rest)))
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 rest))) =>
    .cons b0 (.cons b1 (.cons b2 (.cons b3 (smuggleCarryWords rest))))
  | other => other

def mkSingleLeafTree (leaf : ByteList) : ByteList × ByteList :=
  (realBlake3 (.cons 0 leaf), .cons 226 (.cons 0 leaf))

def emptyPadTree : ByteList × ByteList :=
  (zeroAddr32, byteListOfNatList [226, 1])

def padNodeTree : ByteList × ByteList :=
  let h := IxCCAiur.IxVM.hashNode65Pure zeroDigestWords zeroDigestWords
  (digestWordsToByteList h, byteListOfNatList [226, 2, 1, 1])

/-- Tail-recursive builder for a right-leaning `0xE2` spine tree with `depth` internal
`node(pad, _)` levels terminating at `leaf`. -/
def mkSpineTreeAux : Nat → DigestWords → ByteList → DigestWords × ByteList
  | 0, h, body => (h, .cons 226 body)
  | k + 1, h, body =>
    mkSpineTreeAux k (IxCCAiur.IxVM.hashNode65Pure zeroDigestWords h) (.cons 2 (.cons 1 body))

def mkSpineTree (depth : Nat) (leaf : ByteList) : DigestWords × ByteList :=
  let leafW := digestWordsOfByteList leaf
  mkSpineTreeAux depth (IxCCAiur.IxVM.hashLeaf33Pure leafW) (.cons 0 leaf)

/-! ## Sealed Fixtures -/

def sealedId : ByteList × ByteList := sealConst identity

def aliasIdConst : Ixon.Constant :=
  { identity with
    info := .defn ⟨.defn, .safe, {}, 1, idType, .ref 0 #[0]⟩
    refs := #[realConstAddr identity] }

def sealedAliasId : ByteList × ByteList := sealConst aliasIdConst

def idTree : ByteList × ByteList := mkSingleLeafTree sealedId.1
def idFrames : Frames := mkStore [sealedId]
def validCheckIdClaim : ByteList := checkClaim 3 emptyRoleAddr sealedId.1
def validContainsIdClaim : ByteList := containsClaim 4 0 idTree.1 sealedId.1
def validEvalClaim : ByteList := evalClaim 3 emptyRoleAddr sealedAliasId.1 sealedId.1
def evalFrames : Frames := mkStore [sealedId, sealedAliasId]

-- Minimal `Nat` basis (recursor synthesized by `basisRecFallback?`) plus a `Nat` literal `1`
-- so `blobs` duplicate-key and `≥ 256` probes actually read and authenticate a blob entry.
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

def sealedNatBlk : ByteList × ByteList := sealConst natBlockConst
def sealedNatIPrj : ByteList × ByteList := sealConst natIPrjConst
def sealedNatZeroCPrj : ByteList × ByteList := sealConst natZeroCPrjConst
def sealedNatSuccCPrj : ByteList × ByteList := sealConst natSuccCPrjConst

def natRoleBytes : ByteList :=
  byteListAppend (byteListOfNatList [0xE8, 0x03, 4, 4, 0]) <|
  byteListAppend sealedNatIPrj.1 <|
  .cons 1 <| byteListAppend sealedNatZeroCPrj.1 <|
  .cons 2 <| byteListAppend sealedNatSuccCPrj.1 <|
  .cons 3 <| byteListAppend sealedId.1 (.cons 0 .nil)

def natRoleAddr : ByteList := realBlake3 natRoleBytes

def natOneBlobBytes : ByteList := .cons 1 .nil
def natOneBlobAddr : ByteList := realBlake3 natOneBlobBytes
def natOneBlobIxonAddr : Address := ⟨byteArrayOfByteList natOneBlobAddr⟩

def natOneDefConst : Ixon.Constant :=
  ⟨.defn ⟨.defn, .safe, {}, 0, .ref 1 #[], .nat 0⟩,
    #[], #[natOneBlobIxonAddr, realConstAddr natIPrjConst], #[.zero], #[]⟩

def sealedNatOneDef : ByteList × ByteList := sealConst natOneDefConst

def natLitFrames : Frames :=
  { roles := [(natRoleAddr, natRoleBytes)]
    blobs := [(natOneBlobAddr, natOneBlobBytes)]
    consts := [sealedNatBlk, sealedNatIPrj, sealedNatZeroCPrj, sealedNatSuccCPrj, sealedNatOneDef] }

def validNatLitClaim : ByteList := checkClaim 3 natRoleAddr sealedNatOneDef.1

def sealRawConst (raw : ByteList) : ByteList × ByteList :=
  (realBlake3 raw, raw)

def checkRawConst (raw : ByteList) : Nat :=
  let (addr, bs) := sealRawConst raw
  let f : Frames := mkStore [(addr, bs)]
  runVerifyOn (f.params (checkClaim 3 emptyRoleAddr addr))

def two64 : Nat := 18446744073709551616
def badPayload : ByteList := .cons 0xFF .nil

/-! ## Probe Harness -/

structure Probe where
  name : String
  expected : Nat
  preFix? : Option Nat := none
  note : String := ""
  exec : Unit → Nat

def probes : List Probe := [
  -- 1. Positive controls
  { name := "ctrl_check_id_v3", expected := 1
    exec := fun _ => runVerifyOn (idFrames.params validCheckIdClaim) },
  { name := "ctrl_contains_id_v0", expected := 1
    exec := fun _ =>
      let f : Frames := { trees := [idTree] }
      runVerifyOn (f.params validContainsIdClaim) },
  { name := "ctrl_reveal_id_v0", expected := 1
    exec := fun _ =>
      let f : Frames := { consts := [sealedId] }
      runVerifyOn (f.params (revealDefnKindClaim 0 sealedId.1 0)) },
  { name := "ctrl_check_v10_evalroot", expected := 1
    exec := fun _ =>
      let f : Frames := { idFrames with trees := [idTree] }
      runVerifyOn (f.params (checkClaimV 10 emptyRoleAddr sealedId.1 none (some idTree.1))) },
  { name := "ctrl_check_nat_lit_blob", expected := 1
    exec := fun _ => runVerifyOn (natLitFrames.params validNatLitClaim) },
  { name := "ctrl_eval_alias_id", expected := 1
    exec := fun _ => runVerifyOn (evalFrames.params validEvalClaim) },

  -- 2. Empty / truncated / trailing-byte claims
  { name := "wire_empty_claim", expected := 0
    exec := fun _ => runVerifyOn (idFrames.params .nil) },
  { name := "wire_trunc_1b", expected := 0
    exec := fun _ => runVerifyOn (idFrames.params (byteListOfNatList [228])) },
  { name := "wire_trunc_2b", expected := 0
    exec := fun _ => runVerifyOn (idFrames.params (byteListOfNatList [228, 4])) },
  { name := "wire_trunc_hdr_only", expected := 0
    exec := fun _ => runVerifyOn (idFrames.params (byteListOfNatList [228, 4, 3])) },
  { name := "wire_trunc_ctx_spec_only", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (byteListAppend (byteListOfNatList [228, 4, 3])
        (digestWordsToByteList specDigestWords))) },
  { name := "wire_trunc_check_minus1", expected := 0
    exec := fun _ => runVerifyOn (idFrames.params (byteListDropLast 1 validCheckIdClaim)) },
  { name := "wire_trunc_check_minus2", expected := 0
    exec := fun _ => runVerifyOn (idFrames.params (byteListDropLast 2 validCheckIdClaim)) },
  { name := "wire_trunc_binding_tag_1b", expected := 0
    exec := fun _ => runVerifyOn (idFrames.params (byteListOfNatList [232])) },
  { name := "wire_trunc_contains_minus1", expected := 0
    exec := fun _ =>
      let f : Frames := { trees := [idTree] }
      runVerifyOn (f.params (byteListDropLast 1 validContainsIdClaim)) },
  { name := "wire_trailing_1b_check_v3", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (byteListAppend validCheckIdClaim (.cons 0 .nil))) },
  { name := "wire_trailing_32b_check_v4", expected := 0
    exec := fun _ =>
      let c := byteListAppend (checkClaim 4 emptyRoleAddr sealedId.1) idTree.1
      let f : Frames := { idFrames with trees := [idTree] }
      runVerifyOn (f.params c) },
  { name := "wire_trailing_1b_contains", expected := 0
    exec := fun _ =>
      let f : Frames := { trees := [idTree] }
      runVerifyOn (f.params (byteListAppend validContainsIdClaim (.cons 0 .nil))) },
  { name := "wire_trailing_1b_eval", expected := 0
    exec := fun _ =>
      runVerifyOn (evalFrames.params (byteListAppend validEvalClaim (.cons 0 .nil))) },

  -- 3. Unknown / retired claim tags
  { name := "wire_tag_0", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (mkCheckRaw [0] 4 3 emptyRoleAddr (.cons 0 .nil) sealedId.1 (.cons 0 .nil))) },
  { name := "wire_tag_224_v0", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (mkCheckRaw [224] 4 3 emptyRoleAddr (.cons 0 .nil) sealedId.1 (.cons 0 .nil))) },
  { name := "wire_tag_225_v1", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (mkCheckRaw [225] 4 3 emptyRoleAddr (.cons 0 .nil) sealedId.1 (.cons 0 .nil))) },
  { name := "wire_tag_226_atree", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (mkCheckRaw [226] 4 3 emptyRoleAddr (.cons 0 .nil) sealedId.1 (.cons 0 .nil))) },
  { name := "wire_tag_232_0_v8", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (mkCheckRaw [232, 0] 4 3 emptyRoleAddr (.cons 0 .nil) sealedId.1 (.cons 0 .nil))) },
  { name := "wire_tag_232_1_retired_v9", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (mkCheckRaw [232, 1] 4 3 emptyRoleAddr (.cons 0 .nil) sealedId.1 (.cons 0 .nil))) },
  { name := "wire_tag_232_3_v11", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (mkCheckRaw [232, 3] 4 3 emptyRoleAddr (.cons 0 .nil) sealedId.1 (.cons 0 .nil))) },
  { name := "wire_tag_236_wide_tagn4", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (mkCheckRaw [0xEC, 0x00, 0x00] 4 3 emptyRoleAddr (.cons 0 .nil) sealedId.1 (.cons 0 .nil))) },
  { name := "wire_tag_255", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (mkCheckRaw [255] 4 3 emptyRoleAddr (.cons 0 .nil) sealedId.1 (.cons 0 .nil))) },

  -- 4. format ≠ 4
  { name := "wire_fmt_0_check", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (mkCheckRaw [228] 0 3 emptyRoleAddr (.cons 0 .nil) sealedId.1 (.cons 0 .nil))) },
  { name := "wire_fmt_3_check", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (mkCheckRaw [228] 3 3 emptyRoleAddr (.cons 0 .nil) sealedId.1 (.cons 0 .nil))) },
  { name := "wire_fmt_5_check", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (mkCheckRaw [228] 5 3 emptyRoleAddr (.cons 0 .nil) sealedId.1 (.cons 0 .nil))) },
  { name := "wire_fmt_255_check", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (mkCheckRaw [228] 255 3 emptyRoleAddr (.cons 0 .nil) sealedId.1 (.cons 0 .nil))) },
  { name := "wire_fmt_3_contains", expected := 0
    exec := fun _ =>
      let f : Frames := { trees := [idTree] }
      runVerifyOn (f.params (containsClaim 3 0 idTree.1 sealedId.1)) },

  -- 5. Bad validator ∉ {0, 3, 4, 10, 11} and cross-variant validators
  { name := "wire_val_check_0", expected := 0
    exec := fun _ => runVerifyOn (idFrames.params (checkClaim 0 emptyRoleAddr sealedId.1)) },
  { name := "wire_val_check_1", expected := 0
    exec := fun _ => runVerifyOn (idFrames.params (checkClaim 1 emptyRoleAddr sealedId.1)) },
  { name := "wire_val_check_2", expected := 0
    exec := fun _ => runVerifyOn (idFrames.params (checkClaim 2 emptyRoleAddr sealedId.1)) },
  { name := "wire_val_check_5", expected := 0
    exec := fun _ => runVerifyOn (idFrames.params (checkClaim 5 emptyRoleAddr sealedId.1)) },
  { name := "wire_val_check_9", expected := 0
    exec := fun _ => runVerifyOn (idFrames.params (checkClaim 9 emptyRoleAddr sealedId.1)) },
  { name := "wire_val_check_12", expected := 0
    exec := fun _ => runVerifyOn (idFrames.params (checkClaim 12 emptyRoleAddr sealedId.1)) },
  { name := "wire_val_check_255", expected := 0
    exec := fun _ => runVerifyOn (idFrames.params (checkClaim 255 emptyRoleAddr sealedId.1)) },
  { name := "wire_val_contains_3", expected := 0
    exec := fun _ =>
      let f : Frames := { trees := [idTree] }
      runVerifyOn (f.params (containsClaim 4 3 idTree.1 sealedId.1)) },
  { name := "wire_val_reveal_3", expected := 0
    exec := fun _ =>
      let f : Frames := { consts := [sealedId] }
      runVerifyOn (f.params (revealDefnKindClaim 3 sealedId.1 0)) },
  { name := "wire_val_eval_4", expected := 0
    exec := fun _ =>
      runVerifyOn (evalFrames.params (evalClaim 4 emptyRoleAddr sealedAliasId.1 sealedId.1)) },
  { name := "wire_val_checkenv_2", expected := 0
    exec := fun _ =>
      let f : Frames := { idFrames with trees := [idTree] }
      runVerifyOn (f.params (checkEnvClaim 2 emptyRoleAddr idTree.1 none)) },
  { name := "wire_val_binding_4", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (bindingClaimV 4 (digestWordsToByteList specDigestWords) emptyRoleAddr)) },

  -- 6. optAsm / optAxioms tag ∉ {0, 1}
  { name := "wire_optasm_tag_2", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (mkCheckRaw [228] 4 3 emptyRoleAddr (.cons 0 .nil) sealedId.1 (.cons 2 .nil))) },
  { name := "wire_optasm_tag_255", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (mkCheckRaw [228] 4 3 emptyRoleAddr (.cons 0 .nil) sealedId.1 (.cons 255 .nil))) },
  { name := "wire_optasm_tag_1_trunc31", expected := 0
    exec := fun _ =>
      let tail := .cons 1 (byteListTake 31 idTree.1)
      let f : Frames := { idFrames with trees := [idTree] }
      runVerifyOn (f.params (mkCheckRaw [228] 4 3 emptyRoleAddr (.cons 0 .nil) sealedId.1 tail)) },
  { name := "wire_optax_tag_2", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (mkCheckRaw [228] 4 3 emptyRoleAddr (.cons 2 .nil) sealedId.1 (.cons 0 .nil))) },
  { name := "wire_checkenv_optasm_tag_2", expected := 0
    exec := fun _ =>
      let f : Frames := { idFrames with trees := [idTree] }
      let c := byteListAppend (byteListOfNatList [229, 4, 3])
        (byteListAppend (mkClaimCtxBytes emptyRoleAddr) (byteListAppend idTree.1 (.cons 2 .nil)))
      runVerifyOn (f.params c) },

  -- 7. Validator 10/11 missing or empty eval_root
  { name := "wire_v10_missing_evalroot", expected := 0
    exec := fun _ => runVerifyOn (idFrames.params (checkClaimV 10 emptyRoleAddr sealedId.1 none none)) },
  { name := "wire_v11_missing_evalroot", expected := 0
    exec := fun _ => runVerifyOn (idFrames.params (checkClaimV 11 emptyRoleAddr sealedId.1 none none)) },
  { name := "wire_v10_trunc31_evalroot", expected := 0
    exec := fun _ =>
      let f : Frames := { idFrames with trees := [idTree] }
      let c := checkClaimV 10 emptyRoleAddr sealedId.1 none (some (byteListTake 31 idTree.1))
      runVerifyOn (f.params c) },
  { name := "wire_v10_trailing_after_evalroot", expected := 0
    exec := fun _ =>
      let f : Frames := { idFrames with trees := [idTree] }
      let c := checkClaimV 10 emptyRoleAddr sealedId.1 none (some (byteListAppend idTree.1 (.cons 0 .nil)))
      runVerifyOn (f.params c) },
  { name := "wire_v10_unloaded_evalroot", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (checkClaimV 10 emptyRoleAddr sealedId.1 none (some idTree.1))) },
  { name := "wire_v10_empty_evalroot_pad", expected := 0
    exec := fun _ =>
      let f : Frames := { idFrames with trees := [emptyPadTree] }
      runVerifyOn (f.params (checkClaimV 10 emptyRoleAddr sealedId.1 none (some emptyPadTree.1))) },
  { name := "wire_v11_empty_evalroot_pad", expected := 0
    exec := fun _ =>
      let f : Frames := { idFrames with trees := [emptyPadTree] }
      runVerifyOn (f.params (checkClaimV 11 emptyRoleAddr sealedId.1 none (some emptyPadTree.1))) },
  { name := "wire_v11_empty_evalroot_padnode", expected := 0
    exec := fun _ =>
      let f : Frames := { idFrames with trees := [padNodeTree] }
      runVerifyOn (f.params (checkClaimV 11 emptyRoleAddr sealedId.1 none (some padNodeTree.1))) },
  { name := "wire_v10_checkenv_missing_evalroot", expected := 0
    exec := fun _ =>
      let f : Frames := { idFrames with trees := [idTree] }
      runVerifyOn (f.params (checkEnvClaimV 10 emptyRoleAddr idTree.1 none none)) },
  { name := "wire_v11_checkenv_empty_evalroot", expected := 0
    exec := fun _ =>
      let f : Frames := { idFrames with trees := [idTree, emptyPadTree] }
      runVerifyOn (f.params (checkEnvClaimV 11 emptyRoleAddr idTree.1 none (some emptyPadTree.1))) },

  -- 8. Duplicate keys in VerifyParams.{consts, blobs, roles, trees}
  { name := "wire_dup_consts_bad_then_good", expected := 0, preFix? := some 1
    note := "blobTrieInsert is last-write-wins"
    exec := fun _ =>
      let f : Frames := mkStore [(sealedId.1, badPayload), sealedId]
      runVerifyOn (f.params validCheckIdClaim) },
  { name := "wire_dup_consts_good_then_bad", expected := 0
    exec := fun _ =>
      let f : Frames := mkStore [sealedId, (sealedId.1, badPayload)]
      runVerifyOn (f.params validCheckIdClaim) },
  { name := "wire_dup_consts_good_then_good", expected := 0, preFix? := some 1
    note := "blobTrieInsert accepts duplicate identical keys"
    exec := fun _ =>
      let f : Frames := mkStore [sealedId, sealedId]
      runVerifyOn (f.params validCheckIdClaim) },
  { name := "wire_dup_roles_bad_then_good", expected := 0, preFix? := some 1
    note := "blobTrieInsert is last-write-wins"
    exec := fun _ =>
      let f : Frames :=
        { roles := [(emptyRoleAddr, badPayload), (emptyRoleAddr, emptyRoleBytes)]
          consts := [sealedId] }
      runVerifyOn (f.params validCheckIdClaim) },
  { name := "wire_dup_roles_good_then_bad", expected := 0
    exec := fun _ =>
      let f : Frames :=
        { roles := [(emptyRoleAddr, emptyRoleBytes), (emptyRoleAddr, badPayload)]
          consts := [sealedId] }
      runVerifyOn (f.params validCheckIdClaim) },
  { name := "wire_dup_trees_bad_then_good", expected := 0, preFix? := some 1
    note := "blobTrieInsert is last-write-wins"
    exec := fun _ =>
      let f : Frames := { trees := [(idTree.1, badPayload), idTree] }
      runVerifyOn (f.params validContainsIdClaim) },
  { name := "wire_dup_trees_good_then_bad", expected := 0
    exec := fun _ =>
      let f : Frames := { trees := [idTree, (idTree.1, badPayload)] }
      runVerifyOn (f.params validContainsIdClaim) },
  { name := "wire_dup_blobs_bad_then_good", expected := 0, preFix? := some 1
    note := "blobTrieInsert is last-write-wins"
    exec := fun _ =>
      let f : Frames :=
        { natLitFrames with blobs := [(natOneBlobAddr, badPayload), (natOneBlobAddr, natOneBlobBytes)] }
      runVerifyOn (f.params validNatLitClaim) },
  { name := "wire_dup_blobs_good_then_bad", expected := 0
    exec := fun _ =>
      let f : Frames :=
        { natLitFrames with blobs := [(natOneBlobAddr, natOneBlobBytes), (natOneBlobAddr, badPayload)] }
      runVerifyOn (f.params validNatLitClaim) },

  -- 9. Oversized / overflow / truncated TagN lengths (authenticated constants)
  { name := "wire_tagn4_muts_hi32_ge1", expected := 0
    exec := fun _ => checkRawConst (byteListOfNatList [0xCE, 0xFF, 0xFF, 0xFF, 0xFF]) },
  { name := "wire_tagn4_muts_u64_overflow", expected := 0
    exec := fun _ =>
      checkRawConst (byteListOfNatList [0xCF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]) },
  { name := "wire_tagn4_muts_huge_empty", expected := 0
    exec := fun _ => checkRawConst (byteListOfNatList [0xCE, 0x00, 0x00, 0x00, 0x01]) },
  { name := "wire_tagn0_lvls_rung5_hi32_ge1", expected := 0
    exec := fun _ =>
      checkRawConst (byteListOfNatList [0xD0, 0x01, 0xC3, 0, 0, 0, 0, 0, 0, 0, 0, 0x00, 0x00]) },
  { name := "wire_tagn0_lvls_u64_overflow", expected := 0
    exec := fun _ =>
      checkRawConst (byteListOfNatList [0xD0, 0x01, 0xC3, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]) },
  { name := "wire_tagn0_invalid_c4", expected := 0
    exec := fun _ => checkRawConst (byteListOfNatList [0xD0, 0x01, 0xC4]) },
  { name := "wire_tagn0_trunc_rung4", expected := 0
    exec := fun _ => checkRawConst (byteListOfNatList [0xD0, 0x01, 0xC2, 0x00, 0x00]) },
  { name := "wire_tagn0_sharing_huge_empty", expected := 0
    exec := fun _ =>
      checkRawConst (byteListOfNatList [0xD0, 0x01, 0x00, 0x00, 0x00, 0xC2, 0x00, 0x00, 0x00, 0x01]) },
  { name := "wire_tagn0_refs_huge_empty", expected := 0
    exec := fun _ =>
      checkRawConst (byteListOfNatList [0xD0, 0x01, 0x00, 0x00, 0x00, 0x00, 0xC2, 0x00, 0x00, 0x00, 0x01]) },
  { name := "wire_tagn2_univ_u64_overflow", expected := 0
    exec := fun _ =>
      checkRawConst (byteListOfNatList
        [0xD0, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x33,
         0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]) },

  -- 10. Digest words d0..d7 ≥ 2^32 (and key words ≥ 2^32)
  { name := "wire_digest_d0_plus_2p32", expected := 0
    exec := fun _ =>
      let p := idFrames.params validCheckIdClaim
      let d := IxCCAiur.IxVM.blake3PureWords p.claim
      verifyWithDigest p { d with w0 := d.w0 + two32 } },
  { name := "wire_digest_d3_plus_2p32", expected := 0
    exec := fun _ =>
      let p := idFrames.params validCheckIdClaim
      let d := IxCCAiur.IxVM.blake3PureWords p.claim
      verifyWithDigest p { d with w3 := d.w3 + two32 } },
  { name := "wire_digest_d7_plus_2p32", expected := 0
    exec := fun _ =>
      let p := idFrames.params validCheckIdClaim
      let d := IxCCAiur.IxVM.blake3PureWords p.claim
      verifyWithDigest p { d with w7 := d.w7 + two32 } },
  { name := "wire_digest_all_plus_2p32", expected := 0
    exec := fun _ =>
      let p := idFrames.params validCheckIdClaim
      let d := IxCCAiur.IxVM.blake3PureWords p.claim
      verifyWithDigest p
        { w0 := d.w0 + two32, w1 := d.w1 + two32, w2 := d.w2 + two32, w3 := d.w3 + two32
          w4 := d.w4 + two32, w5 := d.w5 + two32, w6 := d.w6 + two32, w7 := d.w7 + two32 } },
  { name := "wire_digest_d0_plus_2p64", expected := 0
    exec := fun _ =>
      let p := idFrames.params validCheckIdClaim
      let d := IxCCAiur.IxVM.blake3PureWords p.claim
      verifyWithDigest p { d with w0 := d.w0 + two64 } },
  { name := "wire_const_key_w0_plus_2p32", expected := 0
    exec := fun _ =>
      let base := idFrames.params validCheckIdClaim
      let k := digestWordsOfByteList sealedId.1
      let kBad : DigestWords := { k with w0 := k.w0 + two32 }
      runVerifyOn { base with consts := [(kBad, sealedId.2)] } },

  -- 11. ByteList elements ≥ 256 (violating PartitionGlue.ParamsByteListOk)
  { name := "wire_bytelist_claim_tag_484", expected := 0
    exec := fun _ =>
      let d := IxCCAiur.IxVM.blake3PureWords validCheckIdClaim
      let p := idFrames.params (byteListBumpHead 256 validCheckIdClaim)
      verifyWithDigest p d },
  { name := "wire_bytelist_claim_fmt_260", expected := 0
    exec := fun _ =>
      let d := IxCCAiur.IxVM.blake3PureWords validCheckIdClaim
      let c := mkCheckRaw [228] 260 3 emptyRoleAddr (.cons 0 .nil) sealedId.1 (.cons 0 .nil)
      verifyWithDigest (idFrames.params c) d },
  { name := "wire_bytelist_claim_target_carry", expected := 0, preFix? := some 1
    note := "requires ParamsByteListOk: takeWord4 mods 256, packWordLE does not"
    exec := fun _ =>
      let carriedTarget := smuggleCarryWords sealedId.1
      let forgedClaim := checkClaim 3 emptyRoleAddr carriedTarget
      let reducedClaim := byteListMap (fun b => b % 256) forgedClaim
      let dReduced := IxCCAiur.IxVM.blake3PureWords reducedClaim
      let dHonest := IxCCAiur.IxVM.blake3PureWords validCheckIdClaim
      if digestWordsEq dReduced dHonest then 99
      else verifyWithDigest (idFrames.params forgedClaim) dReduced },
  { name := "wire_bytelist_const_tag_ge256", expected := 0
    exec := fun _ =>
      let f : Frames := mkStore [(sealedId.1, byteListBumpHead 256 sealedId.2)]
      runVerifyOn (f.params validCheckIdClaim) },
  { name := "wire_bytelist_role_tag_ge256", expected := 0
    exec := fun _ =>
      let f : Frames :=
        { roles := [(emptyRoleAddr, byteListBumpHead 256 emptyRoleBytes)]
          consts := [sealedId] }
      runVerifyOn (f.params validCheckIdClaim) },
  { name := "wire_bytelist_blob_257", expected := 0, preFix? := some 1
    note := "requires ParamsByteListOk: takeNatChunk4 does not mod 256"
    exec := fun _ =>
      let f : Frames := { natLitFrames with blobs := [(natOneBlobAddr, .cons 257 .nil)] }
      runVerifyOn (f.params validNatLitClaim) },
  { name := "wire_bytelist_tree_tag_482", expected := 0
    exec := fun _ =>
      let f : Frames := { trees := [(idTree.1, byteListBumpHead 256 idTree.2)] }
      runVerifyOn (f.params validContainsIdClaim) },
  { name := "wire_bytelist_tree_leaf_carry", expected := 0, preFix? := some 1
    note := "requires ParamsByteListOk: parseAddrWords/packWordLE does not mod 256"
    exec := fun _ =>
      let carriedBytes := .cons 226 (.cons 0 (smuggleCarryWords sealedId.1))
      let f : Frames := { trees := [(idTree.1, carriedBytes)] }
      runVerifyOn (f.params validContainsIdClaim) },

  -- 12. AssumptionTree 0xE2 malformed framing & depth-4097 (> Ix.AssumptionTree.maxDepth = 4096)
  { name := "wire_atree_bad_header_225", expected := 0
    exec := fun _ =>
      let f : Frames := { trees := [(idTree.1, .cons 225 (.cons 0 sealedId.1))] }
      runVerifyOn (f.params validContainsIdClaim) },
  { name := "wire_atree_bad_body_tag_3", expected := 0
    exec := fun _ =>
      let f : Frames := { trees := [(zeroAddr32, byteListOfNatList [226, 3])] }
      runVerifyOn (f.params (containsClaim 4 0 zeroAddr32 sealedId.1)) },
  { name := "wire_atree_trailing_byte", expected := 0
    exec := fun _ =>
      let f : Frames := { trees := [(idTree.1, byteListAppend idTree.2 (.cons 0 .nil))] }
      runVerifyOn (f.params validContainsIdClaim) },
  { name := "wire_atree_root_mismatch", expected := 0
    exec := fun _ =>
      let f : Frames := { trees := [(zeroAddr32, idTree.2)] }
      runVerifyOn (f.params (containsClaim 4 0 zeroAddr32 sealedId.1)) },
  { name := "wire_atree_depth_4097_contains", expected := 0, preFix? := some 1
    note := "loadAssumptionTreeStore uses wireParseFuel instead of maxDepth = 4096"
    exec := fun _ =>
      let (rootW, treeBs) := mkSpineTree 4097 sealedId.1
      let rootBs := digestWordsToByteList rootW
      let f : Frames := { trees := [(rootBs, treeBs)] }
      runVerifyOn (f.params (containsClaim 4 0 rootBs sealedId.1)) },

  -- 13. tag 1 empty assumption tree (optAsm = some zeroDigestWords) at validator 4
  { name := "wire_v4_check_empty_asm_tag1", expected := 0, preFix? := some 1
    note := "prepareCheckStore accepts empty optAsm and routes to compositional v4"
    exec := fun _ =>
      let f : Frames := { idFrames with trees := [emptyPadTree] }
      runVerifyOn (f.params (checkClaimV 4 emptyRoleAddr sealedId.1 (some emptyPadTree.1) none)) },
  { name := "wire_v4_check_empty_asm_unloaded", expected := 0
    exec := fun _ =>
      runVerifyOn (idFrames.params (checkClaimV 4 emptyRoleAddr sealedId.1 (some zeroAddr32) none)) },
  { name := "wire_v4_checkenv_empty_asm_tag1", expected := 0, preFix? := some 1
    note := "prepareCheckEnvStore accepts empty optAsm and routes to compositional v4"
    exec := fun _ =>
      let f : Frames := { idFrames with trees := [idTree, emptyPadTree] }
      runVerifyOn (f.params (checkEnvClaimV 4 emptyRoleAddr idTree.1 (some emptyPadTree.1) none)) },
  { name := "wire_v4_checkenv_empty_owned_tag1", expected := 0
    exec := fun _ =>
      let f : Frames := { idFrames with trees := [emptyPadTree] }
      runVerifyOn (f.params (checkEnvClaimV 4 emptyRoleAddr emptyPadTree.1 none none)) }
]

def run : IO Unit := do
  IO.println "| case | expected | actual | status |"
  IO.println "| --- | --- | --- | --- |"
  let mut passed : Nat := 0
  let mut divergences : Nat := 0
  let mut hardFails : Nat := 0
  for p in probes do
    let actual := p.exec ()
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
  IO.println s!"Summary: {passed} pass, {divergences} known-divergence, {hardFails} fail"
  if hardFails > 0 then
    throw (IO.userError s!"AdversarialWire: {hardFails} unexpected failure(s)")

end AdvWire

#eval show IO Unit from do
  if (← IO.getEnv "E1_DRY") == some "1" then return
  AdvWire.run
