import IxCCAiur.Compression.StarkWire
import IxCCAiur.Compression.CompressWrapPure
import IxCCAiur.Compression.AggregatePure

/-! # Aggregation 19-Shape & Looseness Fixture Suite (`IxCCAiur/tests/AggrFixtures.lean`)

Standalone probe suite exercising `AggregatePure`'s claim, shape, binding, catalog,
dynamic-link, and evaluation-discharge helpers:

1. `parseAllowedBlob` (80-byte allowed-identity pin).
2. Claim/statement parsers (`aggrParseCheckEnv`, `aggrParseCheck`, `aggrParseBinding`,
   `aggrParseCatalog`, `aggrParseLeafEval`, `aggrParseStructuralLeafHeader`, `aggrParseRange`).
3. Validator `10`/`11` (and `12..17`) rejection across flat (`2..5`), structural (`6..9`),
   and binding-discharge (`13..14`) claim parsers and shape wrappers.
4. Context & user-axiom merge (`aggrAssertSameContextBase`, `aggrAssertSameContext`,
   `aggrAssertAxiomsMerge`).
5. Canonical `0xE2` Merkle trees & flat/structural assumption discharge
   (`aggrCheckCanonicalTree`, `aggrAssertDisjoint`, `aggrAssertDisjointUnion`,
   `aggrAssertDifference`, `aggrVerifyDischargeChoice`, `aggrAssertStructuralDifference`).
6. Cross-binding validator `5` (`aggrIsClassRole`, `aggrBindingClass`, `aggrContextClass`).
7. Catalog join shape `16` (`aggrCatalogPart`).
8. Dynamic link shape `17` (`aggrParseDynamicLink`, `aggrAssertSecurityEnvelope`,
   `aggrAssertCodecArity`, `aggrLinkedEntryAddr`, `aggrAssertLinkedMerge`,
   `aggrVerifyBridgeCert`).
9. Eval discharge shape `18` (`aggrParseEvalAssumption`, `aggrParseEvalAssumed`,
   `aggrParseEvalDischargeOut`, `aggrExtractRemovedLeaf`, `aggrAssertPackedAddrU64s`,
   `aggrBindingEqAddr`, `aggrVerifyEqCheckRecord`).
10. 19-shape dispatch & tree arity (`stepHasRecChild0`, `stepHasRecChild1`,
    `verifyAggregateStep`, `verifyAggregateRoot`).
11. Explicit `KNOWN-LOOSENESS` adversarial witnesses for all 4 documented `A4` loosenesses
    (`aggrBindingClass`, `aggrBindingEqAddr`/`aggrFindRoleAddr`, `aggrVerifyEqCheckRecord`,
    `aggrAssertCodecArity`) plus the `aggrVerifyBridgeCert` tag-228 disjunct (witnessed
    directly on `AggregatePure.aggrVerifyBridgeCert` by kernel-checked theorems). Any
    `KNOWN-LOOSENESS` probe whose observed output changes (including after a hardening fix)
    fails loudly so the suite must be updated to lock in the tightened behavior.

Check / run from the repository root:

```
lake -d IxCCAiur env lean -DwarningAsError=true IxCCAiur/tests/AggrFixtures.lean
lake -d IxCCAiur env lean --run IxCCAiur/tests/AggrFixtures.lean
```
-/

set_option autoImplicit false

namespace AggrFixtures

open StarkWire
open CompressWrapPure
open AggregatePure

/-! ## Helpers -/

def ofNatList (ns : List Nat) : ByteList :=
  ns.foldr (fun b acc => .cons b acc) .nil

def appendBytes (a b : ByteList) : ByteList :=
  byteListAppend a b

def dropLastBytes (bs : ByteList) : ByteList :=
  match bs with
  | .nil => .nil
  | .cons _ .nil => .nil
  | .cons b rest => .cons b (dropLastBytes rest)

def mkAddr (b0 : Nat) (b31 : Nat := 0) : DigestBytes :=
  { d0 := { b0 := b0 % 256, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }
    d1 := u64Zero
    d2 := u64Zero
    d3 := { b0 := 0, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := b31 % 256 } }

def addrA : DigestBytes := mkAddr 0x10
def addrB : DigestBytes := mkAddr 0x20
def addrC : DigestBytes := mkAddr 0x30
def addrD : DigestBytes := mkAddr 0x40
def addrSpec : DigestBytes := mkAddr 0x51
def addrBind : DigestBytes := mkAddr 0x52
def addrBind2 : DigestBytes := mkAddr 0x53
def addrEq : DigestBytes := mkAddr 0x61
def addrEqAlt : DigestBytes := mkAddr 0x62
def addrTyp : DigestBytes := mkAddr 0x71
def addrLhs : DigestBytes := mkAddr 0x72
def addrRhs : DigestBytes := mkAddr 0x73
def addrVk : DigestBytes := mkAddr 0x81
def addrTgt : DigestBytes := mkAddr 0x82
def addrCert : DigestBytes := mkAddr 0x83

def optAddrOnto : OptAddr → ByteList → ByteList
  | .none, tail => .cons 0 tail
  | .some a, tail => .cons 1 (digestBytesOnto a tail)

def u32LEOnto (v : Nat) (tail : ByteList) : ByteList :=
  .cons (v % 256)
    (.cons ((v / 256) % 256)
      (.cons ((v / 65536) % 256)
        (.cons ((v / 16777216) % 256) tail)))

def u64ListOnto : U64List → ByteList → ByteList
  | .nil, tail => tail
  | .cons w rest, tail => u64BytesOnto w (u64ListOnto rest tail)

def mkU64List (n : Nat) : U64List :=
  (List.range n).foldr (fun i acc => .cons (u64BytesOfU32 (i + 1)) acc) .nil

def packAddrToU64List (a : DigestBytes) : U64List :=
  let mk (b0 b1 b2 b3 : Nat) : U64Bytes :=
    { b0, b1, b2, b3, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }
  .cons (mk a.d0.b0 a.d0.b1 a.d0.b2 a.d0.b3)
    (.cons (mk a.d0.b4 a.d0.b5 a.d0.b6 a.d0.b7)
      (.cons (mk a.d1.b0 a.d1.b1 a.d1.b2 a.d1.b3)
        (.cons (mk a.d1.b4 a.d1.b5 a.d1.b6 a.d1.b7)
          (.cons (mk a.d2.b0 a.d2.b1 a.d2.b2 a.d2.b3)
            (.cons (mk a.d2.b4 a.d2.b5 a.d2.b6 a.d2.b7)
              (.cons (mk a.d3.b0 a.d3.b1 a.d3.b2 a.d3.b3)
                (.cons (mk a.d3.b4 a.d3.b5 a.d3.b6 a.d3.b7) .nil)))))))

/-! ## Canonical Tree Builders -/

def leafTreeBytes (a : DigestBytes) : ByteList :=
  .cons 226 (.cons 0 (digestBytesOnto a .nil))

def pairTreeBytes (a b : DigestBytes) : ByteList :=
  .cons 226 (.cons 2 (.cons 0 (digestBytesOnto a (.cons 0 (digestBytesOnto b .nil)))))

def tripleTreeBytesCanon (a b c : DigestBytes) : ByteList :=
  .cons 226 (.cons 2
    (.cons 2 (.cons 0 (digestBytesOnto a (.cons 0 (digestBytesOnto b
      (.cons 2 (.cons 0 (digestBytesOnto c (.cons 1 .nil))))))))))

def treeARoot : DigestBytes := aggrLeafHash addrA
def treeBRoot : DigestBytes := aggrLeafHash addrB
def treeABRoot : DigestBytes := aggrNodeHash (aggrLeafHash addrA) (aggrLeafHash addrB)
def treeBCRoot : DigestBytes := aggrNodeHash (aggrLeafHash addrB) (aggrLeafHash addrC)
def treeABCRoot : DigestBytes :=
  aggrNodeHash
    (aggrNodeHash (aggrLeafHash addrA) (aggrLeafHash addrB))
    (aggrNodeHash (aggrLeafHash addrC) dummyDigestBytes)

/-! ## Claim & Statement Builders -/

def mkCheckLike (tag fmt val : Nat) (spec binding : DigestBytes) (axioms : OptAddr)
    (target : DigestBytes) (asm : OptAddr) (extra : ByteList := .nil) : ByteList :=
  .cons tag (.cons fmt (.cons val
    (digestBytesOnto spec
      (digestBytesOnto binding
        (optAddrOnto axioms
          (digestBytesOnto target
            (optAddrOnto asm extra)))))))

def mkCheckEnv (val : Nat) (binding : DigestBytes := addrBind) (axioms : OptAddr := .none)
    (root : DigestBytes := treeARoot) (asm : OptAddr := .none) (extra : ByteList := .nil) : ByteList :=
  mkCheckLike 229 4 val addrSpec binding axioms root asm extra

def mkCheck (val : Nat) (binding : DigestBytes := addrBind) (axioms : OptAddr := .none)
    (target : DigestBytes := addrA) (asm : OptAddr := .none) (extra : ByteList := .nil) : ByteList :=
  mkCheckLike 228 4 val addrSpec binding axioms target asm extra

def mkBindingClaim (fmt val : Nat) (spec binding : DigestBytes) (extra : ByteList := .nil) : ByteList :=
  .cons 232 (.cons 2 (.cons fmt (.cons val (digestBytesOnto spec (digestBytesOnto binding extra)))))

def mkCatalogClaim (fmt val : Nat) (members : DigestBytes) (extra : ByteList := .nil) : ByteList :=
  .cons 232 (.cons 0 (.cons fmt (.cons val (digestBytesOnto members extra))))

def mkLeafEvalClaim (fmt val : Nat) (extra : ByteList := .nil) : ByteList :=
  .cons 227 (.cons fmt (.cons val
    (digestBytesOnto addrSpec (digestBytesOnto addrBind
      (.cons 0 (digestBytesOnto addrLhs (digestBytesOnto addrRhs (digestBytesOnto addrTyp extra))))))))

def mkRangeClaim (tag : Nat) (lo hi r0 r1 r2 : U64Bytes) (extra : ByteList := .nil) : ByteList :=
  .cons tag (digestBytesOnto addrA
    (u64BytesOnto lo (u64BytesOnto hi
      (u64BytesOnto r0 (u64BytesOnto r1 (u64BytesOnto r2 extra))))))

def mkDynamicLink (ins outs : U64List) (bridge : OptBridge) (extra : ByteList := .nil) : ByteList :=
  let bTail := match bridge with
    | .noBridge => .cons 0 extra
    | .someBridge sp bi tg cd ce =>
      .cons 1 (digestBytesOnto sp (digestBytesOnto bi (digestBytesOnto tg
        (u64BytesOnto cd (digestBytesOnto ce extra)))))
  .cons 232 (.cons 13 (digestBytesOnto addrVk (u64BytesOnto (u64BytesOfU32 0)
    (u32LEOnto (u64ListLen ins) (u64ListOnto ins
      (u32LEOnto (u64ListLen outs) (u64ListOnto outs bTail)))))))

def mkEvalAssumption (circ : OptCircuitRef) (extra : ByteList := .nil) : ByteList :=
  let tail := match circ with
    | .noCircuitRef => .cons 0 extra
    | .someCircuitRef vk e => .cons 1 (digestBytesOnto vk (u64BytesOnto e extra))
  .cons 232 (.cons 14 (digestBytesOnto addrLhs (digestBytesOnto addrRhs (digestBytesOnto addrTyp tail))))

/-! ## Role-Table & `@Eq` Constant Record Builders -/

def mkRoleEntries (entries : List (Nat × DigestBytes)) (tail : ByteList) : ByteList :=
  entries.foldr (fun (r, a) acc => .cons r (digestBytesOnto a acc)) tail

def mkRoleTable (ver cnt : Nat) (entries : List (Nat × DigestBytes))
    (tail : ByteList := .cons 0 .nil) : DigestBytes × ByteList :=
  let bs := .cons 232 (.cons 3 (.cons ver (.cons cnt (mkRoleEntries entries tail))))
  (bytesToAddr bs, bs)

def roleEntries108 (overrideRole? : Option (Nat × DigestBytes) := none) : List (Nat × DigestBytes) :=
  (List.range 108).map fun i =>
    match overrideRole? with
    | some (r, a) => if i == r then (i, a) else (i, mkAddr (i + 1) 1)
    | none => (i, mkAddr (i + 1) 1)

def honestRoleTable108 : DigestBytes × ByteList :=
  mkRoleTable 4 108 (roleEntries108 (some (8, addrEq)))

def honestAllowedBytes : ByteList :=
  digestBytesOnto addrA
    (u64BytesOnto (u64BytesOfU32 0)
      (digestBytesOnto addrB
        (u64BytesOnto (u64BytesOfU32 1) .nil)))

def honestAllowedDigest : Digest32Words :=
  packDigest (blake3HashBytes honestAllowedBytes)

def honestAllowedParams : AllowedParams :=
  (parseAllowedBlob honestAllowedDigest honestAllowedBytes).val

def mkEqRecord (ctag flags : Nat) (lvlsBytes : ByteList := .cons 0 .nil)
    (uIdxBytes : ByteList := .cons 0 .nil) (valBytes : ByteList := .cons 0 .nil)
    (shareBytes : ByteList := .cons 0 .nil) (nrefs : Nat := 4)
    (refs : List DigestBytes := [addrEq, addrTyp, addrLhs, addrRhs])
    (tail : ByteList := ofNatList [1, 0, 0]) : DigestBytes × ByteList :=
  let refsBs := refs.foldr (fun a acc => digestBytesOnto a acc) tail
  let afterU := ofNatList [32, 1, 32, 2, 32, 3]
  let bs :=
    .cons ctag (.cons flags
      (appendBytes lvlsBytes
        (.cons 115 (.cons 33 (.cons 0
          (appendBytes uIdxBytes
            (appendBytes afterU
              (appendBytes valBytes
                (appendBytes shareBytes
                  (.cons nrefs refsBs))))))))))
  (bytesToAddr bs, bs)

def baseEnvParams : SysParams :=
  { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1
    numQueries := 128, commitPowBits := 0, queryPowBits := 20, pinning := 1 }

/-! ## Kernel-Checked Witness for `aggrVerifyBridgeCert` Tag-228 Disjunct -/

def bridgeClaim228 : ByteList := mkCheck 3 addrBind .none addrTgt .none
def bridgeClaim229 : ByteList := mkCheckEnv 3 addrBind .none addrTgt .none

private theorem digest32WordsEq_self (d : Digest32Words) : digest32WordsEq d d = 1 := by
  simp [digest32WordsEq]

private theorem u64BytesEq_self (u : U64Bytes) : u64BytesEq u u = 1 := by
  simp [u64BytesEq]

private theorem digestBytesEq_self (d : DigestBytes) : digestBytesEq d d = 1 := by
  simp [digestBytesEq, u64BytesEq_self]

private theorem bridgeClaim228_parse :
    aggrParseCheck bridgeClaim228 =
      { ok := 1
        ctx := { spec := addrSpec, binding := addrBind, axioms := .none, validator := 3 }
        root := addrTgt
        assumptions := .none } := by
  decide

private theorem bridgeClaim229_parse :
    aggrParseCheckEnv bridgeClaim229 =
      { ok := 1
        ctx := { spec := addrSpec, binding := addrBind, axioms := .none, validator := 3 }
        root := addrTgt
        assumptions := .none } := by
  decide

private theorem bridgeClaim228_head :
    (readU8 bridgeClaim228).ok = 1 ∧ (readU8 bridgeClaim228).val = 228 := by
  decide

private theorem bridgeClaim229_head :
    (readU8 bridgeClaim229).ok = 1 ∧ (readU8 bridgeClaim229).val = 229 := by
  decide

/-- `aggrVerifyBridgeCert` accepts a tag-228 `Check` v3 bridge certificate when `certConst`
equals `bytesToAddr child1Preimage` (the claim's own address), even when `certConst ≠ pC.root`. -/
theorem bridgeCert_tag228_accepts_claimAddr (ef : Nat) (ap : AllowedParams) (ad : Digest32Words)
    (w : AggrStepWitness)
    (hKind : w.auxKind0 = 0)
    (hPre : w.child1Preimage = bridgeClaim228)
    (hChild : verifyChildDigestWithFloor ef 0 ap ad w.child1 =
      { ok := 1, digest := packDigest (blake3HashBytes bridgeClaim228) }) :
    aggrVerifyBridgeCert ef addrSpec addrBind (bytesToAddr bridgeClaim228) ap ad w = 1 := by
  unfold aggrVerifyBridgeCert checkPreimageDigest
  rw [hKind, hChild, hPre]
  simp only [digest32WordsEq_self, bridgeClaim228_head.1, bridgeClaim228_head.2,
    bridgeClaim228_parse, optAddrEq, digestBytesEq_self]
  decide

/-- `aggrVerifyBridgeCert` ALSO accepts the exact same tag-228 `Check` v3 bridge certificate
when `certConst` equals `pC.root` (`addrTgt`), witnessing the tag-228 `||` disjunct. -/
theorem bridgeCert_tag228_accepts_rootAddr (ef : Nat) (ap : AllowedParams) (ad : Digest32Words)
    (w : AggrStepWitness)
    (hKind : w.auxKind0 = 0)
    (hPre : w.child1Preimage = bridgeClaim228)
    (hChild : verifyChildDigestWithFloor ef 0 ap ad w.child1 =
      { ok := 1, digest := packDigest (blake3HashBytes bridgeClaim228) }) :
    aggrVerifyBridgeCert ef addrSpec addrBind addrTgt ap ad w = 1 := by
  unfold aggrVerifyBridgeCert checkPreimageDigest
  rw [hKind, hChild, hPre]
  simp only [digest32WordsEq_self, bridgeClaim228_head.1, bridgeClaim228_head.2,
    bridgeClaim228_parse, optAddrEq, digestBytesEq_self, beq_self_eq_true, Bool.or_true]
  decide

/-- Contrast: for tag-229 `CheckEnv`, `aggrVerifyBridgeCert` rejects `certConst = pC.root`
whenever `bytesToAddr bridgeClaim229 ≠ addrTgt`. -/
theorem bridgeCert_tag229_rejects_rootAddr (ef : Nat) (ap : AllowedParams) (ad : Digest32Words)
    (w : AggrStepWitness)
    (hKind : w.auxKind0 = 0)
    (hPre : w.child1Preimage = bridgeClaim229)
    (hChild : verifyChildDigestWithFloor ef 0 ap ad w.child1 =
      { ok := 1, digest := packDigest (blake3HashBytes bridgeClaim229) })
    (hNe : digestBytesEq (bytesToAddr bridgeClaim229) addrTgt = 0) :
    aggrVerifyBridgeCert ef addrSpec addrBind addrTgt ap ad w = 0 := by
  unfold aggrVerifyBridgeCert checkPreimageDigest
  rw [hKind, hChild, hPre]
  simp only [digest32WordsEq_self, bridgeClaim229_head.1, bridgeClaim229_head.2,
    bridgeClaim229_parse, optAddrEq, digestBytesEq_self, hNe]
  decide

theorem bridgeCert_tag229_accepts_claimAddr (ef : Nat) (ap : AllowedParams) (ad : Digest32Words)
    (w : AggrStepWitness)
    (hKind : w.auxKind0 = 0)
    (hPre : w.child1Preimage = bridgeClaim229)
    (hChild : verifyChildDigestWithFloor ef 0 ap ad w.child1 =
      { ok := 1, digest := packDigest (blake3HashBytes bridgeClaim229) }) :
    aggrVerifyBridgeCert ef addrSpec addrBind (bytesToAddr bridgeClaim229) ap ad w = 1 := by
  unfold aggrVerifyBridgeCert checkPreimageDigest
  rw [hKind, hChild, hPre]
  simp only [digest32WordsEq_self, bridgeClaim229_head.1, bridgeClaim229_head.2,
    bridgeClaim229_parse, optAddrEq, digestBytesEq_self]
  decide

/-! ## Probe Harness -/

structure Probe where
  name : String
  expected : Nat
  /-- When `some cur`, this probe witnesses a known looseness whose current shipped return value
  is `cur` (instead of the hardened `expected`). Any deviation from `cur` fails loudly so a
  future hardening rotation must promote the fixture to a strict `PASS` regression check. -/
  loosenessCurrent? : Option Nat := none
  note : String := ""
  exec : Unit → Nat

def ok1 (b : Bool) : Nat := if b then 1 else 0

def probes : List Probe :=
  let (rtAddr, rtBytes) := honestRoleTable108
  let (eqRecAddr, eqRecBytes) := mkEqRecord 208 0x01
  let (eqThmAddr, eqThmBytes) := mkEqRecord 208 0x09
  let ctx3 : CheckEnvCtx := { spec := addrSpec, binding := addrBind, axioms := .none, validator := 3 }
  let ctx3AxA : CheckEnvCtx := { ctx3 with axioms := .some treeARoot }
  let ctx4 : CheckEnvCtx := { ctx3 with validator := 4 }
  let ctx5 : CheckEnvCtx := { ctx3 with validator := 5 }
  let ceV3 := mkCheckEnv 3
  let ceV4 := mkCheckEnv 4
  let ceV5 := mkCheckEnv 5
  let ceV3Asm := mkCheckEnv 3 (asm := .some treeBRoot)
  let catAB := mkCatalogClaim 4 3 treeABRoot
  let listA : DigestBytesList := .cons addrA .nil
  let listB : DigestBytesList := .cons addrB .nil
  let listC : DigestBytesList := .cons addrC .nil
  let listAB : DigestBytesList := .cons addrA (.cons addrB .nil)
  let listBC : DigestBytesList := .cons addrB (.cons addrC .nil)
  let listAC : DigestBytesList := .cons addrA (.cons addrC .nil)
  let listABC : DigestBytesList := .cons addrA (.cons addrB (.cons addrC .nil))
  let classRoleSet : List Nat := [0, 1, 2, 29, 30, 31, 36, 37, 38, 39, 40, 56, 57]
  let baseStep (sh : Nat) : AggrStepWitness :=
    { emptyStepWitness with allowedBytes := honestAllowedBytes, shape := sh }
  [
    -- 1. parseAllowedBlob
    { name := "allowed_valid_80b", expected := 1
      exec := fun _ =>
        let r := parseAllowedBlob honestAllowedDigest honestAllowedBytes
        ok1 (r.ok == 1 && r.val.verifyIdx == 0 && r.val.aggrIdx == 1) },
    { name := "allowed_wrong_digest", expected := 0
      exec := fun _ =>
        (parseAllowedBlob { honestAllowedDigest with w7 := honestAllowedDigest.w7 + 1 } honestAllowedBytes).ok },
    { name := "allowed_short_79b", expected := 0
      exec := fun _ =>
        let bs := dropLastBytes honestAllowedBytes
        (parseAllowedBlob (packDigest (blake3HashBytes bs)) bs).ok },
    { name := "allowed_long_81b", expected := 0
      exec := fun _ =>
        let bs := appendBytes honestAllowedBytes (.cons 0 .nil)
        (parseAllowedBlob (packDigest (blake3HashBytes bs)) bs).ok },
    { name := "allowed_noncanon_verifyIdx", expected := 0
      exec := fun _ =>
        let bs := digestBytesOnto addrA (u64BytesOnto (u64BytesOfNat glPrime)
          (digestBytesOnto addrB (u64BytesOnto (u64BytesOfU32 1) .nil)))
        (parseAllowedBlob (packDigest (blake3HashBytes bs)) bs).ok },
    { name := "allowed_noncanon_aggrIdx", expected := 0
      exec := fun _ =>
        let bs := digestBytesOnto addrA (u64BytesOnto (u64BytesOfU32 0)
          (digestBytesOnto addrB (u64BytesOnto (u64BytesOfNat (glPrime + 1)) .nil)))
        (parseAllowedBlob (packDigest (blake3HashBytes bs)) bs).ok },

    -- 2. Claim & statement parsers (including validator 10/11 rejection on flat/structural/discharge)
    { name := "parse_checkenv_v3", expected := 1
      exec := fun _ => (aggrParseCheckEnv ceV3).ok },
    { name := "parse_checkenv_v4_ax_asm", expected := 1
      exec := fun _ => (aggrParseCheckEnv (mkCheckEnv 4 addrBind (.some treeARoot) treeBRoot (.some treeABRoot))).ok },
    { name := "parse_checkenv_v5", expected := 1
      exec := fun _ => (aggrParseCheckEnv ceV5).ok },
    { name := "parse_checkenv_bad_tag_228", expected := 0
      exec := fun _ => (aggrParseCheckEnv (mkCheck 3)).ok },
    { name := "parse_checkenv_bad_fmt_3", expected := 0
      exec := fun _ => (aggrParseCheckEnv (mkCheckLike 229 3 3 addrSpec addrBind .none treeARoot .none)).ok },
    { name := "parse_checkenv_bad_fmt_5", expected := 0
      exec := fun _ => (aggrParseCheckEnv (mkCheckLike 229 5 3 addrSpec addrBind .none treeARoot .none)).ok },
    { name := "parse_checkenv_bad_optax_2", expected := 0
      exec := fun _ =>
        let bs := ofNatList [229, 4, 3]
        let bs := appendBytes bs (digestBytesOnto addrSpec (digestBytesOnto addrBind
          (.cons 2 (digestBytesOnto treeARoot (.cons 0 .nil)))))
        (aggrParseCheckEnv bs).ok },
    { name := "parse_checkenv_bad_optasm_2", expected := 0
      exec := fun _ =>
        let bs := appendBytes (dropLastBytes ceV3) (.cons 2 .nil)
        (aggrParseCheckEnv bs).ok },
    { name := "parse_checkenv_truncated", expected := 0
      exec := fun _ => (aggrParseCheckEnv (dropLastBytes ceV3)).ok },
    { name := "parse_checkenv_trailing_byte", expected := 0
      exec := fun _ => (aggrParseCheckEnv (appendBytes ceV3 (.cons 0 .nil))).ok },
    { name := "parse_checkenv_reject_v10_v17_and_others", expected := 1
      exec := fun _ =>
        let badVals := [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 255]
        let okNoExtra := badVals.all fun v => (aggrParseCheckEnv (mkCheckEnv v)).ok == 0
        let okWithEval := [10, 11, 16, 17].all fun v =>
          (aggrParseCheckEnv (mkCheckEnv v (extra := digestBytesOnto addrD .nil))).ok == 0
        ok1 (okNoExtra && okWithEval) },
    { name := "parse_check_v3_v4_valid", expected := 1
      exec := fun _ => ok1 ((aggrParseCheck (mkCheck 3)).ok == 1 && (aggrParseCheck (mkCheck 4)).ok == 1) },
    { name := "parse_check_reject_v5_v10_v11", expected := 1
      exec := fun _ =>
        let bad := [0, 2, 5, 10, 11, 12, 14, 16, 255].all fun v =>
          (aggrParseCheck (mkCheck v)).ok == 0 &&
          (aggrParseCheck (mkCheck v (extra := digestBytesOnto addrD .nil))).ok == 0
        ok1 bad },
    { name := "parse_check_trailing_byte", expected := 0
      exec := fun _ => (aggrParseCheck (appendBytes (mkCheck 3) (.cons 0 .nil))).ok },
    { name := "parse_binding_valid_v3", expected := 1
      exec := fun _ => (aggrParseBinding (mkBindingClaim 4 3 addrSpec addrBind)).ok },
    { name := "parse_binding_reject_v4_v10_bad_subtag_trailing", expected := 1
      exec := fun _ =>
        ok1 ((aggrParseBinding (mkBindingClaim 4 4 addrSpec addrBind)).ok == 0 &&
             (aggrParseBinding (mkBindingClaim 4 10 addrSpec addrBind)).ok == 0 &&
             (aggrParseBinding (mkBindingClaim 3 3 addrSpec addrBind)).ok == 0 &&
             (aggrParseBinding (mkCatalogClaim 4 3 addrSpec)).ok == 0 &&
             (aggrParseBinding (mkBindingClaim 4 3 addrSpec addrBind (.cons 0 .nil))).ok == 0) },
    { name := "parse_catalog_valid_and_rejects", expected := 1
      exec := fun _ =>
        ok1 ((aggrParseCatalog catAB).ok == 1 &&
             (aggrParseCatalog (mkCatalogClaim 4 4 treeABRoot)).ok == 0 &&
             (aggrParseCatalog (mkCatalogClaim 4 5 treeABRoot)).ok == 0 &&
             (aggrParseCatalog (mkCatalogClaim 4 3 treeABRoot (.cons 0 .nil))).ok == 0) },
    { name := "parse_leaf_eval_valid_and_rejects", expected := 1
      exec := fun _ =>
        ok1 ((aggrParseLeafEval (mkLeafEvalClaim 4 3)).ok == 1 &&
             (aggrParseLeafEval (mkLeafEvalClaim 4 4)).ok == 1 &&
             (aggrParseLeafEval (mkLeafEvalClaim 4 5)).ok == 0 &&
             (aggrParseLeafEval (mkLeafEvalClaim 4 10)).ok == 0 &&
             (aggrParseLeafEval (mkLeafEvalClaim 4 3 (.cons 0 .nil))).ok == 0) },
    { name := "parse_structural_leaf_header", expected := 1
      exec := fun _ =>
        let rev := ofNatList [230, 4, 0] |> fun h => appendBytes h (digestBytesOnto addrA .nil)
        let con := ofNatList [231, 4, 0] |> fun h => appendBytes h (digestBytesOnto addrB .nil)
        let badV := ofNatList [230, 4, 3] |> fun h => appendBytes h (digestBytesOnto addrA .nil)
        ok1 ((aggrParseStructuralLeafHeader 230 rev).ok == 1 &&
             (aggrParseStructuralLeafHeader 231 con).ok == 1 &&
             (aggrParseStructuralLeafHeader 230 con).ok == 0 &&
             (aggrParseStructuralLeafHeader 230 badV).ok == 0 &&
             (aggrParseStructuralLeafHeader 230 (dropLastBytes rev)).ok == 0) },
    { name := "parse_range_valid_and_rejects", expected := 1
      exec := fun _ =>
        let u0 := u64BytesOfU32 0
        let u1 := u64BytesOfU32 1
        let gp := u64BytesOfNat glPrime
        ok1 ((aggrParseRange (mkRangeClaim 82 u0 u1 u0 u0 u0)).ok == 1 &&
             (aggrParseRange (mkRangeClaim 83 u0 u1 u0 u0 u0)).ok == 0 &&
             (aggrParseRange (mkRangeClaim 82 gp u1 u0 u0 u0)).ok == 0 &&
             (aggrParseRange (mkRangeClaim 82 u0 gp u0 u0 u0)).ok == 0 &&
             (aggrParseRange (mkRangeClaim 82 u0 u1 u0 u0 gp)).ok == 0 &&
             (aggrParseRange (mkRangeClaim 82 u0 u1 u0 u0 u0 (.cons 0 .nil))).ok == 0) },

    -- 3. Context equality & axiom merge
    { name := "ctx_base_ignores_axioms", expected := 1
      exec := fun _ => aggrAssertSameContextBase ctx3 ctx3AxA },
    { name := "ctx_base_rejects_diff_spec_bind_val", expected := 1
      exec := fun _ =>
        ok1 (aggrAssertSameContextBase ctx3 { ctx3 with spec := addrA } == 0 &&
             aggrAssertSameContextBase ctx3 { ctx3 with binding := addrBind2 } == 0 &&
             aggrAssertSameContextBase ctx3 ctx4 == 0 &&
             aggrAssertSameContextBase ctx3 ctx5 == 0) },
    { name := "ctx_full_checks_axioms", expected := 1
      exec := fun _ =>
        ok1 (aggrAssertSameContext ctx3AxA ctx3AxA == 1 &&
             aggrAssertSameContext ctx3 ctx3AxA == 0) },
    { name := "axioms_merge_trivials", expected := 1
      exec := fun _ =>
        ok1 (aggrAssertAxiomsMerge .none .none .none .nil .nil .nil == 1 &&
             aggrAssertAxiomsMerge .none (.some treeARoot) (.some treeARoot) .nil .nil .nil == 1 &&
             aggrAssertAxiomsMerge (.some treeARoot) .none (.some treeARoot) .nil .nil .nil == 1 &&
             aggrAssertAxiomsMerge (.some treeARoot) (.some treeARoot) (.some treeARoot) .nil .nil .nil == 1 &&
             aggrAssertAxiomsMerge .none (.some treeARoot) .none .nil .nil .nil == 0) },
    { name := "axioms_merge_disjoint_union", expected := 1
      exec := fun _ =>
        aggrAssertAxiomsMerge (.some treeARoot) (.some treeBRoot) (.some treeABRoot)
          (leafTreeBytes addrA) (leafTreeBytes addrB) (pairTreeBytes addrA addrB) },
    { name := "axioms_merge_overlapping_union", expected := 1
      exec := fun _ =>
        aggrAssertAxiomsMerge (.some treeABRoot) (.some treeBCRoot) (.some treeABCRoot)
          (pairTreeBytes addrA addrB) (pairTreeBytes addrB addrC) (tripleTreeBytesCanon addrA addrB addrC) },
    { name := "axioms_merge_reject_drop_or_tamper", expected := 1
      exec := fun _ =>
        ok1 (aggrAssertAxiomsMerge (.some treeARoot) (.some treeBRoot) .none
               (leafTreeBytes addrA) (leafTreeBytes addrB) .nil == 0 &&
             aggrAssertAxiomsMerge (.some treeARoot) (.some treeBRoot) (.some treeARoot)
               (leafTreeBytes addrA) (leafTreeBytes addrB) (leafTreeBytes addrA) == 0 &&
             aggrAssertAxiomsMerge (.some treeARoot) (.some treeBRoot) (.some treeABRoot)
               (leafTreeBytes addrA) (leafTreeBytes addrB) (pairTreeBytes addrB addrA) == 0 &&
             aggrAssertAxiomsMerge (.some treeARoot) (.some treeBRoot) (.some treeABRoot)
               (leafTreeBytes addrA) (leafTreeBytes addrB) (ofNatList [226, 1]) == 0) },

    -- 4. Canonical trees & flat/structural discharge
    { name := "tree_canon_1_2_3_leaves", expected := 1
      exec := fun _ =>
        ok1 ((aggrCheckCanonicalTree treeARoot (leafTreeBytes addrA)).ok == 1 &&
             (aggrCheckCanonicalTree treeABRoot (pairTreeBytes addrA addrB)).ok == 1 &&
             (aggrCheckCanonicalTree treeABCRoot (tripleTreeBytesCanon addrA addrB addrC)).ok == 1) },
    { name := "tree_reject_bad_tag_empty_unsorted_dup_trailing", expected := 1
      exec := fun _ =>
        let dupRoot := aggrNodeHash treeARoot treeARoot
        let unsRoot := aggrNodeHash treeBRoot treeARoot
        ok1 ((aggrCheckCanonicalTree treeARoot (.cons 225 (.cons 0 (digestBytesOnto addrA .nil)))).ok == 0 &&
             (aggrCheckCanonicalTree dummyDigestBytes (ofNatList [226, 1])).ok == 0 &&
             (aggrCheckCanonicalTree unsRoot (pairTreeBytes addrB addrA)).ok == 0 &&
             (aggrCheckCanonicalTree dupRoot (pairTreeBytes addrA addrA)).ok == 0 &&
             (aggrCheckCanonicalTree treeARoot (appendBytes (leafTreeBytes addrA) (.cons 0 .nil))).ok == 0) },
    { name := "flat_difference_f52_direction", expected := 1
      exec := fun _ =>
        ok1 (aggrAssertDifference listA listB listB listA == 1 &&
             aggrAssertDifference listB listA listB listAB == 1 &&
             aggrAssertDifference listB .nil listB .nil == 0 &&
             aggrAssertDifference listB listB listB listB == 1 &&
             aggrAssertDifference listB listB listB .nil == 0 &&
             aggrAssertDisjoint listA listB == 1 &&
             aggrAssertDisjoint listA listA == 0 &&
             aggrAssertDisjointUnion listA listB listAB == 1 &&
             aggrAssertDisjointUnion listAB listBC listABC == 0) },
    { name := "structural_discharge_choice_and_diff", expected := 1
      exec := fun _ =>
        let carry := ofNatList [0]
        let carryTrail := ofNatList [0, 0]
        let badTag := ofNatList [2]
        let depth0 := ofNatList [1, 0]
        let depth65 := ofNatList [1, 65]
        let pathR2L := .cons 1 (.cons 1 (.cons 1 (digestBytesOnto treeBRoot .nil)))
        let pathR2L_2step :=
          .cons 1 (.cons 2 (.cons 1 (digestBytesOnto treeBRoot (.cons 1 (digestBytesOnto (aggrLeafHash addrC) .nil)))))
        let pathWrongSide := .cons 1 (.cons 1 (.cons 0 (digestBytesOnto treeBRoot .nil)))
        let pathWrongRoot := .cons 1 (.cons 1 (.cons 1 (digestBytesOnto treeARoot .nil)))
        let tbl : PathTable := .cons { candidate := addrA, bytes := carry }
          (.cons { candidate := addrB, bytes := pathR2L } .nil)
        ok1 ((aggrVerifyDischargeChoice addrA 0 treeARoot treeBRoot carry).ok == 1 &&
             (aggrVerifyDischargeChoice addrA 0 treeARoot treeBRoot carryTrail).ok == 0 &&
             (aggrVerifyDischargeChoice addrA 0 treeARoot treeBRoot badTag).ok == 0 &&
             (aggrVerifyDischargeChoice addrA 2 treeARoot treeBRoot depth0).ok == 0 &&
             (aggrVerifyDischargeChoice addrA 2 treeARoot treeBRoot depth65).ok == 0 &&
             (aggrVerifyDischargeChoice addrA 2 treeARoot treeBRoot pathR2L).ok == 1 &&
             (aggrVerifyDischargeChoice addrA 2 treeABRoot (aggrLeafHash addrC) pathR2L_2step).ok == 1 &&
             (aggrVerifyDischargeChoice addrA 0 treeARoot treeBRoot pathR2L).ok == 0 &&
             (aggrVerifyDischargeChoice addrA 1 treeARoot treeBRoot pathR2L).ok == 0 &&
             (aggrVerifyDischargeChoice addrA 2 treeARoot treeBRoot pathWrongSide).ok == 0 &&
             (aggrVerifyDischargeChoice addrA 2 treeARoot treeBRoot pathWrongRoot).ok == 0 &&
             aggrAssertStructuralDifference listA listB treeBRoot treeBRoot listA tbl == 1) },

    -- 5. Cross-binding validator 5
    { name := "class_roles_exact_13", expected := 1
      exec := fun _ =>
        ok1 (((List.range 110).all fun i =>
          (aggrIsClassRole i == 1) == classRoleSet.contains i)) },
    { name := "binding_class_honest_108_invariance", expected := 1
      exec := fun _ =>
        let r0 := aggrBindingClass rtAddr rtBytes
        let (rtNonClsA, rtNonClsB) := mkRoleTable 4 108 (roleEntries108 (some (3, mkAddr 0xFE 0x09)))
        let r1 := aggrBindingClass rtNonClsA rtNonClsB
        let (rtClsA, rtClsB) := mkRoleTable 4 108 (roleEntries108 (some (57, mkAddr 0xFE 0x09)))
        let r2 := aggrBindingClass rtClsA rtClsB
        ok1 (r0.ok == 1 && r1.ok == 1 && r2.ok == 1 &&
             digestBytesEq r0.cls r1.cls == 1 &&
             digestBytesEq r0.cls r2.cls == 0) },
    { name := "binding_class_reject_bad_hash_hdr_cnt_order_trunc", expected := 1
      exec := fun _ =>
        let (rt107A, rt107B) := mkRoleTable 4 107 ((roleEntries108).take 107)
        let (rt109A, rt109B) := mkRoleTable 4 109 (roleEntries108 ++ [(108, addrA)])
        let swapped := match roleEntries108 with
          | (0, a0) :: (1, a1) :: rest => (1, a1) :: (0, a0) :: rest
          | xs => xs
        let (rtSwA, rtSwB) := mkRoleTable 4 108 swapped
        let badHdrBs := .cons 232 (.cons 2 (.cons 4 (.cons 108 (mkRoleEntries roleEntries108 (.cons 0 .nil)))))
        let (rtTrA, rtTrB) := mkRoleTable 4 108 ((roleEntries108).take 107) .nil
        ok1 ((aggrBindingClass addrA rtBytes).ok == 0 &&
             (aggrBindingClass (bytesToAddr badHdrBs) badHdrBs).ok == 0 &&
             (aggrBindingClass rt107A rt107B).ok == 0 &&
             (aggrBindingClass rt109A rt109B).ok == 0 &&
             (aggrBindingClass rtSwA rtSwB).ok == 0 &&
             (aggrBindingClass rtTrA rtTrB).ok == 0) },
    { name := "context_class_v3_v5_and_rejects", expected := 1
      exec := fun _ =>
        let c3 := { ctx3 with binding := rtAddr }
        let r3 := aggrContextClass c3 rtBytes
        let r5 := aggrContextClass ctx5 .nil
        ok1 (r3.ok == 1 && r5.ok == 1 && digestBytesEq r5.cls ctx5.binding == 1 &&
             (aggrContextClass ctx4 rtBytes).ok == 0 &&
             (aggrContextClass { ctx3 with validator := 10 } rtBytes).ok == 0 &&
             (aggrContextClass { ctx3 with validator := 11 } rtBytes).ok == 0 &&
             (aggrContextClass { ctx3 with validator := 0 } rtBytes).ok == 0) },

    -- 6. Catalog join shape 16
    { name := "catalog_part_v3_v5_and_catalog", expected := 1
      exec := fun _ =>
        let r3 := aggrCatalogPart (packAddress (bytesToAddr ceV3)) ceV3 .nil
        let r5 := aggrCatalogPart (packAddress (bytesToAddr ceV5)) ceV5 .nil
        let rc := aggrCatalogPart (packAddress (bytesToAddr catAB)) catAB (pairTreeBytes addrA addrB)
        ok1 (r3.ok == 1 && aggrAssertSameList r3.val (.cons (bytesToAddr ceV3) .nil) == 1 &&
             r5.ok == 1 && aggrAssertSameList r5.val (.cons (bytesToAddr ceV5) .nil) == 1 &&
             rc.ok == 1 && aggrAssertSameList rc.val listAB == 1) },
    { name := "catalog_part_rejects", expected := 1
      exec := fun _ =>
        let ceV10 := mkCheckEnv 10 (extra := digestBytesOnto addrD .nil)
        let chk3 := mkCheck 3
        let catV4 := mkCatalogClaim 4 4 treeABRoot
        ok1 ((aggrCatalogPart zeroDigest32Words ceV3 .nil).ok == 0 &&
             (aggrCatalogPart (packAddress (bytesToAddr ceV4)) ceV4 .nil).ok == 0 &&
             (aggrCatalogPart (packAddress (bytesToAddr ceV3Asm)) ceV3Asm .nil).ok == 0 &&
             (aggrCatalogPart (packAddress (bytesToAddr ceV10)) ceV10 .nil).ok == 0 &&
             (aggrCatalogPart (packAddress (bytesToAddr chk3)) chk3 .nil).ok == 0 &&
             (aggrCatalogPart (packAddress (bytesToAddr catAB)) catAB (leafTreeBytes addrA)).ok == 0 &&
             (aggrCatalogPart (packAddress (bytesToAddr catAB)) catAB (pairTreeBytes addrB addrA)).ok == 0 &&
             (aggrCatalogPart (packAddress (bytesToAddr catV4)) catV4 (pairTreeBytes addrA addrB)).ok == 0) },

    -- 7. Dynamic link shape 17 & bridge cert fail-closed checks
    { name := "parse_dynamic_link_valid_and_rejects", expected := 1
      exec := fun _ =>
        let dl0 := mkDynamicLink (mkU64List 2) (mkU64List 1) .noBridge
        let br := OptBridge.someBridge addrSpec addrBind addrTgt (u64BytesOfU32 1) addrCert
        let dl1 := mkDynamicLink (mkU64List 8) (mkU64List 8) br
        let badBtag := appendBytes (dropLastBytes dl0) (.cons 2 .nil)
        ok1 ((aggrParseDynamicLink dl0).ok == 1 &&
             (aggrParseDynamicLink dl1).ok == 1 &&
             (aggrParseDynamicLink (appendBytes dl0 (.cons 0 .nil))).ok == 0 &&
             (aggrParseDynamicLink (dropLastBytes dl1)).ok == 0 &&
             (aggrParseDynamicLink badBtag).ok == 0) },
    { name := "security_envelope_preset_and_rejects", expected := 1
      exec := fun _ =>
        ok1 (aggrAssertSecurityEnvelope baseEnvParams == 1 &&
             aggrAssertSecurityEnvelope { baseEnvParams with capHeight := 1 } == 0 &&
             aggrAssertSecurityEnvelope { baseEnvParams with logFinalPolyLen := 1 } == 0 &&
             aggrAssertSecurityEnvelope { baseEnvParams with maxLogArity := 2 } == 0 &&
             aggrAssertSecurityEnvelope { baseEnvParams with logBlowup := 3 } == 0 &&
             aggrAssertSecurityEnvelope { baseEnvParams with numQueries := 127 } == 0 &&
             aggrAssertSecurityEnvelope { baseEnvParams with queryPowBits := 19 } == 0) },
    { name := "codec_arity_1_and_2", expected := 1
      exec := fun _ =>
        let c1 := u64BytesOfU32 1
        let c2 := u64BytesOfU32 2
        ok1 (aggrAssertCodecArity c1 (mkU64List 8) (mkU64List 8) == 1 &&
             aggrAssertCodecArity c1 (mkU64List 8) (mkU64List 7) == 0 &&
             aggrAssertCodecArity c1 (mkU64List 7) (mkU64List 8) == 0 &&
             aggrAssertCodecArity c2 (mkU64List 8) .nil == 1 &&
             aggrAssertCodecArity c2 (mkU64List 8) (mkU64List 1) == 0 &&
             aggrAssertCodecArity c2 (mkU64List 7) .nil == 0) },
    { name := "linked_merge_valid_and_rejects", expected := 1
      exec := fun _ =>
        ok1 (aggrAssertLinkedMerge .none .none .none .nil .nil == 1 &&
             aggrAssertLinkedMerge (.some treeARoot) .none (.some treeARoot) .nil .nil == 1 &&
             aggrAssertLinkedMerge .none (.some addrA) (.some treeARoot) .nil .nil == 1 &&
             aggrAssertLinkedMerge (.some treeARoot) (.some addrA) (.some treeARoot) .nil .nil == 1 &&
             aggrAssertLinkedMerge (.some treeARoot) (.some addrB) (.some treeABRoot)
               (leafTreeBytes addrA) (pairTreeBytes addrA addrB) == 1 &&
             aggrAssertLinkedMerge .none (.some addrA) .none .nil .nil == 0 &&
             aggrAssertLinkedMerge .none (.some addrA) (.some treeBRoot) .nil .nil == 0 &&
             aggrAssertLinkedMerge (.some treeARoot) (.some addrB) (.some treeARoot)
               (leafTreeBytes addrA) (leafTreeBytes addrA) == 0) },
    { name := "bridge_cert_rejects_bad_auxkind_and_empty_child", expected := 1
      exec := fun _ =>
        let w0 := { emptyStepWitness with auxKind0 := 0, child1Preimage := bridgeClaim228 }
        let w1 := { w0 with auxKind0 := 1 }
        let w2 := { w0 with auxKind0 := 2 }
        ok1 (aggrVerifyBridgeCert 1 addrSpec addrBind addrTgt honestAllowedParams honestAllowedDigest w0 == 0 &&
             aggrVerifyBridgeCert 1 addrSpec addrBind addrTgt honestAllowedParams honestAllowedDigest w1 == 0 &&
             aggrVerifyBridgeCert 1 addrSpec addrBind addrTgt honestAllowedParams honestAllowedDigest w2 == 0) },

    -- 8. Eval discharge shape 18 & `@Eq` check record
    { name := "parse_eval_assumption", expected := 1
      exec := fun _ =>
        let e0 := mkEvalAssumption .noCircuitRef
        let e1 := mkEvalAssumption (.someCircuitRef addrVk (u64BytesOfU32 0))
        ok1 ((aggrParseEvalAssumption e0).ok == 1 &&
             (aggrParseEvalAssumption e1).ok == 1 &&
             (aggrParseEvalAssumption (appendBytes e0 (.cons 0 .nil))).ok == 0 &&
             (aggrParseEvalAssumption (appendBytes (dropLastBytes e0) (.cons 2 .nil))).ok == 0) },
    { name := "parse_eval_assumed_valid_and_rejects", expected := 1
      exec := fun _ =>
        let evalTail := digestBytesOnto addrC .nil
        let lnkTail := .cons 1 (digestBytesOnto addrC (digestBytesOnto addrD .nil))
        let lnkNoneTail := .cons 0 (digestBytesOnto addrD .nil)
        ok1 ([10, 11, 16, 17].all (fun v => (aggrParseEvalAssumed (mkCheckEnv v (extra := evalTail))).ok == 1) &&
             [12, 13].all (fun v => (aggrParseEvalAssumed (mkCheckEnv v (extra := lnkTail))).ok == 1) &&
             (aggrParseEvalAssumed (mkCheckEnv 12 (extra := lnkNoneTail))).ok == 0 &&
             (aggrParseEvalAssumed (mkCheckEnv 13 (extra := lnkNoneTail))).ok == 0 &&
             [3, 4, 5, 14, 15].all (fun v => (aggrParseEvalAssumed (mkCheckEnv v)).ok == 0) &&
             (aggrParseEvalAssumed (mkLeafEvalClaim 4 10)).ok == 0 &&
             (aggrParseEvalAssumed (mkCheckEnv 10 (extra := appendBytes evalTail (.cons 0 .nil)))).ok == 0) },
    { name := "parse_eval_discharge_out_parity_and_isolation", expected := 1
      exec := fun _ =>
        let evalTail := digestBytesOnto addrC .nil
        let lnkTail := .cons 0 (digestBytesOnto addrD .nil)
        ok1 ((aggrParseEvalDischargeOut (mkCheck 14) 228 10).ok == 1 &&
             (aggrParseEvalDischargeOut (mkCheck 15) 228 11).ok == 1 &&
             (aggrParseEvalDischargeOut (mkCheck 15) 228 10).ok == 0 &&
             (aggrParseEvalDischargeOut (mkCheck 14) 228 11).ok == 0 &&
             (aggrParseEvalDischargeOut (mkCheck 13 (extra := lnkTail)) 228 10).ok == 0 &&
             (aggrParseEvalDischargeOut (mkCheck 12 (extra := lnkTail)) 228 11).ok == 0 &&
             (aggrParseEvalDischargeOut (mkCheckEnv 14) 228 10).ok == 0 &&
             (aggrParseEvalDischargeOut (mkCheck 14) 228 3).ok == 0 &&
             (aggrParseEvalDischargeOut (mkCheck 16 (extra := evalTail)) 228 12).ok == 0) },
    { name := "extract_removed_leaf_and_packed_addr", expected := 1
      exec := fun _ =>
        let rSingle := aggrExtractRemovedLeaf listA .nil
        let rMid := aggrExtractRemovedLeaf listABC listAC
        let packed := packAddrToU64List addrA
        let badHi := match packed with
          | .cons w rest => .cons { w with b4 := 1 } rest
          | xs => xs
        ok1 (rSingle.ok == 1 && digestBytesEq rSingle.removed addrA == 1 &&
             rMid.ok == 1 && digestBytesEq rMid.removed addrB == 1 &&
             (aggrExtractRemovedLeaf .nil .nil).ok == 0 &&
             (aggrExtractRemovedLeaf listAB listAB).ok == 0 &&
             (aggrExtractRemovedLeaf listAB .nil).ok == 0 &&
             (aggrExtractRemovedLeaf listAB listC).ok == 0 &&
             aggrAssertPackedAddrU64s packed addrA == 1 &&
             aggrAssertPackedAddrU64s packed addrB == 0 &&
             aggrAssertPackedAddrU64s badHi addrA == 0 &&
             aggrAssertPackedAddrU64s (mkU64List 7) addrA == 0) },
    { name := "binding_eq_addr_honest_and_rejects", expected := 1
      exec := fun _ =>
        let r := aggrBindingEqAddr rtAddr rtBytes
        let (noEqA, noEqB) := mkRoleTable 4 2 [(0, addrA), (1, addrB)]
        let badHdr := ofNatList [232, 2, 4, 0, 0]
        ok1 (r.ok == 1 && digestBytesEq r.val addrEq == 1 &&
             (aggrBindingEqAddr noEqA noEqB).ok == 0 &&
             (aggrBindingEqAddr addrA rtBytes).ok == 0 &&
             (aggrBindingEqAddr (bytesToAddr badHdr) badHdr).ok == 0) },
    { name := "eq_check_record_honest_defn_thm_and_sharing", expected := 1
      exec := fun _ =>
        let (shA, shB) := mkEqRecord 208 0x01 (shareBytes := ofNatList [1, 0])
        ok1 (aggrVerifyEqCheckRecord eqRecAddr rtAddr addrLhs addrRhs addrTyp rtBytes eqRecBytes == 1 &&
             aggrVerifyEqCheckRecord eqThmAddr rtAddr addrLhs addrRhs addrTyp rtBytes eqThmBytes == 1 &&
             aggrVerifyEqCheckRecord shA rtAddr addrLhs addrRhs addrTyp rtBytes shB == 1) },
    { name := "eq_check_record_rejects", expected := 1
      exec := fun _ =>
        let (badCtagA, badCtagB) := mkEqRecord 209 0x01
        let (unsafA, unsafB) := mkEqRecord 208 0x00
        let (partA, partB) := mkEqRecord 208 0x02
        let (opaqA, opaqB) := mkEqRecord 208 0x05
        let (lvl1A, lvl1B) := mkEqRecord 208 0x01 (lvlsBytes := .cons 1 .nil)
        let (ref3A, ref3B) := mkEqRecord 208 0x01 (nrefs := 3) (refs := [addrEq, addrTyp, addrLhs])
        let (badR0A, badR0B) := mkEqRecord 208 0x01 (refs := [addrEqAlt, addrTyp, addrLhs, addrRhs])
        let (badR3A, badR3B) := mkEqRecord 208 0x01 (refs := [addrEq, addrTyp, addrLhs, addrA])
        let (badValA, badValB) := mkEqRecord 208 0x01 (valBytes := .cons 0xFF .nil) (refs := []) (tail := .nil)
        ok1 (aggrVerifyEqCheckRecord addrA rtAddr addrLhs addrRhs addrTyp rtBytes eqRecBytes == 0 &&
             aggrVerifyEqCheckRecord badCtagA rtAddr addrLhs addrRhs addrTyp rtBytes badCtagB == 0 &&
             aggrVerifyEqCheckRecord unsafA rtAddr addrLhs addrRhs addrTyp rtBytes unsafB == 0 &&
             aggrVerifyEqCheckRecord partA rtAddr addrLhs addrRhs addrTyp rtBytes partB == 0 &&
             aggrVerifyEqCheckRecord opaqA rtAddr addrLhs addrRhs addrTyp rtBytes opaqB == 0 &&
             aggrVerifyEqCheckRecord lvl1A rtAddr addrLhs addrRhs addrTyp rtBytes lvl1B == 0 &&
             aggrVerifyEqCheckRecord ref3A rtAddr addrLhs addrRhs addrTyp rtBytes ref3B == 0 &&
             aggrVerifyEqCheckRecord badR0A rtAddr addrLhs addrRhs addrTyp rtBytes badR0B == 0 &&
             aggrVerifyEqCheckRecord badR3A rtAddr addrLhs addrRhs addrTyp rtBytes badR3B == 0 &&
             aggrVerifyEqCheckRecord badValA rtAddr addrLhs addrRhs addrTyp rtBytes badValB == 0) },

    -- 9. 19-shape dispatch & recursive tree arity
    { name := "shapes_0_to_18_rec_child_arity", expected := 1
      exec := fun _ =>
        let expectedFixed : List (Nat × Nat × Nat) := [
          (0, 0, 0), (1, 1, 0),
          (2, 0, 0), (3, 0, 1), (4, 1, 0), (5, 1, 1),
          (6, 0, 0), (7, 0, 1), (8, 1, 0), (9, 1, 1),
          (10, 0, 0), (11, 1, 1), (12, 1, 0),
          (13, 0, 0), (14, 1, 0), (15, 1, 1), (16, 1, 1)
        ]
        let okFixed := expectedFixed.all fun (sh, r0, r1) =>
          let w := baseStep sh
          stepHasRecChild0 w == r0 && stepHasRecChild1 w == r1
        let dlNo := mkDynamicLink .nil .nil .noBridge
        let dlBr := mkDynamicLink .nil .nil (.someBridge addrSpec addrBind addrTgt (u64BytesOfU32 1) addrCert)
        let ok17 :=
          stepHasRecChild1 { baseStep 17 with auxKind0 := 1, outputBytes := dlNo } == 0 &&
          stepHasRecChild1 { baseStep 17 with auxKind0 := 0, outputBytes := dlBr } == 0 &&
          stepHasRecChild1 { baseStep 17 with auxKind0 := 1, outputBytes := dlBr } == 1
        let ok18 := [0, 1].all fun a0 => [0, 1].all fun a1 =>
          let w := { baseStep 18 with auxKind0 := a0, auxKind1 := a1 }
          stepHasRecChild0 w == a0 && stepHasRecChild1 w == a1
        ok1 (okFixed && ok17 && ok18) },
    { name := "verify_step_rejects_all_19_empty_and_oob", expected := 1
      exec := fun _ =>
        let okShapes := (List.range 20).all fun sh =>
          verifyAggregateStep honestAllowedDigest zeroDigest32Words (baseStep sh) == 0
        let okBadAllowed := verifyAggregateStep zeroDigest32Words zeroDigest32Words (baseStep 0) == 0
        let ok255 := verifyAggregateStep honestAllowedDigest zeroDigest32Words (baseStep 255) == 0
        let okArity :=
          verifyAggregateRoot honestAllowedDigest zeroDigest32Words (.step0 (baseStep 1)) == 0 &&
          verifyAggregateRoot honestAllowedDigest zeroDigest32Words (.step1 (baseStep 0) (.step0 (baseStep 0))) == 0 &&
          verifyAggregateRoot honestAllowedDigest zeroDigest32Words (.step1 (baseStep 5) (.step0 (baseStep 0))) == 0 &&
          verifyAggregateRoot honestAllowedDigest zeroDigest32Words
            (.step2 (baseStep 1) (.step0 (baseStep 0)) (.step0 (baseStep 0))) == 0
        ok1 (okShapes && okBadAllowed && ok255 && okArity) },

    -- 10. Explicit KNOWN-LOOSENESS adversarial witnesses (A4.1–A4.4 + tag-228 disjunct)
    -- A4.1: aggrBindingClass ignores version and trailing bytes after 108 entries.
    { name := "looseness_a4_1_binding_class_ver_0", expected := 0, loosenessCurrent? := some 1
      note := "aggrBindingClass ignores role-table version byte (accepts 0 != 4)"
      exec := fun _ =>
        let (a, bs) := mkRoleTable 0 108 (roleEntries108 (some (8, addrEq)))
        (aggrBindingClass a bs).ok },
    { name := "looseness_a4_1_binding_class_ver_99", expected := 0, loosenessCurrent? := some 1
      note := "aggrBindingClass ignores role-table version byte (accepts 99 != 4)"
      exec := fun _ =>
        let (a, bs) := mkRoleTable 99 108 (roleEntries108 (some (8, addrEq)))
        (aggrBindingClass a bs).ok },
    { name := "looseness_a4_1_binding_class_trailing_garbage", expected := 0, loosenessCurrent? := some 1
      note := "aggrBindingClass ignores trailing bytes after 108 entries (and preserves class hash)"
      exec := fun _ =>
        let (a, bs) := mkRoleTable 4 108 (roleEntries108 (some (8, addrEq))) (ofNatList [0xDE, 0xAD, 0xBE, 0xEF])
        let r := aggrBindingClass a bs
        let rHonest := aggrBindingClass rtAddr rtBytes
        ok1 (r.ok == 1 && digestBytesEq r.cls rHonest.cls == 1) },
    { name := "looseness_a4_1_binding_class_missing_evidence_count", expected := 0, loosenessCurrent? := some 1
      note := "aggrBindingClass accepts 108 entries with no trailing evidence-count byte"
      exec := fun _ =>
        let (a, bs) := mkRoleTable 4 108 (roleEntries108 (some (8, addrEq))) .nil
        (aggrBindingClass a bs).ok },

    -- A4.2: aggrBindingEqAddr / aggrFindRoleAddr ignores version, count, sorting, duplicates, and trailing Nil.
    { name := "looseness_a4_2_binding_eq_ver_99", expected := 0, loosenessCurrent? := some 1
      note := "aggrBindingEqAddr ignores role-table version byte (accepts 99 != 4)"
      exec := fun _ =>
        let (a, bs) := mkRoleTable 99 108 (roleEntries108 (some (8, addrEq)))
        (aggrBindingEqAddr a bs).ok },
    { name := "looseness_a4_2_binding_eq_count_1", expected := 0, loosenessCurrent? := some 1
      note := "aggrBindingEqAddr does not enforce count == 108 (accepts count == 1)"
      exec := fun _ =>
        let (a, bs) := mkRoleTable 4 1 [(8, addrEq)]
        (aggrBindingEqAddr a bs).ok },
    { name := "looseness_a4_2_binding_eq_unsorted", expected := 0, loosenessCurrent? := some 1
      note := "aggrFindRoleAddr does not check ascending role-index order ([20, 8])"
      exec := fun _ =>
        let (a, bs) := mkRoleTable 4 2 [(20, addrA), (8, addrEq)]
        (aggrBindingEqAddr a bs).ok },
    { name := "looseness_a4_2_binding_eq_duplicate_role8", expected := 0, loosenessCurrent? := some 1
      note := "aggrFindRoleAddr accepts duplicate role 8 and returns the first address"
      exec := fun _ =>
        let (a, bs) := mkRoleTable 4 2 [(8, addrEq), (8, addrEqAlt)]
        let r := aggrBindingEqAddr a bs
        ok1 (r.ok == 1 && digestBytesEq r.val addrEq == 1) },
    { name := "looseness_a4_2_binding_eq_truncated_after_role8", expected := 0, loosenessCurrent? := some 1
      note := "aggrFindRoleAddr stops on match without reading remaining declared entries (cnt=10, 1 present)"
      exec := fun _ =>
        let (a, bs) := mkRoleTable 4 10 [(8, addrEq)] .nil
        (aggrBindingEqAddr a bs).ok },
    { name := "looseness_a4_2_binding_eq_trailing_garbage", expected := 0, loosenessCurrent? := some 1
      note := "aggrBindingEqAddr does not require EOF / canonical evidence after role 8"
      exec := fun _ =>
        let (a, bs) := mkRoleTable 4 1 [(8, addrEq)] (ofNatList [0xFF, 0xEE, 0xDD])
        (aggrBindingEqAddr a bs).ok },

    -- A4.3: aggrVerifyEqCheckRecord ignores bits 4..7 of flags, _u_idx, trailing refs/univs/bytes.
    { name := "looseness_a4_3_eq_rec_flags_high_bits_0xf1", expected := 0, loosenessCurrent? := some 1
      note := "aggrVerifyEqCheckRecord ignores bits 4..7 of flags (0xF1 has invalid asserts nibble 0xF)"
      exec := fun _ =>
        let (a, bs) := mkEqRecord 208 0xF1
        aggrVerifyEqCheckRecord a rtAddr addrLhs addrRhs addrTyp rtBytes bs },
    { name := "looseness_a4_3_eq_rec_flags_thm_asserts_0x19", expected := 0, loosenessCurrent? := some 1
      note := "aggrVerifyEqCheckRecord ignores bits 4..7 of flags (0x19 theorem with assertions)"
      exec := fun _ =>
        let (a, bs) := mkEqRecord 208 0x19
        aggrVerifyEqCheckRecord a rtAddr addrLhs addrRhs addrTyp rtBytes bs },
    { name := "looseness_a4_3_eq_rec_oob_univ_idx", expected := 0, loosenessCurrent? := some 1
      note := "aggrVerifyEqCheckRecord ignores parsed universe index _u_idx (12345 with 1-entry univ table)"
      exec := fun _ =>
        -- TagN0(12345) = 128 + 47*256 + 185 = [0xAF, 0xB9]
        let (a, bs) := mkEqRecord 208 0x01 (uIdxBytes := ofNatList [0xAF, 0xB9])
        aggrVerifyEqCheckRecord a rtAddr addrLhs addrRhs addrTyp rtBytes bs },
    { name := "looseness_a4_3_eq_rec_nrefs_100_truncated", expected := 0, loosenessCurrent? := some 1
      note := "aggrVerifyEqCheckRecord checks nrefs > 3 and skips reading refs 4..99, univs, and binders"
      exec := fun _ =>
        let (a, bs) := mkEqRecord 208 0x01 (nrefs := 100) (tail := .nil)
        aggrVerifyEqCheckRecord a rtAddr addrLhs addrRhs addrTyp rtBytes bs },
    { name := "looseness_a4_3_eq_rec_missing_univs_binders", expected := 0, loosenessCurrent? := some 1
      note := "aggrVerifyEqCheckRecord accepts EOF immediately after refs[0..3]"
      exec := fun _ =>
        let (a, bs) := mkEqRecord 208 0x01 (tail := .nil)
        aggrVerifyEqCheckRecord a rtAddr addrLhs addrRhs addrTyp rtBytes bs },
    { name := "looseness_a4_3_eq_rec_trailing_garbage", expected := 0, loosenessCurrent? := some 1
      note := "aggrVerifyEqCheckRecord ignores arbitrary trailing bytes after refs[0..3]"
      exec := fun _ =>
        let (a, bs) := mkEqRecord 208 0x01 (tail := ofNatList [0xDE, 0xAD, 0xBE, 0xEF])
        aggrVerifyEqCheckRecord a rtAddr addrLhs addrRhs addrTyp rtBytes bs },
    { name := "looseness_a4_3_eq_rec_let_header_ge_16", expected := 0, loosenessCurrent? := some 1
      note := "aggrSkipExprsFuel accepts letE header value 24 >= 16 without range check"
      exec := fun _ =>
        let (a, bs) := mkEqRecord 208 0x01 (valBytes := ofNatList [0xA8, 0x10, 0x00, 0x00, 0x00])
        aggrVerifyEqCheckRecord a rtAddr addrLhs addrRhs addrTyp rtBytes bs },

    -- A4.4: aggrAssertCodecArity leaves codecs ∉ {1, 2} unchecked.
    { name := "looseness_a4_4_codec_0_empty", expected := 0, loosenessCurrent? := some 1
      note := "aggrAssertCodecArity returns 1 unconditionally for codec 0"
      exec := fun _ => aggrAssertCodecArity (u64BytesOfU32 0) .nil .nil },
    { name := "looseness_a4_4_codec_3_arbitrary_arity", expected := 0, loosenessCurrent? := some 1
      note := "aggrAssertCodecArity returns 1 unconditionally for codec 3 with (1, 9) arity"
      exec := fun _ => aggrAssertCodecArity (u64BytesOfU32 3) (mkU64List 1) (mkU64List 9) },
    { name := "looseness_a4_4_codec_u64_max", expected := 0, loosenessCurrent? := some 1
      note := "aggrAssertCodecArity returns 1 unconditionally for codec 2^64 - 1"
      exec := fun _ =>
        let uMax : U64Bytes := { b0 := 255, b1 := 255, b2 := 255, b3 := 255, b4 := 255, b5 := 255, b6 := 255, b7 := 255 }
        aggrAssertCodecArity uMax .nil (mkU64List 1) },

    -- Tag-228 disjunct in aggrVerifyBridgeCert (proved on AggregatePure.aggrVerifyBridgeCert above).
    { name := "looseness_bridge_cert_tag228_disjunct", expected := 0, loosenessCurrent? := some 1
      note := "aggrVerifyBridgeCert accepts certConst = bytesToAddr claim OR certConst = pC.root on tag 228 (proved by bridgeCert_tag228_accepts_{claimAddr,rootAddr}; tag 229 accepts only claim addr)"
      exec := fun _ =>
        let p := aggrParseCheck bridgeClaim228
        let p2 := aggrParseCheckEnv bridgeClaim229
        let claimAddr := bytesToAddr bridgeClaim228
        let claimAddr2 := bytesToAddr bridgeClaim229
        ok1 (p.ok == 1 && digestBytesEq claimAddr p.root == 0 &&
             p2.ok == 1 && digestBytesEq claimAddr2 p2.root == 0) }
  ]

def run : IO UInt32 := do
  IO.println "| case | expected | actual | status |"
  IO.println "| --- | --- | --- | --- |"
  let mut passed : Nat := 0
  let mut loosenesses : Nat := 0
  let mut hardFails : Nat := 0
  for p in probes do
    let actual := p.exec ()
    let (label, isFail, isLoose) :=
      match p.loosenessCurrent? with
      | none =>
        if actual == p.expected then ("PASS", false, false)
        else ("FAIL", true, false)
      | some cur =>
        if actual == cur then ("KNOWN-LOOSENESS", false, true)
        else if actual == p.expected then
          ("FAIL (looseness fixed — remove loosenessCurrent? and lock in as PASS)", true, false)
        else
          (s!"FAIL (unexpected value; expected current {cur} or hardened {p.expected})", true, false)
    if isFail then hardFails := hardFails + 1
    else if isLoose then loosenesses := loosenesses + 1
    else passed := passed + 1
    let expStr := match p.loosenessCurrent? with
      | none => s!"{p.expected}"
      | some cur => s!"{p.expected} (current {cur})"
    let statusStr := if !p.note.isEmpty && (isLoose || isFail) then s!"{label}: {p.note}" else label
    IO.println s!"| {p.name} | {expStr} | {actual} | {statusStr} |"
  IO.println ""
  IO.println s!"Summary: {passed} pass, {loosenesses} known-looseness, {hardFails} fail"
  if hardFails > 0 then
    IO.eprintln s!"AggrFixtures: {hardFails} failure(s)"
    return 1
  return 0

end AggrFixtures

def main : IO UInt32 :=
  AggrFixtures.run
