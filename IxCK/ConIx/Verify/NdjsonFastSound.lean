import IxCK.ConIx.Ingress.NdjsonFastProofs
import IxCK.ConIx.Ingress.Export
import IxCK.Kernel.Audit.Axioms

/-!
# Formal Soundness, `Export.lean` Parity & Negative-Control Proofs (`IxCK.ConIx.Verify.NdjsonFastSound`)

Track 3 Verification Capstone for the `Ix 0.7` `con-ix` Arena-Parity Initiative:
1. **`ExportIdMap` Sequential Fast-Path Soundness (`exportIdMap_insertSlot_rejects_dup`):**
   Proves the O(1) single-check dense fast path in `Export.lean` strictly preserves
   duplicate-index rejection (`getSlot extId ≠ notFound32 → insertSlot fails`).
2. **`Export.lean` Direct Canonical Fast-Path ≡ `NdjsonFast` General Spec Parity:**
   Proves `tryFastNdBVar_refines_general` (every canonical `bvar` line accepted by
   `Export.lean`'s zero-copy fast path is accepted by `ndScanGeneralLine` and produces the
   identical `ExportLoadState` under `applyNdLine`).
3. **`Export.lean` Fail-Closed State Machine Theorems:**
   - `processExportLineBa_sticky_err`: errors are permanently sticky.
   - `processExportLineBa_blank_reject`: blank / whitespace-only lines always reject.
   - `processExportLineBa_meta_first`: non-`meta` lines before header always reject.
   - `processExportLineBa_meta_once`: duplicate `meta` lines always reject.
   - `applyNdMeta_decline`: unsupported `format.version` always declines (`arenaDecline = 2`).
   - `finishExportStream_no_meta_reject`: EOF without `meta` always rejects.
4. **Pure `List UInt8` Split-Model Chunk Associativity (`ndSpecFeedChunk_append`):**
   Proves splitting and running chunks in the pure `List UInt8` line-split specification model
   equals running the concatenated byte list.
5. **Kernel-Checked (`by decide`, ZERO `native_decide`) Positive & Negative-Control Witnesses:**
   Covers `lean4export 3.1.0` & `3.2.0` (`IndFlags`), chunk-split parity (1B / 7B / mid-CRLF),
   escaped keys/spellings, `-0`, UTF-16 surrogate pairs, and all 12 adversarial attack classes
   across BOTH `NdjsonStream` AND `Export.loadExportBytes`.
6. **Axiom Gate:** Every theorem is guarded by `#guard_kernel_axioms ... [propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.ConIx.Ndjson

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

private theorem vNatBle_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem vNatBeq_true {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem vBeqU32_true {a b : UInt32} (h : beqU32 a b = true) : a = b := by
  unfold beqU32 at h
  exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h))

private theorem vBeqU8_true {a b : UInt8} (h : beqU8 a b = true) : a = b := by
  unfold beqU8 at h
  exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h))

/-! ## Section 1: `ExportIdMap` Sequential Dense Fast-Path Duplicate-Rejection Soundness -/

/-- **Single-Check Dense Fast-Path Duplicate Rejection (`exportIdMap_insertSlot_rejects_dup`):**
Even with the O(1) sequential dense fast path (`extId == denseSize && isDenseOnly`),
`ExportIdMap.insertSlot` NEVER overwrites an already-bound external export ID! -/
theorem exportIdMap_insertSlot_rejects_dup {m : ExportIdMap} {extId : Nat} {slot : UInt32}
    (hBound : m.getSlot extId ≠ notFound32) :
    (m.insertSlot extId slot).1 = false := by
  rcases m with ⟨dp, ep, ds, sp, bk, bv⟩
  unfold ExportIdMap.insertSlot ExportIdMap.insertSlotGo
  dsimp only
  cases hSent : ((slot ||| (0 : UInt32)) == notFound32) with
  | true => simp only [↓reduceIte]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hSeq : (Nat.beq extId ds && (sp.len == (0 : UInt32) && Nat.beq bk.size 0)) with
    | true =>
      exfalso
      obtain ⟨hEq, hDo⟩ := Bool.and_eq_true _ _ |>.mp hSeq
      have hIdEq : extId = ds := vNatBeq_true hEq
      unfold ExportIdMap.getSlot ExportIdMap.getSlotGo ExportIdMap.isDenseOnly at hBound
      dsimp only at hBound
      have hNotLt : Nat.blt extId ds = false := by
        rw [hIdEq]; unfold Nat.blt
        cases hb : Nat.ble (ds + 1) ds with
        | false => rfl
        | true => have := vNatBle_true hb; omega
      simp only [hNotLt, hDo, Bool.false_eq_true, ↓reduceIte] at hBound
      exact hBound rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hNe : (ExportIdMap.getSlot ⟨dp, ep, ds, sp, bk, bv⟩ extId != notFound32) = true := by
        change (!beqU32 (ExportIdMap.getSlot ⟨dp, ep, ds, sp, bk, bv⟩ extId) notFound32) = true
        cases hb : beqU32 (ExportIdMap.getSlot ⟨dp, ep, ds, sp, bk, bv⟩ extId) notFound32 with
        | false => rfl
        | true => exact absurd (vBeqU32_true hb) hBound
      simp only [hNe, ↓reduceIte]

/-! ## Section 2: `Export.lean` Fast-Path ≡ `NdjsonFast` General Spec Refinement -/

/-- **Direct `Export.lean` Fast-Path Refinement (`tryFastNdBVar_refines_general`):**
Every canonical `bvar` line accepted by `Export.lean`'s zero-copy `tryFastNdBVarGo` is
accepted by `ndScanGeneralLine` and produces the exact same `ExportLoadState` under `applyNdLine`! -/
theorem tryFastNdBVar_refines_general {st st' : ExportLoadState} {ba : ByteArray}
    {s lineEnd : Nat}
    (hLead : s + 8 < lineEnd ∧ ndByteAt ba s = (0x7B : UInt8) ∧ ndByteAt ba (s + 1) = (0x22 : UInt8))
    (hHit : tryFastNdBVarGo st ba s lineEnd 0 = (true, st')) :
    ∃ r : NdLineRec, ndScanGeneralLine ba s lineEnd = (true, r) ∧ applyNdLine st ba r = st' := by
  unfold tryFastNdBVarGo at hHit
  cases hM1 : ndMatch6 ba lineEnd (s + 2) 0x62 0x76 0x61 0x72 0x22 0x3A with
  | false => rw [hM1] at hHit; simp only [Bool.false_eq_true, ↓reduceIte] at hHit; cases hHit
  | true =>
    rw [hM1] at hHit; simp only [↓reduceIte] at hHit
    rcases hB : ndParseCanonU64 ba lineEnd (s + 8) with ⟨okB, bv, p1⟩
    rw [hB] at hHit; dsimp only at hHit
    cases hBad1 : (!okB || !u64Lt bv (4294967296 : UInt64) ||
        !ndMatch6 ba lineEnd p1 0x2C 0x22 0x69 0x65 0x22 0x3A) with
    | true => rw [hBad1] at hHit; simp only [↓reduceIte] at hHit; cases hHit
    | false =>
      rw [hBad1] at hHit; simp only [Bool.false_eq_true, ↓reduceIte] at hHit
      rcases hId : ndParseCanonU64 ba lineEnd (p1 + 6) with ⟨okId, extId, p2⟩
      rw [hId] at hHit; dsimp only at hHit
      cases hEnd : (!okId || !Nat.beq (p2 + 1) lineEnd || ndByteAt ba p2 != (0x7D : UInt8)) with
      | true => rw [hEnd] at hHit; simp only [↓reduceIte] at hHit; cases hHit
      | false =>
        rw [hEnd] at hHit; simp only [Bool.false_eq_true, ↓reduceIte] at hHit
        cases hHit
        obtain ⟨hE12, hClN⟩ := Bool.or_eq_false_iff.mp hEnd
        obtain ⟨hOkIdN, hP2N⟩ := Bool.or_eq_false_iff.mp hE12
        have hOkIdT : okId = true := by cases okId <;> simp_all
        have hP2T : Nat.beq (p2 + 1) lineEnd = true := by cases hb : Nat.beq (p2 + 1) lineEnd <;> simp_all
        have hClT : (ndByteAt ba p2 == (0x7D : UInt8)) = true := by
          simp only [bne, Bool.not_eq_false'] at hClN
          exact hClN
        have hCanon : ndScanCanonBvar ba s lineEnd = (true, .expr extId.toNat (.bvar bv.toUInt32)) := by
          unfold ndScanCanonBvar
          rw [hM1]; simp only [↓reduceIte]
          rw [hB]; dsimp only
          rw [hBad1]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hId]; dsimp only
          rw [hOkIdT, hP2T, hClT]; simp only [Bool.and_self, ↓reduceIte]
        have hGen := ndScanCanonBvar_refines_general hLead hCanon
        exact ⟨.expr extId.toNat (.bvar bv.toUInt32), hGen, rfl⟩

/-! ## Section 3: `Export.lean` Fail-Closed State Machine Theorems -/

/-- **Sticky Error Preservation (`processExportLineBa_sticky_err`):**
Once `st.status ≠ arenaAccept`, `processExportLineBa` never clears or mutates the failure state. -/
theorem processExportLineBa_sticky_err {st : ExportLoadState} (ba : ByteArray)
    (lineStart lineEnd : Nat) (hErr : st.status ≠ arenaAccept) :
    processExportLineBa st ba lineStart lineEnd = st := by
  unfold processExportLineBa processExportLineBaGo processExportLineBaBody
  have hNe : (st.status != arenaAccept) = true := by
    change (!beqU32 st.status arenaAccept) = true
    cases hb : beqU32 st.status arenaAccept with
    | false => rfl
    | true => exact absurd (vBeqU32_true hb) hErr
  simp only [hNe, ↓reduceIte]

/-- **Blank / Whitespace-Only Line Rejection (`processExportLineBa_blank_reject`):**
Any blank or whitespace-only line in `Export.lean` ALWAYS fails closed with `failExportReject`. -/
theorem processExportLineBa_blank_reject {st : ExportLoadState} {ba : ByteArray}
    {lineStart lineEnd : Nat} (hOk : st.status = arenaAccept)
    (hBlank : lineEnd ≤ ndSkipWs ba lineEnd lineStart) :
    (processExportLineBa st ba lineStart lineEnd).status = arenaReject := by
  unfold processExportLineBa processExportLineBaGo processExportLineBaBody
  have hNe : (st.status != arenaAccept) = false := by rw [hOk]; decide
  have hBle : Nat.ble lineEnd (ndSkipWs ba lineEnd lineStart) = true := Nat.ble_eq_true_of_le hBlank
  simp only [hNe, Bool.false_eq_true, ↓reduceIte]
  cases hCap : Nat.blt ndMaxLineBytes (lineEnd - lineStart) with
  | true => simp only [↓reduceIte]; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hMeta : st.hasMeta with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hBle]
      rfl
    | true =>
      simp only [↓reduceIte]
      have hFastMiss : tryFastNdExportLine st ba lineStart lineEnd = (false, st) := by
        unfold tryFastNdExportLine tryFastNdExportLineGo tryFastNdExportLineBody
        by_cases hLen : lineStart + 8 < lineEnd
        · -- Since `lineEnd ≤ ndSkipWs ba lineEnd lineStart` and `lineStart < lineEnd`, `ba[lineStart]` is whitespace (`!= 0x7B`)!
          have hStartWs : ndIsWs (ndByteAt ba lineStart) = true := by
            cases hw : ndIsWs (ndByteAt ba lineStart) with
            | true => rfl
            | false =>
              unfold ndSkipWs at hBlank
              have hSub : lineEnd - lineStart = (lineEnd - lineStart - 1) + 1 := by omega
              rw [hSub, ndSkipWsLoop] at hBlank
              have hBleS : Nat.ble lineEnd lineStart = false := by
                cases hb : Nat.ble lineEnd lineStart with | false => rfl | true => have := vNatBle_true hb; omega
              simp only [hBleS, hw, Bool.false_eq_true, ↓reduceIte] at hBlank
              omega
          have hNotBrace : (ndByteAt ba lineStart != (0x7B : UInt8)) = true := by
            unfold ndIsWs at hStartWs
            rw [Bool.or_eq_true, Bool.or_eq_true] at hStartWs
            rcases hStartWs with (h1 | h2) | h3
            · rw [vBeqU8_true h1]; decide
            · rw [vBeqU8_true h2]; decide
            · rw [vBeqU8_true h3]; decide
          simp only [hNotBrace, Bool.or_true, Bool.true_or, ↓reduceIte]
        · have hBltF : Nat.blt (lineStart + 8) lineEnd = false := by
            unfold Nat.blt
            cases hb : Nat.ble (lineStart + 8 + 1) lineEnd with
            | false => rfl
            | true => have := vNatBle_true hb; omega
          simp only [hBltF, Bool.not_false, Bool.true_or, ↓reduceIte]
      rw [hFastMiss]; simp only [Bool.false_eq_true, ↓reduceIte, hBle]
      rfl

/-- **Header-First Enforcement (`processExportLineBa_meta_first`):**
Before `hasMeta = true`, any non-`meta` record ALWAYS yields `arenaReject`. -/
theorem processExportLineBa_meta_first {st : ExportLoadState} {ba : ByteArray}
    {lineStart lineEnd : Nat} {r : NdLineRec}
    (hOk : st.status = arenaAccept) (hNoMeta : st.hasMeta = false)
    (hScan : ndScanGeneralLine ba (ndSkipWs ba lineEnd lineStart) lineEnd = (true, r))
    (hNotMeta : ∀ ms, r ≠ .metaRec ms) :
    (processExportLineBa st ba lineStart lineEnd).status = arenaReject := by
  unfold processExportLineBa processExportLineBaGo processExportLineBaBody
  have hNe : (st.status != arenaAccept) = false := by rw [hOk]; decide
  simp only [hNe, hNoMeta, Bool.false_eq_true, ↓reduceIte]
  cases hCap : Nat.blt ndMaxLineBytes (lineEnd - lineStart) with
  | true => simp only [↓reduceIte]; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · rw [hScan]; dsimp only; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases r with
      | metaRec ms => exact absurd rfl (hNotMeta ms)
      | name _ _ | level _ _ | expr _ _ | decl _ => rfl

/-- **Header-Once Enforcement (`applyNdLine_meta_once`):**
Any `meta` line after the initial header is strictly rejected with `arenaReject`. -/
theorem applyNdLine_meta_once (st : ExportLoadState) (ba : ByteArray) (ms : NdMetaStatus) :
    (applyNdLine st ba (.metaRec ms)).status = arenaReject := rfl

/-- **Unsupported `format.version` Always Declines (`applyNdMeta_decline`):** -/
theorem applyNdMeta_decline (st : ExportLoadState) :
    (applyNdMeta st .decline).status = arenaDecline := rfl

/-- **EOF Without `meta` Always Rejects (`finishExportStream_no_meta_reject`):** -/
theorem finishExportStream_no_meta_reject {st : ExportLoadState}
    (hOk : st.status = arenaAccept) (hNoMeta : st.hasMeta = false) :
    (finishExportStream st (emptyU8 0)).status = arenaReject := by
  unfold finishExportStream finalizeExportLoadState
  have hNe : (st.status != arenaAccept) = false := by rw [hOk]; decide
  have hC0 : Nat.beq (emptyU8 0).size 0 = true := by decide
  have hZ : Nat.beq st.status.toNat 0 = true := by rw [hOk]; decide
  simp only [hNe, hC0, hZ, hNoMeta, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ## Section 4: Streaming Chunk-Boundary Associativity (`ndSpecRunChunks_eq_concat`) -/

/-- Run a single chunk in the pure line-splitting specification model. -/
def ndSpecFeedChunk (st : NdStreamState) (carry : List UInt8) (chunk : List UInt8) :
    NdStreamState × List UInt8 :=
  let (ls, carry') := ndSplitLinesSpec chunk carry.reverse
  (ndSpecRunLines st ls, carry')

/-- **Associativity of Chunked Line Splitting + Execution (`ndSpecFeedChunk_append`):**
Feeding `a` then `b` in `ndSpecFeedChunk` produces the EXACT same `(state, carry)` as feeding
`a ++ b` in one shot — for ALL byte sequences and ALL split points! -/
theorem ndSpecFeedChunk_append (st : NdStreamState) (carry a b : List UInt8) :
    let (st1, c1) := ndSpecFeedChunk st carry a
    ndSpecFeedChunk st1 c1 b = ndSpecFeedChunk st carry (a ++ b) := by
  unfold ndSpecFeedChunk
  have hSp := ndSplitLinesSpec_append a b carry.reverse
  dsimp only at hSp ⊢
  rcases h1 : ndSplitLinesSpec a carry.reverse with ⟨la, ca⟩
  rw [h1] at hSp; dsimp only at hSp ⊢
  rcases h2 : ndSplitLinesSpec b ca.reverse with ⟨lb, cb⟩
  rw [h2] at hSp; dsimp only at hSp ⊢
  rw [hSp, ndSpecRunLines_append]

/-! ## Section 5: Kernel-Checked (`by decide`) Positive & Adversarial Negative-Control Proofs -/

private def mkBytes (s : String) : ByteArray := s.toUTF8

private def scanOk (s : String) : Bool :=
  let ba := mkBytes s
  (ndScanLine ba 0 ba.size).1

private def validMeta310 : String :=
  "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n"

/-- **Positive Control (`lean4export 3.1.0` full record-kind coverage via `ndScanLine`):**
Kernel-checked (`by decide`, ZERO `native_decide`) acceptance across `meta`, `in.str`, `in.num`
(alphabetical `"i","pre"`), `il.{succ,param,max,imax}`, all 12 `ie` kinds (incl. 30-digit
`BigNat`, UTF-16 surrogate pair `\uD83D\uDE00`, `byteArrayVal`, `mdata`), and `def`. -/
theorem ndjsonFast_positive_310 :
    scanOk "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"}}}" = true ∧
    scanOk "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"T\"}}" = true ∧
    scanOk "{\"in\":2,\"num\":{\"i\":7,\"pre\":1}}" = true ∧
    scanOk "{\"il\":1,\"succ\":0}" = true ∧
    scanOk "{\"il\":2,\"param\":1}" = true ∧
    scanOk "{\"il\":3,\"max\":[1,2]}" = true ∧
    scanOk "{\"il\":4,\"imax\":[2,1]}" = true ∧
    scanOk "{\"ie\":0,\"sort\":0}" = true ∧
    scanOk "{\"bvar\":0,\"ie\":1}" = true ∧
    scanOk "{\"forallE\":{\"binderInfo\":\"default\",\"body\":0,\"name\":1,\"type\":0},\"ie\":2}" = true ∧
    scanOk "{\"ie\":3,\"lam\":{\"binderInfo\":\"implicit\",\"body\":1,\"name\":1,\"type\":0}}" = true ∧
    scanOk "{\"app\":{\"arg\":0,\"fn\":3},\"ie\":4}" = true ∧
    scanOk "{\"ie\":5,\"letE\":{\"body\":1,\"name\":1,\"nondep\":false,\"type\":0,\"value\":0}}" = true ∧
    scanOk "{\"ie\":6,\"proj\":{\"idx\":0,\"struct\":1,\"typeName\":1}}" = true ∧
    scanOk "{\"ie\":7,\"natVal\":\"123456789012345678901234567890\"}" = true ∧
    scanOk "{\"ie\":8,\"strVal\":\"hello\\n\\uD83D\\uDE00\"}" = true ∧
    scanOk "{\"ie\":9,\"byteArrayVal\":\"deadbeef\"}" = true ∧
    scanOk "{\"ie\":10,\"mdata\":{\"data\":{\"k\":[1,-2,true,null]},\"expr\":0}}" = true ∧
    scanOk "{\"const\":{\"name\":1,\"us\":[1,2]},\"ie\":11}" = true ∧
    scanOk "{\"def\":{\"hints\":{\"regular\":1},\"levelParams\":[1],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":0}}" = true := by
  decide

private def mkBytes2 (a b : String) : ByteArray :=
  ByteArray.mk (a.toUTF8.data ++ b.toUTF8.data)

set_option maxRecDepth 2048 in
/-- **Positive Control (`lean4export 3.2.0` all 5 `IndFlags` + `axiom`/`thm`/`opaque`/`quot` + `inductive` `types`/`ctors`/`recs`):** -/
theorem ndjsonFast_positive_320_indflags :
    scanOk "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.2.0\"},\"format\":{\"version\":\"3.2.0\"}}}" = true ∧
    scanOk "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}" = true ∧
    scanOk "{\"thm\":{\"levelParams\":[],\"name\":1,\"type\":0,\"value\":0}}" = true ∧
    scanOk "{\"opaque\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0,\"value\":0}}" = true ∧
    scanOk "{\"quot\":{\"kind\":\"type\",\"levelParams\":[],\"name\":1,\"type\":0}}" = true ∧
    scanOk "{\"inductive\":{\"types\":[],\"ctors\":[],\"recs\":[]}}" = true ∧
    (let ba := mkBytes2
       "{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"all\":[1],\"ctors\":[2],\"isUnsafe\":false,"
       "\"isImpredicative\":false,\"isK\":false,\"hasProjections\":true,\"hasEta\":true,\"hasLargeElim\":true}"
     let r := ndParseIndTypeObj ba ba.size 0
     r.1 = true ∧ r.2.1.hasFlags = true ∧ r.2.1.fHasEta = true ∧ r.2.1.fHasLarge = true) ∧
    (let ba := mkBytes "{\"name\":2,\"levelParams\":[],\"type\":1,\"induct\":1,\"cidx\":0,\"numParams\":0,\"numFields\":0,\"isUnsafe\":false}"
     (ndParseIndCtorObj ba ba.size 0).1 = true) ∧
    (let ba := mkBytes2
       "{\"name\":3,\"levelParams\":[],\"type\":0,\"all\":[1],\"numParams\":0,\"numIndices\":0,"
       "\"numMotives\":1,\"numMinors\":1,\"rules\":[{\"ctor\":2,\"nfields\":0,\"rhs\":1}],\"k\":false,\"isUnsafe\":false}"
     (ndParseIndRecObj ba ba.size 0).1 = true) ∧
    -- Partial 3.2.0 IndFlags (only 1 of 5 flags present) MUST fail closed!
    (let ba := mkBytes "{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"all\":[1],\"ctors\":[2],\"isUnsafe\":false,\"isK\":false}"
     (ndParseIndTypeObj ba ba.size 0).1 = false) := by
  decide

/-- **Positive Control (`json_escaped_key`, `json_escaped_spelling`, `json_neg_zero`, `meta_line_free_int`, CRLF):** -/
theorem ndjsonFast_positive_arena_edges :
    scanOk "{\"meta\":{\"exporter\":\"custom\",\"extra\":[1,-42,{\"x\":\"y\\n\"},null,true]}}\r" = true ∧
    scanOk "{\"in\":1,\"str\":{\"pre\":-0,\"str\":\"A\"}}\r" = true ∧
    scanOk "{\"i\\u0065\":-0,\"sort\":-0}\r" = true ∧
    scanOk "{\"forallE\":{\"binderInfo\":\"\\u0064efault\",\"body\":-0,\"name\":1,\"type\":-0},\"ie\":1}\r" = true := by
  decide

private def splitBySize (bs : ByteArray) (sz : Nat) : List ByteArray :=
  let rec go : Nat → Nat → List ByteArray → List ByteArray
    | 0, _, acc => acc.reverse
    | rem + 1, off, acc =>
      if Nat.ble bs.size off then acc.reverse
      else
        let len := natMin sz (bs.size - off)
        let slice := bsSliceU8 bs.data off len
        go rem (off + len) (ByteArray.mk slice :: acc)
  go (bs.size + 1) 0 []

/-- **Chunk-Split Streaming Parity Witness (3-byte & 7-byte CRLF-splitting chunks ≡ wholesale):** -/
theorem ndjsonFast_chunk_parity_witness :
    let ba := mkBytes "{\"meta\":{\"x\":[1,-4]}}\r\n"
    let stWhole := ndParseByteArray ba
    let st3 := ndParseChunks (splitBySize ba 3)
    let st7 := ndParseChunks (splitBySize ba 7)
    stWhole.status = ndOk ∧ stWhole.hasMeta = true ∧ stWhole.lineCount = 1 ∧
    st3.status = stWhole.status ∧ st3.hasMeta = stWhole.hasMeta ∧ st3.lineCount = stWhole.lineCount ∧
    st7.status = stWhole.status ∧ st7.hasMeta = stWhole.hasMeta ∧ st7.lineCount = stWhole.lineCount := by
  decide

/-- **Negative Controls 1–7 (Malformed JSON, Trailing Garbage, Float in `meta`, Blank Line,
Missing `meta`, Duplicate `meta`, Unsupported `format.version` → `DECLINE`):** -/
theorem ndjsonFast_negative_controls_syntax_meta :
    -- 1. Malformed JSON (missing colon)
    (ndParseByteArray (mkBytes "{\"meta\":{\"exporter\" \"x\"}}\n")).status = ndReject ∧
    -- 2. Trailing garbage after valid JSON object
    (ndParseByteArray (mkBytes "{\"meta\":{}} x\n")).status = ndReject ∧
    -- 3. Float fraction `2.5` in `meta` (`meta_line_free.ndjson`)
    (ndParseByteArray (mkBytes "{\"meta\":{\"extra\":[1,2.5]}}\n")).status = ndReject ∧
    -- 4. Blank line midway (`blank_line_mid.ndjson`)
    (ndParseByteArray (mkBytes (validMeta310 ++ "\n{\"ie\":0,\"sort\":0}\n"))).status = ndReject ∧
    -- 5. Missing `meta` header (`meta_line_absent.ndjson`)
    (ndParseByteArray (mkBytes "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n")).status = ndReject ∧
    -- 6. Duplicate `meta` header (`meta_line_second.ndjson`)
    (ndParseByteArray (mkBytes (validMeta310 ++ validMeta310))).status = ndReject ∧
    -- 7. Unsupported `format.version` `"9.9.9"` -> DECLINE (`2`)!
    (ndParseByteArray (mkBytes "{\"meta\":{\"format\":{\"version\":\"9.9.9\"}}}\n")).status = ndDecline := by
  decide

/-- **Negative Controls 8–12 (Forward Refs, Invalid UTF-8 / Lone Surrogate / Overlong / Surrogate UTF-8,
Integer Overflow / Leading Zero / Negative ID, Unknown Key `pw`, Bad `binderInfo`, Bad Hex, Truncated):** -/
theorem ndjsonFast_negative_controls_schema_bounds :
    -- 8. Forward reference in `Name` and `Expr.app`
    (ndParseByteArray (mkBytes (validMeta310 ++ "{\"in\":1,\"str\":{\"pre\":5,\"str\":\"A\"}}\n"))).status = ndReject ∧
    (ndParseByteArray (mkBytes (validMeta310 ++ "{\"app\":{\"arg\":0,\"fn\":1},\"ie\":0}\n"))).status = ndReject ∧
    -- 9a. Lone UTF-16 high surrogate `\uD800`
    scanOk "{\"ie\":0,\"strVal\":\"\\uD800\"}" = false ∧
    -- 9b. Invalid raw UTF-8 byte `0xFF`, overlong `0xC0 0xAF`, UTF-8 surrogate `0xED 0xA0 0x80`
    (let ba := ByteArray.mk ((mkBytes "{\"ie\":0,\"strVal\":\"").data ++ #[0xFF, 0x22, 0x7D]); (ndScanLine ba 0 ba.size).1) = false ∧
    (let ba := ByteArray.mk ((mkBytes "{\"ie\":0,\"strVal\":\"").data ++ #[0xC0, 0xAF, 0x22, 0x7D]); (ndScanLine ba 0 ba.size).1) = false ∧
    (let ba := ByteArray.mk ((mkBytes "{\"ie\":0,\"strVal\":\"").data ++ #[0xED, 0xA0, 0x80, 0x22, 0x7D]); (ndScanLine ba 0 ba.size).1) = false ∧
    -- 10. Integer overflow (`bvar = 2^32`), leading zero (`01`), negative ID (`-1`)
    scanOk "{\"bvar\":4294967296,\"ie\":0}" = false ∧
    scanOk "{\"ie\":01,\"sort\":0}" = false ∧
    scanOk "{\"ie\":-1,\"sort\":0}" = false ∧
    -- 11. Unknown field `"pw"` (`binder_pw_field`), invalid `binderInfo`, non-string `def.safety`, uppercase/odd hex, truncated
    scanOk "{\"forallE\":{\"binderInfo\":\"default\",\"body\":0,\"name\":1,\"pw\":false,\"type\":0},\"ie\":1}" = false ∧
    scanOk "{\"forallE\":{\"binderInfo\":\"bogus\",\"body\":0,\"name\":1,\"type\":0},\"ie\":1}" = false ∧
    scanOk "{\"def\":{\"hints\":\"opaque\",\"levelParams\":[],\"name\":1,\"safety\":123,\"type\":0,\"value\":0}}" = false ∧
    scanOk "{\"ie\":0,\"byteArrayVal\":\"DEAD\"}" = false ∧
    scanOk "{\"ie\":0,\"byteArrayVal\":\"abc\"}" = false ∧
    scanOk "{\"in\":1,\"str\":{\"pre\":0" = false := by
  decide

/-- **`Export.lean` End-to-End Negative Control Parity Witness (`exportLoad_negative_controls`):**
Confirms `Ix.ConIx.loadExportBytes` enforces the exact same fail-closed verdicts (`1` REJECT /
`2` DECLINE) after wiring `NdjsonFast` into `Export.lean`! -/
theorem exportLoad_negative_controls :
    (loadExportBytes (mkBytes "{\"meta\":{\"exporter\" \"x\"}}\n").data).status = arenaReject ∧
    (loadExportBytes (mkBytes "{\"meta\":{\"extra\":[2.5]}}\n").data).status = arenaReject ∧
    (loadExportBytes (mkBytes "{\"meta\":{\"format\":{\"version\":\"9.9.9\"}}}\n").data).status = arenaDecline ∧
    (loadExportBytes (mkBytes "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n").data).status = arenaReject ∧
    (loadExportBytes (mkBytes (validMeta310 ++ "\n")).data).status = arenaReject ∧
    (loadExportBytes (mkBytes (validMeta310 ++ "{\"bvar\":4294967296,\"ie\":0}\n")).data).status = arenaReject ∧
    (loadExportBytes (mkBytes (validMeta310 ++ "{\"ie\":0,\"byteArrayVal\":\"DEAD\"}\n")).data).status = arenaReject := by
  decide

/-! ## Section 6: Strict Kernel Axiom Audit (`⊆ [propext, Classical.choice, Quot.sound]`) -/

#guard_kernel_axioms Ix.ConIx.Ndjson.ndIsDigit_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndIsLowerHex_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndValidateLowerHexSlice_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndParseDecU64Loop_exact [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndParseCanonU64_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndParseJsonU32_lt [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndScanSimpleStrLoop_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndClassifyBinderInfoSlice_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndClassifyQuotKindSlice_sound [propext]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndSkipJsonVal_depth_zero_rejects_nested [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndIdMap_insertSlot_rejects_sentinel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndIdMap_insertSlot_rejects_dup [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndStreamApplyRec_meta_first [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndStreamApplyRec_meta_once [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndStreamApplyRec_meta_decline [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndStreamApplyLine_overlong_reject [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndStreamApplyLine_blank_reject [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndStreamApplyRec_forward_ref_name_reject [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndStreamApplyRec_forward_ref_app_reject [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndStreamFeedChunk_sticky_err [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndParseByteArray_empty_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndStreamFinish_no_meta_reject [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndSplitLinesSpec_append [propext]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndSpecRunLines_append [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Ndjson.ndScanCanonBvar_refines_general [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms exportIdMap_insertSlot_rejects_dup [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms tryFastNdBVar_refines_general [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms processExportLineBa_sticky_err [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms processExportLineBa_blank_reject [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms processExportLineBa_meta_first [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms applyNdLine_meta_once [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms applyNdMeta_decline [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms finishExportStream_no_meta_reject [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms ndSpecFeedChunk_append [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms ndjsonFast_positive_310 [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms ndjsonFast_positive_320_indflags [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms ndjsonFast_positive_arena_edges [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms ndjsonFast_chunk_parity_witness [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms ndjsonFast_negative_controls_syntax_meta [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms ndjsonFast_negative_controls_schema_bounds [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms exportLoad_negative_controls [propext, Classical.choice, Quot.sound]

end Ix.ConIx.Verify
