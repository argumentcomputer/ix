import IxCK.Ixon.Verify.WorkAdmission
import IxCK.Fixtures.ByteAdmissionCore
import IxCK.Fixtures.Check

/-! The parser's work accounting (`Ixon.Verify.Work`): the metered parser
agrees with production on outcome and cursor, and the exact work of
malformed and well-formed inputs is pinned by compiled runtime checks. -/

open Ixon.Verify Tests.Ix.Kernel.IxonFixtures

namespace Tests.Ix.Kernel.ParserWork

def sameOutcome [BEq α] : Work.Outcome α → Work.Outcome α → Bool
  | .ok left ls, .ok right rs => left == right && ls.idx == rs.idx && ls.bytes == rs.bytes
  | .error left ls, .error right rs => left == right && ls.idx == rs.idx && ls.bytes == rs.bytes
  | _, _ => false

def sameExcept [BEq α] : Except String α → Except String α → Bool
  | .ok left, .ok right => left == right
  | .error left, .error right => left == right
  | _, _ => false

def checked [BEq α] (metered : Work.M α) (production : Ixon.GetM α)
    (credit : Nat) (input : ByteArray) (offset : Nat := 0) : Bool :=
  let state : Ixon.GetState := { bytes := input, idx := offset }
  let parsed := metered state
  let stop := Work.finish parsed.1
  sameOutcome parsed.1 (production state) && stop.bytes == input &&
    offset ≤ stop.idx && stop.idx ≤ input.size &&
    parsed.2 ≤ 16 * (stop.idx - offset) + credit + 1

def exactExprCost (value : Ixon.Expr) (expected : Nat) : Bool :=
  let input := Ixon.serExpr value
  match Work.expr { bytes := input } with
  | (.ok result stop, work) => result == value && stop.idx == input.size && work == expected
  | _ => false

/-- A claimed count larger than the remaining bytes is rejected before any
element is read: the stop index is right after the count's 9-byte TagN (and
the reference index for `ref`/`recur`). -/
def expressionCountBombs : List (ByteArray × Nat × Nat) :=
  [((Ixon.runPut do
      Ixon.putTagN 4 7 18446744073709551615
      Ixon.putExpr (.var 0)), 9, 18)] ++
    [8, 9].map (fun flag => ((Ixon.runPut do
      Ixon.putTagN 4 flag 18446744073709551615
      Ixon.putU8 3
      Ixon.putExpr (.var 0)), 9, 18)) ++
    [2, 3].map (fun flag => ((Ixon.runPut do
      Ixon.putTagN 4 flag 18446744073709551615
      Ixon.putTagN 0 0 0
      Ixon.putTagN 0 0 0), 10, 20))

def expressionCases : List Ixon.Expr := [
  .var 18446744073709551615, .ref 2 #[0, 1, 127, 128], .recur 3 #[7, 8],
  .prj 2 1 (.var 0), .app (.app (.var 0) (.var 1)) (.var 2),
  .lam (.sort 0) (.lam (.var 0) (.var 1)),
  .all (.sort 0) (.all (.var 0) (.var 1)),
  .letE true (.value .many) (.sort 0) (.var 0) (.letE false .borrow (.var 0) (.var 0) (.var 0)),
  .letE false (.value .erased) (.sort 0) (.var 0) (.var 0)]

def recordChecked (maxBytes budget : Nat) (input : ByteArray) : Bool :=
  let parsed := Work.record maxBytes budget input
  sameExcept parsed.1 (Ixon.Bounded.deConstant maxBytes budget input) &&
    parsed.2 ≤ 16 * input.size + 2 * budget + 3

def recordCases : List Ixon.Constant := variants.map Prod.snd ++
  [sharedIdentity, Codec.sharedUniverseBudget, ⟨.muts #[], #[], #[], #[], #[]⟩]

def sameStage : Except _root_.Ix.Kernel.Admission.ByteError _root_.Ix.Kernel.Ingress.Constants →
    Except _root_.Ix.Kernel.Admission.ByteError _root_.Ix.Kernel.Ingress.Constants → Bool
  | .ok left, .ok right => left == right
  | .error left, .error right => decide (left = right)
  | _, _ => false

def stageChecked (limits : _root_.Ix.Kernel.Admission.Limits) (records : _root_.Ix.Kernel.Admission.Records) : Bool :=
  let parsed := Work.Admission.parserStage limits records []
  sameStage parsed.1 (do _root_.Ix.Kernel.Admission.preflight limits records []; _root_.Ix.Kernel.Admission.decodeRecords limits records) &&
    parsed.2 ≤ 16 * limits.maxTotalBytes + limits.maxRecords * (2 * limits.maxRecordUnivNodes + 3)

/-! ## Runtime checks -/

set_option compiler.extract_closed false in
def runChecks : IO (Nat × Nat) := do
  let r ← Tests.Ix.Kernel.Fixtures.Runner.new "ParserWork"
  -- Exact accounting controls pin the metric itself, beyond agreement with
  -- production values. Zero-cost or omitted constructor/collection charges
  -- cannot satisfy these expectations.
  r.check "exactExprCost_atoms" <|
    [Ixon.Expr.sort 0, .var 0, .str 0, .nat 0, .share 0].all fun e => exactExprCost e 3
  r.check "exactExprCost_ref" <|
    [0, 1, 2, 7].all fun n => exactExprCost (.ref 0 (Array.replicate n 0)) (5 + 5 * n)
  r.check "exactExprCost_recur" <|
    [0, 1, 2, 7].all fun n => exactExprCost (.recur 0 (Array.replicate n 0)) (5 + 5 * n)
  r.check "exactExprCost_app_spine" <|
    [1, 2, 7].all fun n =>
      exactExprCost ((List.range n).foldl (fun e _ => .app e (.var 0)) (.var 0)) (5 + 5 * n)
  r.check "exactExprCost_lam_spine" <|
    [1, 2, 7].all fun n =>
      exactExprCost ((List.range n).foldl (fun e _ => .lam (.sort 0) e) (.var 0)) (5 + 7 * n)
  r.check "exactExprCost_all_spine" <|
    [1, 2, 7].all fun n =>
      exactExprCost ((List.range n).foldl (fun e _ => .all (.sort 0) e) (.var 0)) (5 + 7 * n)
  -- A let's mode is in its header: no byte follows it.
  r.check "exactExprCost_let" <|
    exactExprCost (.letE false (.value .many) (.sort 0) (.var 0) (.var 0)) 12
  -- The metered TagN reader (`Work.tagN`)
  r.check "tagN_0x88_eof" <|
    match Work.tagN 0 { bytes := ⟨#[0x88]⟩ } with
    | (.error reason stop, work) => reason == "EOF" && stop.idx == 1 && work == 2
    | _ => false
  r.check "tagN_0x88_0x00_ok" <|
    match Work.tagN 0 { bytes := ⟨#[0x88, 0x00]⟩ } with
    | (.ok value stop, work) => value == ⟨0, 2176⟩ && stop.idx == 2 && work == 3
    | _ => false
  r.check "tagN_0xC4_invalid" <|
    match Work.tagN 0 { bytes := ⟨#[0xC4]⟩ } with
    | (.error reason stop, work) => reason == "invalid TagN code 4" && stop.idx == 1 && work == 1
    | _ => false
  r.check "tagN_overflow_uint64" <|
    match Work.tagN 0 { bytes := ⟨#[0xC3, 0x80, 0xBF, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF]⟩ } with
    | (.error reason stop, work) => reason == "TagN value exceeds UInt64" && stop.idx == 9 && work == 17
    | _ => false
  r.check "tagN_max_uint64" <|
    match Work.tagN 0 { bytes := ⟨#[0xC3, 0x7F, 0xBF, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF]⟩ } with
    | (.ok value stop, work) => value.value == 18446744073709551615 && stop.idx == 9 && work == 18
    | _ => false
  r.check "tagN_0xC3_truncations" <|
    (List.range 8).all fun n =>
      match Work.tagN 0 { bytes := (⟨#[0xC3]⟩ : ByteArray) ++ ⟨Array.replicate n 0⟩ } with
      | (.error reason stop, work) => reason == "EOF" && stop.idx == n + 1 && work == n + 2
      | _ => false
  -- The first array element is complete. The second fails inside a let after
  -- parsing its header, type and value. Its work must be retained, and the
  -- claimed array count must not cause extra iterations or allocation.
  r.check "work_array_let_eof" <|
    ([2, 64, 18446744073709551615].map fun count =>
      match Work.array Work.expr count { bytes := ⟨#[0x10, 0xA0, 0x03, 0x10]⟩ } with
      | (.error reason stop, work) => (reason, stop.idx, work)
      | _ => ("accepted", 0, 0)) == [("EOF", 4, 14), ("EOF", 4, 14), ("EOF", 4, 14)]
  -- A let header outside the sixteen (nonDep, mode) values fails before its type.
  r.check "work_array_invalid_let_header" <|
    (match Work.array Work.expr 2 { bytes := ⟨#[0x10, 0xA8, 0x08, 0x10]⟩ } with
      | (.error reason stop, work) => (reason, stop.idx, work)
      | _ => ("accepted", 0, 0)) == ("getExpr: invalid let header 16", 3, 8)
  -- A claimed spine length is checked against the remaining bytes first.
  r.check "expr_spine_exceeds_remaining" <|
    match Work.expr { bytes := ⟨#[0x72, 0x10]⟩ } with
    | (.error reason stop, work) =>
      reason == "count exceeds remaining bytes" && stop.idx == 1 && work == 2
    | _ => false
  r.check "expressionCountBombs" <|
    expressionCountBombs.all fun (input, stopIdx, expected) =>
      checked Work.expr Ixon.getExpr 0 input &&
        match Work.expr { bytes := input } with
        | (.error reason stop, work) =>
          reason == "count exceeds remaining bytes" && stop.idx == stopIdx && work == expected
        | _ => false
  -- Check every truncation from a nonzero cursor, including complete reads
  -- with an untouched suffix, and all single-byte tags/malformed branches.
  r.check "expressionCases_truncations" <|
    expressionCases.all fun value =>
      let input := Ixon.serExpr value
      (List.range (input.size + 1)).all fun size =>
        checked Work.expr Ixon.getExpr 0 ((⟨#[0xff, 0xee]⟩ : ByteArray) ++ input.extract 0 size) 2
  r.check "expressionCases_suffix" <|
    expressionCases.all fun value =>
      checked Work.expr Ixon.getExpr 0 ((⟨#[0xff, 0xee]⟩ : ByteArray) ++ Ixon.serExpr value ++ ⟨#[0xdd]⟩) 2
  r.check "all_single_bytes" <|
    (List.range 256).all fun byte =>
      let input : ByteArray := ⟨#[byte.toUInt8]⟩
      checked (Work.tagN 0) (Ixon.getTagN 0) 0 input && checked (Work.tagN 2) (Ixon.getTagN 2) 0 input &&
        checked (Work.tagN 4) (Ixon.getTagN 4) 0 input && checked Work.expr Ixon.getExpr 0 input
  -- Every TagN vector and rejection of `Tests.Ix.Kernel.Codec`, metered and in
  -- production, from a nonzero cursor, with every truncation.
  r.check "codec_tagNVectors_truncations" <|
    Codec.tagNVectors.all fun (f, _, _, bytes) =>
      (List.range (bytes.length + 1)).all fun size =>
        checked (Work.tagN f) (Ixon.getTagN f) 0 ((⟨#[0xff, 0xee]⟩ : ByteArray) ++ ⟨(bytes.take size).toArray⟩) 2
  r.check "codec_tagNRejected" <|
    Codec.tagNRejected.all fun (f, bytes, _, _) =>
      checked (Work.tagN f) (Ixon.getTagN f) 0 ((⟨#[0xff, 0xee]⟩ : ByteArray) ++ ⟨bytes.toArray⟩) 2
  r.check "univ_successorBomb" <|
    match Work.univ 64 { bytes := Codec.successorBomb } with
    | (.error reason stop, work) =>
      reason == "getUnivBounded: expanded-node budget exhausted" && stop.idx == 9 && work == 18
    | _ => false
  r.check "univ_eof" <|
    match Work.univ 3 { bytes := ⟨#[0x40, 0]⟩ } with
    | (.error reason stop, work) => reason == "EOF" && stop.idx == 2 && work == 10
    | _ => false
  r.check "univArray_eof" <|
    match Work.univArray 2 4 { bytes := ⟨#[0, 0x40, 0]⟩ } with
    | (.error reason stop, work) => reason == "EOF" && stop.idx == 3 && work == 17
    | _ => false
  -- Successor counts 1 and 31 are in rung 1 of `f = 2`; 32 and 256 in rung 2.
  r.check "univ_addSucc_costs" <|
    [(1, 10), (31, 70), (32, 73), (256, 521)].all fun (count, cost) =>
      match Work.univ (count + 1) { bytes := Ixon.serUniv (.addSucc count .zero) } with
      | (.ok (value, remaining) _, work) => value == .addSucc count .zero && remaining == 0 && work == cost
      | _ => false
  r.check "boundedUniverses_truncations" <|
    Codec.boundedUniverses.all fun value =>
      let input := Ixon.serUniv value
      [0, value.nodeCount - 1, value.nodeCount, value.nodeCount + 1].all fun budget =>
        (List.range (input.size + 1)).all fun size =>
          checked (Work.univ budget) (Ixon.Bounded.getUniv budget) (2 * budget)
            ((⟨#[0xff, 0xee]⟩ : ByteArray) ++ input.extract 0 size) 2
  r.check "record_empty_work" ((Work.record 0 0 ⟨#[]⟩).2 == 3)
  r.check "record_over_maxBytes_work" ((Work.record 0 0 ⟨#[0]⟩).2 == 1)
  r.check "record_empty_muts_work" ((Work.record 256 0 (Ixon.serConstant ⟨.muts #[], #[], #[], #[], #[]⟩)).2 == 15)
  r.check "record_sharedUniverseBudget_work" <|
    [(0, 14), (16, 54), (31, 86), (32, 95)].all fun (budget, work) =>
      (Work.record 256 budget (Ixon.serConstant Codec.sharedUniverseBudget)).2 == work
  r.check "recordCases_exact" <|
    recordCases.all fun value =>
      let input := Ixon.serConstant value
      let budget := Ixon.Bounded.univNodes value.univs
      sameExcept (Work.record input.size budget input).1 (.ok value)
  r.check "recordCases_truncations" <|
    recordCases.all fun value =>
      let input := Ixon.serConstant value
      let budget := Ixon.Bounded.univNodes value.univs
      (List.range (input.size + 1)).all fun size =>
        let part := input.extract 0 size
        recordChecked input.size budget part &&
          checked (Work.constant budget) (Ixon.Bounded.getConstant budget) (2 * budget)
            ((⟨#[0xff, 0xee]⟩ : ByteArray) ++ part) 2
  r.check "recordCases_bounds_and_suffix" <|
    recordCases.all fun value =>
      let input := Ixon.serConstant value
      [0, input.size - 1, input.size].all fun maxBytes =>
        [0, Ixon.Bounded.univNodes value.univs].all fun budget =>
          recordChecked maxBytes budget input && recordChecked (maxBytes + 1) budget (input.push 0xff)
  r.check "recordChecked_alternateSpellings" (Codec.alternateSpellings.all (recordChecked 256 64))
  r.check "recordChecked_max_univs_count"
    (recordChecked 256 64 (Codec.recordUnivsPayload 18446744073709551615 ⟨#[]⟩))
  r.check "recordChecked_successorBomb"
    (recordChecked 256 64 (Codec.recordUnivsPayload 2 (Ixon.serUniv .zero ++ Codec.successorBomb)))
  r.check "stageChecked_variants" (stageChecked ByteAdmission.limits (ByteAdmission.encode variants))
  r.check "stageChecked_empty_second" (stageChecked ByteAdmission.limits (ByteAdmission.one ++ [(address 2, ⟨#[]⟩)]))
  r.check "stageChecked_invalidSharingCount"
    (stageChecked ByteAdmission.limits (ByteAdmission.one ++ [(address 2, Codec.invalidSharingCount)]))
  r.check "stage_maxRecords_0_work" <|
    (Work.Admission.parserStage { ByteAdmission.limits with maxRecords := 0 }
      [(address 1, ⟨#[]⟩)] []).2 == 0
  r.check "stage_maxTotalBytes_0_work" <|
    (Work.Admission.parserStage { ByteAdmission.limits with maxTotalBytes := 0 }
      [(address 1, ⟨#[0xff]⟩)] []).2 == 0
  -- A failed canonical record terminates the batch. Trailing records contribute
  -- no parser work; the work of earlier records and the failed record remains.
  r.check "stage_short_circuits_on_failure" <|
    let initial := ByteAdmission.one ++ [(address 2, Codec.invalidSharingCount)]
    let first := Work.Admission.parserStage ByteAdmission.limits initial []
    let more := Work.Admission.parserStage ByteAdmission.limits
      (initial ++ ByteAdmission.encode variants) []
    first.2 > 3 && first.2 == more.2 && sameStage first.1 more.1
  r.finish

end Tests.Ix.Kernel.ParserWork
