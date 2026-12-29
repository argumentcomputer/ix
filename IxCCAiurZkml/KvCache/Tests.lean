import IxCCAiurZkml.KvCache.KvCacheSpec
import IxCCAiurZkml.KvCache.KvBlock64Air

/-! # Executable Test Suite & Adversarial Negative Controls: `KV_BLOCK = 64` Accumulator

Compiles `KvBlock64` (512-row `zkAttn` 2-byte `exp` tables, zero `UInt8` dependency),
prints exact `AirTotals` + per-chip column/degree/lookup stats, validates pure `KvCacheSpec`
`KV_BLOCK = 64` streaming equivalence across `130` tokens (2 frozen 64-token blocks + active
tail), and runs positive and adversarial negative controls on `exp_neg_q4_12`,
`combine_softmax_pair`, `finalize_deferred_div`, `poly_block64_push`, and
`verify_block64_decode_merge`.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.KvCache.Tests

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCCAiurZkml.KvCache
open IxCCAiurZkml.KvCache.KvBlock64Air

private def failIO {α : Type} (msg : String) : IO α :=
  throw (IO.userError s!"[FAIL] {msg}")

private def expectOk {α : Type} (label : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => failIO s!"{label}: unexpected error: {e}"

private def expectErr {α : Type} (label : String) : Except String α → IO Unit
  | .error _ => pure ()
  | .ok _ => failIO s!"{label}: expected REJECT (negative control), but circuit ACCEPTED!"

private def assertEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    failIO s!"{label}: got {repr actual}, expected {repr expected}"

private def compileAndReport (label : String) (prog : Modules.Program F)
    (entries : List String) : IO (Modules.Prepared prog) := do
  let prep ← expectOk s!"prepare {label}" (Modules.prepareWithKey ZMod.val prog entries)
  let compiled ← expectOk s!"compileOptimized {label}" (prep.compileOptimized {})
  let sys := compiled.circuit.system
  IO.println (AirTotals.format label (airTotals sys))
  for s in sys.stats do
    IO.println s!"  - {s.format}"
  pure prep

/-- Fixed-point Q16.16 reference model matching `KvBlock64::combine_softmax_pair`. -/
private def refCombine (bL bR : Int × Nat × List Int) : Int × Nat × List Int :=
  let (mL, lL, accL) := bL
  let (mR, lR, accR) := bR
  if mL < mR then
    let alpha := zkAttnExpNeg (mR - mL).toNat
    let lNew := (alpha * lL) / 65536 + lR
    let accNew := List.zipWith (fun a b => ((alpha : Int) * a).ediv 65536 + b) accL accR
    (mR, lNew, accNew)
  else
    let alpha := zkAttnExpNeg (mL - mR).toNat
    let lNew := lL + (alpha * lR) / 65536
    let accNew := List.zipWith (fun a b => a + ((alpha : Int) * b).ediv 65536) accL accR
    (mL, lNew, accNew)

private def refFinalize (l : Nat) (acc : List Int) : List Int :=
  acc.map fun a => (a * 65536).ediv (l : Int)

private def blkVal (b : Int × Nat × List Int) : SourceValue F :=
  let (m, l, acc) := b
  .tuple ([.field (m : F), .field (l : F)] ++ acc.map fun a => .field (a : F))

def runAll : IO Unit := do
  IO.println "=== KvBlock64 Immutable KV-Cache Accumulator Test Suite ==="
  let prep ← compileAndReport "KvBlock64" KvBlock64Air.program KvBlock64Air.publicEntries
  let hProv := prep.environment.source.checkedHints KvBlock64Air.hints
  let mut passed : Nat := 0

  -- 1. Pure `KvCacheSpec` parity across 130 tokens (`KV_BLOCK = 64`: 2 frozen blocks + 2-token tail)
  let tokens : List (Int × List Rat) := (List.range 130).map fun i =>
    let s : Int := -(((i * 7 + 3) % 12 : Nat) : Int)
    let v : List Rat := [((i % 5 : Nat) : Rat), (((i + 1) % 7 : Nat) : Rat),
                         -(((i % 3 : Nat) : Rat)), (((i * 3) % 11 : Nat) : Rat)]
    (s, v)
  let blocks := buildCausalBlockStats64 base2RatExpModel 4 tokens
  assertEq "130 tokens -> 3 logical KV_BLOCK=64 blocks" blocks.length 3
  let red := reduceAttnBlocksLeftSplit64 base2RatExpModel 4 blocks
  let direct := fullCausalStats base2RatExpModel 4 tokens
  assertEq "KV_BLOCK=64 leftSplit == fullCausalStats (130 tokens)" red direct
  let newTok : Int × List Rat := (-2, [3, -1, 2, 4])
  assertEq "mergeDecodeStep == fullCausalStats(tokens ++ [newTok])"
    (mergeDecodeStep base2RatExpModel red newTok)
    (fullCausalStats base2RatExpModel 4 (tokens ++ [newTok]))
  -- Streaming `KvPolyAccumulator` over 130 tokens freezes exact 2 blocks of 64 + active len 2
  let alphaF : F := 1234567
  let kvEncs : List F := (List.range 130).map fun i => ((i * 19 + 7 : Nat) : F)
  let accEnd := kvEncs.foldl KvPolyAccumulator.push (KvPolyAccumulator.empty alphaF)
  assertEq "KvPolyAccumulator frozenBlocks == 2" accEnd.frozenCommits.length 2
  assertEq "KvPolyAccumulator activeLen == 2" accEnd.activeLen 2
  passed := passed + 2

  -- 2. `KvBlock64::exp_neg_q4_12` exactness across boundary deltas
  for d in ([0, 1, 17, 255, 256, 1024, 4096, 8192, 32768, 65535] : List Nat) do
    let (res, _) ← expectOk s!"exp_neg_q4_12({d})" <|
      prep.run "KvBlock64::exp_neg_q4_12" [.field (d : F)] 20000 hProv
    assertEq s!"exp_neg_q4_12({d}) == zkAttnExpNeg" res (.field ((zkAttnExpNeg d : Nat) : F))
  passed := passed + 1

  -- 3. `KvBlock64::poly_block64_push` (interior step + block-64 freeze boundary!)
  let (pMid, _) ← expectOk "poly_block64_push interior" <|
    prep.run "KvBlock64::poly_block64_push"
      [.field 100, .field 7, .field 13, .field 5, .field 0] 20000 hProv
  assertEq "poly_block64_push interior result" pMid (.tuple [.field 0, .field 135, .field 91])
  let (pFreeze, _) ← expectOk "poly_block64_push block-64 freeze" <|
    prep.run "KvBlock64::poly_block64_push"
      [.field 100, .field 7, .field 13, .field 5, .field 1] 20000 hProv
  assertEq "poly_block64_push freeze result" pFreeze (.tuple [.field 135, .field 0, .field 1])
  passed := passed + 2

  -- 4. End-to-end `KvBlock64::verify_block64_decode_merge` (2 frozen 64-tok blocks + tail + decode)
  let b0 : Int × Nat × List Int := (12000, 180000, [420000, -150000, 90000, 310000])
  let b1 : Int × Nat × List Int := (14500, 220000, [-80000, 510000, 260000, -120000])
  let bTail : Int × Nat × List Int := (11000, 95000, [110000, 75000, -45000, 88000])
  let sNew : Int := 15200
  let vNew : List Int := [64000, -32000, 48000, 96000]
  let tailMerged := refCombine bTail (sNew, 65536, vNew)
  let frozenMerged := refCombine b0 b1
  let total := refCombine frozenMerged tailMerged
  let expOut := refFinalize total.2.1 total.2.2
  let tailPolyIn : F := 987654
  let tailPowIn : F := 42
  let tokKvEnc : F := 777
  let nextPoly : F := tailPolyIn + tokKvEnc * tailPowIn
  let expPolyVal : SourceValue F := .tuple [.field nextPoly, .field 0, .field 1]
  let expOutVal : SourceValue F := .tuple (expOut.map fun z => .field (z : F))
  let (resMerge, _) ← expectOk "verify_block64_decode_merge honest (block-64 boundary freeze)" <|
    prep.run "KvBlock64::verify_block64_decode_merge"
      [blkVal b0, blkVal b1, blkVal bTail,
       .field (sNew : F), .tuple (vNew.map fun z => .field (z : F)),
       .field tailPolyIn, .field tailPowIn, .field alphaF, .field tokKvEnc, .field 1,
       expPolyVal, expOutVal]
      100000 hProv
  assertEq "verify_block64_decode_merge return == 1" resMerge (.field 1)
  passed := passed + 1

  -- 5. ADVERSARIAL NEGATIVE CONTROLS (ALL MUST REJECT!)
  -- 5a. Off-by-1 tampered attention output
  let badOutVal : SourceValue F :=
    .tuple (.field ((expOut[0]! + 1 : Int) : F) :: (expOut.drop 1).map fun z => .field (z : F))
  expectErr "KvBlock64 tampered attention output" <|
    prep.run "KvBlock64::verify_block64_decode_merge"
      [blkVal b0, blkVal b1, blkVal bTail,
       .field (sNew : F), .tuple (vNew.map fun z => .field (z : F)),
       .field tailPolyIn, .field tailPowIn, .field alphaF, .field tokKvEnc, .field 1,
       expPolyVal, badOutVal]
      100000 hProv

  -- 5b. Tampered frozen polynomial KV commitment
  let badPolyVal : SourceValue F := .tuple [.field (nextPoly + 1), .field 0, .field 1]
  expectErr "KvBlock64 tampered poly commitment" <|
    prep.run "KvBlock64::verify_block64_decode_merge"
      [blkVal b0, blkVal b1, blkVal bTail,
       .field (sNew : F), .tuple (vNew.map fun z => .field (z : F)),
       .field tailPolyIn, .field tailPowIn, .field alphaF, .field tokKvEnc, .field 1,
       badPolyVal, expOutVal]
      100000 hProv

  -- 5c. Out-of-range delta = 65536 in `exp_neg_q4_12`
  expectErr "KvBlock64 exp_neg_q4_12 rejects 65536" <|
    prep.run "KvBlock64::exp_neg_q4_12" [.field 65536] 20000 hProv

  -- 5d. Denominator underflow `l = 65535 < 65536` in `finalize_deferred_div`
  expectErr "KvBlock64 finalize_deferred_div rejects l < 65536" <|
    prep.run "KvBlock64::finalize_deferred_div"
      [.field 65535, .tuple [.field 100, .field 100, .field 100, .field 100]] 20000 hProv

  -- 5e. Non-boolean `is_block_end = 2` in `poly_block64_push`
  expectErr "KvBlock64 poly_block64_push rejects non-boolean flag" <|
    prep.run "KvBlock64::poly_block64_push"
      [.field 100, .field 7, .field 13, .field 5, .field 2] 20000 hProv

  -- 5f. Dishonest `kv.max_sel` hint picking the smaller max (`mL = 12000 < mR = 14500`, hint lies `0`)
  let dishonestMaxSel : HintDispatcher F := fun ch key =>
    match ch with
    | "kv.max_sel" => .ok (.field 0)
    | _ => KvBlock64Air.hints (fun _ _ => .error .unavailable) ch key
  expectErr "KvBlock64 dishonest kv.max_sel hint" <|
    prep.run "KvBlock64::combine_softmax_pair"
      [.field 12000, .field 180000, .tuple [.field 100, .field 100, .field 100, .field 100],
       .field 14500, .field 220000, .tuple [.field 100, .field 100, .field 100, .field 100]]
      50000 (prep.environment.source.checkedHints dishonestMaxSel)

  -- 5g. Dishonest `kv.final_div` hint forging quotient +1
  let dishonestDiv : HintDispatcher F := fun ch key =>
    match ch, key with
    | "kv.final_div", .tuple [.field accVal, .field lF] =>
      let zAcc := decodeSigned accVal
      let lNat := lF.val
      let num := zAcc * 65536
      .ok (.tuple [.field ((num.ediv (lNat : Int) + 1) : F), .field (num.emod (lNat : Int) : F)])
    | _, _ => KvBlock64Air.hints (fun _ _ => .error .unavailable) ch key
  expectErr "KvBlock64 dishonest kv.final_div hint" <|
    prep.run "KvBlock64::finalize_deferred_div"
      [.field 131072, .tuple [.field 100000, .field 200000, .field 300000, .field 400000]]
      50000 (prep.environment.source.checkedHints dishonestDiv)
  passed := passed + 7

  IO.println s!"[PASS] KvBlock64: {passed}/{passed} tests & negative controls passed!"

end IxCCAiurZkml.KvCache.Tests

def main : IO Unit := IxCCAiurZkml.KvCache.Tests.runAll
