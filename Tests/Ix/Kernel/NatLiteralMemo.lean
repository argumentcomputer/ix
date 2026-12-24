import IxCK.Kernel.Ixon.Reader

/-! # IX-39: Direct-`ByteArray` `Nat` decoding and literal-blob memoization

Regression and hostile-input checks for `Ix.Kernel.Reader`:
1. `canonicalNatural` and `natural` (compiled via `@[csimp]` `naturalFast` without
   `List UInt8` materialization) match `naturalOfList bs.toList` across slice-split
   boundaries (`0..1000` bytes) and reject trailing-zero non-canonical encodings.
2. A single record containing 2,048 non-shared `.nat 0` occurrences referencing one
   64 KiB canonical `Nat` blob reads in bounded time and memory.
3. `MemberReader.mk'` memoizes across 256 sharing entries referencing the 64 KiB blob.
4. `readRecords` and `readRecordsBare` share a stream-wide literal cache across 512
   distinct records all referencing the same 64 KiB `.nat` and `.str` blobs.
5. A non-canonical (trailing-zero) 64 KiB `.nat` blob referenced 1,024 times fails
   closed with `ReadError.malformed` in bounded time. -/

namespace Tests.Ix.Kernel.NatLiteralMemo

open _root_.Ix.Kernel.Reader

private def mkAddr (tag : Nat) : Address :=
  let bytes := ByteArray.mk <| Array.ofFn (n := 32) fun i =>
    if i.val == 0 then (tag % 256).toUInt8
    else if i.val == 1 then ((tag / 256) % 256).toUInt8
    else if i.val == 2 then ((tag / 65536) % 256).toUInt8
    else 0xA5
  ⟨bytes⟩

private def mkCanonicalBlob (n : Nat) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := n) fun i =>
    if i.val + 1 == n then 0x7F
    else ((i.val % 251) + 1).toUInt8

private def mkTrailingZeroBlob (n : Nat) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := n) fun i =>
    if i.val + 1 == n then 0
    else ((i.val % 251) + 1).toUInt8

private def mkAsciiBlob (n : Nat) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := n) fun i =>
    (65 + (i.val % 26)).toUInt8

/-- Balanced binary `.app` tree of `2^depth` leaves, each equal to `leaf` (no `.share`). -/
private def mkTree (leaf : Ixon.Expr) : Nat → Ixon.Expr
  | 0 => leaf
  | d + 1 =>
    let sub := mkTree leaf d
    .app sub sub

private def checkTreeLeaves (expected : Nat) : CExpr .anon → Bool
  | .lit (.natVal n) => n == expected
  | .app f a => checkTreeLeaves expected f && checkTreeLeaves expected a
  | _ => false

private def countTreeLeaves : CExpr .anon → Nat
  | .lit (.natVal _) => 1
  | .app f a => countTreeLeaves f + countTreeLeaves a
  | _ => 0

private def checkNatLit (expected : Nat) : CExpr .anon → Bool
  | .lit (.natVal n) => n == expected
  | _ => false

private def checkPairLit (expectedNat : Nat) (expectedStr : String) : CExpr .anon → Bool
  | .app (.lit (.natVal n)) (.lit (.strVal s)) => n == expectedNat && s == expectedStr
  | _ => false

def run : IO UInt32 := do
  -- 1. Direct-ByteArray canonicalNatural & natural parity across split boundaries.
  if canonicalNatural ByteArray.empty then
    IO.eprintln "nat-literal-memo: empty ByteArray should be non-canonical"
    return 1
  if natural ByteArray.empty != 0 then
    IO.eprintln "nat-literal-memo: natural #[] != 0"
    return 1
  if !canonicalNatural (ByteArray.mk #[0]) then
    IO.eprintln "nat-literal-memo: #[0] should be canonical (zero)"
    return 1
  if natural (ByteArray.mk #[0]) != 0 then
    IO.eprintln "nat-literal-memo: natural #[0] != 0"
    return 1
  if canonicalNatural (ByteArray.mk #[0, 0]) then
    IO.eprintln "nat-literal-memo: #[0, 0] should be non-canonical"
    return 1
  if canonicalNatural (ByteArray.mk #[1, 0]) then
    IO.eprintln "nat-literal-memo: #[1, 0] should be non-canonical"
    return 1

  for len in [1, 2, 7, 8, 9, 15, 16, 31, 32, 33, 63, 64, 65, 127, 128, 255, 256, 257, 1000] do
    let bs := mkCanonicalBlob len
    if !canonicalNatural bs then
      IO.eprintln s!"nat-literal-memo: canonicalNatural rejected canonical len={len}"
      return 1
    let got := natural bs
    let ref := naturalOfList bs.toList
    if got != ref then
      IO.eprintln s!"nat-literal-memo: natural != naturalOfList at len={len}"
      return 1
    if len > 1 && canonicalNatural (mkTrailingZeroBlob len) then
      IO.eprintln s!"nat-literal-memo: canonicalNatural accepted trailing-zero len={len}"
      return 1

  -- 2. Hostile 64 KiB canonical Nat blob.
  let bigLen : Nat := 65536
  let bigNatBlob := mkCanonicalBlob bigLen
  let bigBadBlob := mkTrailingZeroBlob bigLen
  let bigStrBlob := mkAsciiBlob bigLen
  let some expectedStr := String.fromUTF8? bigStrBlob
    | do IO.eprintln "nat-literal-memo: failed to decode ASCII string blob"; return 1

  let t0 ← IO.monoMsNow
  let expectedNat := natural bigNatBlob
  let t1 ← IO.monoMsNow
  if expectedNat % 256 != 1 then
    IO.eprintln "nat-literal-memo: unexpected LSB on 64 KiB Nat"
    return 1
  if expectedNat >>> (8 * (bigLen - 1)) != 0x7F then
    IO.eprintln "nat-literal-memo: unexpected MSB on 64 KiB Nat"
    return 1

  let natAddr := mkAddr 100001
  let badAddr := mkAddr 100002
  let strAddr := mkAddr 100003
  let blobStore : Address → Option ByteArray := fun a =>
    if a == natAddr then some bigNatBlob
    else if a == badAddr then some bigBadBlob
    else if a == strAddr then some bigStrBlob
    else none

  -- 3. Single record with 2,048 non-shared `.nat 0` occurrences referencing the 64 KiB blob.
  let recAddr := mkAddr 1
  let bigTree := mkTree (.nat 0) 11 -- 2^11 = 2048 leaves
  let bigRec : Ixon.Constant := ⟨.axio ⟨false, 0, bigTree⟩, #[], #[natAddr], #[], #[]⟩
  let cxSingle : Ctx .anon :=
    { store := storeOf #[(recAddr, bigRec)], blob := blobStore, roles := {}, index := {} }
  let tSingle0 ← IO.monoMsNow
  match readRecord cxSingle {} recAddr bigRec with
  | .error e =>
    IO.eprintln s!"nat-literal-memo: single-record read failed: {repr e}"
    return 1
  | .ok r =>
    let tSingle1 ← IO.monoMsNow
    match r.decls.toList with
    | [.axiomDecl cv] =>
      let leaves := countTreeLeaves cv.type
      if leaves != 2048 || !checkTreeLeaves expectedNat cv.type then
        IO.eprintln s!"nat-literal-memo: single-record mismatch (leaves={leaves})"
        return 1
      IO.println s!"nat-literal-memo: 64KiB Nat single convert={t1 - t0}ms; 2048 non-shared leaves readRecord={tSingle1 - tSingle0}ms"
    | _ =>
      IO.eprintln "nat-literal-memo: unexpected decl shape for single record"
      return 1

  -- 4. Sharing table (`MemberReader.mk'`) with 256 entries referencing the 64 KiB blob.
  let sharingEntries : Array Ixon.Expr := Array.ofFn (n := 256) fun i =>
    if i.val == 0 then .nat 0 else .app (.share (i.val - 1).toUInt64) (.nat 0)
  let sharedRec : Ixon.Constant := ⟨.axio ⟨false, 0, .share 255⟩, sharingEntries, #[natAddr], #[], #[]⟩
  let tShare0 ← IO.monoMsNow
  let mr := MemberReader.mk' cxSingle sharedRec id (fun _ => none)
  match mr.read (.nat 0) with
  | .error e =>
    IO.eprintln s!"nat-literal-memo: MemberReader.read failed: {repr e}"
    return 1
  | .ok expr =>
    let tShare1 ← IO.monoMsNow
    if !checkNatLit expectedNat expr then
      IO.eprintln "nat-literal-memo: MemberReader literal mismatch"
      return 1
    IO.println s!"nat-literal-memo: 256 sharing entries MemberReader.mk'={tShare1 - tShare0}ms"

  -- 5. Stream of 512 distinct records all referencing the SAME 64 KiB Nat + String blobs.
  let streamCount : Nat := 512
  let records : Array (Address × Ixon.Constant) := Array.ofFn (n := streamCount) fun i =>
    let a := mkAddr (10 + i.val)
    let c : Ixon.Constant :=
      ⟨.axio ⟨false, 0, .app (.nat 0) (.str 1)⟩, #[], #[natAddr, strAddr], #[], #[]⟩
    (a, c)
  let cxStream : Ctx .anon :=
    { store := storeOf records, blob := blobStore, roles := {}, index := {} }

  let tStream0 ← IO.monoMsNow
  match readRecords cxStream {} records with
  | .error (e, idx) =>
    IO.eprintln s!"nat-literal-memo: readRecords failed at {idx}: {repr e}"
    return 1
  | .ok (_, decls) =>
    let tStream1 ← IO.monoMsNow
    if decls.size != streamCount then
      IO.eprintln s!"nat-literal-memo: readRecords decl count {decls.size} != {streamCount}"
      return 1
    for d in decls do
      match d with
      | .axiomDecl cv =>
        if !checkPairLit expectedNat expectedStr cv.type then
          IO.eprintln "nat-literal-memo: readRecords literal mismatch"
          return 1
      | _ =>
        IO.eprintln "nat-literal-memo: unexpected decl in readRecords"
        return 1
    IO.println s!"nat-literal-memo: {streamCount} records x 64KiB Nat+Str readRecords={tStream1 - tStream0}ms"

  let tBare0 ← IO.monoMsNow
  match readRecordsBare cxStream {} records with
  | .error (e, idx) =>
    IO.eprintln s!"nat-literal-memo: readRecordsBare failed at {idx}: {repr e}"
    return 1
  | .ok (_, decls) =>
    let tBare1 ← IO.monoMsNow
    if decls.size != streamCount then
      IO.eprintln s!"nat-literal-memo: readRecordsBare decl count {decls.size} != {streamCount}"
      return 1
    IO.println s!"nat-literal-memo: {streamCount} records x 64KiB Nat+Str readRecordsBare={tBare1 - tBare0}ms"

  -- 6. Hostile repeated non-canonical 64 KiB Nat blob rejected cleanly.
  let badAddrRec := mkAddr 99999
  let badRec : Ixon.Constant :=
    ⟨.axio ⟨false, 0, mkTree (.nat 0) 10⟩, #[], #[badAddr], #[], #[]⟩
  let cxBad : Ctx .anon :=
    { store := storeOf #[(badAddrRec, badRec)], blob := blobStore, roles := {}, index := {} }
  let tBad0 ← IO.monoMsNow
  match readRecord cxBad {} badAddrRec badRec with
  | .error (.malformed _) =>
    let tBad1 ← IO.monoMsNow
    IO.println s!"nat-literal-memo: non-canonical 64KiB Nat x1024 rejected cleanly in {tBad1 - tBad0}ms"
  | .ok _ =>
    IO.eprintln "nat-literal-memo: expected malformed on non-canonical blob, got ok"
    return 1
  | .error e =>
    IO.eprintln s!"nat-literal-memo: expected malformed on non-canonical blob, got {repr e}"
    return 1

  IO.println "nat-literal-memo: all checks passed"
  return 0

end Tests.Ix.Kernel.NatLiteralMemo
