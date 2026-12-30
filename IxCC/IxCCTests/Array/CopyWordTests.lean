import IxCC.Rt.Rc.Array.Proof.OpsCopy
import IxCC.Rt.Rc.Array.Wrappers

/-! # The word-wise element copy (`Ops.copy`) under `Lir.eval`

For every element kind, every length `0 ..= 17`, source and destination offsets `0 ..= 3` and
cell bases that are and are not 8-byte aligned, `Ops.copy k` run alone:

* returns with clock `copyCharges k n` and times out with one charge less (the charge count of
  `copy_returns` is exact, and for one-byte elements it is `n / 8 + n % 8`, not `n`);
* leaves every destination byte of positions `dstOff ..< dstOff + n` equal to the source byte
  it copies, every other byte of a window around the destination unchanged, and the source
  unchanged.

The two cells lie apart, as `copy_returns` requires. -/

set_option autoImplicit false

namespace IxCCTests.Array.CopyWordTests

open IxCC
open IxCC.Lir
open IxCC.X86 (Memory)
open IxCC.Rt.Rc.Array

private def check (cond : Bool) (label : String) (cnt : IO.Ref Nat) : IO Unit := do
  cnt.modify (· + 1)
  unless cond do throw (IO.userError s!"FAIL CopyWordTests: {label}")

private def kinds : List ElemKind :=
  [.boxed, .packed .w8, .packed .w16, .packed .w32, .packed .w64]

/-- A source pattern byte at address `a`. -/
private def srcByte (a : Word) : UInt8 := (a.toNat * 37 + 11).toUInt8

/-- The background byte of the destination region. -/
private def bgByte (a : Word) : UInt8 := (a.toNat * 5 + 200).toUInt8

private def srcLo : Word := 0x10000
private def dstLo : Word := 0x20000

/-- All memory readable and writable; the source region holds `srcByte`, the rest `bgByte`. -/
private def initMem : Memory :=
  { bytes := fun a => if srcLo ≤ a ∧ a < dstLo then srcByte a else bgByte a
    readable := fun _ => true
    writable := fun _ => true }

private def copyProgram (k : ElemKind) : Program := { funcs := #[Ops.copy k], main := 0 }

private def runCopy (k : ElemKind) (clock : Nat) (src : Word) (srcOff : Nat) (dst : Word)
    (dstOff n : Nat) : Outcome :=
  Lir.eval (copyProgram k) clock
    [src, UInt64.ofNat srcOff, dst, UInt64.ofNat dstOff, UInt64.ofNat n] initMem 0

private def kindName (k : ElemKind) : String := Ops.kindName k

/-- One copy, checked byte by byte over a window around both cells. -/
private def checkOne (k : ElemKind) (src : Word) (srcOff : Nat) (dst : Word) (dstOff n : Nat)
    (cnt : IO.Ref Nat) : IO Unit := do
  let tag := s!"{kindName k} n={n} src={src} srcOff={srcOff} dst={dst} dstOff={dstOff}"
  let c := copyCharges k n
  match runCopy k c src srcOff dst dstOff n with
  | .ok ([], mem') =>
    let B := k.bytes
    let lo := dst.toNat + 24 + B * dstOff
    let hi := dst.toNat + 24 + B * (dstOff + n)
    let srcStart := src.toNat + 24 + B * srcOff
    let mut ok := true
    for x in [dst.toNat - 16 : hi + 32] do
      let a : Word := UInt64.ofNat x
      let want := if lo ≤ x ∧ x < hi then initMem.bytes (UInt64.ofNat (srcStart + (x - lo)))
        else initMem.bytes a
      if mem'.bytes a != want then ok := false
    for x in [src.toNat : src.toNat + 24 + B * (srcOff + n) + 16] do
      let a : Word := UInt64.ofNat x
      if mem'.bytes a != initMem.bytes a then ok := false
    check ok s!"bytes {tag}" cnt
  | _ => throw (IO.userError s!"FAIL CopyWordTests: no return with clock {c}: {tag}")
  if 0 < c then
    match runCopy k (c - 1) src srcOff dst dstOff n with
    | .timeout => check true s!"exact charges {tag}" cnt
    | _ => throw (IO.userError s!"FAIL CopyWordTests: returned with clock {c - 1}: {tag}")

/-- `copyCharges` of packed and boxed copies matches the loop charge model. -/
private def checkCharges (cnt : IO.Ref Nat) : IO Unit := do
  for n in List.range 26 do
    check (copyCharges (.packed .w8) n == n / 8 + n % 8) s!"copyCharges u8 {n}" cnt
    check (copyCharges (.packed .w16) n == n / 4 + n % 4) s!"copyCharges u16 {n}" cnt
    check (copyCharges (.packed .w64) n == n / 8 + n % 8) s!"copyCharges u64 {n}" cnt
    check (copyCharges .boxed n == n) s!"copyCharges boxed {n}" cnt

def run : IO Nat := do
  let cnt ← IO.mkRef 0
  checkCharges cnt
  for k in kinds do
    for n in List.range 26 do
      for (sBase, dBase) in [((0 : Word), (0 : Word)), (3, 5), (1, 0), (0, 7)] do
        for (srcOff, dstOff) in [(0, 0), (1, 0), (0, 3), (3, 1)] do
          checkOne k (srcLo + sBase) srcOff (dstLo + dBase) dstOff n cnt
  let n ← cnt.get
  IO.println s!"PASS CopyWordTests (word-wise Ops.copy, lengths 0-25, unaligned): {n} assertions"
  return n

end IxCCTests.Array.CopyWordTests
