/-!
# Clean First-Order Binary Wire Buffer (`IxCC.Bootstrap.SelfHost.WireBuf`)

Zero-`StateT`, zero-`NatLib` (all lengths/varints stay within `UInt64` / small `Nat < 2^62`),
fast linear `ByteArray` writer and cursor reader shared by `LamCodec`, `FirCodec`, `LirCodec`,
and all 4 stages of `ixcc-native`.

Also defines the canonical 5-byte stage response envelope (`status:u8`, `msgLen:u32 LE`,
`msgBytes`, `payloadBytes`) used uniformly across Stage 0..3 and `native_ixcc_cli.c`.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.WireBuf

/-! ## Response Envelope Framing -/

def pushU32LE (out : ByteArray) (v : Nat) : ByteArray :=
  let u : UInt32 := UInt32.ofNat v
  let out := out.push (u &&& 0xFF).toUInt8
  let out := out.push ((u >>> 8) &&& 0xFF).toUInt8
  let out := out.push ((u >>> 16) &&& 0xFF).toUInt8
  out.push ((u >>> 24) &&& 0xFF).toUInt8

def readU16LE (b : ByteArray) (off : Nat) : Option Nat :=
  if off + 2 ≤ b.size then
    let v : UInt64 := (b.get! off).toUInt64 ||| ((b.get! (off + 1)).toUInt64 <<< 8)
    some v.toNat
  else none

def readU32LE (b : ByteArray) (off : Nat) : Option Nat :=
  if off + 4 ≤ b.size then
    let v : UInt64 :=
      (b.get! off).toUInt64 |||
      ((b.get! (off + 1)).toUInt64 <<< 8) |||
      ((b.get! (off + 2)).toUInt64 <<< 16) |||
      ((b.get! (off + 3)).toUInt64 <<< 24)
    some v.toNat
  else none

def readU64LE (b : ByteArray) (off : Nat) : Option UInt64 :=
  if off + 8 ≤ b.size then
    some ((b.get! off).toUInt64 |||
          ((b.get! (off + 1)).toUInt64 <<< 8) |||
          ((b.get! (off + 2)).toUInt64 <<< 16) |||
          ((b.get! (off + 3)).toUInt64 <<< 24) |||
          ((b.get! (off + 4)).toUInt64 <<< 32) |||
          ((b.get! (off + 5)).toUInt64 <<< 40) |||
          ((b.get! (off + 6)).toUInt64 <<< 48) |||
          ((b.get! (off + 7)).toUInt64 <<< 56))
  else none

abbrev WBuf := ByteArray

/-- Allocate an empty `WBuf` with non-zero capacity argument (`cap + 1`) so `Array.emptyWithCapacity`
erases to `arrEmpty (cap + 1)` instead of `ByteArray.emptyWithCapacity`'s `arrEmpty 0`.
This prevents ANF CSE from merging `WBuf` roots with boxed `#[]` (`arrEmpty 0`) and keeps
`WBuf` statically `.packed .w8` (`0x7F02`, 512 MiB max) even when `FirOpt` is not run. -/
def wEmpty (cap : Nat := 1024) : WBuf :=
  ByteArray.mk (Array.emptyWithCapacity (cap + 1))

private def pushBytes8 (bs : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | 0, _, w => w
  | rem + 1, i, w =>
    if h : i + 7 < bs.size then
      let w := w.push (bs[i]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 1]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 2]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 3]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 4]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 5]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 6]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 7] &&& 0xFF)
      pushBytes8 bs rem (i + 8) w
    else w

private def pushBytesTail (bs : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | 0, _, w => w
  | rem + 1, i, w =>
    if h : i < bs.size then pushBytesTail bs rem (i + 1) (w.push (bs[i] &&& 0xFF))
    else w

private def pushBytesChunks (bs : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | 0, _, w => w
  | chunks + 1, i, w =>
    pushBytesChunks bs chunks (i + 16384) (pushBytes8 bs 2048 i w)

/-- Append slice `bs[off .. off + len)` into `w`, keeping `w` statically `.packed .w8` (`0x7F02`).
2-level chunked (16 KiB outer / 8-byte unrolled inner) so call depth stays `< 35K` even at 512 MiB
without borrow-based tail-call elimination. -/
def wAppendSlice (w bs : ByteArray) (off len : Nat) : ByteArray :=
  let avail :=
    if off < bs.size then
      let maxLen := bs.size - off
      if len ≤ maxLen then len else maxLen
    else 0
  let chunks := avail / 16384
  let rem := avail % 16384
  let w1 := pushBytesChunks bs chunks off w
  let off1 := off + chunks * 16384
  let n8 := rem / 8
  let w2 := pushBytes8 bs n8 off1 w1
  pushBytesTail bs (rem % 8) (off1 + n8 * 8) w2

/-- Linear-time in-place byte-array append (avoids `ByteArray.copySlice` reallocation and
keeps `w` statically `.packed .w8` (`0x7F02`, 512 MiB max) even when `bs` is boxed `0x7F01`). -/
def wAppend (w bs : ByteArray) : ByteArray :=
  wAppendSlice w bs 0 bs.size

/-- Alpha-distinct from both `pushBytes*` (`(bs, rem, i, w)`) and `copyPayload*`
(`(w, bs, i, rem)`) so Ixon content-addressing never merges the boxed-input response message copy
with the packed-input payload copy. -/
private def copyMsgLoop (i : Nat) (bs : ByteArray) (w : ByteArray) : Nat → ByteArray
  | 0 => w
  | rem + 1 =>
    if h : i < bs.size then copyMsgLoop (i + 1) bs (w.push (bs[i] &&& 0xFF)) rem
    else w

/-- Alpha-distinct from `pushBytes*` and `copyMsgLoop` (parameter order `(w, bs, i, rem)`),
called ONLY on packed `payload` so both `payload` and `encodeResponse`'s return `ByteArray` stay
statically `.packed .w8` (`0x7F02`, 512 MiB max), 2-level chunked for bounded call depth. -/
private def copyPayload8 (w : ByteArray) (bs : ByteArray) : Nat → Nat → ByteArray
  | _, 0 => w
  | i, rem + 1 =>
    if h : i + 7 < bs.size then
      let w := w.push (bs[i]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 1]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 2]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 3]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 4]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 5]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 6]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 7] &&& 0xFF)
      copyPayload8 w bs (i + 8) rem
    else w

private def copyPayloadTail (w : ByteArray) (bs : ByteArray) : Nat → Nat → ByteArray
  | _, 0 => w
  | i, rem + 1 =>
    if h : i < bs.size then copyPayloadTail (w.push (bs[i] &&& 0xFF)) bs (i + 1) rem
    else w

private def copyPayloadChunks (w : ByteArray) (bs : ByteArray) : Nat → Nat → ByteArray
  | _, 0 => w
  | i, chunks + 1 =>
    copyPayloadChunks (copyPayload8 w bs i 2048) bs (i + 16384) chunks

/-- Encode a payload-free error response (`status`, `msgLen`, `msgBytes`) without touching
`copyPayload*` or `ByteArray.empty`, keeping `encodeResponse`'s `payload` parameter strictly
`.packed .w8` (`0x7F02`). -/
def encodeError (status : UInt8) (msg : String) : ByteArray :=
  let msgBytes := msg.toUTF8
  let hdr := pushU32LE
    ((wEmpty (5 + msgBytes.size)).push (status &&& 0xFF))
    msgBytes.size
  copyMsgLoop 0 msgBytes hdr msgBytes.size

def encodeResponse (status : UInt8) (msg : String) (payload : ByteArray) : ByteArray :=
  let msgBytes := msg.toUTF8
  let hdr := pushU32LE
    ((wEmpty (5 + msgBytes.size + payload.size)).push (status &&& 0xFF))
    msgBytes.size
  let withMsg := copyMsgLoop 0 msgBytes hdr msgBytes.size
  let avail := payload.size
  let chunks := avail / 16384
  let rem := avail % 16384
  let out1 := copyPayloadChunks withMsg payload 0 chunks
  let off1 := chunks * 16384
  let n8 := rem / 8
  let out2 := copyPayload8 out1 payload off1 n8
  copyPayloadTail out2 payload (off1 + n8 * 8) (rem % 8)

/-! ## Binary Writer (`WBuf`) -/

def wU8 (w : WBuf) (b : UInt8) : WBuf := w.push (b &&& 0xFF)

def wBool (w : WBuf) (b : Bool) : WBuf := w.push (if b then 1 else 0)

def wU64 (w : WBuf) (v : UInt64) : WBuf :=
  let w := w.push (v &&& 0xFF).toUInt8
  let w := w.push ((v >>> 8) &&& 0xFF).toUInt8
  let w := w.push ((v >>> 16) &&& 0xFF).toUInt8
  let w := w.push ((v >>> 24) &&& 0xFF).toUInt8
  let w := w.push ((v >>> 32) &&& 0xFF).toUInt8
  let w := w.push ((v >>> 40) &&& 0xFF).toUInt8
  let w := w.push ((v >>> 48) &&& 0xFF).toUInt8
  w.push ((v >>> 56) &&& 0xFF).toUInt8

private def wVarU64Loop : Nat → UInt64 → WBuf → WBuf
  | 0, _, w => w
  | fuel + 1, v, w =>
    let lo := (v &&& 0x7F).toUInt8
    let hi := v >>> 7
    if hi == 0 then w.push lo
    else wVarU64Loop fuel hi (w.push (lo ||| 0x80))

/-- Write an unsigned `UInt64` as LEB128 varint (at most 10 bytes). -/
def wVarU64 (w : WBuf) (v : UInt64) : WBuf := wVarU64Loop 10 v w

/-- Write a small `Nat` (`< 2^64`) as LEB128 varint. -/
def wNat64 (w : WBuf) (n : Nat) : WBuf := wVarU64 w (UInt64.ofNat n)

/-- Write a signed `Int` (fits signed 64-bit, e.g. displacement) as ZigZag-encoded `UInt64`. -/
def wInt64 (w : WBuf) (i : Int) : WBuf :=
  let enc : UInt64 :=
    if i ≥ 0 then (UInt64.ofNat i.toNat) <<< 1
    else ((UInt64.ofNat (-i).toNat) <<< 1) - 1
  wVarU64 w enc

def wBytes (w : WBuf) (bs : ByteArray) : WBuf :=
  wAppend (wNat64 w bs.size) bs

def wString (w : WBuf) (s : String) : WBuf :=
  wBytes w s.toUTF8

def wList {α : Type} (enc : WBuf → α → WBuf) (w : WBuf) (xs : List α) : WBuf :=
  let rec go : WBuf → List α → WBuf
    | acc, [] => acc
    | acc, x :: rest => go (enc acc x) rest
  go (wNat64 w xs.length) xs

def wArray {α : Type} (enc : WBuf → α → WBuf) (w : WBuf) (xs : Array α) : WBuf :=
  let rec go : Nat → Nat → WBuf → WBuf
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
      if h : i < xs.size then go fuel (i + 1) (enc acc xs[i]) else acc
  go xs.size 0 (wNat64 w xs.size)

def wOption {α : Type} (enc : WBuf → α → WBuf) (w : WBuf) : Option α → WBuf
  | none => w.push 0
  | some a => enc (w.push 1) a

/-! ## Binary Reader (`RBuf` + First-Order `RRes`) -/

inductive RRes (α : Type) where
  | ok (val : α) (off : Nat)
  | err (msg : String)

def rU8 (b : ByteArray) (off : Nat) : RRes UInt8 :=
  if h : off < b.size then .ok b[off] (off + 1)
  else .err "wire: unexpected EOF reading u8"

def rBool (b : ByteArray) (off : Nat) : RRes Bool :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 off1 => .ok false off1
  | .ok 1 off1 => .ok true off1
  | .ok v _ => .err s!"wire: invalid bool byte {v}"

def rU64 (b : ByteArray) (off : Nat) : RRes UInt64 :=
  match readU64LE b off with
  | some v => .ok v (off + 8)
  | none => .err "wire: unexpected EOF reading u64"

private def rVarU64Loop (b : ByteArray) : Nat → Nat → UInt64 → UInt64 → RRes UInt64
  | 0, _, _, _ => .err "wire: varint overflow"
  | fuel + 1, off, acc, shift =>
    if h : off < b.size then
      let byte := b[off]
      let lo := (byte &&& 0x7F).toUInt64
      let acc1 := acc ||| (lo <<< shift)
      if (byte &&& 0x80) == 0 then .ok acc1 (off + 1)
      else rVarU64Loop b fuel (off + 1) acc1 (shift + 7)
    else .err "wire: unexpected EOF reading varint"

def rVarU64 (b : ByteArray) (off : Nat) : RRes UInt64 :=
  rVarU64Loop b 10 off 0 0

def rNat64 (b : ByteArray) (off : Nat) : RRes Nat :=
  match rVarU64 b off with
  | .err e => .err e
  | .ok v off1 => .ok v.toNat off1

def rInt64 (b : ByteArray) (off : Nat) : RRes Int :=
  match rVarU64 b off with
  | .err e => .err e
  | .ok enc off1 =>
    if (enc &&& 1) == 0 then .ok (Int.ofNat (enc >>> 1).toNat) off1
    else .ok (Int.negOfNat ((enc + 1) >>> 1).toNat) off1

private def sliceBytes8 (i : Nat) : Nat → ByteArray → ByteArray → ByteArray
  | 0, _, w => w
  | rem + 1, bs, w =>
    if h : i + 7 < bs.size then
      let w := w.push (bs[i]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 1]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 2]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 3]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 4]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 5]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 6]'(by omega) &&& 0xFF)
      let w := w.push (bs[i + 7] &&& 0xFF)
      sliceBytes8 (i + 8) rem bs w
    else w

private def sliceBytesTail (i : Nat) : Nat → ByteArray → ByteArray → ByteArray
  | 0, _, w => w
  | rem + 1, bs, w =>
    if h : i < bs.size then sliceBytesTail (i + 1) rem bs (w.push (bs[i] &&& 0xFF))
    else w

private def sliceBytesChunks (i : Nat) : Nat → ByteArray → ByteArray → ByteArray
  | 0, _, w => w
  | chunks + 1, bs, w =>
    sliceBytesChunks (i + 16384) chunks bs (sliceBytes8 i 2048 bs w)

/-- Pure `ByteArray` slice `b[start .. stop)` with alpha-distinct helper loops (parameter order
`(i, rem, bs, w)`) and zero calls to `ByteArray.extract` / `ByteArray.copySlice` /
`Array.extract.loop`, so user wire decoders never share polymorphic `Array.extract.loop` with
`IxMP` limb arrays and never mix with packed `WBuf` helpers. -/
def sliceBytes (b : ByteArray) (start stop : Nat) : ByteArray :=
  let s := if start ≤ b.size then start else b.size
  let e := if stop ≤ b.size then stop else b.size
  let avail := if s < e then e - s else 0
  let w0 : ByteArray := ByteArray.mk (Array.emptyWithCapacity (avail + 2))
  if avail == 0 then w0
  else
    let chunks := avail / 16384
    let rem := avail % 16384
    let w1 := sliceBytesChunks s chunks b w0
    let off1 := s + chunks * 16384
    let n8 := rem / 8
    let w2 := sliceBytes8 off1 n8 b w1
    sliceBytesTail (off1 + n8 * 8) (rem % 8) b w2

def rBytes (b : ByteArray) (off : Nat) : RRes ByteArray :=
  match rNat64 b off with
  | .err e => .err e
  | .ok len off1 =>
    if off1 + len ≤ b.size then .ok (sliceBytes b off1 (off1 + len)) (off1 + len)
    else .err "wire: unexpected EOF reading bytes"

def rString (b : ByteArray) (off : Nat) : RRes String :=
  match rBytes b off with
  | .err e => .err e
  | .ok bs off1 =>
    match String.fromUTF8? bs with
    | some s => .ok s off1
    | none => .err "wire: invalid UTF-8 string"

def rList {α : Type} (dec : ByteArray → Nat → RRes α) (b : ByteArray) (off : Nat) :
    RRes (List α) :=
  let rec go : Nat → Nat → List α → RRes (List α)
    | 0, cur, acc => .ok acc.reverse cur
    | n + 1, cur, acc =>
      match dec b cur with
      | .err e => .err e
      | .ok x cur1 => go n cur1 (x :: acc)
  match rNat64 b off with
  | .err e => .err e
  | .ok n off1 => go n off1 []

def rArray {α : Type} (dec : ByteArray → Nat → RRes α) (b : ByteArray) (off : Nat) :
    RRes (Array α) :=
  let rec go : Nat → Nat → Array α → RRes (Array α)
    | 0, cur, acc => .ok acc cur
    | n + 1, cur, acc =>
      match dec b cur with
      | .err e => .err e
      | .ok x cur1 => go n cur1 (acc.push x)
  match rNat64 b off with
  | .err e => .err e
  | .ok n off1 => go n off1 (Array.mkEmpty n)

def rOption {α : Type} (dec : ByteArray → Nat → RRes α) (b : ByteArray) (off : Nat) :
    RRes (Option α) :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 off1 => .ok none off1
  | .ok 1 off1 =>
    match dec b off1 with
    | .err e => .err e
    | .ok a off2 => .ok (some a) off2
  | .ok t _ => .err s!"wire: invalid option tag {t}"

end IxCC.Bootstrap.SelfHost.WireBuf
