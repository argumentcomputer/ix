import IxOS.SelfHost.WireBuf
import IxOS.SelfHost.V3EnvCodec
import Ix.Frontend.Circuit.Wire

/-!
# Self-Hosted Lean Frontend Inter-Stage Wire Codec (`StageLeanElab` → `StageIxeEmit`)

Compact, 100% pure, first-order binary codec for passing `IxonLiteEnv` from Stage F1
(`StageLeanElab`, zero `IxCK.Ixon.Codec` dependencies) to Stage F2 (`StageIxeEmit`,
zero `Ix.Frontend.Elab` dependencies).

Wire layout:
  `[hasMain:u8] [mainLen:u16 LE] [mainUtf8]`
  `[nBlobs:u32 LE] (addr[64] || len:u32 LE || bytes)*`
  `[nConsts:u32 LE] (addr[64] || len:u32 LE || bytes)*`
  `[nNamed:u32 LE] (name || addr[64])*`
  where `name` is encoded recursively as:
    - `0`                         (`.anon`)
    - `1 || len:u16 LE || utf8 || parent` (`.str parent s`)
    - `2 || n:u64 LE || parent`           (`.num parent n`)
-/

set_option autoImplicit false

namespace IxOS.SelfHost.LiteWire

open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.V3EnvCodec
open Ix.Frontend.Circuit.Wire

inductive LiteName where
  | anon
  | str (parent : LiteName) (s : String)
  | num (parent : LiteName) (n : Nat)
  deriving Inhabited

structure LiteEntry where
  addr  : IxAddr
  bytes : ByteArray
  deriving Inhabited

structure LiteEnvWire where
  mainName? : Option String
  blobs     : Array LiteEntry
  consts    : Array LiteEntry
  named     : Array (LiteName × IxAddr)
  deriving Inhabited

def liteNameOfIx : Ix.Name → LiteName
  | .anonymous _ => .anon
  | .str p s _ => .str (liteNameOfIx p) s
  | .num p n _ => .num (liteNameOfIx p) n

private def formatLiteNameAcc : LiteName → List String → String
  | .anon, acc => ".".intercalate acc
  | .str p s, acc => formatLiteNameAcc p (s :: acc)
  | .num p n, acc => formatLiteNameAcc p (toString n :: acc)

def formatLiteName (nm : LiteName) : String :=
  formatLiteNameAcc nm []

private def pushU16LE (out : ByteArray) (v : Nat) : ByteArray :=
  (out.push (UInt8.ofNat (v % 256))).push (UInt8.ofNat ((v / 256) % 256))

private def pushU64LEW (out : ByteArray) (v : UInt64) : ByteArray :=
  let out := out.push (v &&& 0xFF).toUInt8
  let out := out.push ((v >>> 8) &&& 0xFF).toUInt8
  let out := out.push ((v >>> 16) &&& 0xFF).toUInt8
  let out := out.push ((v >>> 24) &&& 0xFF).toUInt8
  let out := out.push ((v >>> 32) &&& 0xFF).toUInt8
  let out := out.push ((v >>> 40) &&& 0xFF).toUInt8
  let out := out.push ((v >>> 48) &&& 0xFF).toUInt8
  out.push ((v >>> 56) &&& 0xFF).toUInt8

private def readU64LEW (b : ByteArray) (off : Nat) : Option UInt64 :=
  if off + 8 > b.size then none
  else
    let v : UInt64 :=
      (b.get! off).toUInt64 |||
      ((b.get! (off + 1)).toUInt64 <<< 8) |||
      ((b.get! (off + 2)).toUInt64 <<< 16) |||
      ((b.get! (off + 3)).toUInt64 <<< 24) |||
      ((b.get! (off + 4)).toUInt64 <<< 32) |||
      ((b.get! (off + 5)).toUInt64 <<< 40) |||
      ((b.get! (off + 6)).toUInt64 <<< 48) |||
      ((b.get! (off + 7)).toUInt64 <<< 56)
    some v

private def pushAddr64W (out : ByteArray) (a : IxAddr) : ByteArray :=
  wAppendSlice out a.hash 0 64

private def pushEntriesLoop (entries : Array LiteEntry) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | rem + 1, i, out =>
    let e := entries[i]!
    let out := pushAddr64W out e.addr
    let out := pushU32LE out e.bytes.size
    let out := wAppend out e.bytes
    pushEntriesLoop entries rem (i + 1) out

private def pushLiteName : LiteName → ByteArray → ByteArray
  | .anon, out => out.push 0
  | .str p s, out =>
    let utf8 := s.toUTF8
    let out := out.push 1
    let out := pushU16LE out utf8.size
    let out := wAppend out utf8
    pushLiteName p out
  | .num p n, out =>
    let out := out.push 2
    let out := pushU64LEW out n.toUInt64
    pushLiteName p out

private def pushNamedLoop (named : Array (LiteName × IxAddr)) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | rem + 1, i, out =>
    let (nm, a) := named[i]!
    let out := pushLiteName nm out
    let out := pushAddr64W out a
    pushNamedLoop named rem (i + 1) out

def encodeLiteEnvWire (w : LiteEnvWire) : ByteArray :=
  let out := wEmpty 4096
  let out :=
    match w.mainName? with
    | none => out.push 0
    | some s =>
      let utf8 := s.toUTF8
      let out := out.push 1
      let out := pushU16LE out utf8.size
      wAppend out utf8
  let out := pushU32LE out w.blobs.size
  let out := pushEntriesLoop w.blobs w.blobs.size 0 out
  let out := pushU32LE out w.consts.size
  let out := pushEntriesLoop w.consts w.consts.size 0 out
  let out := pushU32LE out w.named.size
  pushNamedLoop w.named w.named.size 0 out

private def readAddr64W (b : ByteArray) (off : Nat) : Except String (IxAddr × Nat) :=
  if off + 64 > b.size then .error "LiteWire: truncated address"
  else match IxCC.Ixon.Address.ofBytes? (b.extract off (off + 64)) with
    | some a => .ok (a, off + 64)
    | none => .error "LiteWire: invalid address"

private def readEntriesLoop (b : ByteArray) :
    Nat → Nat → Array LiteEntry → Except String (Array LiteEntry × Nat)
  | 0, off, acc => .ok (acc, off)
  | rem + 1, off, acc =>
    match readAddr64W b off with
    | .error e => .error e
    | .ok (addr, off1) =>
      match readU32LE b off1 with
      | none => .error "LiteWire: truncated entry length"
      | some len =>
        let off2 := off1 + 4
        if off2 + len > b.size then .error "LiteWire: truncated entry bytes"
        else
          let bytes := b.extract off2 (off2 + len)
          readEntriesLoop b rem (off2 + len) (acc.push { addr, bytes })

private def readLiteNameLoop (b : ByteArray) :
    Nat → Nat → Except String (LiteName × Nat)
  | 0, _ => .error "LiteWire: name nesting depth exceeded"
  | fuel + 1, off =>
    if off ≥ b.size then .error "LiteWire: truncated name tag"
    else
      let tag := b.get! off
      if tag == 0 then .ok (.anon, off + 1)
      else if tag == 1 then
        match readU16LE b (off + 1) with
        | none => .error "LiteWire: truncated name string length"
        | some len =>
          let off1 := off + 3
          if off1 + len > b.size then .error "LiteWire: truncated name string bytes"
          else match String.fromUTF8? (b.extract off1 (off1 + len)) with
            | none => .error "LiteWire: invalid UTF-8 in name"
            | some s =>
              match readLiteNameLoop b fuel (off1 + len) with
              | .error e => .error e
              | .ok (p, off2) => .ok (.str p s, off2)
      else if tag == 2 then
        match readU64LEW b (off + 1) with
        | none => .error "LiteWire: truncated numeric name component"
        | some v =>
          match readLiteNameLoop b fuel (off + 9) with
          | .error e => .error e
          | .ok (p, off2) => .ok (.num p v.toNat, off2)
      else .error "LiteWire: invalid name tag"

private def readNamedLoop (b : ByteArray) :
    Nat → Nat → Array (LiteName × IxAddr) → Except String (Array (LiteName × IxAddr) × Nat)
  | 0, off, acc => .ok (acc, off)
  | rem + 1, off, acc =>
    match readLiteNameLoop b 128 off with
    | .error e => .error e
    | .ok (nm, off1) =>
      match readAddr64W b off1 with
      | .error e => .error e
      | .ok (addr, off2) =>
        readNamedLoop b rem off2 (acc.push (nm, addr))

def decodeLiteEnvWire (b : ByteArray) : Except String LiteEnvWire :=
  if b.size < 1 then .error "LiteWire: empty buffer"
  else
    let hasMain := b.get! 0
    let mainRes : Except String (Option String × Nat) :=
      if hasMain == 0 then .ok (none, 1)
      else if hasMain == 1 then
        match readU16LE b 1 with
        | none => .error "LiteWire: truncated main length"
        | some len =>
          if 3 + len > b.size then .error "LiteWire: truncated main bytes"
          else match String.fromUTF8? (b.extract 3 (3 + len)) with
            | none => .error "LiteWire: invalid UTF-8 in main"
            | some s => .ok (some s, 3 + len)
      else .error "LiteWire: invalid hasMain tag"
    match mainRes with
    | .error e => .error e
    | .ok (mainName?, off1) =>
      match readU32LE b off1 with
      | none => .error "LiteWire: truncated blob count"
      | some nBlobs =>
        match readEntriesLoop b nBlobs (off1 + 4) (Array.mkEmpty nBlobs) with
        | .error e => .error e
        | .ok (blobs, off2) =>
          match readU32LE b off2 with
          | none => .error "LiteWire: truncated const count"
          | some nConsts =>
            match readEntriesLoop b nConsts (off2 + 4) (Array.mkEmpty nConsts) with
            | .error e => .error e
            | .ok (consts, off3) =>
              match readU32LE b off3 with
              | none => .error "LiteWire: truncated named count"
              | some nNamed =>
                match readNamedLoop b nNamed (off3 + 4) (Array.mkEmpty nNamed) with
                | .error e => .error e
                | .ok (named, _) =>
                  .ok { mainName?, blobs, consts, named }

/-! ## Shared First-Order `ByteList` / `DigestWords` / `B2M16` Bridges (Zero `IxCK.Ixon.Codec`) -/

private def byteListToPackedGo : ByteList → ByteArray → ByteArray
  | .nil, out => out
  | .cons b rest, out => byteListToPackedGo rest (out.push (UInt8.ofNat b &&& 0xFF))

def byteListToPacked (bs : ByteList) : ByteArray :=
  byteListToPackedGo bs (wEmpty 128)

private def byteArraySliceToListRev (bs : ByteArray) (off : Nat) :
    Nat → ByteList → ByteList
  | 0, acc => acc
  | rem + 1, acc =>
    let idx := off + rem
    byteArraySliceToListRev bs off rem (.cons (bs.get! idx).toNat acc)

def byteArraySliceToByteList (bs : ByteArray) (off len : Nat) : ByteList :=
  let avail :=
    if off < bs.size then
      let m := bs.size - off
      if len ≤ m then len else m
    else 0
  byteArraySliceToListRev bs off avail .nil

@[inline] private def readU32LEAt (bs : ByteArray) (off : Nat) : Nat :=
  let b0 := (bs.get! off).toUInt64
  let b1 := (bs.get! (off + 1)).toUInt64
  let b2 := (bs.get! (off + 2)).toUInt64
  let b3 := (bs.get! (off + 3)).toUInt64
  (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)).toNat

def digestWordsOfIxAddr (a : IxAddr) : DigestWords :=
  let h := a.hash
  { w0  := readU32LEAt h 0,  w1  := readU32LEAt h 4
    w2  := readU32LEAt h 8,  w3  := readU32LEAt h 12
    w4  := readU32LEAt h 16, w5  := readU32LEAt h 20
    w6  := readU32LEAt h 24, w7  := readU32LEAt h 28
    w8  := readU32LEAt h 32, w9  := readU32LEAt h 36
    w10 := readU32LEAt h 40, w11 := readU32LEAt h 44
    w12 := readU32LEAt h 48, w13 := readU32LEAt h 52
    w14 := readU32LEAt h 56, w15 := readU32LEAt h 60 }

@[inline] private def pushWordLE32 (out : ByteArray) (w : Nat) : ByteArray :=
  let u := UInt32.ofNat w
  let out := out.push (u &&& 0xFF).toUInt8
  let out := out.push ((u >>> 8) &&& 0xFF).toUInt8
  let out := out.push ((u >>> 16) &&& 0xFF).toUInt8
  out.push ((u >>> 24) &&& 0xFF).toUInt8

def ixAddrOfDigestWords (d : DigestWords) : IxAddr :=
  let b := wEmpty 64
  let b := pushWordLE32 b d.w0
  let b := pushWordLE32 b d.w1
  let b := pushWordLE32 b d.w2
  let b := pushWordLE32 b d.w3
  let b := pushWordLE32 b d.w4
  let b := pushWordLE32 b d.w5
  let b := pushWordLE32 b d.w6
  let b := pushWordLE32 b d.w7
  let b := pushWordLE32 b d.w8
  let b := pushWordLE32 b d.w9
  let b := pushWordLE32 b d.w10
  let b := pushWordLE32 b d.w11
  let b := pushWordLE32 b d.w12
  let b := pushWordLE32 b d.w13
  let b := pushWordLE32 b d.w14
  let b := pushWordLE32 b d.w15
  match IxCC.Ixon.Address.ofBytes? b with
  | some a => a
  | none => default

def b2m16HashWords (bs : ByteList) : DigestWords :=
  digestWordsOfIxAddr (b2m16Bytes (byteListToPacked bs))

end IxOS.SelfHost.LiteWire
