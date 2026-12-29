import Ix.Address
import Ix.TagRegistry
import Ix.Version
import IxDE.AgentM.Wire

/-!
# `IxDE.Wiki.Wire` — Canonical `crates/ixde-git` Binary Wire Parity Codecs (ZERO JSON)

Implements the exact canonical binary wire format shared with `crates/ixde-git/src/wire.rs`,
`crates/ixde-git/src/wiki.rs` (`E9 18`), `crates/ixde-git/src/issues.rs` (`E9 19`), and
`crates/ixde-git/src/reviews.rs` (`E9 1A`):

- 4-byte versioned header `[b0, b1, major, minor]` validated via `Ix.TagRegistry.peekHeader`
  (rejecting `0xFF.*` dev versions, test-only `F9 11`, wrong tags, truncation, trailing bytes).
- `u32` little-endian length prefixes for strings, byte arrays, and sequences (matching
  `WireWriter::write_str`, `write_bytes`, `write_slice` in `crates/ixde-git/src/wire.rs`).
- Format-tagged `GitOid` (`0x01 || 20 B` SHA-1, `0x02 || 32 B` SHA-256).
- Strict `128`-lowercase-hex (`64 B` `B2M16`) address decoding for `ixon://<128-hex>` citations.
- Production header predicates for `F9 20..22` PQ signatures, `F9 04..05` `CertiWHIR`,
  and `F9 00`/`F9 02` `CertiFRI`.

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Wiki.Wire

open IxDE.AgentM.Wire

/-! ## 1. Format-Agnostic `GitOid` (SHA-1 20 B / SHA-256 32 B) -/

inductive GitObjectFormat where
  | sha1
  | sha256
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Format-agnostic Git object identifier matching `crates/ixde-git/src/oid.rs`. -/
inductive GitOid where
  | sha1 (bytes : ByteArray)
  | sha256 (bytes : ByteArray)
  deriving Repr, Inhabited

namespace GitOid

def beq : GitOid → GitOid → Bool
  | .sha1 a, .sha1 b => a.data == b.data
  | .sha256 a, .sha256 b => a.data == b.data
  | _, _ => false

instance : BEq GitOid := ⟨GitOid.beq⟩

def zeroSha1 : GitOid := .sha1 (ByteArray.mk (Array.replicate 20 0))
def zeroSha256 : GitOid := .sha256 (ByteArray.mk (Array.replicate 32 0))

def format : GitOid → GitObjectFormat
  | .sha1 _ => .sha1
  | .sha256 _ => .sha256

def rawBytes : GitOid → ByteArray
  | .sha1 b => b
  | .sha256 b => b

def hasValidWidth : GitOid → Bool
  | .sha1 b => b.size == 20
  | .sha256 b => b.size == 32

def toHex (oid : GitOid) : String :=
  IxDE.AgentM.Wire.hexOfBytes oid.rawBytes

/-- Exact `crates/ixde-git/src/wire.rs::write_git_oid` encoding (`0x01 || 20B` or `0x02 || 32B`). -/
def encodeBytes : GitOid → List UInt8
  | .sha1 b =>
    let raw := b.data.toList
    let fixed := if raw.length == 20 then raw else (raw ++ List.replicate 20 0).take 20
    1 :: fixed
  | .sha256 b =>
    let raw := b.data.toList
    let fixed := if raw.length == 32 then raw else (raw ++ List.replicate 32 0).take 32
    2 :: fixed

/-- Exact `crates/ixde-git/src/wire.rs::read_git_oid` decoding. -/
def decodeBytes : List UInt8 → Option (GitOid × List UInt8)
  | 1 :: rest =>
    match takeBytesAux 20 rest [] with
    | some (bs, r) => some (.sha1 (ByteArray.mk bs.toArray), r)
    | none => none
  | 2 :: rest =>
    match takeBytesAux 32 rest [] with
    | some (bs, r) => some (.sha256 (ByteArray.mk bs.toArray), r)
    | none => none
  | _ => none

/-- Deterministic `GitOid.sha256` derived from the first 32 bytes of a `64 B` `B2M16` digest. -/
def sha256OfAddress (a : Address) : GitOid :=
  let bs32 := (a.hash.data.toList ++ List.replicate 32 0).take 32
  .sha256 (ByteArray.mk bs32.toArray)

theorem decodeBytes_encodeBytes {oid : GitOid} (hw : oid.hasValidWidth = true)
    (rest : List UInt8) :
    decodeBytes (oid.encodeBytes ++ rest) = some (oid, rest) := by
  cases oid with
  | sha1 b =>
    have hlen : b.data.toList.length = 20 := by
      rw [Array.length_toList]; simpa [hasValidWidth] using hw
    unfold encodeBytes decodeBytes
    simp only [hlen, beq_self_eq_true, ↓reduceIte, List.cons_append]
    have ht := takeBytesAux_exact b.data.toList rest
    rw [hlen] at ht
    rw [ht]
  | sha256 b =>
    have hlen : b.data.toList.length = 32 := by
      rw [Array.length_toList]; simpa [hasValidWidth] using hw
    unfold encodeBytes decodeBytes
    simp only [hlen, beq_self_eq_true, ↓reduceIte, List.cons_append]
    have ht := takeBytesAux_exact b.data.toList rest
    rw [hlen] at ht
    rw [ht]

end GitOid

/-! ## 2. Exact `u32` LE Length-Prefixed Codecs (`crates/ixde-git/src/wire.rs` Parity) -/

private theorem testBit_u32_byte_shift (w : UInt32) (s : UInt32) (hs : s.toNat < 32) (i : Nat) :
    ((((w >>> s).toUInt8).toUInt32 <<< s).toNat).testBit i =
      (decide (i < 32) && decide (s.toNat ≤ i) && decide (i - s.toNat < 8) &&
        w.toNat.testBit i) := by
  have hmod32 : (s.toNat % 32) = s.toNat := Nat.mod_eq_of_lt hs
  rw [UInt32.toNat_shiftLeft, hmod32, UInt8.toNat_toUInt32, UInt32.toNat_toUInt8,
      UInt32.toNat_shiftRight, hmod32]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h1 : i < 32 <;> by_cases h2 : s.toNat ≤ i <;> by_cases h3 : i - s.toNat < 8
  · have heq : s.toNat + (i - s.toNat) = i := by omega
    simp [h1, h2, h3, heq]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]

private theorem testBit_u32_byte0 (w : UInt32) (i : Nat) :
    (w.toUInt8.toUInt32.toNat).testBit i = (decide (i < 8) && w.toNat.testBit i) := by
  rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, Nat.testBit_mod_two_pow]

private theorem u32_byte_reassemble (w : UInt32) :
    (w.toUInt8.toUInt32 |||
     ((w >>> 8).toUInt8.toUInt32 <<< 8) |||
     ((w >>> 16).toUInt8.toUInt32 <<< 16) |||
     ((w >>> 24).toUInt8.toUInt32 <<< 24)) = w := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt32.toNat_or, Nat.testBit_or, testBit_u32_byte0,
    testBit_u32_byte_shift w 8 (by decide),
    testBit_u32_byte_shift w 16 (by decide),
    testBit_u32_byte_shift w 24 (by decide),
    show (8 : UInt32).toNat = 8 from rfl,
    show (16 : UInt32).toNat = 16 from rfl,
    show (24 : UInt32).toNat = 24 from rfl]
  by_cases hi : i < 32
  · have h4 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
    rcases h4 with h | h | h | h
    · simp [hi, h, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show i - 8 < 8 by omega,
        show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
        show i - 16 < 8 by omega, show ¬(24 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
        show ¬(i - 16 < 8) by omega, show i - 24 < 8 by omega]
  · have hlt : w.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le w.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hwf : w.toNat.testBit i = false := Nat.testBit_lt_two_pow hlt
    have h8 : ¬ (i < 8) := by omega
    simp [hi, h8, hwf]

def encGitU32LE (w : UInt32) : List UInt8 :=
  [ w.toUInt8,
    (w >>> 8).toUInt8,
    (w >>> 16).toUInt8,
    (w >>> 24).toUInt8 ]

def decGitU32LE : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    some (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24), rest)
  | _ => none

theorem decGitU32LE_encGitU32LE (w : UInt32) (rest : List UInt8) :
    decGitU32LE (encGitU32LE w ++ rest) = some (w, rest) := by
  simp only [encGitU32LE, List.cons_append, List.nil_append, decGitU32LE]
  rw [u32_byte_reassemble]

def encGitLen (n : Nat) : List UInt8 :=
  encGitU32LE (UInt32.ofNat n)

def decGitLen (bs : List UInt8) : Option (Nat × List UInt8) :=
  (decGitU32LE bs).map fun (w, r) => (w.toNat, r)

theorem decGitLen_encGitLen {n : Nat} (hn : n < UInt32.size) (rest : List UInt8) :
    decGitLen (encGitLen n ++ rest) = some (n, rest) := by
  simp only [decGitLen, encGitLen, decGitU32LE_encGitU32LE, Option.map_some, Option.some.injEq,
    Prod.mk.injEq, and_true]
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn]

/-- `u32_le`-length-prefixed byte slice matching `crates/ixde-git/src/wire.rs::write_bytes`. -/
def encGitBytes (bs : ByteArray) : List UInt8 :=
  let raw := bs.data.toList
  encGitLen raw.length ++ raw

/-- `u32_le`-length-prefixed byte slice decoder matching `crates/ixde-git/src/wire.rs::read_bytes`. -/
def decGitBytes (bs : List UInt8) : Option (ByteArray × List UInt8) :=
  match decGitLen bs with
  | none => none
  | some (len, r1) =>
    match takeBytesAux len r1 [] with
    | none => none
    | some (raw, r2) => some (ByteArray.mk raw.toArray, r2)

/-- `u32_le`-length-prefixed UTF-8 string matching `crates/ixde-git/src/wire.rs::write_str`. -/
def encGitStr (s : String) : List UInt8 :=
  let raw := s.toUTF8.data.toList
  encGitLen raw.length ++ raw

/-- `u32_le`-length-prefixed UTF-8 string decoder matching `crates/ixde-git/src/wire.rs::read_str`. -/
def decGitStr (bs : List UInt8) : Option (String × List UInt8) :=
  match decGitLen bs with
  | none => none
  | some (len, r1) =>
    match takeBytesAux len r1 [] with
    | none => none
    | some (raw, r2) =>
      match String.fromUTF8? (ByteArray.mk raw.toArray) with
      | some s => some (s, r2)
      | none => none

/-- `u32_le`-count-prefixed sequence matching `crates/ixde-git/src/wire.rs::write_slice`. -/
def encGitList {α : Type} (f : α → List UInt8) (xs : List α) : List UInt8 :=
  let rec go : List α → List UInt8
    | [] => []
    | x :: rest => f x ++ go rest
  encGitLen xs.length ++ go xs

/-- `u32_le`-count-prefixed sequence decoder matching `crates/ixde-git/src/wire.rs::read_vec`. -/
def decGitList {α : Type} (f : List UInt8 → Option (α × List UInt8))
    (bs : List UInt8) : Option (List α × List UInt8) :=
  match decGitLen bs with
  | none => none
  | some (count, r1) => decListN f count r1 []

/-- Canonical 4-byte `Ix.TagRegistry` versioned header matching `write_tag_header`. -/
def encGitTagHeader (tag : Ix.TagRegistry.ObjectTag)
    (ver : Ix.IxVersion := Ix.IxVersion.current) : List UInt8 :=
  (Ix.TagRegistry.encodeHeader tag ver).data.toList

/-- Validate and strip a 4-byte `Ix.TagRegistry` header fail-closed (rejecting wrong tag,
    `0xFF.*` dev version, non-current version, and test-only tags). -/
def stripGitTagHeader (expected : Ix.TagRegistry.ObjectTag) (bytes : ByteArray) :
    Except String (List UInt8) :=
  stripTagRegistryHeader expected bytes

/-! ## 3. Production Cryptographic Header Predicates (`F9 00/02/04/05/20..22`) -/

/-- Exact canonical PQ signature payload byte length (excluding the 4-byte `F9 xx 00 06` header),
    matching `Cryptix.BlackQuartz.sigBytes` (`29792` B for FIPS 205 SLH-DSA-256s) and
    `Cryptix.CertiMLDSA.Params.mlDsa87.sigSize` (`4627` B for FIPS 204 ML-DSA-87) (`P2-9`). -/
def minPqSigPayloadBytes : UInt8 → Option Nat
  | 0x20 => some 29792  -- F9 20: SLH-DSA-BLAKE2b-256s (BlackQuartz)
  | 0x21 => some 29792  -- F9 21: SLH-DSA-SHAKE-256s (FIPS 205)
  | 0x22 => some 4627   -- F9 22: ML-DSA-87 (FIPS 204)
  | _    => none

/-- Minimum total wire bytes (`4-byte header + canonical signature payload`) per PQ algorithm (`P2-9`). -/
def minPqSigWireBytes (subByte : UInt8) : Option Nat :=
  (minPqSigPayloadBytes subByte).map (· + 4)

/-- True iff `bytes` carries a production-versioned PQ signature header
    (`F9 20` `SLH-DSA-BLAKE2b-256s`, `F9 21` `SLH-DSA-SHAKE-256s`, or `F9 22` `ML-DSA-87`)
    AND satisfies the minimum canonical signature byte length (`29796` B for `F9 20`/`F9 21`,
    `4631` B for `F9 22`) (`P2-9`). Rejects 4-byte header-only payloads, `F9 11`, and `0xFF.*`. -/
def isPqSignatureHeader (bytes : ByteArray) : Bool :=
  match bytes.data.toList with
  | 0xF9 :: b1 :: maj :: min :: _ =>
    match minPqSigWireBytes b1 with
    | some minLen =>
      bytes.size ≥ minLen &&
      (Ix.IxVersion.validateProduction ⟨maj, min⟩).isOk
    | none => false
  | _ => false

/-- True iff `bytes` begins with a production-versioned `CertiWHIR` proof header
    (`F9 04 00 06` transparent or `F9 05 00 06` ZK). Matches `wire.rs::is_certiwhir_proof`. -/
def isCertiWhirHeader (bytes : ByteArray) : Bool :=
  match bytes.data.toList with
  | 0xF9 :: b1 :: maj :: min :: _ =>
    (b1 == 0x04 || b1 == 0x05) &&
    (Ix.IxVersion.validateProduction ⟨maj, min⟩).isOk
  | _ => false

/-- True iff `bytes` begins with a production-versioned `CertiFRI` proof header
    (`F9 00 00 06` or `F9 02 00 06`). -/
def isCertiFriHeader (bytes : ByteArray) : Bool :=
  match bytes.data.toList with
  | 0xF9 :: b1 :: maj :: min :: _ =>
    (b1 == 0x00 || b1 == 0x02) &&
    (Ix.IxVersion.validateProduction ⟨maj, min⟩).isOk
  | _ => false

theorem isPqSignatureHeader_rejects_legacyAkita (payload : List UInt8) :
    isPqSignatureHeader (ByteArray.mk ([0xF9, 0x11, 0x00, 0x06] ++ payload).toArray) = false := by
  rfl

theorem isPqSignatureHeader_rejects_headerOnly_slh :
    isPqSignatureHeader (ByteArray.mk #[0xF9, 0x20, 0x00, 0x06]) = false := by
  decide

theorem isPqSignatureHeader_rejects_headerOnly_mldsa :
    isPqSignatureHeader (ByteArray.mk #[0xF9, 0x22, 0x00, 0x06]) = false := by
  decide

/-! ## 4. Strict `128`-Lowercase-Hex (`64 B` `B2M16`) Decoder -/

def hexValLower? (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else none

private def parseHexPairsAux : List Char → List UInt8 → Option (List UInt8)
  | [], acc => some acc.reverse
  | c1 :: c2 :: rest, acc =>
    match hexValLower? c1, hexValLower? c2 with
    | some h1, some h2 => parseHexPairsAux rest (((h1 <<< 4) ||| h2) :: acc)
    | _, _ => none
  | [_], _ => none

/-- Decode an exact `128`-character lowercase hex string into a `64 B` `B2M16` `Address`.
    Rejects uppercase hex, non-hex chars, and any length ≠ 128 (including legacy 64-hex BLAKE3!). -/
def decodeHex128? (s : String) : Option Address :=
  let cs := s.toList
  if cs.length != 128 then none
  else
    match parseHexPairsAux cs [] with
    | some bs =>
      if bs.length == 64 then some ⟨ByteArray.mk bs.toArray⟩ else none
    | none => none

theorem decodeHex128_size {s : String} {a : Address} (h : decodeHex128? s = some a) :
    a.hash.size = 64 := by
  unfold decodeHex128? at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i bs _
      split at h
      · rename_i hlen
        cases h
        simpa [ByteArray.size] using (beq_iff_eq.mp hlen)
      · cases h
    · cases h

theorem decodeHex128_rejects_short {s : String} (hne : s.toList.length ≠ 128) :
    decodeHex128? s = none := by
  unfold decodeHex128?
  have hne' : (s.toList.length != 128) = true := by
    simp [bne_iff_ne, hne]
  simp [hne']

/-! ## 5. Wiki Identifier Validators (`crates/ixde-git/src/wiki.rs` Parity) -/

private def isAsciiLowerOrDigit (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9')

private def isValidIdentChar (c : Char) : Bool :=
  isAsciiLowerOrDigit c || c == '.' || c == '_' || c == '-'

private def containsDotDot (s : String) : Bool :=
  (s.splitOn "..").length > 1

/-- Validate a wiki `page_id` matching `crates/ixde-git/src/wiki.rs::validate_page_id`:
    `[a-z0-9][a-z0-9._-]*`, cannot equal `"head"`, cannot end with `".lock"`, no `".."`. -/
def validatePageId (pageId : String) : Except String Unit :=
  match pageId.toList with
  | [] => .error "wiki page_id cannot be empty"
  | c0 :: rest =>
    if !isAsciiLowerOrDigit c0 then
      .error s!"wiki page_id '{pageId}' must start with [a-z0-9]"
    else if !rest.all isValidIdentChar then
      .error s!"wiki page_id '{pageId}' must match [a-z0-9][a-z0-9._-]*"
    else if pageId == "head" || pageId.endsWith ".lock" || containsDotDot pageId then
      .error s!"wiki page_id '{pageId}' is reserved or unsafe"
    else
      .ok ()

/-- Validate a relative wiki `slug` matching `crates/ixde-git/src/wiki.rs::validate_wiki_slug`:
    non-empty relative path with segments in `[a-z0-9._-]+`, rejecting `.`, `..`, leading/trailing `/`. -/
def validateWikiSlug (slug : String) : Except String Unit :=
  if slug.isEmpty || slug.startsWith "/" || slug.endsWith "/" then
    .error s!"wiki slug '{slug}' must be a non-empty relative path"
  else
    let segs := slug.splitOn "/"
    if segs.all fun seg =>
      !seg.isEmpty && seg != "." && seg != ".." && seg.toList.all isValidIdentChar
    then .ok ()
    else .error s!"wiki slug '{slug}' contains an invalid segment"

/-! ## 6. Canonical Byte-Lexical Address Sorting & Deduplication -/

/-- Byte-lexical `<` comparison on `64 B` `B2M16` addresses. -/
def addrLt (a b : Address) : Bool :=
  a.cmpBytes b == .lt

def insertUniqueSortedAddr (a : Address) : List Address → List Address
  | [] => [a]
  | x :: rest =>
    if a == x then x :: rest
    else if addrLt a x then a :: x :: rest
    else x :: insertUniqueSortedAddr a rest

def sortDedupAddrs (xs : List Address) : List Address :=
  xs.foldl (fun acc a => insertUniqueSortedAddr a acc) []

def insertUniqueSortedStr (s : String) : List String → List String
  | [] => [s]
  | x :: rest =>
    if s == x then x :: rest
    else if s < x then s :: x :: rest
    else x :: insertUniqueSortedStr s rest

def sortDedupStrs (xs : List String) : List String :=
  xs.foldl (fun acc s => insertUniqueSortedStr s acc) []

end IxDE.Wiki.Wire
