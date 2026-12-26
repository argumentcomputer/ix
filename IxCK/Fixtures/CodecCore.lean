import IxCK.Ixon.Canonical
import IxCK.Ixon.WireCheck
import IxCK.Ixon.Bounded.Size
import IxCK.Fixtures.IxonFixtures
import IxCK.Fixtures.Check

/-! Executable definitions and compiled runtime checks for the production Ixon
codec (`IxCK.Fixtures.Codec` adds the proof-bearing `example`s over
`IxCK.Ixon.Verify` so `ixck-fixture-tests` does not compile or link proof-only
modules). -/

open Tests.Ix.Kernel.IxonFixtures

namespace Tests.Ix.Kernel.Codec

def exactConstant (value : Ixon.Constant) : Bool :=
  match Ixon.deConstantExact (Ixon.serConstant value) with
  | .ok decoded => decoded == value
  | .error _ => false

def exactExpr (value : Ixon.Expr) : Bool :=
  match Ixon.deExpr (Ixon.serExpr value) with
  | .ok decoded => decoded == value
  | .error _ => false

def exactUniv (value : Ixon.Univ) : Bool :=
  match Ixon.deUniv (Ixon.serUniv value) with
  | .ok decoded => decoded == value
  | .error _ => false

def exactBoundedConstant (value : Ixon.Constant) : Bool :=
  let bytes := Ixon.serConstant value
  let nodes := Ixon.Bounded.univNodes value.univs
  match Ixon.Bounded.deConstant bytes.size nodes bytes with
  | .ok decoded => decoded == value
  | .error _ => false

def exactCanonicalConstant (value : Ixon.Constant) : Bool :=
  let bytes := Ixon.serConstant value
  match Ixon.Canonical.deConstant bytes.size (Ixon.Bounded.univNodes value.univs) bytes with
  | .ok decoded => decoded == value
  | .error _ => false

/-- The variants every canonical reader reads: all but the axiom with `2^64 - 1`
universe parameters, a level count the wire carries and no reader admits
(`Ixon.maxLevelCount`). -/
def canonicalVariants : List (Address × Ixon.Constant) :=
  variants.filter fun (_, value) => value.info.maxLvls < Ixon.maxLevelCount

def sharedUniverseBudget : Ixon.Constant :=
  ⟨.muts #[], #[], #[], #[.addSucc 15 .zero, .addSucc 15 .zero], #[]⟩

/-- An empty block with empty sharing and reference tables, a universe table of
`count` entries spelled by `payload`, and the empty binder-data section. -/
def recordUnivsPayload (count : UInt64) (payload : ByteArray) : ByteArray :=
  Ixon.runPut do
    Ixon.putConstantInfo (.muts #[])
    Ixon.putTagN 0 0 0
    Ixon.putTagN 0 0 0
    Ixon.putTagN 0 0 count
    Ixon.putBytes payload
    Ixon.putBinders #[]

/-- An empty block whose sharing count is the raw bytes `count`, followed by
empty reference and universe tables. -/
def recordSharingCount (count : List UInt8) : ByteArray := Ixon.runPut do
  Ixon.putConstantInfo (.muts #[])
  Ixon.putBytes ⟨count.toArray⟩
  Ixon.putTagN 0 0 0
  Ixon.putTagN 0 0 0

/-- The sharing count is `0xC4`: code 4 of an `f = 0` TagN header, which no
rung uses. -/
def invalidSharingCount : ByteArray := recordSharingCount [0xC4]

def nonBooleanAxiom : ByteArray := Ixon.runPut do
  Ixon.putTagN 4 Ixon.Constant.FLAG Ixon.ConstantInfo.CONST_AXIO
  Ixon.putU8 2
  Ixon.putTagN 0 0 0
  Ixon.putExpr (.sort 0)
  Ixon.putTagN 0 0 0
  Ixon.putTagN 0 0 0
  Ixon.putTagN 0 0 0

-- Production decoding accepts these alternate universe spellings. Canonical
-- decoding rejects nonmaximal successor chains and ignored universe tag sizes
-- rather than normalizing their bytes.
def alternateSpellings : List ByteArray := [
  recordUnivsPayload 1 ⟨#[1, 1, 0]⟩,
  recordUnivsPayload 1 ⟨#[0x41, 0, 0]⟩]

/-! ### TagN integers

Ixon v4 writes every integer as TagN (`Ixon.putTagN f flag value`, `f ∈ {0,
2, 4}`): six rungs of 1, 2, 3, 4, 5 and 9 bytes, each starting where the
previous one ends, so every value has exactly one encoding and there is no
nonminimal spelling to reject. The reader rejects exactly an invalid code
(`f = 0, 2`), a 9-byte value reaching `2^64`, and truncation. The vectors are
sharing's `Tests.Ixon.tagNUnits` (`Tests/Ix/Ixon.lean`) and the rejection
vectors of `Tests/Ix/IxVM/TagN.lean`, which holds the IxVM program's codec to them. -/

/-- `(f, flag, value, bytes)`: the encodings of `Tests.Ixon.tagNUnits`, the
first and last value of every rung, and `2^64 - 1` for each `f`. -/
def tagNVectors : List (Nat × UInt8 × UInt64 × List UInt8) := [
  (4, 0xA, 7, [0xA7]),
  (4, 0xA, 8, [0xA8, 0x00]),
  (4, 0x1, 1031, [0x1B, 0xFF]),
  (4, 0, 1032, [0x0C, 0x00, 0x00]),
  (4, 0, 66567, [0x0C, 0xFF, 0xFF]),
  (4, 0, 66568, [0x0D, 0, 0, 0]),
  (4, 0, 16843783, [0x0D, 0xFF, 0xFF, 0xFF]),
  (4, 0, 16843784, [0x0E, 0, 0, 0, 0]),
  (4, 0, 4311811079, [0x0E, 0xFF, 0xFF, 0xFF, 0xFF]),
  (4, 0, 4311811080, [0x0F, 0, 0, 0, 0, 0, 0, 0, 0]),
  (4, 0, 18446744073709551615, [0x0F, 0xF7, 0xFB, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF]),
  (0, 0, 127, [0x7F]),
  (0, 0, 128, [0x80, 0x00]),
  (0, 0, 16512, [0xC0, 0x00, 0x00]),
  (0, 0, 82047, [0xC0, 0xFF, 0xFF]),
  (0, 0, 82048, [0xC1, 0, 0, 0]),
  (0, 0, 16859263, [0xC1, 0xFF, 0xFF, 0xFF]),
  (0, 0, 16859264, [0xC2, 0, 0, 0, 0]),
  (0, 0, 4311826560, [0xC3, 0, 0, 0, 0, 0, 0, 0, 0]),
  (0, 0, 18446744073709551615, [0xC3, 0x7F, 0xBF, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF]),
  (2, 3, 32, [0xE0, 0x00]),
  (2, 3, 4128, [0xF0, 0x00, 0x00]),
  (2, 3, 69663, [0xF0, 0xFF, 0xFF]),
  (2, 3, 69664, [0xF1, 0, 0, 0]),
  (2, 3, 16846879, [0xF1, 0xFF, 0xFF, 0xFF]),
  (2, 3, 16846880, [0xF2, 0, 0, 0, 0]),
  (2, 3, 4311814176, [0xF3, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2, 0, 18446744073709551615, [0x33, 0xDF, 0xEF, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF])]

/-- `(f, bytes, reason, stop)`: every rejection vector of `tagNUnits`, with the
reader's reason and the cursor it stops at. Invalid codes stop right after
the header byte, overflow after the 8-byte payload, truncation at the end of
the input. -/
def tagNRejected : List (Nat × List UInt8 × String × Nat) := [
  (2, [0x34], "invalid TagN code 4", 1),
  (2, [0x3F], "invalid TagN code 15", 1),
  (0, [0xC4], "invalid TagN code 4", 1),
  (0, [0xFF], "invalid TagN code 63", 1),
  (0, [0xC4, 0x00, 0x00], "invalid TagN code 4", 1),
  (2, [0x34, 0x00, 0x00], "invalid TagN code 4", 1),
  (0, [0xC4, 0, 0, 0, 0, 0, 0, 0, 0], "invalid TagN code 4", 1),
  (4, [0x0F, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF], "TagN value exceeds UInt64", 9),
  (0, [0xC3, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF], "TagN value exceeds UInt64", 9),
  -- The smallest overflowing 9-byte payloads, one past `2^64 - 1` above.
  (0, [0xC3, 0x80, 0xBF, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF], "TagN value exceeds UInt64", 9),
  (2, [0x33, 0xE0, 0xEF, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF], "TagN value exceeds UInt64", 9),
  (4, [0x0F, 0xF8, 0xFB, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF], "TagN value exceeds UInt64", 9),
  (4, [0x08], "EOF", 1),
  (4, [0x0D, 0x00, 0x00], "EOF", 3),
  (4, [0x0E, 0x00, 0x00, 0x00], "EOF", 4),
  (4, [0x0F, 0x00, 0x00, 0x00], "EOF", 4)]

-- Ixon v4's production decoder rejects an invalid TagN code, a TagN value
-- reaching 2^64, truncation and non-Boolean flags; the bounded and canonical
-- decoders report its reason. The integers are a record's sharing count
-- (`f = 0`) and a universe term (`f = 2`).
def decoderRejectedSpellings : List (ByteArray × String) := [
  (invalidSharingCount, "invalid TagN code 4"),
  (recordSharingCount [0xC4, 0x00, 0x00], "invalid TagN code 4"),
  (recordUnivsPayload 1 ⟨#[0x34]⟩, "invalid TagN code 4"),
  (recordUnivsPayload 1 ⟨#[0x3F]⟩, "invalid TagN code 15"),
  (recordSharingCount [0xC3, 0x80, 0xBF, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF], "TagN value exceeds UInt64"),
  (recordUnivsPayload 1 ⟨#[0x33, 0xE0, 0xEF, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF]⟩,
    "TagN value exceeds UInt64"),
  (recordSharingCount [0xC3, 0x00, 0x00, 0x00], "EOF"),
  (nonBooleanAxiom, "expected Bool (0 or 1), got 2")]

/-- Byte and word boundaries, and every TagN rung boundary (the last value of
a rung, the first of the next, and one past it) for `f = 0, 2, 4`. -/
def wordBoundaries : List UInt64 :=
  [0, 1, 7, 8, 31, 32, 127, 128, 255, 256, 65535, 65536, 18446744073709551615] ++
    [0, 2, 4].flatMap fun f =>
      [Ixon.tagNEnd1 f, Ixon.tagNEnd2 f, Ixon.tagNEnd3 f, Ixon.tagNEnd4 f, Ixon.tagNEnd5 f].flatMap
        fun e => [(e - 1).toUInt64, e.toUInt64, (e + 1).toUInt64]

def boundedUniverses : List Ixon.Univ :=
  [.zero, .var 18446744073709551615, .max .zero (.var 0),
    .imax (.succ .zero) (.max (.var 1) (.succ (.var 2))),
    .max (.addSucc 31 .zero) (.addSucc 31 .zero)] ++
    [0, 1, 31, 32, 255, 256].map fun n =>
      .addSucc n (.max (.var 18446744073709551615) (.imax .zero (.var 1)))

-- Ten bytes can request UInt64.max successor nodes (`addSucc` with count
-- `2^64 - 1`: the 9-byte TagN of `f = 2`, flag 0, then the base `zero`).
-- Rejection must happen before successor construction, even when the encoded
-- base is present.
def successorBomb : ByteArray :=
  ⟨#[0x33, 0xDF, 0xEF, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF, 0]⟩

/-- Every mode of each kind: the codes below 256 that decode, which are
exactly the legal sets (7 binder, 28 binder-node, 8 let, 2 field, 6
assertion modes), each read back from its own code. -/
def allModes : List Ixon.AllMode :=
  (List.range 256).filterMap fun c => Ixon.AllMode.ofCode? c.toUInt8
def letModes : List Ixon.LetMode :=
  (List.range 256).filterMap fun c => Ixon.LetMode.ofCode? c.toUInt8
def assertModes : List Ixon.DefAsserts :=
  (List.range 256).filterMap fun c => Ixon.DefAsserts.ofCode? c.toUInt8

-- Resource bounds apply to the bytes actually consumed, excluding an
-- untouched prefix and suffix. Every fixture must successfully read its
-- expected value; an error cannot vacuously satisfy these controls.
def resourceRead [BEq α] (reader : Ixon.GetM α) (units : α → Nat)
    (payload : ByteArray) (expected : α) : Bool :=
  let bytes := (⟨#[0xff, 0xee]⟩ : ByteArray) ++ payload ++ ⟨#[0xdd]⟩
  match reader { bytes, idx := 2 } with
  | .error _ _ => false
  | .ok value finish =>
    value == expected && finish.bytes == bytes && finish.idx == 2 + payload.size &&
      units value ≤ 2 * (finish.idx - 2)

def resourceExpr (value : Ixon.Expr) : Bool :=
  resourceRead Ixon.getExpr (fun expr => expr.resourceSize + 1) (Ixon.serExpr value) value

def resourceConstant (value : Ixon.Constant) : Bool :=
  let bytes := Ixon.serConstant value
  let nodes := Ixon.Bounded.univNodes value.univs
  resourceRead Ixon.getConstant Ixon.Constant.resourceSize bytes value &&
    match Ixon.Bounded.deConstant bytes.size nodes bytes with
    | .error _ => false
    | .ok decoded => decoded.resourceSize + Ixon.Bounded.univNodes decoded.univs ≤ 2 * bytes.size + nodes

-- Compressed application spines can contain more constructors than bytes;
-- a one-unit-per-byte claim would be false even on canonical input.
def compressedApp : Ixon.Expr :=
  (List.range 128).foldl (fun e _ => .app e (.var 0)) (.var 0)

def failsAt (reader : Ixon.GetM α) (bytes : ByteArray) (start finish : Nat) : Bool :=
  match reader { bytes, idx := start } with
  | .error _ state => state.bytes == bytes && state.idx == finish
  | .ok _ _ => false

end Tests.Ix.Kernel.Codec

/-- Independently specified Ixon expression bytes, every vector of
`Tests/Fixtures/ixon/expressions.txt`: binder telescopes (domains only),
let headers at every let mode (`nonDep + 2 ·` the mode's code), and the
multi-byte TagN cases (the first and last value of every rung of `f = 4` and
`f = 0`, a count of 8 and a rung-3 `Share`), checked for the codec's exact
round trip. -/
def upstreamExpressions : List (String × List UInt8) := [
  ("app", [0x73, 0x13, 0x12, 0x11, 0x10]),
  ("lam", [0x83, 0x00, 0x00, 0x00, 0x10]),
  ("all", [0x92, 0x00, 0x00, 0x10]),
  ("ordinary_let", [0xa1, 0x00, 0x61, 0x10]),
  ("unique_let", [0xa4, 0x00, 0x11, 0x10]),
  ("unique_borrowed_let_nondep", [0xa7, 0x00, 0x11, 0x10]),
  ("once_let_nondep", [0xa8, 0x01, 0x00, 0x11, 0x10]),
  ("erased_let", [0xa8, 0x04, 0x00, 0x11, 0x10]),
  ("borrow", [0xa8, 0x06, 0x00, 0x41, 0x02, 0x11, 0x10]),
  ("borrow_nondep", [0xa8, 0x07, 0x00, 0x11, 0x10]),
  ("reference", [0x20, 0x00]),
  ("recursion", [0x32, 0x02, 0x00, 0x01]),
  ("tagn4_rung1_last", [0x17]),
  ("tagn4_rung2_first", [0x18, 0x00]),
  ("tagn4_rung2_last", [0x1b, 0xff]),
  ("tagn4_rung3_first", [0x1c, 0x00, 0x00]),
  ("tagn4_rung3_last", [0x1c, 0xff, 0xff]),
  ("tagn4_rung4_first", [0x1d, 0x00, 0x00, 0x00]),
  ("tagn4_rung4_last", [0x1d, 0xff, 0xff, 0xff]),
  ("tagn4_rung5_first", [0x1e, 0x00, 0x00, 0x00, 0x00]),
  ("tagn4_rung5_last", [0x1e, 0xff, 0xff, 0xff, 0xff]),
  ("tagn4_rung6_first", [0x1f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]),
  ("tagn4_rung6_last", [0x1f, 0xf7, 0xfb, 0xfe, 0xfe, 0xfe, 0xff, 0xff, 0xff]),
  ("tagn0_rung1_last", [0x20, 0x7f]),
  ("tagn0_rung2_first", [0x20, 0x80, 0x00]),
  ("tagn0_rung2_last", [0x20, 0xbf, 0xff]),
  ("tagn0_rung3_first", [0x20, 0xc0, 0x00, 0x00]),
  ("tagn0_rung3_last", [0x20, 0xc0, 0xff, 0xff]),
  ("tagn0_rung4_first", [0x20, 0xc1, 0x00, 0x00, 0x00]),
  ("tagn0_rung4_last", [0x20, 0xc1, 0xff, 0xff, 0xff]),
  ("tagn0_rung5_first", [0x20, 0xc2, 0x00, 0x00, 0x00, 0x00]),
  ("tagn0_rung5_last", [0x20, 0xc2, 0xff, 0xff, 0xff, 0xff]),
  ("tagn0_rung6_first", [0x20, 0xc3, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]),
  ("tagn0_rung6_last", [0x20, 0xc3, 0x7f, 0xbf, 0xfe, 0xfe, 0xfe, 0xff, 0xff, 0xff]),
  ("app_telescope_8", [0x78, 0x00, 0x18, 0x00, 0x17, 0x16, 0x15, 0x14, 0x13, 0x12, 0x11, 0x10]),
  ("ref_univs_8", [0x28, 0x00, 0x00, 0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07]),
  ("share_rung3", [0xbc, 0x00, 0x00])]

/-- The values the fixture's rung vectors encode, from its rung table:
`tagn4_rungK_{first,last}` is `var` of the first and last value of rung `K`
of `f = 4`, `tagn0_rungK_{first,last}` a `ref` whose index is that value for
`f = 0`; its count, universe and share vectors; and its binder and let vectors. -/
def rungValue (f : Nat) (first : Bool) (rung : Nat) : UInt64 :=
  let ends := [0, Ixon.tagNEnd1 f, Ixon.tagNEnd2 f, Ixon.tagNEnd3 f, Ixon.tagNEnd4 f,
    Ixon.tagNEnd5 f, 2 ^ 64]
  (if first then ends[rung - 1]! else ends[rung]! - 1).toUInt64

def upstreamValues : List (String × Ixon.Expr) :=
  ("tagn4_rung1_last", .var (rungValue 4 false 1)) ::
  ("tagn0_rung1_last", .ref (rungValue 0 false 1) #[]) ::
  ([2, 3, 4, 5, 6].flatMap fun rung =>
    [(s!"tagn4_rung{rung}_first", .var (rungValue 4 true rung)),
     (s!"tagn4_rung{rung}_last", .var (rungValue 4 false rung)),
     (s!"tagn0_rung{rung}_first", .ref (rungValue 0 true rung) #[]),
     (s!"tagn0_rung{rung}_last", .ref (rungValue 0 false rung) #[])]) ++
  [("app_telescope_8", (List.range 8).foldl (fun e i => .app e (.var (7 - i).toUInt64)) (.var 8)),
   ("ref_univs_8", .ref 0 #[0, 1, 2, 3, 4, 5, 6, 7]),
   ("share_rung3", .share 1032),
   ("lam", .lam (.sort 0) (.lam (.sort 0) (.lam (.sort 0) (.var 0)))),
   ("all", .all (.sort 0) (.all (.sort 0) (.var 0))),
   ("ordinary_let", .letE true (.value .many) (.sort 0) (.nat 1) (.var 0)),
   ("unique_let", .letE false (.value .unique) (.sort 0) (.var 1) (.var 0)),
   ("unique_borrowed_let_nondep", .letE true (.value .uniqueBorrowed) (.sort 0) (.var 1) (.var 0)),
   ("once_let_nondep", .letE true (.value .once) (.sort 0) (.var 1) (.var 0)),
   ("erased_let", .letE false (.value .erased) (.sort 0) (.var 1) (.var 0)),
   ("borrow", .letE false .borrow (.sort 0) (.prj 2 1 (.var 1)) (.var 0)),
   ("borrow_nondep", .letE true .borrow (.sort 0) (.var 1) (.var 0))]

-- Ixon v4 does not check on read that a record's sharing table is the
-- canonical one (`canonicalSharingTiered` of its roots): canonical decoding
-- accepts any backward table, here a slot referenced exactly once (the
-- certified entry's verdict is in `Tests.Ix.Kernel.ByteAdmission`).
def singleUseSharing : Ixon.Constant :=
  { identity with
    sharing := #[.var 0]
    info := .defn ⟨.defn, .safe, {}, 1, idType, .leanLam (.sort 0) (.leanLam (.var 0) (.share 0))⟩ }

namespace Tests.Ix.Kernel.Codec

/-! ## Runtime checks -/

set_option compiler.extract_closed false in
def runChecks : IO (Nat × Nat) := do
  let r ← Tests.Ix.Kernel.Fixtures.Runner.new "Codec"
  -- Round trips: exact, bounded, canonical
  r.check "exactConstant_variants" (variants.all fun (_, value) => exactConstant value)
  r.check "exactConstant_falseStore" (falseStore.all fun (_, value) => exactConstant value)
  r.check "exactConstant_separatedFalse" (separatedFalse.all fun (_, value) => exactConstant value)
  r.check "exactConstant_sharedIdentity" (exactConstant sharedIdentity)
  r.check "exactConstant_empty_muts" (exactConstant ⟨.muts #[], #[], #[], #[], #[]⟩)
  r.check "exactBoundedConstant_variants" (variants.all fun (_, value) => exactBoundedConstant value)
  r.check "exactBoundedConstant_falseStore" (falseStore.all fun (_, value) => exactBoundedConstant value)
  r.check "exactBoundedConstant_separatedFalse" (separatedFalse.all fun (_, value) => exactBoundedConstant value)
  r.check "exactBoundedConstant_sharedIdentity" (exactBoundedConstant sharedIdentity)
  r.check "exactBoundedConstant_empty_muts" (exactBoundedConstant ⟨.muts #[], #[], #[], #[], #[]⟩)
  r.check "exactBoundedConstant_4096_univs" (exactBoundedConstant ⟨.muts #[], #[], #[], Array.replicate 4096 .zero, #[]⟩)
  r.check "exactCanonicalConstant_canonicalVariants"
    (canonicalVariants.all fun (_, value) => exactCanonicalConstant value)
  -- the codec reads the axiom with `2^64 - 1` universe parameters (above); the canonical
  -- decoder refuses it, and only it
  r.check "canonical_refuses_only_addr17"
    ((variants.filter fun (_, value) => !exactCanonicalConstant value).map (·.1) == [address 17])
  r.check "exactCanonicalConstant_falseStore" (falseStore.all fun (_, value) => exactCanonicalConstant value)
  r.check "exactCanonicalConstant_separatedFalse" (separatedFalse.all fun (_, value) => exactCanonicalConstant value)
  r.check "exactCanonicalConstant_sharedIdentity" (exactCanonicalConstant sharedIdentity)
  r.check "exactCanonicalConstant_empty_muts" (exactCanonicalConstant ⟨.muts #[], #[], #[], #[], #[]⟩)
  -- Malformed address widths are outside the wire domain regardless of typing.
  r.check "invalid_ref_address_width" (!Ixon.WireCheck.validConstant ⟨.muts #[], #[], #[⟨⟨#[0]⟩⟩], #[], #[]⟩)
  r.check "invalid_iPrj_address_width" (!Ixon.WireCheck.validConstant ⟨.iPrj ⟨0, ⟨⟨#[0]⟩⟩⟩, #[], #[], #[], #[]⟩)
  r.check "validExpr_deep_app_4096" <|
    Ixon.WireCheck.validExpr
      ((List.range 4096).foldl (fun e i => .app e (.var i.toUInt64)) (.var 0))
  r.check "exactBoundedConstant_sharedUniverseBudget" (exactBoundedConstant sharedUniverseBudget)
  -- Each entry fits 16 nodes, but the table requires 32. Resetting the budget
  -- at each entry would incorrectly accept either of these insufficient limits.
  r.check "sharedUniverseBudget_rejects_16_31" <|
    [16, 31].all fun budget =>
      !(Ixon.Bounded.deConstant 256 budget (Ixon.serConstant sharedUniverseBudget)).isOk
  r.check "sharedUniverseBudget_accepts_32" <|
    match Ixon.Bounded.deConstant 256 32 (Ixon.serConstant sharedUniverseBudget) with
    | .ok value => value == sharedUniverseBudget
    | .error _ => false
  -- TagN vectors and rejections
  r.check "tagNVectors_roundtrip" <|
    tagNVectors.all fun (f, flag, value, bytes) =>
      Ixon.runPut (Ixon.putTagN f flag value) == ⟨bytes.toArray⟩ &&
        match Ixon.runGetExact (Ixon.getTagN f) ⟨bytes.toArray⟩ with
        | .ok tag => tag == ⟨flag, value⟩
        | .error _ => false
  r.check "tagNRejected" <|
    tagNRejected.all fun (f, bytes, reason, stop) =>
      match Ixon.getTagN f { bytes := ⟨bytes.toArray⟩ } with
      | .error e state => e == reason && state.idx == stop
      | .ok _ _ => false
  r.check "tagN_trailing_byte" <|
    match Ixon.runGetExact (Ixon.getTagN 4) ⟨#[0x07, 0x00]⟩ with
    | .error e => e == "trailing bytes: consumed 1 of 2"
    | .ok _ => false
  r.check "decoderRejectedSpellings" <|
    decoderRejectedSpellings.all fun (bytes, reason) =>
      (match Ixon.deConstantExact bytes with | .error e => e == reason | .ok _ => false) &&
      (match Ixon.Bounded.deConstant 256 64 bytes with | .error e => e == reason | .ok _ => false) &&
      (match Ixon.Canonical.deConstant 256 64 bytes with | .error e => e == reason | .ok _ => false)
  r.check "tagN0_0x80_0x00" <|
    match Ixon.runGetExact (Ixon.getTagN 0) ⟨#[0x80, 0x00]⟩ with
    | .ok tag => tag == ⟨0, 128⟩
    | .error _ => false
  r.check "univ_var32_0xE0_0x00" <|
    [Ixon.deConstantExact, Ixon.Bounded.deConstant 256 64, Ixon.Canonical.deConstant 256 64].all
      fun decode => match decode (recordUnivsPayload 1 ⟨#[0xE0, 0x00]⟩) with
        | .ok value => value == ⟨.muts #[], #[], #[], #[.var 32], #[]⟩
        | .error _ => false
  r.check "alternateSpellings_bounded_ok_canonical_rejects" <|
    alternateSpellings.all fun bytes =>
      (Ixon.Bounded.deConstant 256 64 bytes).isOk &&
        match Ixon.Canonical.deConstant 256 64 bytes with
        | .ok _ => false
        | .error reason => reason == "getConstantCanonical: noncanonical wire encoding"
  -- Claimed lengths are consumed as streaming loops, not preallocations.
  r.check "streaming_univ_count_max" <|
    !(Ixon.Bounded.deConstant 256 64 (recordUnivsPayload 18446744073709551615 ⟨#[]⟩)).isOk
  r.check "streaming_sharing_count_max" <|
    !(Ixon.Bounded.deConstant 256 64 (Ixon.runPut do
      Ixon.putConstantInfo (.muts #[])
      Ixon.putTagN 0 0 18446744073709551615)).isOk
  r.check "streaming_refs_count_max" <|
    !(Ixon.Bounded.deConstant 256 64 (Ixon.runPut do
      Ixon.putConstantInfo (.muts #[])
      Ixon.putTagN 0 0 0
      Ixon.putTagN 0 0 18446744073709551615)).isOk
  r.check "wordBoundaries_exprs" <|
    wordBoundaries.all fun n =>
      [Ixon.Expr.var n, .sort n, .str n, .nat n, .share n,
        .ref n #[n], .recur n #[n], .prj n n (.var 0)].all exactExpr
  r.check "wordBoundaries_univ_var" (wordBoundaries.all fun n => exactUniv (.var n))
  r.check "addSucc_boundaries" <|
    [0, 1, 31, 32, 255, 256].all fun n =>
      exactUniv (.addSucc n (.max (.var 18446744073709551615) (.imax .zero (.var 1))))
  r.check "boundedUniverses_exact_surplus_under" <|
    boundedUniverses.all fun value =>
      let bytes := Ixon.serUniv value
      [0, 1, 16].all (fun surplus =>
        match Ixon.Bounded.deUniv (bytes.size + surplus) (value.nodeCount + surplus) bytes with
        | .ok decoded => decoded == value
        | .error _ => false) &&
      !(Ixon.Bounded.deUniv (bytes.size - 1) value.nodeCount bytes).isOk &&
      !(Ixon.Bounded.deUniv bytes.size (value.nodeCount - 1) bytes).isOk
  r.check "successorBomb_bounded_1" <|
    match Ixon.Bounded.deConstant 256 64 (recordUnivsPayload 1 successorBomb) with
    | .error reason => reason == "getUnivBounded: expanded-node budget exhausted"
    | .ok _ => false
  r.check "successorBomb_bounded_2" <|
    match Ixon.Bounded.deConstant 256 64
        (recordUnivsPayload 2 (Ixon.serUniv .zero ++ successorBomb)) with
    | .error reason => reason == "getUnivBounded: expanded-node budget exhausted"
    | .ok _ => false
  r.check "successorBomb_canonical_rejects" <|
    !(Ixon.Canonical.deConstant 256 64 (recordUnivsPayload 1 successorBomb)).isOk
  r.check "successorBomb_deUniv" <|
    match Ixon.Bounded.deUniv successorBomb.size 64 successorBomb with
    | .error reason => reason == "getUnivBounded: expanded-node budget exhausted"
    | .ok _ => false
  r.check "successorBomb_getUniv_cursor9" <|
    match Ixon.Bounded.getUniv 64 { bytes := successorBomb } with
    | .error reason state =>
      reason == "getUnivBounded: expanded-node budget exhausted" && state.idx == 9
    | .ok _ _ => false
  r.check "getUnivFuel_1_rejects_succ" <|
    !(Ixon.runGet (Ixon.Bounded.getUnivFuel 1 64) (Ixon.serUniv (.succ .zero))).isOk
  r.check "boundedUniverses_suffix_and_truncations" <|
    boundedUniverses.all fun value =>
      let bytes := Ixon.serUniv value
      !(Ixon.Bounded.deUniv (bytes.size + 1) value.nodeCount (bytes ++ ⟨#[0]⟩)).isOk &&
        (List.range bytes.size).all (fun n =>
          !(Ixon.Bounded.deUniv bytes.size value.nodeCount (bytes.extract 0 n)).isOk)
  -- Modes
  r.check "binderMode_count_7" <|
    ((List.range 256).filterMap fun c => Ixon.BinderMode.ofCode? c.toUInt8).length == 7
  r.check "allModes_letModes_assertModes_counts" <|
    allModes.length == 28 && letModes.length == 8 && assertModes.length == 6
  r.check "fieldMode_count_2" <|
    ((List.range 256).filterMap fun c => Ixon.FieldMode.ofCode? c.toUInt8).length == 2
  r.check "allModes_roundtrip" (allModes.all fun m => Ixon.AllMode.ofCode? m.toCode == some m)
  r.check "letModes_header_roundtrip" <|
    letModes.all fun m => [false, true].all fun nonDep =>
      Ixon.LetMode.header nonDep m < 16 && Ixon.LetMode.ofHeader? (Ixon.LetMode.header nonDep m) == some (nonDep, m)
  r.check "letModes_header_domain" <|
    (List.range 64).all fun h =>
      (Ixon.LetMode.ofHeader? h.toUInt64).isSome == decide (h < 16)
  -- Every let mode and dependency flag in a let header; binders carry no mode.
  r.check "exactExpr_all_letModes" <|
    letModes.all fun m => [false, true].all fun nonDep =>
      exactExpr (.all (.sort 0) (.lam (.var 0) (.letE nonDep m (.var 1) (.var 0) (.var 0))))
  r.check "exactExpr_let_app" <|
    exactExpr (.letE false (.value .many) (.sort 0) (.app (.var 0) (.var 1)) (.var 2))
  r.check "exactExpr_app_spines" <|
    [1, 7, 8, 31, 32, 128].all fun n =>
      exactExpr ((List.range n).foldl (fun e i => .app e (.var i.toUInt64)) (.ref 0 #[]))
  -- Exact framing rejects suffixes even though the legacy prefix API succeeds.
  r.check "legacy_deConstant_allows_suffix" <|
    match Ixon.deConstant (Ixon.serConstant identity ++ ⟨#[255]⟩) with
    | .ok value => value == identity
    | _ => false
  r.check "deConstantExact_rejects_suffix" (!(Ixon.deConstantExact (Ixon.serConstant identity ++ ⟨#[255]⟩)).isOk)
  r.check "deConstantExact_rejects_concat"
    (!(Ixon.deConstantExact (Ixon.serConstant identity ++ Ixon.serConstant identity)).isOk)
  r.check "deExpr_rejects_suffix" (!(Ixon.deExpr (Ixon.serExpr (.var 0) ++ ⟨#[0]⟩)).isOk)
  r.check "deUniv_rejects_suffix" (!(Ixon.deUniv (Ixon.serUniv .zero ++ ⟨#[0]⟩)).isOk)
  r.check "deConstantExact_rejects_empty" (!(Ixon.deConstantExact ⟨#[]⟩).isOk)
  r.check "deConstantExact_rejects_0xff" (!(Ixon.deConstantExact ⟨#[255]⟩).isOk)
  r.check "deExpr_rejects_0x80_0xff" (!(Ixon.deExpr ⟨#[0x80, 0xff]⟩).isOk)
  r.check "getTagN_prefix_rejects_0xC4"
    (!(Ixon.runGet (Ixon.getTagN 0) ⟨#[0xC4, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩).isOk)
  r.check "getTagN_prefix_rejects_overflow"
    (!(Ixon.runGet (Ixon.getTagN 0) ⟨#[0xC3, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0]⟩).isOk)
  -- Every proper prefix of a valid record is incomplete.
  r.check "variedBlock_proper_prefixes" <|
    (List.range (Ixon.serConstant variedBlock).size).all fun n =>
      !(Ixon.deConstantExact ((Ixon.serConstant variedBlock).extract 0 n)).isOk
  r.check "variants_bounded_under_suffix_prefixes" <|
    variants.all fun (_, value) =>
      let bytes := Ixon.serConstant value
      let nodes := Ixon.Bounded.univNodes value.univs
      !(Ixon.Bounded.deConstant (bytes.size - 1) nodes bytes).isOk &&
        !(Ixon.Bounded.deConstant (bytes.size + 1) nodes (bytes ++ ⟨#[0]⟩)).isOk &&
        (List.range bytes.size).all (fun n =>
          !(Ixon.Bounded.deConstant bytes.size nodes (bytes.extract 0 n)).isOk)
  r.check "variants_canonical_under_suffix_prefixes" <|
    variants.all fun (_, value) =>
      let bytes := Ixon.serConstant value
      let nodes := Ixon.Bounded.univNodes value.univs
      !(Ixon.Canonical.deConstant (bytes.size - 1) nodes bytes).isOk &&
        !(Ixon.Canonical.deConstant (bytes.size + 1) nodes (bytes ++ ⟨#[0]⟩)).isOk &&
        (List.range bytes.size).all (fun n =>
          !(Ixon.Canonical.deConstant bytes.size nodes (bytes.extract 0 n)).isOk)
  -- Resource bounds
  r.check "resourceConstant_stores" <|
    (variants ++ falseStore ++ separatedFalse).all fun (_, value) => resourceConstant value
  r.check "resourceConstant_sharedIdentity" (resourceConstant sharedIdentity)
  r.check "resourceConstant_sharedUniverseBudget" (resourceConstant sharedUniverseBudget)
  r.check "resourceConstant_empty_muts" (resourceConstant ⟨.muts #[], #[], #[], #[], #[]⟩)
  r.check "resourceConstant_128_tables" <|
    resourceConstant ⟨.muts #[], Array.replicate 128 (.var 0),
      Array.replicate 128 (address 0), Array.replicate 128 .zero, #[]⟩
  r.check "resourceRead_alternateSpellings" <|
    alternateSpellings.all fun bytes =>
      match Ixon.deConstantExact bytes with
      | .error _ => false
      | .ok value => resourceRead Ixon.getConstant Ixon.Constant.resourceSize bytes value
  r.check "resourceExpr_wordBoundaries" <|
    wordBoundaries.all fun n =>
      [Ixon.Expr.var n, .sort n, .str n, .nat n, .share n,
        .ref n #[n], .recur n #[n], .prj n n (.var 0)].all resourceExpr
  r.check "resourceExpr_letModes" <|
    letModes.all fun m => [false, true].all fun nonDep =>
      resourceExpr (.all (.sort 0) (.lam (.var 0) (.letE nonDep m (.var 1) (.var 0) (.var 0))))
  r.check "resourceExpr_let_app" <|
    resourceExpr (.letE false (.value .many) (.sort 0) (.app (.var 0) (.var 1)) (.var 2))
  r.check "resourceExpr_ref_recur_levels" <|
    [0, 1, 7, 8, 31, 32, 128, 1024].all fun n =>
      let levels := Array.replicate n 0
      (Ixon.Expr.ref 0 levels).resourceSize == n + 1 &&
        resourceExpr (.ref 0 levels) && resourceExpr (.recur 0 levels)
  r.check "resourceExpr_spines" <|
    [1, 7, 8, 31, 32, 128].all fun n =>
      resourceExpr ((List.range n).foldl (fun e _ => .app e (.var 0)) (.var 0)) &&
        resourceExpr ((List.range n).foldl (fun e _ => .lam (.sort 0) e) (.var 0)) &&
        resourceExpr ((List.range n).foldl (fun e _ => .all (.sort 0) e) (.var 0))
  r.checkProp "compressedApp_resourceSize_gt_bytes"
    (compressedApp.resourceSize > (Ixon.serExpr compressedApp).size)
  r.check "resourceExpr_compressedApp" (resourceExpr compressedApp)
  r.check "deExpr_0x18_0_var8" <|
    match Ixon.deExpr ⟨#[0x18, 0]⟩ with
    | .ok value => value == .var 8 && Ixon.serExpr value == ⟨#[0x18, 0]⟩
    | .error _ => false
  -- UInt64.max counts stop at the first failed element.
  r.check "failsAt_getArray_u8" (failsAt (Ixon.getArray Ixon.getU8 18446744073709551615) ⟨#[9, 8, 7, 6, 5]⟩ 2 5)
  r.check "failsAt_getArray_expr_malformed"
    (failsAt (Ixon.getArray Ixon.getExpr 18446744073709551615) ⟨#[9, 8, 0x10, 0xc0, 0x10]⟩ 2 4)
  r.check "failsAt_getArray_tagN0"
    (failsAt (Ixon.getArray (Ixon.getTagN 0) 18446744073709551615) ⟨#[9, 8, 0, 0xC4, 0]⟩ 2 4)
  r.check "failsAt_getArray_address"
    (failsAt (Ixon.getArray (Ixon.Serialize.get : Ixon.GetM Address) 18446744073709551615)
      ⟨Array.replicate 129 0⟩ 2 66)
  r.check "failsAt_getArray_expr_eof"
    (failsAt (Ixon.getArray Ixon.getExpr 18446744073709551615) ⟨#[0x10, 0x10]⟩ 0 2)
  -- Upstream expression vectors & single-use sharing
  r.check "upstreamExpressions_length_37" (upstreamExpressions.length == 37)
  r.check "upstreamExpressions_roundtrip" <|
    upstreamExpressions.all fun (_, bytes) =>
      match Ixon.deExpr ⟨bytes.toArray⟩ with
      | .ok source => Ixon.serExpr source == ⟨bytes.toArray⟩
      | .error _ => false
  r.check "upstreamValues_length_34" (upstreamValues.length == 34)
  r.check "upstreamValues_match" <|
    upstreamValues.all fun (name, value) =>
      match upstreamExpressions.lookup name with
      | some bytes => match Ixon.deExpr ⟨bytes.toArray⟩ with
        | .ok decoded => decoded == value
        | .error _ => false
      | none => false
  r.check "canonical_accepts_singleUseSharing" <|
    match Ixon.Canonical.deConstant 256 64 (Ixon.serConstant singleUseSharing) with
    | .ok value => value == singleUseSharing
    | .error _ => false
  r.finish

end Tests.Ix.Kernel.Codec
