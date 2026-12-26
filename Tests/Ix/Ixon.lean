module
public import Ix.Ixon
public import Ix.Address.Pure
public import Blake3.Rust
public import Tests.Gen.Ixon
public import Tests.FFI.Ixon
public import Tests.Ix.RoleBinding
public import Tests.Ix.RolePublication
public import Tests.Ix.RoleGeneration
public import Tests.Ix.RoleArtifactConsumer
public import Tests.Ix.RolePacking
public import Tests.Ix.HostAdmission
public import Tests.Ix.CircuitMeta

open LSpec LSpec.Prop Ixon
open Tests.FFI.Ixon (rsEqUnivSerialization rsEqExprSerialization rsEqConstantSerialization rsEqEnvSerialization)

set_option compiler.extract_closed false

/-!
## Roundtrip Tests for New Format Types
-/

def univSerde (u : Univ) : Bool :=
  let bytes := serUniv u
  match deUniv bytes with
  | .ok u' => u == u'
  | .error _ => false

def exprSerde (e : Expr) : Bool :=
  let bytes := serExpr e
  match deExpr bytes with
  | .ok e' => e == e'
  | .error _ => false

def constantSerde (c : Constant) : Bool :=
  let bytes := serConstant c
  match deConstant bytes with
  | .ok c' => c == c'
  | .error _ => false

def commSerde (c : Comm) : Bool :=
  let bytes := serComm c
  match deComm bytes with
  | .ok c' => c == c'
  | .error _ => false

def envSerde (raw : RawEnv) : Bool :=
  let env := raw.toEnv
  match serEnv env with
  | .error _ => false
  | .ok bytes1 =>
    match deEnv bytes1 with
    | .ok env' =>
      -- Byte-level equality after roundtrip
      match serEnv env' with
      | .ok bytes2 => bytes1 == bytes2
      | .error _ => false
    | .error _ => false

/-!
## Unit Tests for New Format Types
-/

def univUnits : LSpec.Spec := do
  let cases : List Univ := [
    .zero,
    .var 0,
    .var 31,
    .var 32,
    .var 42,
    .var 0x100,
    .var 0xffffffffffffffff,
    .succ .zero,
    .succ (.succ .zero),
    .succ (.succ (.succ .zero)),  -- Test telescope compression
    Univ.addSucc 31 .zero,
    Univ.addSucc 32 .zero,         -- 32 successors: TagN f=2 rung 2
    .max .zero (.var 0),
    .imax (.var 1) .zero,
    .max (.succ .zero) (.succ (.succ .zero)),
  ]
  for u in cases do
    itBool s!"Univ roundtrip: {repr u}" (univSerde u)
    itBool s!"Univ Lean==Rust bytes: {repr u}" (rsEqUnivSerialization u (serUniv u))

def univPrefixAccepts (bytes : ByteArray) : Bool :=
  match runGet getUniv bytes with
  | .ok .zero => true
  | _ => false

def univExactRejects (bytes : ByteArray) : Bool :=
  match deUniv bytes with
  | .error _ => true
  | .ok _ => false

def univExactUnits : LSpec.Spec := do
  it "Univ prefix runner may leave trailing bytes" do
    let bytes := serUniv Univ.zero ++ [0].toByteArray
    expect (univPrefixAccepts bytes)
  it "Univ full-buffer decoder rejects trailing bytes" do
    let bytes := serUniv Univ.zero ++ [0].toByteArray
    expect (univExactRejects bytes)

def exprUnits : LSpec.Spec := do
  let cases : List Expr := [
    .sort 0,
    .var 0,
    .var 42,
    .ref 0 #[],
    .ref 1 #[0, 1, 2],
    .recur 0 #[],
    .recur 2 #[1],
    .str 5,
    .nat 10,
    .share 0,
    .app (.var 0) (.var 1),
    .app (.app (.var 0) (.var 1)) (.var 2),  -- Nested apps (telescope)
    .lam (.sort 0) (.var 0),
    .lam (.sort 0) (.lam (.sort 1) (.var 0)),  -- Nested lams (telescope)
    .all (.sort 0) (.var 0),
    .all (.sort 0) (.all (.sort 1) (.var 0)),  -- Nested alls (telescope)
    .leanLet true (.sort 0) (.var 0) (.var 1),
    .leanLet false (.sort 0) (.var 0) (.var 1),
    .letE false (.value .once) (.sort 0) (.var 0) (.var 1),
    .letE true .borrow (.sort 0) (.var 0) (.var 1),
    .prj 0 1 (.var 0),
  ]
  for e in cases do
    itBool s!"Expr roundtrip: {repr e}" (exprSerde e)
    itBool s!"Expr Lean==Rust bytes: {repr e}" (rsEqExprSerialization e (serExpr e))

def exprPrefixAccepts (bytes : ByteArray) : Bool :=
  match runGet getExpr bytes with
  | .ok (.sort 0) => true
  | _ => false

def exprExactRejects (bytes : ByteArray) : Bool :=
  match deExpr bytes with
  | .error _ => true
  | .ok _ => false

def exprExactUnits : LSpec.Spec := do
  it "Expr prefix runner may leave trailing bytes" do
    let bytes := serExpr (.sort 0) ++ [0].toByteArray
    expect (exprPrefixAccepts bytes)
  it "Expr full-buffer decoder rejects trailing bytes" do
    let bytes := serExpr (.sort 0) ++ [0].toByteArray
    expect (exprExactRejects bytes)

def exprPrefixRejects (bytes : Array UInt8) : Bool :=
  match runGet getExpr (ByteArray.mk bytes) with
  | .error _ => true
  | .ok _ => false

/-- Directed malformed vectors for the maximal-telescope grammar, checked via
    `runGet getExpr` so rejection comes from the grammar itself rather than
    trailing bytes. Reserved let codes and additional malformed vectors are
    covered by `Tests.IxonGolden.rejectedExprCases`. -/
def strictExprUnits : LSpec.Spec := do
  itBool "rejects empty app spine" (exprPrefixRejects #[0x70])
  itBool "rejects nested app base"
    (exprPrefixRejects #[0x71, 0x71, 0x10, 0x11, 0x12])
  itBool "rejects nested lambda body"
    (exprPrefixRejects #[0x81, 0x00, 0x81, 0x00, 0x10])
  itBool "rejects nested forall codomain"
    (exprPrefixRejects #[0x91, 0x00, 0x91, 0x00, 0x10])

/-! ## TagN integer code -/

/-- Rung boundary values for an `f`-bit flag, plus the `UInt64` extremes. -/
def tagNBoundaries (f : Nat) : List Nat :=
  let ends := [tagNEnd1 f, tagNEnd2 f, tagNEnd3 f, tagNEnd4 f, tagNEnd5 f]
  [0, 1, 2 ^ 64 - 1] ++ ends.flatMap fun e => [e - 1, e, e + 1]

/-- Encode, check the width, decode exactly. -/
def tagNRoundtrip (f : Nat) (flag : UInt8) (v : Nat) : Bool :=
  let t : TagN := ⟨flag, v.toUInt64⟩
  let bytes := runPut (putTagN f flag v.toUInt64)
  bytes.size == tagNByteWidth f v &&
    match runGetExact (getTagN f) bytes with
    | .ok t' => t' == t
    | .error _ => false

def tagNEncodes (f : Nat) (flag : UInt8) (v : Nat) (expected : Array UInt8) : Bool :=
  runPut (putTagN f flag v.toUInt64) == ByteArray.mk expected

def tagNRejects (f : Nat) (bytes : Array UInt8) : Bool :=
  match runGetExact (getTagN f) (ByteArray.mk bytes) with
  | .error _ => true
  | .ok _ => false

/-- Every byte string of length 1 or 2 that decodes exactly re-encodes to
itself (no value has two encodings within these lengths). -/
def tagNShortCanonical (f : Nat) : Bool := Id.run do
  for a in [0:256] do
    let one := ByteArray.mk #[a.toUInt8]
    if let .ok t := runGetExact (getTagN f) one then
      if runPut (putTagN f t.flag t.value) != one then return false
    for b in [0:256] do
      let two := ByteArray.mk #[a.toUInt8, b.toUInt8]
      if let .ok t := runGetExact (getTagN f) two then
        if runPut (putTagN f t.flag t.value) != two then return false
  return true

def tagNUnits : LSpec.Spec := do
  for f in [0, 2, 4] do
    let flags : List UInt8 := [0, (2 ^ f - 1).toUInt8]
    for flag in flags do
      for v in tagNBoundaries f do
        itBool s!"TagN f={f} flag={flag} value={v}: width and roundtrip"
          (tagNRoundtrip f flag v)
  itBool "TagN rung ends f=0" ([tagNEnd1 0, tagNEnd2 0, tagNEnd3 0, tagNEnd4 0, tagNEnd5 0]
    == [128, 16512, 82048, 16859264, 4311826560])
  itBool "TagN rung ends f=2" ([tagNEnd1 2, tagNEnd2 2, tagNEnd3 2, tagNEnd4 2, tagNEnd5 2]
    == [32, 4128, 69664, 16846880, 4311814176])
  itBool "TagN rung ends f=4" ([tagNEnd1 4, tagNEnd2 4, tagNEnd3 4, tagNEnd4 4, tagNEnd5 4]
    == [8, 1032, 66568, 16843784, 4311811080])
  itBool "TagN f=4 bytes: 7" (tagNEncodes 4 0xA 7 #[0xA7])
  itBool "TagN f=4 bytes: 8" (tagNEncodes 4 0xA 8 #[0xA8, 0x00])
  itBool "TagN f=4 bytes: 1031" (tagNEncodes 4 0x1 1031 #[0x1B, 0xFF])
  itBool "TagN f=4 bytes: 1032" (tagNEncodes 4 0 1032 #[0x0C, 0x00, 0x00])
  itBool "TagN f=4 bytes: 66567" (tagNEncodes 4 0 66567 #[0x0C, 0xFF, 0xFF])
  itBool "TagN f=4 bytes: 66568" (tagNEncodes 4 0 66568 #[0x0D, 0, 0, 0])
  itBool "TagN f=4 bytes: 16843783" (tagNEncodes 4 0 16843783 #[0x0D, 0xFF, 0xFF, 0xFF])
  itBool "TagN f=4 bytes: 16843784" (tagNEncodes 4 0 16843784 #[0x0E, 0, 0, 0, 0])
  itBool "TagN f=4 bytes: 4311811079"
    (tagNEncodes 4 0 4311811079 #[0x0E, 0xFF, 0xFF, 0xFF, 0xFF])
  itBool "TagN f=4 bytes: 4311811080"
    (tagNEncodes 4 0 4311811080 #[0x0F, 0, 0, 0, 0, 0, 0, 0, 0])
  itBool "TagN f=0 bytes: 127" (tagNEncodes 0 0 127 #[0x7F])
  itBool "TagN f=0 bytes: 128" (tagNEncodes 0 0 128 #[0x80, 0x00])
  itBool "TagN f=0 bytes: 16512" (tagNEncodes 0 0 16512 #[0xC0, 0x00, 0x00])
  itBool "TagN f=0 bytes: 82047" (tagNEncodes 0 0 82047 #[0xC0, 0xFF, 0xFF])
  itBool "TagN f=0 bytes: 82048" (tagNEncodes 0 0 82048 #[0xC1, 0, 0, 0])
  itBool "TagN f=0 bytes: 16859263" (tagNEncodes 0 0 16859263 #[0xC1, 0xFF, 0xFF, 0xFF])
  itBool "TagN f=0 bytes: 16859264" (tagNEncodes 0 0 16859264 #[0xC2, 0, 0, 0, 0])
  itBool "TagN f=0 bytes: 4311826560"
    (tagNEncodes 0 0 4311826560 #[0xC3, 0, 0, 0, 0, 0, 0, 0, 0])
  itBool "TagN f=0 bytes: 2^64 - 1"
    (tagNEncodes 0 0 (2 ^ 64 - 1) #[0xC3, 0x7F, 0xBF, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF])
  itBool "TagN f=2 bytes: 32" (tagNEncodes 2 3 32 #[0xE0, 0x00])
  itBool "TagN f=2 bytes: 4128" (tagNEncodes 2 3 4128 #[0xF0, 0x00, 0x00])
  itBool "TagN f=2 bytes: 69663" (tagNEncodes 2 3 69663 #[0xF0, 0xFF, 0xFF])
  itBool "TagN f=2 bytes: 69664" (tagNEncodes 2 3 69664 #[0xF1, 0, 0, 0])
  itBool "TagN f=2 bytes: 16846879" (tagNEncodes 2 3 16846879 #[0xF1, 0xFF, 0xFF, 0xFF])
  itBool "TagN f=2 bytes: 16846880" (tagNEncodes 2 3 16846880 #[0xF2, 0, 0, 0, 0])
  itBool "TagN f=2 bytes: 4311814176"
    (tagNEncodes 2 3 4311814176 #[0xF3, 0, 0, 0, 0, 0, 0, 0, 0])
  itBool "TagN f=2 rejects code 4" (tagNRejects 2 #[0x34])
  itBool "TagN f=2 rejects code 15" (tagNRejects 2 #[0x3F])
  itBool "TagN f=0 rejects code 4" (tagNRejects 0 #[0xC4])
  itBool "TagN f=0 rejects code 63" (tagNRejects 0 #[0xFF])
  itBool "TagN f=4 rejects overflow"
    (tagNRejects 4 #[0x0F, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF])
  itBool "TagN f=0 rejects overflow"
    (tagNRejects 0 #[0xC3, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF])
  -- The smallest overflowing rung-6 payloads: 2^64 - R5 for each f, one past
  -- the payload of 2^64 - 1 (R5 = 0x1_0101_4080, 0x1_0101_1020, 0x1_0101_0408).
  itBool "TagN f=0 rejects the smallest overflow"
    (tagNRejects 0 #[0xC3, 0x80, 0xBF, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF])
  itBool "TagN f=2 accepts 2^64 - 1"
    (tagNEncodes 2 0 (2 ^ 64 - 1) #[0x33, 0xDF, 0xEF, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF])
  itBool "TagN f=2 rejects the smallest overflow"
    (tagNRejects 2 #[0x33, 0xE0, 0xEF, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF])
  itBool "TagN f=4 accepts 2^64 - 1"
    (tagNEncodes 4 0 (2 ^ 64 - 1) #[0x0F, 0xF7, 0xFB, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF])
  itBool "TagN f=4 rejects the smallest overflow"
    (tagNRejects 4 #[0x0F, 0xF8, 0xFB, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF])
  -- An invalid code followed by as many bytes as a valid rung would read:
  -- a reader that kept only the low two code bits would accept these.
  itBool "TagN f=0 rejects code 4 with two following bytes" (tagNRejects 0 #[0xC4, 0x00, 0x00])
  itBool "TagN f=2 rejects code 4 with two following bytes" (tagNRejects 2 #[0x34, 0x00, 0x00])
  itBool "TagN rejects truncated rung 2" (tagNRejects 4 #[0x08])
  itBool "TagN rejects truncated rung 4" (tagNRejects 4 #[0x0D, 0x00, 0x00])
  itBool "TagN rejects truncated rung 5" (tagNRejects 4 #[0x0E, 0x00, 0x00, 0x00])
  itBool "TagN rejects truncated rung 6" (tagNRejects 4 #[0x0F, 0x00, 0x00, 0x00])
  itBool "TagN rejects trailing byte" (tagNRejects 4 #[0x07, 0x00])
  itBool "TagN f=0 short strings canonical" (tagNShortCanonical 0)
  itBool "TagN f=2 short strings canonical" (tagNShortCanonical 2)
  itBool "TagN f=4 short strings canonical" (tagNShortCanonical 4)

/-! ## ExprMeta arena wire format

Directed byte vectors for the arena encoding (implicit post-order children,
explicit TagN backward deltas); the same vectors are pinned in Rust
(`ixon::metadata::tests::arena_vector_*`). Name indices are 0 and 1 (one
byte in every integer code). -/

def arenaVecNames (_ : Unit) : Address × Address × NameIndex × NameReverseIndex :=
  let a := Address.blake3 (ByteArray.mk #[1])
  let b := Address.blake3 (ByteArray.mk #[2])
  (a, b, (({} : NameIndex).insert a 0).insert b 1, #[a, b])

def arenaBytes (arena : ExprMetaArena) : ByteArray :=
  runPut (putExprMetaArenaIndexed arena (arenaVecNames ()).2.2.1)

def arenaFrom (bytes : Array UInt8) : Except String ExprMetaArena :=
  runGetExact (getExprMetaArenaIndexed (arenaVecNames ()).2.2.2) (ByteArray.mk bytes)

/-- The arena writes exactly `bytes`, and `bytes` read back to the arena. -/
def arenaVector (arena : ExprMetaArena) (bytes : Array UInt8) : Bool :=
  arenaBytes arena == ByteArray.mk bytes &&
    match arenaFrom bytes with
    | .ok a => a == arena
    | .error _ => false

def arenaRejects (bytes : Array UInt8) : Bool :=
  match arenaFrom bytes with
  | .error _ => true
  | .ok _ => false

def exprMetaArenaUnits : LSpec.Spec := do
  it "arena: a post-order tree writes no references" do
    let (a, b, _, _) := arenaVecNames ()
    -- `fun (x : T) => f x` in post-order: every child implicit.
    let tree : ExprMetaArena := { nodes := #[
      .ref b, .ref a, .leaf, .app 1 2, .binder a .default 0 3] }
    expect (arenaVector tree #[0x05, 0x38, 0x01, 0x38, 0x00, 0x00, 0x0B, 0x13, 0x00])
  it "arena: shared nodes are explicit backward deltas" do
    let (a, b, _, _) := arenaVecNames ()
    -- Shared nodes: explicit backward deltas next to implicit slots.
    let dag : ExprMetaArena := { nodes := #[
      .leaf, .app 0 0, .letBinder a 0 1 0, .prj b 1, .mdata #[] 3] }
    expect (arenaVector dag #[0x05, 0x00, 0x0A, 0x00, 0x32, 0x00, 0x01, 0x01, 0x40,
      0x01, 0x01, 0x49, 0x00])
  itBool "arena: rejects a wrapped forward reference"
    (arenaRejects #[0x04, 0x00, 0x00, 0x00,
      0x40, 0x00, 0xC3, 0x7B, 0xBF, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF])
  itBool "arena: rejects the retired call-site kinds 10 and 11"
    (arenaRejects #[0x01, 0x50, 0x00, 0x00, 0x00, 0x00, 0x00] &&
      arenaRejects #[0x01, 0x58, 0x00, 0x00, 0x00, 0x00, 0x00])
  itBool "arena: rejects an explicit slot at the implicit position"
    (arenaRejects #[0x02, 0x00, 0x08, 0x00, 0x00])
  itBool "arena: rejects an implicit slot with no preceding node"
    (arenaRejects #[0x01, 0x09, 0x00])
  itBool "arena: rejects mask bits beyond the kind's slots"
    (arenaRejects #[0x01, 0x01] && arenaRejects #[0x02, 0x00, 0x0C] &&
      arenaRejects #[0x01, 0x39, 0x00])
  itBool "arena: rejects unknown kinds" (arenaRejects #[0x01, 0x60])
  itBool "arena: rejects every truncation"
    (let bytes : Array UInt8 := #[0x05, 0x38, 0x01, 0x38, 0x00, 0x00, 0x0B, 0x13, 0x00]
     (List.range bytes.size).all fun n => arenaRejects (bytes.extract 0 n))
  itBool "arena: the canonical form of a rejected vector is accepted"
    (arenaVector { nodes := #[.leaf, .app 0 0] } #[0x02, 0x00, 0x0A, 0x00])

def constantUnits : LSpec.Spec := do
  it "Constant roundtrip" do
    let defn := Definition.mk .defn .safe {} 0 (.sort 0) (.var 0)
    let c := Constant.mk
      (.defn defn)
      #[.var 0, .sort 1]  -- sharing
      #[⟨(Blake3.Rust.hash "ref".toUTF8).val⟩]  -- refs
      #[.zero, .succ .zero]  -- univs
      #[]  -- binder data
    expect (constantSerde c)

def commUnits : LSpec.Spec := do
  it "Comm roundtrip" do
    let addr1 : Address := ⟨(Blake3.Rust.hash "secret".toUTF8).val⟩
    let addr2 : Address := ⟨(Blake3.Rust.hash "payload".toUTF8).val⟩
    let c := Comm.mk addr1 addr2
    expect (commSerde c)

/-! ## Env Unit Tests -/

def envSerdeUnit (env : Env) : Bool :=
  match serEnv env with
  | .error _ => false
  | .ok bytes1 =>
    match deEnv bytes1 with
    | .ok env' =>
      match serEnv env' with
      | .ok bytes2 => bytes1 == bytes2
      | .error _ => false
    | .error _ => false

def envUnitTests : LSpec.Spec := do
  it "Empty env roundtrip" do
    let emptyEnv : Env := {}
    expect (envSerdeUnit emptyEnv)
  it "Env with blob roundtrip" do
    let blobBytes := ByteArray.mk #[4, 5, 6]
    let blobAddr := Address.blake3 blobBytes
    let envWithBlob : Env := { blobs := ({} : Std.HashMap _ _).insert blobAddr blobBytes }
    expect (envSerdeUnit envWithBlob)
  it "Env with name roundtrip" do
    let testName := Ix.Name.mkStr Ix.Name.mkAnon "test"
    let testNameAddr := testName.getHash
    let envWithName : Env := { names := ({} : Std.HashMap _ _).insert testNameAddr testName }
    expect (envSerdeUnit envWithName)
  it "Env with named (empty meta) roundtrip" do
    let testName := Ix.Name.mkStr Ix.Name.mkAnon "test"
    let namedDef : Definition := {
      kind := .defn, safety := .safe, lvls := 0, typ := .sort 0, value := .sort 0
    }
    let namedConst : Constant := {
      info := .defn namedDef, sharing := #[], refs := #[], univs := #[]
    }
    let constAddr := Address.blake3 (serConstant namedConst)
    let envWithNamed : Env := Id.run do
      let mut env : Env := {}
      env := env.storeConst constAddr namedConst
      env := { env with names := RawEnv.addNameComponents env.names testName }
      env := env.registerName testName { addr := constAddr, constMeta := .empty }
      return env
    expect (envSerdeUnit envWithNamed)
  it "Env with nested name roundtrip" do
    let testName := Ix.Name.mkStr Ix.Name.mkAnon "test"
    let namedDef : Definition := {
      kind := .defn, safety := .safe, lvls := 0, typ := .sort 0, value := .sort 0
    }
    let namedConst : Constant := {
      info := .defn namedDef, sharing := #[], refs := #[], univs := #[]
    }
    let constAddr := Address.blake3 (serConstant namedConst)
    let nestedName := Ix.Name.mkStr (Ix.Name.mkNat testName 42) "bar"
    let envWithNestedName : Env := Id.run do
      let mut env : Env := {}
      env := env.storeConst constAddr namedConst
      env := { env with names := RawEnv.addNameComponents env.names nestedName }
      env := env.registerName nestedName
        { addr := constAddr, constMeta := .empty,
          original := some (Address.blake3 (ByteArray.mk #[99]), .empty) }
      return env
    expect (envSerdeUnit envWithNestedName)
  it "Env with blob+comm roundtrip" do
    let blobBytes := ByteArray.mk #[4, 5, 6]
    let blobAddr := Address.blake3 blobBytes
    let secretAddr := Address.blake3 (ByteArray.mk #[10, 11, 12])
    let payloadAddr := Address.blake3 (ByteArray.mk #[13, 14, 15])
    let commAddr := Address.blake3 (ByteArray.mk #[16, 17, 18])
    let envWithBlobAndComm : Env := {
      blobs := ({} : Std.HashMap _ _).insert blobAddr blobBytes,
      comms := ({} : Std.HashMap _ _).insert commAddr (Comm.mk secretAddr payloadAddr)
    }
    expect (envSerdeUnit envWithBlobAndComm)
  it "Bundle env (main/assumptions/hints) roundtrip" do
    let bundleDef : Definition := {
      kind := .defn, safety := .safe, lvls := 0, typ := .sort 0, value := .sort 0
    }
    let bundleConst : Constant := {
      info := .defn bundleDef, sharing := #[], refs := #[], univs := #[]
    }
    let bundleConstAddr := Address.blake3 (serConstant bundleConst)
    let bundleEnv : Env := Id.run do
      let mut env : Env := {}
      env := env.storeConst bundleConstAddr bundleConst
      return { env with
        main := some bundleConstAddr
        assumptions := ({} : Std.HashSet Address)
          |>.insert (Address.blake3 (ByteArray.mk #[42]))
          |>.insert (Address.blake3 (ByteArray.mk #[43]))
        anonHints := ({} : Std.HashMap _ _).insert bundleConstAddr (.regular 5) }
    expect (envSerdeUnit bundleEnv)

/-! ## Cross-implementation serialization comparison tests -/

def univSerializationMatches (u : Univ) : Bool :=
  rsEqUnivSerialization u (serUniv u)

def exprSerializationMatches (e : Expr) : Bool :=
  rsEqExprSerialization e (serExpr e)

def constantSerializationMatches (c : Constant) : Bool :=
  rsEqConstantSerialization c (serConstant c)

def envSerializationMatches (raw : RawEnv) : Bool :=
  match serEnv raw.toEnv with
  | .ok bytes => rsEqEnvSerialization raw bytes
  | .error _ => false

/-- Strict byte equality between the pure-Lean writer and the Rust
    writer over the same RawEnv (a stronger check than
    `rsEqEnvSerialization`'s content comparison). -/
def envBytesMatchRust (raw : RawEnv) : Bool :=
  match serEnv raw.toEnv with
  | .ok bytes => match rsSerEnvFFI raw with
    | .ok rustBytes => bytes == rustBytes
    | .error _ => false
  | .error _ => false

/-- Combined `RawEnv` property: Lean roundtrip, Rust decode parity, and strict
    Lean==Rust byte identity on one generated `RawEnv`. -/
def envSerdeAndRustParity (raw : RawEnv) : Bool :=
  match serEnv raw.toEnv with
  | .error _ => false
  | .ok bytes1 =>
    let leanRoundtrip :=
      match deEnv bytes1 with
      | .ok env' =>
        match serEnv env' with
        | .ok bytes2 => bytes1 == bytes2
        | .error _ => false
      | .error _ => false
    let rustParity :=
      rsEqEnvSerialization raw bytes1 &&
      match rsSerEnvFFI raw with
      | .ok rustBytes => bytes1 == rustBytes
      | .error _ => false
    leanRoundtrip && rustParity

/-- Unit tests for Lean==Rust serialization comparison -/
def envSerializationUnitTests : LSpec.Spec := do
  let mkEmptyRaw (_ : Unit) : RawEnv :=
    { consts := #[], named := #[], blobs := #[], comms := #[] }
  let mkBlobRaw (_ : Unit) : RawEnv :=
    let blobBytes := ByteArray.mk #[4, 5, 6]
    let blobAddr := Address.blake3 blobBytes
    { consts := #[], named := #[],
      blobs := #[{ addr := blobAddr, bytes := blobBytes }],
      comms := #[] }
  let mkCommRaw (_ : Unit) : RawEnv :=
    let commAddr := Address.blake3 (ByteArray.mk #[7, 8, 9])
    let secretAddr := Address.blake3 (ByteArray.mk #[10, 11, 12])
    let payloadAddr := Address.blake3 (ByteArray.mk #[13, 14, 15])
    { consts := #[], named := #[], blobs := #[],
      comms := #[{ addr := commAddr, comm := Comm.mk secretAddr payloadAddr }] }
  let mkBlobCommRaw (_ : Unit) : RawEnv :=
    let blobBytes := ByteArray.mk #[4, 5, 6]
    let blobAddr := Address.blake3 blobBytes
    let commAddr := Address.blake3 (ByteArray.mk #[7, 8, 9])
    let secretAddr := Address.blake3 (ByteArray.mk #[10, 11, 12])
    let payloadAddr := Address.blake3 (ByteArray.mk #[13, 14, 15])
    { consts := #[], named := #[],
      blobs := #[{ addr := blobAddr, bytes := blobBytes }],
      comms := #[{ addr := commAddr, comm := Comm.mk secretAddr payloadAddr }] }
  let mkBundleConst (_ : Unit) : Address × Constant :=
    let bundleDef : Definition := {
      kind := .defn, safety := .safe, lvls := 0, typ := .sort 0, value := .sort 0
    }
    let bundleConst : Constant := {
      info := .defn bundleDef, sharing := #[], refs := #[], univs := #[]
    }
    (Address.blake3 (serConstant bundleConst), bundleConst)
  let mkBundleRaw (_ : Unit) : RawEnv :=
    let (bundleConstAddr, bundleConst) := mkBundleConst ()
    { consts := #[{ addr := bundleConstAddr, const := bundleConst }],
      named := #[], blobs := #[], comms := #[],
      main := some bundleConstAddr,
      assumptions := #[
        Address.blake3 (ByteArray.mk #[42]),
        Address.blake3 (ByteArray.mk #[43])],
      anonHints := #[(bundleConstAddr, .regular 5)] }
  let mkNamedRaw (_ : Unit) : RawEnv :=
    let (bundleConstAddr, bundleConst) := mkBundleConst ()
    let namedName := Ix.Name.mkStr Ix.Name.mkAnon "MyDef"
    { consts := #[{ addr := bundleConstAddr, const := bundleConst }],
      named := #[{ name := namedName, addr := bundleConstAddr,
                   constMeta := .empty, hints := some (.regular 7) }],
      blobs := #[], comms := #[],
      names := #[{ addr := namedName.getHash, name := namedName }],
      anonHints := #[(bundleConstAddr, .abbrev)] }
  let mkMetaRaw (_ : Unit) : RawEnv :=
    let (bundleConstAddr, bundleConst) := mkBundleConst ()
    let surgName := Ix.Name.mkStr Ix.Name.mkAnon "surg"
    let blkName := Ix.Name.mkStr Ix.Name.mkAnon "blk"
    let anonAddr := Ix.Name.mkAnon.getHash
    let surgArena : ExprMetaArena := { nodes := #[
      .leaf,
      .binder anonAddr .implicit 0 0,
      .ref surgName.getHash,
      .app 2 1,
      .mdata #[#[(blkName.getHash, .ofName surgName.getHash)]] 3
    ] }
    let surgMeta : ConstantMeta := {
      info := .defn surgName.getHash #[anonAddr] #[surgName.getHash] #[]
        surgArena 0 4,
      metaSharing := #[.app (.share 1) (.var 2), .sort 0],
      metaRefs := #[bundleConstAddr],
      metaUnivs := #[.succ (.var 0), .max .zero (.var 1)],
      univPatches := #[⟨1, #[0, 2]⟩, ⟨4, #[3]⟩]
    }
    let mutsMeta : ConstantMeta := .new
      (.muts #[#[surgName.getHash], #[blkName.getHash]]
        (some { perm := #[1, 0], sourceCtorCounts := #[2, 3],
                evaporated := #[0, 0] }))
    { consts := #[{ addr := bundleConstAddr, const := bundleConst }],
      named := #[
        { name := surgName, addr := bundleConstAddr, constMeta := surgMeta,
          hints := some (.regular 3) },
        { name := blkName, addr := bundleConstAddr, constMeta := mutsMeta }],
      blobs := #[], comms := #[],
      names := #[
        { addr := surgName.getHash, name := surgName },
        { addr := blkName.getHash, name := blkName }] }
  itBool "Empty env Lean==Rust" (envSerializationMatches (mkEmptyRaw ()))
  itBool "Blob env Lean==Rust" (envSerializationMatches (mkBlobRaw ()))
  itBool "Comm env Lean==Rust" (envSerializationMatches (mkCommRaw ()))
  itBool "Blob+Comm env Lean==Rust" (envSerializationMatches (mkBlobCommRaw ()))
  itBool "Bundle env Lean==Rust" (envSerializationMatches (mkBundleRaw ()))
  itBool "Named env Lean==Rust" (envSerializationMatches (mkNamedRaw ()))
  itBool "Empty env bytes Lean==Rust" (envBytesMatchRust (mkEmptyRaw ()))
  itBool "Blob env bytes Lean==Rust" (envBytesMatchRust (mkBlobRaw ()))
  itBool "Bundle env bytes Lean==Rust" (envBytesMatchRust (mkBundleRaw ()))
  itBool "Named env bytes Lean==Rust" (envBytesMatchRust (mkNamedRaw ()))
  itBool "Metadata env bytes Lean==Rust" (envBytesMatchRust (mkMetaRaw ()))
  itBool "Metadata env pure serde" (envSerde (mkMetaRaw ()))

/-! ## Canonical env merkle root: Lean vs. Rust agreement -/

def envMerkleRootMatches (raw : RawEnv) : Bool :=
  let env := raw.toEnv
  raw.merkleRoot == rsEnvMerkleRoot env

/-- Both pure-Lean and Rust FFI agree on the merkle root over the env's
    consts addresses. Distinct tests for various const-set shapes. -/
def envMerkleRootUnitTests : LSpec.Spec := do
  let oneConst : Constant :=
    { info := .axio { isUnsafe := false, lvls := 0, typ := .sort 0 },
      sharing := #[], refs := #[], univs := #[] }
  let mkEmpty (_ : Unit) : RawEnv :=
    { consts := #[], named := #[], blobs := #[], comms := #[] }
  let mkSingle (_ : Unit) : RawEnv :=
    let constAddr := Address.blake3 (ByteArray.mk #[42])
    { consts := #[{ addr := constAddr, const := oneConst }],
      named := #[], blobs := #[], comms := #[] }
  let mkAB (_ : Unit) : RawEnv :=
    let addrA := Address.blake3 "a".toUTF8
    let addrB := Address.blake3 "b".toUTF8
    { consts := #[{ addr := addrA, const := oneConst },
                  { addr := addrB, const := oneConst }],
      named := #[], blobs := #[], comms := #[] }
  let mkBA (_ : Unit) : RawEnv :=
    let addrA := Address.blake3 "a".toUTF8
    let addrB := Address.blake3 "b".toUTF8
    { consts := #[{ addr := addrB, const := oneConst },
                  { addr := addrA, const := oneConst }],
      named := #[], blobs := #[], comms := #[] }
  itBool "empty env merkle root is none" ((mkEmpty ()).merkleRoot == none)
  itBool "empty env: Lean==Rust" (envMerkleRootMatches (mkEmpty ()))
  itBool "single const: Lean==Rust" (envMerkleRootMatches (mkSingle ()))
  itBool "two consts (a,b): Lean==Rust" (envMerkleRootMatches (mkAB ()))
  itBool "two consts (b,a): Lean==Rust" (envMerkleRootMatches (mkBA ()))
  itBool "(a,b) and (b,a) same root"
    ((mkAB ()).merkleRoot == (mkBA ()).merkleRoot)

/-! ## Checked format 4 and versioned storage envelopes -/

/-- The empty env's bytes, with the header byte replaced by `header`. -/
private def emptyEnvWithHeader (header : UInt8) : ByteArray :=
  match serEnv ({} : Env) with
  | .ok bytes => bytes.set! 0 header
  | .error _ => .empty

/-- `r` failed with the readers' format-version error for version `got`. -/
private def versionRejected {α : Type} (r : Except String α) (got : Nat) : Bool :=
  match r with
  | .ok _ => false
  | .error e =>
    (e.splitOn s!"unsupported .ixe envelope version {got}").length > 1

def envHeaderUnits : LSpec.Spec := do
  let mkEmptyBytes (_ : Unit) : ByteArray :=
    match serEnv ({} : Env) with | .ok b => b | .error _ => .empty
  itBool "env header is TagN(4, 0xE, 4) = 0xE4" ((mkEmptyBytes ()).data[0]? == some 0xE4)
  itBool "wireFormatId is ixon-v5" (wireFormatId == "ixon-v5")
  itBool "checked object-format byte remains 4" (Env.OBJECT_FORMAT == 4)
  itBool "Lean reader accepts the version 4 header" ((deEnv (mkEmptyBytes ())).toOption.isSome)
  itBool "Lean reader rejects a version 3 header"
    (versionRejected (deEnv (emptyEnvWithHeader 0xE3)) 3)
  itBool "Lean streaming reader rejects a version 3 header"
    (versionRejected (deEnvVerifiedLazy (emptyEnvWithHeader 0xE3)) 3)
  itBool "Rust reader rejects a version 3 header"
    (versionRejected (deEnvAnon (emptyEnvWithHeader 0xE3)) 3)

/-! ## Envelope versions

Version 4 is the environment envelope without a role binding; version 5 is
the same body after a role-binding header (`Tests.Ix.RoleBinding`). The comms
section is the last one: nothing follows it. -/

private def envelopeCheck (label : String) (ok : Bool) : Except String Unit :=
  if ok then .ok () else .error label

private def readersRefuse (bytes : ByteArray) : Bool :=
  (deEnv bytes).toOption.isNone && (deEnvVerifiedLazy bytes).toOption.isNone &&
    (rsDeEnv bytes).toOption.isNone && (deEnvAnon bytes).toOption.isNone

private def envelopeChecks (definition : Definition) : Except String Unit := do
  let c : Constant := {
    info := .defn definition, sharing := #[], refs := #[], univs := #[] }
  let ca := Address.blake3 (serConstant c)
  let n := Ix.Name.mkStr Ix.Name.mkAnon "EnvelopeA"
  let raw : RawEnv := {
    consts := #[{ addr := ca, const := c }], blobs := #[], comms := #[],
    named := #[{ name := n, addr := ca, constMeta := .empty, hints := some .abbrev }],
    names := #[{ addr := n.getHash, name := n }] }
  let env := raw.toEnv
  let bytes ← serEnv env
  envelopeCheck "v4 bytes agree across writers"
    (bytes == (← rsSerEnvFFI raw) && bytes.data[0]? == some 0xE4)
  let goldenEmpty := runPut do
    putU8 0xE4
    Serialize.put Ix.Merkle.zeroAddress
    putBytes (ByteArray.mk #[0, 0, 0, 0, 0, 1])
    Serialize.put Ix.Name.mkAnon.getHash
    putBytes (ByteArray.mk #[0, 0, 0])
  envelopeCheck "empty v4 bytes retain the legacy layout" ((← serEnv {}) == goldenEmpty)
  let full ← deEnv bytes
  let rust ← rsDeEnv bytes
  let parts ← deEnvVerifiedLazy bytes
  let named ← parts.materializeAllNamed
  let cached ← parts.materializeAll
  for loaded in [full, rust, named, cached] do
    envelopeCheck "full and lazy readers roundtrip" ((← serEnv loaded) == bytes)
  let (s1, s2, s3, s4, s5, s6) := envSectionSizes env
  envelopeCheck "v4 size accounting matches its bytes"
    (67 + s1 + s2 + s3 + s4 + s5 + s6 == bytes.size)
  -- Trailing bytes (among them the two empty counts the earlier binding
  -- envelope wrote after the comms section), truncation, version 6 and a
  -- version-5 tag without a binding header.
  for bad in [bytes ++ ByteArray.mk #[0], bytes ++ ByteArray.mk #[0, 0],
      bytes.extract 0 (bytes.size - 1), bytes.set! 0 0xE6, bytes.set! 0 0xE5] do
    envelopeCheck "readers refuse trailing bytes, truncation and other versions"
      (readersRefuse bad)

/-- Keep the fixture as a parameter so the compiler cannot initialize the
entire closed FFI computation before the selected test runs. -/
private def envelopeUnits (definition : Definition) : Spec :=
  it "envelope: v4 bytes, both writers and readers, malformed controls" do
    let result ← liftM (m := IO) (IO.lazyPure fun _ => envelopeChecks definition)
    discard <| expectOk result

/-! ## The binder-data section

A record ends with its binder-data section. The fixture carries every node
kind: two root blocks, each with a share node, the first with a parameter
list, and the two variants of the sharing entry they name, in order of first
occurrence, the second the sentinel. The Rust crate's `binder_fixture` checks
the same section bytes. -/

def binderFixture : Constant :=
  { info := .defn (Definition.mk .defn .safe {} 3
      (.all (.sort 0) (.share 0)) (.lam (.sort 0) (.share 0)))
    sharing := #[.lam (.sort 0) (.var 0)]
    refs := #[]
    univs := #[.var 0]
    binders := #[
      ⟨false, 0, 0, #[.ifAllZero #[0, 2] {}, .share 0]⟩,
      ⟨false, 1, 0, #[.never {}, .share 1]⟩,
      ⟨true, 0, 0, #[.zero {}]⟩,
      ⟨true, 0, 1, #[.undecided {}]⟩] }

def binderFixtureSection : Array UInt8 :=
  #[4,
    0, 0, 0, 2, 2, 2, 0, 2, 3, 0,
    0, 1, 0, 2, 0, 3, 1,
    1, 0, 0, 1, 1,
    1, 0, 1, 1, 4]

/-- The canonical decoder over a record's own bytes. -/
def canonicalRead (c : Constant) : Bool :=
  let bytes := serConstant c
  (Canonical.deConstant bytes.size loadMaxUnivNodes bytes).toOption == some c

/-- Each form still round-trips; the canonical (local) form rejects it. -/
def noncanonicalSections (_ : Unit) : List (String × Array BinderBlock) :=
  let b := binderFixture.binders
  [("blocks out of order", #[b[1]!, b[0]!, b[2]!, b[3]!]),
   ("a repeated key", b.push b[3]!),
   ("a root block at variant 1", b.set! 1 { b[1]! with variant := 1 }),
   ("an empty parameter list", b.set! 0 { b[0]! with nodes := #[.ifAllZero #[] {}, .share 0] }),
   ("descending parameters", b.set! 0 { b[0]! with nodes := #[.ifAllZero #[2, 0] {}, .share 0] }),
   ("a repeated parameter", b.set! 0 { b[0]! with nodes := #[.ifAllZero #[1, 1] {}, .share 0] }),
   ("a parameter past the level count", b.set! 0 { b[0]! with nodes := #[.ifAllZero #[3] {}, .share 0] }),
   ("an empty block", b.push ⟨true, 0, 2, #[]⟩)]

/-- Each form is canonical (local) and round-trips; only the complete form
rejects it. -/
def incompleteSections (_ : Unit) : List (String × Array BinderBlock) :=
  let b := binderFixture.binders
  [("a variant no share node names", b.push ⟨true, 0, 2, #[.never {}]⟩),
   ("a missing root block", #[b[0]!, b[2]!, b[3]!]),
   ("a missing variant", #[b[0]!, b[1]!, b[2]!]),
   ("variants out of first-occurrence order",
     (b.set! 0 { b[0]! with nodes := #[.ifAllZero #[0, 2] {}, .share 1] }).set! 1
       { b[1]! with nodes := #[.never {}, .share 0] }),
   ("two equal variants", b.set! 3 { b[3]! with nodes := #[.zero {}] }),
   ("a share node at a binder", b.set! 2 { b[2]! with nodes := #[.share 0] }),
   ("a binder node at a share", b.set! 0 { b[0]! with nodes := #[.ifAllZero #[0, 2] {}, .never {}] }),
   ("a node too many", b.set! 2 { b[2]! with nodes := #[.zero {}, .zero {}] }),
   ("a block for an entry that is not shared", b.push ⟨true, 1, 0, #[.never {}]⟩),
   ("no section for a record with binders", #[])]

/-- A projection record carries no binder data. -/
def projectionWithSection (node : BinderNode) : Constant :=
  { info := .dPrj ⟨0, Address.blake3 "block".toUTF8⟩, sharing := #[], refs := #[], univs := #[],
    binders := #[⟨false, 0, 0, #[node]⟩] }

def binderSectionUnits : LSpec.Spec := do
  itBool "section bytes" ((runPut (putBinders binderFixture.binders)).data == binderFixtureSection)
  itBool "the empty section is 0x00" ((runPut (putBinders #[])).data == #[0])
  it "a record ends with its section" do
    let bytes := serConstant binderFixture
    expect ((bytes.extract (bytes.size - binderFixtureSection.size) bytes.size).data
      == binderFixtureSection)
  itBool "record with a section round-trips" (constantSerde binderFixture)
  itBool "record without a section round-trips" (constantSerde { binderFixture with binders := #[] })
  itBool "the fixture's section is canonical" binderFixture.bindersCanonical
  itBool "the fixture's section is complete" binderFixture.bindersComplete
  itBool "the canonical decoder accepts it" (canonicalRead binderFixture)
  itBool "a record without binders and no section is canonical and complete"
    (let c := { binderFixture with
      info := .defn (Definition.mk .defn .safe {} 0 (.sort 0) (.sort 0)), sharing := #[], binders := #[] }
     canonicalRead c && c.bindersComplete)
  for (label, blocks) in noncanonicalSections () do
    let c := { binderFixture with binders := blocks }
    itBool s!"{label}: round-trips" (constantSerde c)
    itBool s!"{label}: not canonical" (!c.bindersCanonical && !canonicalRead c)
  for (label, blocks) in incompleteSections () do
    let c := { binderFixture with binders := blocks }
    itBool s!"{label}: round-trips" (constantSerde c)
    itBool s!"{label}: canonical but not complete"
      (c.bindersCanonical && canonicalRead c && !c.bindersComplete)
  itBool "a projection with a parameter is not canonical"
    (!canonicalRead (projectionWithSection (.ifAllZero #[0] {})))
  itBool "a projection with any section is not canonical"
    (!canonicalRead (projectionWithSection (.never {})))
  itBool "a level count below 2^32 is canonical; 2^32 round-trips and is not"
    (let withLvls (n : Nat) : Constant :=
      { info := .defn (Definition.mk .defn .safe {} n.toUInt64 (.sort 0) (.sort 0)),
        sharing := #[], refs := #[], univs := #[.zero], binders := #[] }
     canonicalRead (withLvls (maxLevelCount - 1)) && constantSerde (withLvls maxLevelCount) &&
       !(withLvls maxLevelCount).bindersCanonical && !canonicalRead (withLvls maxLevelCount))
  it "an unknown node tag is rejected" do
    let bytes := serConstant binderFixture
    let badTag := bytes.set! (bytes.size - binderFixtureSection.size + 5) 5
    expect (deConstant badTag).toOption.isNone
  it "a block kind other than 0 or 1 is rejected" do
    let bytes := serConstant binderFixture
    let badKind := bytes.set! (bytes.size - binderFixtureSection.size + 1) 2
    expect (deConstant badKind).toOption.isNone
  it "a truncated section is rejected" do
    let bytes := serConstant binderFixture
    expect (deConstantExact (bytes.extract 0 (bytes.size - 1))).toOption.isNone
  itBool "section serialization Lean==Rust" (constantSerializationMatches binderFixture)

/-! ## Test Suite (property-based) -/

public def Tests.Ixon.suite : LSpec.Spec := do
  envHeaderUnits
  Tests.Ix.RoleGeneration.units .natDiv
  Tests.Ix.RoleGeneration.artifactUnits .natDiv
  Tests.Ix.RoleArtifactConsumer.units
  Tests.Ix.RolePacking.units
  Tests.Ix.HostAdmission.units
  Tests.Ix.CircuitMeta.units
  Tests.Ix.RoleBinding.units {
    sharing := #[], refs := #[], univs := #[.zero], info := .defn {
      kind := .defn, safety := .safe, lvls := 0, typ := .sort 0, value := .sort 0 } }
  Tests.Ix.RolePublication.units {
    sharing := #[], refs := #[], univs := #[.zero], info := .defn {
      kind := .defn, safety := .safe, lvls := 0, typ := .sort 0, value := .sort 0 } }
  envelopeUnits {
    kind := .defn, safety := .safe, lvls := 0, typ := .sort 0, value := .sort 0 }
  univExactUnits
  univUnits
  exprExactUnits
  exprUnits
  strictExprUnits
  tagNUnits
  exprMetaArenaUnits
  binderSectionUnits
  -- Env unit tests (for debugging serialization)
  envUnitTests
  -- Env serialization comparison unit tests
  envSerializationUnitTests
  -- Env merkle root agreement (Lean vs. Rust FFI)
  envMerkleRootUnitTests
  -- Pure Lean serde roundtrips
  prop "Univ serde roundtrips" fun (u : Univ) => univSerde u
  prop "Expr serde roundtrips" fun (e : Expr) => exprSerde e
  prop "Constant serde roundtrips" fun (c : Constant) => constantSerde c
  prop "Comm serde roundtrips" fun (c : Comm) => commSerde c
  -- Cross-implementation serialization comparison (Lean == Rust)
  prop "Univ serialization Lean==Rust" fun (u : Univ) => univSerializationMatches u
  prop "Expr serialization Lean==Rust" fun (e : Expr) => exprSerializationMatches e
  prop "Constant serialization Lean==Rust" fun (c : Constant) => constantSerializationMatches c
  -- Combined Env serde roundtrip + Lean==Rust decode and strict byte equality
  -- (generated named entries carry full metadata: arena nodes, extension
  -- tables, auxLayout — keeping the metadata wire format in sync).
  prop "Env serde roundtrips and Lean==Rust bytes" fun (raw : RawEnv) => envSerdeAndRustParity raw
  -- Ix 1.0 CommV1 single-block 128 B BLAKE2b-512 checks
  itBool "CommV1 untagged (128 B) & tagged (129 B, 0xE1) round-trip"
    (let c : CommV1 := ⟨AddressV1.b2m16Pure "sec".toUTF8, AddressV1.b2m16Pure "pay".toUTF8⟩
     let u := serCommV1 c
     let t := serCommV1Tagged c
     let okU := match deCommV1 u with | .ok c2 => c2 == c | .error _ => false
     let okT := match deCommV1Tagged t with | .ok c2 => c2 == c | .error _ => false
     u.size == 128 && t.size == 129 && t[0]! == 0xE1
       && okU && okT
       && !(deCommV1Tagged (t.set! 0 0xE2)).isOk
       && !(deCommV1 (u.push 0)).isOk)
  itBool "CommV1.commit uses single-block 128 B ix/comm/v1 (no 129 B spill, disjoint from Merkle node)"
    (let s := AddressV1.b2m16Pure "sec-128".toUTF8
     let p := AddressV1.b2m16Pure "pay-128".toUTF8
     let c : CommV1 := ⟨s, p⟩
     let direct : AddressV1 :=
       ⟨(Ix.Crypto.Blake2b512.hashWithSaltPersonal ByteArray.empty
          Ix.Crypto.Blake2b512.DomainTag.ixComm.personal (s.hash ++ p.hash)).toBytes⟩
     let spill129 : AddressV1 :=
       ⟨(Ix.Crypto.Blake2b512.hashWithSaltPersonal ByteArray.empty
          Ix.Crypto.Blake2b512.DomainTag.ixComm.personal (serCommV1Tagged c)).toBytes⟩
     c.commit == direct && !(c.commit == spill129) && !(c.commit == Ix.Merkle.nodeHashV1 s p))
