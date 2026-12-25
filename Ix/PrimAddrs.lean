module

public import Ix.Address
public import Std.Data.HashSet

/-!
# The canonical primitive addresses (Address-only)

Mirror: crates/common/src/prim_addrs.rs (`PrimAddrs::new()`).

The primitive and reserved-marker content addresses, the Lean parity table,
and their membership set are shared by the resource validator and IxVM claim
harness. They require only the address representation, independently of the
kernel typechecker.
The addresses are hardcoded BLAKE3 hashes matching `PrimAddrs::new()` in
`ix-common`; regenerate them as `docs/kernel.md` describes (`lake exe
ixon-primitives`; `lake test -- --ignored rust-kernel-build-primitives`
prints the table in `PrimAddrs::new` form) and update both tables. The ordered
live comparison is
`Tests.Ix.Kernel.PrimitiveTable` in the `prim-addrs` entry.

`Lean.reduceBool` and `Lean.reduceNat` dispatch by their real content
addresses. `eagerReduce` is a synthetic kernel-only marker: Lean's real
`eagerReduce` compiles to the same canonical content address as `id`, so
address-only dispatch on that real constant would be unsound. The
`pprod`/`pprodMk` addresses support nested-inductive recursor generation.
-/

public section
@[expose] section

namespace Ix

/-- Hardcoded canonical primitive addresses (for lookup in the env). -/
structure PrimAddrs where
  nat : Address
  natZero : Address
  natSucc : Address
  natAdd : Address
  natPred : Address
  natSub : Address
  natMul : Address
  natPow : Address
  natGcd : Address
  natMod : Address
  natDiv : Address
  natBitwise : Address
  natBeq : Address
  natBle : Address
  natLand : Address
  natLor : Address
  natXor : Address
  natShiftLeft : Address
  natShiftRight : Address
  boolType : Address
  boolTrue : Address
  boolFalse : Address
  string : Address
  stringMk : Address
  charType : Address
  charMk : Address
  charOfNat : Address
  stringOfList : Address
  stringToByteArray : Address
  byteArrayEmpty : Address
  list : Address
  listNil : Address
  listCons : Address
  eq : Address
  eqRefl : Address
  quotType : Address
  quotCtor : Address
  quotLift : Address
  quotInd : Address
  reduceBool : Address
  reduceNat : Address
  eagerReduce : Address
  systemPlatformNumBits : Address
  systemPlatformGetNumBits : Address
  subtypeVal : Address
  natDecLe : Address
  natDecEq : Address
  natDecLt : Address
  decidableRec : Address
  decidableIsTrue : Address
  decidableIsFalse : Address
  natLeOfBleEqTrue : Address
  natNotLeOfNotBleEqTrue : Address
  natEqOfBeqEqTrue : Address
  natNeOfBeqEqFalse : Address
  fin : Address
  boolNoConfusion : Address
  int : Address
  intOfNat : Address
  intNegSucc : Address
  intAdd : Address
  intSub : Address
  intMul : Address
  intNeg : Address
  intEmod : Address
  intEdiv : Address
  intBmod : Address
  intBdiv : Address
  intNatAbs : Address
  intPow : Address
  intDecEq : Address
  intDecLe : Address
  intDecLt : Address
  punit : Address
  pprod : Address
  pprodMk : Address
  natRec : Address
  natCasesOn : Address
  bitVec : Address
  bitVecToNat : Address
  bitVecOfNat : Address
  bitVecUlt : Address
  decidableDecide : Address
  ltLt : Address
  ofNatOfNat : Address
  unit : Address
  punitSizeOf1 : Address
  sizeOfSizeOf : Address
  stringBack : Address
  stringUtf8ByteSize : Address
  stringAppend : Address
  stringDecEq : Address

namespace PrimAddrs

def h (hex : String) : Address :=
  let full := if hex.length == 64 then
    "0000000000000000000000000000000000000000000000000000000000000000" ++ hex
  else hex
  (Address.fromString full).getD default

/-- Canonical content-hash addresses, hardcoded from the Ixon-compiled form
    of each primitive (byte-for-byte from Rust `PrimAddrs::new()`).

    `eagerReduce` is intentionally not a compiled Lean content hash — see the
    module doc. -/
def canonical : PrimAddrs where
  nat := h "ee5d424f6fbb5410ce82a4657c586ed8dc57eb2588947578636676e42ed0072b"
  natZero := h "09851a0422a18822447d9785123b46be1d53f1a2d0137992fe16ae693cb3f07d"
  natSucc := h "757ca9ddbbfdfcb939a42c164c435dede6d6d234279f89e1d13668f3ef4d891d"
  natAdd := h "a04e7e6b19f5e48dbb0b53dae24db5dcc1b1a98c8e97551db8fb4b5f4a14caa8"
  natPred := h "b8d8ab1875dbb7fdb150a34988c32d7006204b9506a0ba148f453e5c555bf218"
  natSub := h "f8410bb7b91afaa0cb6f9162faeee2a682e98cde21acf19712380f4e9dbcbf00"
  natMul := h "7e736639472dcc920bdc54d8ff0255a4c03b3c05375eacf08814e341deebd331"
  natPow := h "473d7239744c820ddb45b6ce56d0506734ba90e5699e985444fd7a6647e9b0a0"
  natGcd := h "67d7ee6b70893b2cb583de5e7aaa3d6bcd262d1bfade4e50d14300879c92edf8"
  natMod := h "724d05d36f7ab15477f5f8bd112fb82a51ac6bfcb785b1c4b6d1130940197c60"
  natDiv := h "de28981e34c3f747acded26d1af2702f3d951209d19d4a45a023d4b9e11b4a82"
  natBitwise := h "613428f1f57efacb627722317653284cbe1ff4ce2ac263d6331d4b7123b3850b"
  natBeq := h "dd0668fbe8c2b2a2260e95da62a2bea5df42c670a3e95ccffea03c3a7ffdc1c2"
  natBle := h "a939cc7925834d04a7ced860c5c44484231c9f5c44728d83d55f19c08037f3b4"
  natLand := h "909549deace1f526ca7ac0875e471aa06c9ae98068cb4c18a172cd74db8ec1be"
  natLor := h "8673b383205f1150dc3a9cc9b3ac3e1aec16fd4fbc4ff99cd906b557826641a1"
  natXor := h "5b5ed3a67aa1979f719c8efb66a06ef28cb14a0fddd170f8f385e2dd2e8bb17d"
  natShiftLeft := h "c2a2258d56e14ebdb8c9986365cf0c0f6dfe4128a8faf847dd5e50b4ae7bb310"
  natShiftRight := h "08e48657146ed6a94902994009e2c619411c01aef0ad87d52634388ac39082f0"
  boolType := h "77db82d7052a606eaaf324893161d6989049ef4e0f393e2fe9edaf52f4225ed8"
  boolTrue := h "ef156463a527bfd236472e606b2ccddf73f4585195e365e0430ee3c20921d8cc"
  boolFalse := h "a5fc856de635cfc40ab703eea51cb704dce6985fd7de921f94b8d635e9d3667f"
  string := h "d9619a6766d475be6e1ccd9ad65660411c5e94f17aa38543ae2512ca8d53e272"
  stringMk := h "21f8c1b4b7bf59644bc9abc25e2917cd702a24673bd648923ddfa1c80f56b9c5"
  charType := h "f730fc437187a5bf297d6f68f125ab93a4f15da80eecf8379cef2a5ce3e9b015"
  charMk := h "85f033fda46ae0e305e02bcc83c9f76b04bffb005536a5bc7a15107d57a9c4b6"
  charOfNat := h "81316d5fe9e4a900ebdab5b250b19094fe54ccf8e22d9189ab701e3e528c9a28"
  stringOfList := h "21f8c1b4b7bf59644bc9abc25e2917cd702a24673bd648923ddfa1c80f56b9c5"
  stringToByteArray := h "f43d98f99fb78493f4e3c61d2714f542a060e4637ea2e5157098208111eb287e"
  byteArrayEmpty := h "e2872f038c01610a4f78126ca7abe6573a57f717edf7b990ce01e3d32f60b991"
  list := h "487a90b33c7dcd5f3434aa04338e1a5b290552cbe922eeb59b025b1dcdbf5de0"
  listNil := h "acc4102c8c32f222b755f3f15b5046484ca98618da9a4932143a9711786818fa"
  listCons := h "63cc7dc0943c85e1d79b41c5ca23cbb5e080b67aec17e5c6bfca4fd0073e01ab"
  eq := h "9d3c7bcfcc8f1f1661bce87d371a5da0d5188c1bc05def21d4aa176138c91b10"
  eqRefl := h "54b03dedcfd0b6910e04eb06e402ee285adacfcf388b2cf924abe3b208e07b48"
  quotType := h "c87b29931ce4e002425f8566d1cbf012cb95383f7e7cc3533f5763d63b3f2060"
  quotCtor := h "b38e6ec63d3ac6caa456af698ffaf866e192bd3e84d8092a8415b793a7abb598"
  quotLift := h "abbb9c07b2c466ed630087842844ea0464b95ca0218b2a1ee67907542d443084"
  quotInd := h "2c05f283a450a057bb67a0b44225f478c2d00fbbfd9728b4f8cef6c0f3553cfd"
  reduceBool := h "6f934549cecd15776349147cb2d7b2161caae5ea2af0e5f773bf6e96a34501dd"
  reduceNat := h "9ff7e16f724d7aee1243b6b670cd19c13e153d7a7472789a9b5a6d68224963ab"
  eagerReduce := h "ff00000000000000000000000000000000000000000000000000000000000003"
  systemPlatformNumBits := h "7984aff2c623559abf205435ff3a193e4e8a1339c4d2db4f7fc4301840f121b4"
  systemPlatformGetNumBits := h "e8b0ce9336fdebfe436dc9ef0bf8141a137dce0533ef15d544295567fcae2054"
  subtypeVal := h "8289d019f214f560cfe57247da921a2cdfab41172cf3b56376c3a06e5edff08d"
  natDecLe := h "0ffdfb20326e985a992836ac4efe51e5d1fba929b4597ce4700a608eb39707b0"
  natDecEq := h "fc60d2effc44277e451d20c4ccc9b0387063b10eaeac21bf5e1b37018613c9de"
  natDecLt := h "9818e55e3c6e631c4951a8bba35260bdce9b825608ac92ffb7a338711bc4b2a7"
  decidableRec := h "fdeab48b35df36aeb30fe98790c2aa55b8e07c8a6e5bc181b9657fd9baacf974"
  decidableIsTrue := h "e8cbabcc064bf6132553aa1e8b55968e03c825f8d8cc942df7cbba0925ddb205"
  decidableIsFalse := h "c73f49d6c73837c4976d37710f5aafe3c7626eec4d1e893f804f480acd181ac9"
  natLeOfBleEqTrue := h "9648c8fade1402c8b4e05e7280d56ffdb6485a5b12c053eb409ddb2abe64d49e"
  natNotLeOfNotBleEqTrue := h "47be72026cd031236a38d19bf7891e17e6b72b57347221a9f31d2500374bb1ce"
  natEqOfBeqEqTrue := h "d464a3b9c60c79f1c15c42ba3ecd64f2aa9db4dc466dbeff9c2f7f8c6fe2f809"
  natNeOfBeqEqFalse := h "680e71feb2d9ffab6d006358e66264c3898792eac445696061cdcd78e8e65c1e"
  fin := h "638ff947a118e46c15195a4c6fb4dbe00f69beddefe9ba80e64fc31fe7de140f"
  boolNoConfusion := h "1173d7b6f2bd5f453467d131f67d29e1f1f5a43a61262e1e8036bdb9e1ab640d"
  int := h "35597c7bd15920710c3e00596c6e31ee24a496beb5f61efaeb356dd9e4b2d9f4"
  intOfNat := h "7f2fc3d5811ae7540af7cd6943abed4e822e4939f8d73bc4cda4985ba2653503"
  intNegSucc := h "1c49eff96dc8bbc4d9d0f3faa21b3d90a67fe7ba5e0d6d5abcdef0013a683825"
  intAdd := h "514e4a1d06a0a11bc0de8e7723e56cf92402ea91914970c71666a2723d0a8948"
  intSub := h "5c0921619ad0e89e59589e4ee62da332382217da03df9978d81dc713724edc02"
  intMul := h "88f54e211e3d65e4e64ba847a24db743109268f1459724b3d50b8dbacfa2ac4d"
  intNeg := h "93670808b6171d82d973d9e607cb056474a384ce0d3c10b87f3925d05436629f"
  intEmod := h "2ce0a3a00231981c21c87655b98d6364e171591ca3ca71dc7b2109db6c7211d9"
  intEdiv := h "9c8e862aba5ab52c7c9135df1dda5b5a57718bb6b907c4360d857e0065343563"
  intBmod := h "044d7d889f966d770711406a3c0df8af47ea9933e0f3ce0d2bdb346a57035e44"
  intBdiv := h "2c2ef40da9cea74972fa13d17b5ec3841fea91c5677a6f579c3ac69e67528707"
  intNatAbs := h "9dff1da5f30f3cca942bbfce551d8e0a4d1f13d946ea1ef44c478ea3257551c1"
  intPow := h "46cfb09726a3632e012437660437562edea4df39b8d43a811623c53d90da014d"
  intDecEq := h "98f18a873f25e8047b179d540636329f8f97174fad19f554e94c263f6559291f"
  intDecLe := h "f536bb4fc092404d6dcc5f8cb36f3abf96579a1f1f70aea910fc530adccd2848"
  intDecLt := h "b2464de60d38a47446c49ac3eb5b008b60a5dda9d719ded4368f4540b4321ecb"
  punit := h "1f24b345045e83033dc57342cdd3bd2842d1c3a2c04b193c409873becb75b414"
  pprod := h "02944ab961161c59fe9f4bf62fd114344a79229f604aeb649440c53a9cfc3de9"
  pprodMk := h "0980754525afb7a32e274bef06865a7b03bab07b8343ca334e16ab8049baa6ff"
  natRec := h "a37d28a22a02cd33b3c87380f45c8990c95cce53f154ad332a9cb5f9b1638753"
  natCasesOn := h "4c2eb46bd344dd88dd451538be890ecc4734373b8aeaf13b671c970570949109"
  bitVec := h "805395dc5aee5c43d794dc1fdf6015886d19c78d4ecc57c51685456c1685cce6"
  bitVecToNat := h "2e42823b21abae43f4c0624983662038e4ef9c01e8eeb6d39ec5253b24b2b8db"
  bitVecOfNat := h "175ba497e56e374d9f15daf24c42b02d1670e724a0e34ae9b1e9c77659bbe728"
  bitVecUlt := h "3b998e8e5df761fc96420625171956396536f490ebcb71257eec5144c805b1fb"
  decidableDecide := h "92801abd3918d9d1f5a0976743339a518fc1d9e1adbe93557cb32f115b0084d3"
  ltLt := h "0eeab75a4c4d71e2f7f745ab54fd64a9ce45e9f506ef09f3312711c4619fd178"
  ofNatOfNat := h "8c074cca466bf7a3a5ec2b1f0c11886da5d003837d3b29ca4973b89ab01e0382"
  unit := h "585e362473d1a5811630ce9ce11b21868b6053a1419e7e3e637d8fb8fb0f9fce"
  punitSizeOf1 := h "2f546e3974f2ab35d4cb8e2a452b0c7fc24f6e515cec781744ee78d52fd0fdf0"
  sizeOfSizeOf := h "7c51fbcfd57ae985f7f6845874da7c171aa7edceef4daee875eb53899d4685cd"
  stringBack := h "e57ef8c980a106a930a160739f638fafbdb0581edb8d33e7f127984c57879ecf"
  stringUtf8ByteSize := h "8b9fe10d4c1db6bc6cbe23e43524e90d9e90163de96c5d1ecb624e43509811c0"
  stringAppend := h "807fb1cfd18815263994cdc7d5b2631ab7dfe1974ffc3bb3d89dfec3f1d39bb5"
  stringDecEq := h "eb18229d882c2d810cdfd7af2a57140671422d9f32be96d6b3542fb5da2502b3"

/-- Addresses reserved for kernel-only reduction markers. These are not Lean
    constants and must never be accepted as user environment entries. -/
def reservedMarkerAddrs : Array (String × Address) :=
  #[("eager_reduce", canonical.eagerReduce)]

/-- `(lean_name, canonical_address_hex)` pairs in the same order as Rust's
    `PrimAddrs::lean_parity_table()` / the `kernelPrimitives` list. Used by
    the parity test against `rs_prim_addrs_canonical`. -/
def leanParityTable : Array (String × Address) :=
  let p := canonical
  #[
    ("Nat", p.nat),
    ("Nat.zero", p.natZero),
    ("Nat.succ", p.natSucc),
    ("Nat.add", p.natAdd),
    ("Nat.pred", p.natPred),
    ("Nat.sub", p.natSub),
    ("Nat.mul", p.natMul),
    ("Nat.pow", p.natPow),
    ("Nat.gcd", p.natGcd),
    ("Nat.mod", p.natMod),
    ("Nat.div", p.natDiv),
    ("Nat.bitwise", p.natBitwise),
    ("Nat.beq", p.natBeq),
    ("Nat.ble", p.natBle),
    ("Nat.land", p.natLand),
    ("Nat.lor", p.natLor),
    ("Nat.xor", p.natXor),
    ("Nat.shiftLeft", p.natShiftLeft),
    ("Nat.shiftRight", p.natShiftRight),
    ("Bool", p.boolType),
    ("Bool.true", p.boolTrue),
    ("Bool.false", p.boolFalse),
    ("String", p.string),
    ("String.mk", p.stringMk),
    ("Char", p.charType),
    ("Char.mk", p.charMk),
    ("Char.ofNat", p.charOfNat),
    ("String.ofList", p.stringOfList),
    ("List", p.list),
    ("List.nil", p.listNil),
    ("List.cons", p.listCons),
    ("Eq", p.eq),
    ("Eq.refl", p.eqRefl),
    ("Quot", p.quotType),
    ("Quot.mk", p.quotCtor),
    ("Quot.lift", p.quotLift),
    ("Quot.ind", p.quotInd),
    ("Lean.reduceBool", p.reduceBool),
    ("Lean.reduceNat", p.reduceNat),
    ("eagerReduce", p.eagerReduce),
    ("System.Platform.numBits", p.systemPlatformNumBits),
    ("System.Platform.getNumBits", p.systemPlatformGetNumBits),
    ("Subtype.val", p.subtypeVal),
    ("String.toByteArray", p.stringToByteArray),
    ("ByteArray.empty", p.byteArrayEmpty),
    ("Nat.decLe", p.natDecLe),
    ("Nat.decEq", p.natDecEq),
    ("Nat.decLt", p.natDecLt),
    ("Decidable.rec", p.decidableRec),
    ("Decidable.isTrue", p.decidableIsTrue),
    ("Decidable.isFalse", p.decidableIsFalse),
    ("Nat.le_of_ble_eq_true", p.natLeOfBleEqTrue),
    ("Nat.not_le_of_not_ble_eq_true", p.natNotLeOfNotBleEqTrue),
    ("Nat.eq_of_beq_eq_true", p.natEqOfBeqEqTrue),
    ("Nat.ne_of_beq_eq_false", p.natNeOfBeqEqFalse),
    ("Fin", p.fin),
    ("Bool.noConfusion", p.boolNoConfusion),
    ("Int", p.int),
    ("Int.ofNat", p.intOfNat),
    ("Int.negSucc", p.intNegSucc),
    ("Int.add", p.intAdd),
    ("Int.sub", p.intSub),
    ("Int.mul", p.intMul),
    ("Int.neg", p.intNeg),
    ("Int.emod", p.intEmod),
    ("Int.ediv", p.intEdiv),
    ("Int.bmod", p.intBmod),
    ("Int.bdiv", p.intBdiv),
    ("Int.natAbs", p.intNatAbs),
    ("Int.pow", p.intPow),
    ("Int.decEq", p.intDecEq),
    ("Int.decLe", p.intDecLe),
    ("Int.decLt", p.intDecLt),
    ("PUnit", p.punit),
    ("PProd", p.pprod),
    ("PProd.mk", p.pprodMk),
    ("Nat.rec", p.natRec),
    ("Nat.casesOn", p.natCasesOn),
    ("BitVec", p.bitVec),
    ("BitVec.toNat", p.bitVecToNat),
    ("BitVec.ofNat", p.bitVecOfNat),
    ("BitVec.ult", p.bitVecUlt),
    ("Decidable.decide", p.decidableDecide),
    ("LT.lt", p.ltLt),
    ("OfNat.ofNat", p.ofNatOfNat),
    ("Unit", p.unit),
    ("PUnit._sizeOf_1", p.punitSizeOf1),
    ("SizeOf.sizeOf", p.sizeOfSizeOf),
    ("String.back", p.stringBack),
    ("String.utf8ByteSize", p.stringUtf8ByteSize),
    ("String.append", p.stringAppend),
    ("String.decEq", p.stringDecEq)
  ]

end PrimAddrs

/-- If `addr` is a reserved kernel marker, its diagnostic name. -/
def reservedMarkerName (addr : Address) : Option String :=
  PrimAddrs.reservedMarkerAddrs.findSome? fun (name, marker) =>
    if marker == addr then some name else none

/-- Membership set over every hardcoded primitive and reserved-marker
    address (built once at module init from `leanParityTable` +
    `reservedMarkerAddrs`).

    The IxVM claim harness (`IxVM.ClaimHarness.closureFrom` and its
    siblings) seeds a claim's byte scope with the members an environment
    carries: the kernel can reference them without any `Constant.refs`
    naming them. Membership grants no semantics: every constant a native
    rule recognizes or builds is a role, read through the claim's role
    binding and validated against its specification. -/
def primAddrSet : Std.HashSet Address := Id.run do
  let mut s : Std.HashSet Address :=
    Std.HashSet.emptyWithCapacity (PrimAddrs.leanParityTable.size + 4)
  for (_, a) in PrimAddrs.leanParityTable do
    s := s.insert a
  for (_, a) in PrimAddrs.reservedMarkerAddrs do
    s := s.insert a
  return s

/-! ## `Ix 1.0` Primitive Address Table (`PrimAddrsV1`, 64-byte `B2M16`) -/

/-- Canonical `Ix 1.0` primitive address table over 64-byte `B2M16` [`AddressV1`].
Refuses missing entries, duplicate names, wrong widths, and zero digests
(no silent fallback to legacy `v0.5` BLAKE3 addresses). -/
structure PrimAddrsV1 where
  entries : Array (String × AddressV1)
  deriving BEq, Repr, Inhabited

namespace PrimAddrsV1

/-- Ordered required primitive names matching `PrimAddrs.leanParityTable`. -/
def requiredNames : Array String :=
  PrimAddrs.leanParityTable.map (·.1)

/-- Build a `PrimAddrsV1` strictly from `(name, AddressV1)` pairs. -/
def ofPairs (pairs : Array (String × AddressV1)) : Except String PrimAddrsV1 := do
  let mut table : Std.HashMap String AddressV1 := Std.HashMap.emptyWithCapacity pairs.size
  for (name, addr) in pairs do
    if addr.hash.size != 64 then
      throw s!"PrimAddrsV1: address for `{name}` has {addr.hash.size} bytes, expected 64"
    if addr == AddressV1.zero then
      throw s!"PrimAddrsV1: zero address rejected for `{name}`"
    if table.contains name then
      throw s!"PrimAddrsV1: duplicate entry for `{name}`"
    table := table.insert name addr
  let mut out : Array (String × AddressV1) := Array.mkEmpty requiredNames.size
  for name in requiredNames do
    match table.get? name with
    | some addr => out := out.push (name, addr)
    | none => throw s!"PrimAddrsV1: missing required primitive `{name}`"
  return { entries := out }

/-- Look up a `v1.0` primitive address by canonical constant name. -/
def get? (p : PrimAddrsV1) (name : String) : Option AddressV1 :=
  p.entries.findSome? fun (k, v) => if k == name then some v else none

/-- Migrate every `v0.5` primitive address through an explicit `old -> new` map. -/
def migrateFromV05 (lookup : Address → Option AddressV1) : Except String PrimAddrsV1 := do
  let mut pairs : Array (String × AddressV1) := Array.mkEmpty PrimAddrs.leanParityTable.size
  for (name, a05) in PrimAddrs.leanParityTable do
    match lookup a05 with
    | some a10 => pairs := pairs.push (name, a10)
    | none => throw s!"PrimAddrsV1: unmapped v0.5 primitive `{name}` ({a05})"
  ofPairs pairs

end PrimAddrsV1

end Ix

end
end
