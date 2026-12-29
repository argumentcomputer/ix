/-
  Ix.Frontend.ImportManifestV2: `Ix 0.7` ("Gauss") Extended Import Manifest with
  `B2M16`-Committed `irRoot` (`IrBundleV1`), `extRoot` (Parser/Macro/Simp/Grind Extensions),
  Module Visibility Map (`VisibilityEntry`), Safe `set_option` Allowlist & `pinnedOptions`,
  Canonical Binary Wire Codec, and Machine-Checked Round-Trip Proof (`importManifestV2_roundtrip`).

  100% additive — leaves `ImportManifest.lean` (`ImportManifestV1`) completely frozen for `0.6`!
  Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`,
  strictly `[propext, Classical.choice, Quot.sound]`.
-/
module

public import Ix.Frontend.ImportManifest
public import Ix.Frontend.Visibility

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.ImportManifestV2

open _root_.Ix
open _root_.Ix.Merkle
open _root_.Ix.Frontend
open _root_.Ix.Frontend.Parser
open _root_.Ix.Frontend.ImportManifest
open _root_.Ix.Frontend.Visibility

/-! ## Section 1: `OptionVal` & Safe `set_option` Allowlist -/

/-- Typed value for a `set_option` directive pinned in `ImportManifestV2`. -/
inductive OptionVal where
  | ofBool (b : Bool)
  | ofNat (n : Nat)
  | ofString (s : String)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Kernel-reducible UTF-8 byte-list prefix check (so `by decide` proofs reduce directly!). -/
def byteListHasPrefix : List UInt8 → List UInt8 → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => x == y && byteListHasPrefix xs ys

/-- Kernel-reducible UTF-8 byte-list substring check (so `by decide` proofs reduce directly!). -/
def byteListHasSubstr : List UInt8 → List UInt8 → Bool
  | _, [] => true
  | [], _ :: _ => false
  | xs@(_ :: tail), needle =>
    byteListHasPrefix xs needle || byteListHasSubstr tail needle

/-- Kernel-reducible `String` prefix check over `.toUTF8.data.toList`. -/
def strHasPrefixBytes (s pref : String) : Bool :=
  byteListHasPrefix s.toUTF8.data.toList pref.toUTF8.data.toList

/-- Kernel-reducible `String` substring check over `.toUTF8.data.toList`. -/
def strHasSubstrBytes (haystack needle : String) : Bool :=
  byteListHasSubstr haystack.toUTF8.data.toList needle.toUTF8.data.toList

/-- Explicitly hard-banned option keys that undermine Pollack Defense 1 or kernel/elaborator
    determinism and soundness (`autoImplicit`, `relaxedAutoImplicit`, `debug.*`, `compiler.*`,
    and any `unsafe` option). -/
def isExplicitlyBannedOption (name : String) : Bool :=
  name == "autoImplicit" ||
  name == "relaxedAutoImplicit" ||
  name == "debug" || strHasPrefixBytes name "debug." ||
  name == "compiler" || strHasPrefixBytes name "compiler." ||
  name == "unsafe" || strHasPrefixBytes name "unsafe." ||
  strHasSubstrBytes name "unsafe"

/-- Strict fail-closed allowlist of safe `set_option` keys permitted in `Ix 0.7` Mathlib-compatible
    elaboration (`maxSynthPendingDepth`, `backward.isDefEq.respectTransparency*`,
    `backward.defeqAttrib.useBackward`, `backward.privateInPublic*`,
    `backward.inferInstanceAs.wrap.instances`, `quotPrecheck`, `genSizeOfSpec`, `genInjectivity`,
    `maxRecDepth`, `maxHeartbeats`, `pp.*`, `linter.*` — covering 99%+ of all Mathlib `set_option`
    occurrences while keeping `autoImplicit`/`relaxedAutoImplicit`/`debug.*`/`compiler.*`/`unsafe*`
    hard-banned!). Every unlisted or explicitly banned key is rejected! -/
def isAllowlistedSafeOption (name : String) : Bool :=
  !isExplicitlyBannedOption name && (
    name == "maxSynthPendingDepth" ||
    name == "maxRecDepth" ||
    name == "maxHeartbeats" ||
    name == "backward.isDefEq.respectTransparency" ||
    name == "backward.isDefEq.respectTransparency.types" ||
    name == "backward.isDefEq.respectTransparency.smartUnfolding" ||
    name == "backward.isDefEq.respectTransparency.instanceSearchTypes" ||
    name == "backward.defeqAttrib.useBackward" ||
    name == "backward.privateInPublic" ||
    name == "backward.privateInPublic.warn" ||
    name == "backward.inferInstanceAs.wrap.instances" ||
    name == "quotPrecheck" ||
    name == "genSizeOfSpec" ||
    name == "genInjectivity" ||
    (strHasPrefixBytes name "pp." && name.toUTF8.size > 3) ||
    (strHasPrefixBytes name "linter." && name.toUTF8.size > 7)
  )

/-- Validate a single `(optionName, optionVal)` entry against the safe `set_option` allowlist,
    UTF-8 safety, and expected value type/bounds. -/
def validateSafeOptionEntry (name : String) (val : OptionVal) : Except String Unit := do
  unless Sym.validateUtf8SourceSafe (Sym.ofString name) do
    throw "Pollack Defense 2: banned UTF-8/bidi/invisible character in option name"
  if isExplicitlyBannedOption name then
    throw s!"Pollack Defense 1: option '{name}' is hard-banned"
  unless isAllowlistedSafeOption name do
    throw s!"VerifyElabV2: option '{name}' is not in the safe set_option allowlist"
  match name, val with
  | "maxSynthPendingDepth", .ofNat n =>
    unless n ≤ 32 do
      throw s!"VerifyElabV2: maxSynthPendingDepth={n} exceeds safe bound 32"
  | "maxSynthPendingDepth", _ =>
    throw "VerifyElabV2: maxSynthPendingDepth requires a Nat value"
  | "maxRecDepth", .ofNat n =>
    unless n > 0 && n ≤ 1000000 do
      throw s!"VerifyElabV2: maxRecDepth={n} out of safe bounds (1..1000000)"
  | "maxRecDepth", _ =>
    throw "VerifyElabV2: maxRecDepth requires a Nat value"
  | "maxHeartbeats", .ofNat _ => pure ()
  | "maxHeartbeats", _ =>
    throw "VerifyElabV2: maxHeartbeats requires a Nat value"
  | "backward.isDefEq.respectTransparency", .ofBool _ => pure ()
  | "backward.isDefEq.respectTransparency", _ =>
    throw "VerifyElabV2: backward.isDefEq.respectTransparency requires a Bool value"
  | "backward.isDefEq.respectTransparency.types", .ofBool _ => pure ()
  | "backward.isDefEq.respectTransparency.types", _ =>
    throw "VerifyElabV2: backward.isDefEq.respectTransparency.types requires a Bool value"
  | "backward.isDefEq.respectTransparency.smartUnfolding", .ofBool _ => pure ()
  | "backward.isDefEq.respectTransparency.smartUnfolding", _ =>
    throw "VerifyElabV2: backward.isDefEq.respectTransparency.smartUnfolding requires a Bool value"
  | "backward.isDefEq.respectTransparency.instanceSearchTypes", .ofBool _ => pure ()
  | "backward.isDefEq.respectTransparency.instanceSearchTypes", _ =>
    throw "VerifyElabV2: backward.isDefEq.respectTransparency.instanceSearchTypes requires a Bool value"
  | "backward.defeqAttrib.useBackward", .ofBool _ => pure ()
  | "backward.defeqAttrib.useBackward", _ =>
    throw "VerifyElabV2: backward.defeqAttrib.useBackward requires a Bool value"
  | "backward.privateInPublic", .ofBool _ => pure ()
  | "backward.privateInPublic", _ =>
    throw "VerifyElabV2: backward.privateInPublic requires a Bool value"
  | "backward.privateInPublic.warn", .ofBool _ => pure ()
  | "backward.privateInPublic.warn", _ =>
    throw "VerifyElabV2: backward.privateInPublic.warn requires a Bool value"
  | "backward.inferInstanceAs.wrap.instances", .ofBool _ => pure ()
  | "backward.inferInstanceAs.wrap.instances", _ =>
    throw "VerifyElabV2: backward.inferInstanceAs.wrap.instances requires a Bool value"
  | "quotPrecheck", .ofBool _ => pure ()
  | "quotPrecheck", _ =>
    throw "VerifyElabV2: quotPrecheck requires a Bool value"
  | "genSizeOfSpec", .ofBool _ => pure ()
  | "genSizeOfSpec", _ =>
    throw "VerifyElabV2: genSizeOfSpec requires a Bool value"
  | "genInjectivity", .ofBool _ => pure ()
  | "genInjectivity", _ =>
    throw "VerifyElabV2: genInjectivity requires a Bool value"
  | _, .ofString s =>
    unless Sym.validateUtf8SourceSafe (Sym.ofString s) do
      throw s!"Pollack Defense 2: banned UTF-8/bidi/invisible character in option '{name}' value"
  | _, _ => pure ()

theorem isAllowlistedSafeOption_backward_defeqAttrib_true :
    isAllowlistedSafeOption "backward.defeqAttrib.useBackward" = true := by
  decide

theorem isAllowlistedSafeOption_backward_privateInPublic_true :
    isAllowlistedSafeOption "backward.privateInPublic" = true := by
  decide

theorem isAllowlistedSafeOption_backward_privateInPublic_warn_true :
    isAllowlistedSafeOption "backward.privateInPublic.warn" = true := by
  decide

theorem isAllowlistedSafeOption_autoImplicit_false :
    isAllowlistedSafeOption "autoImplicit" = false := by
  decide

theorem isAllowlistedSafeOption_relaxedAutoImplicit_false :
    isAllowlistedSafeOption "relaxedAutoImplicit" = false := by
  decide

theorem isAllowlistedSafeOption_of_banned {name : String}
    (hb : isExplicitlyBannedOption name = true) :
    isAllowlistedSafeOption name = false := by
  unfold isAllowlistedSafeOption
  simp [hb]

theorem validateSafeOptionEntry_rejects_banned {name : String} {val : OptionVal}
    (hb : isExplicitlyBannedOption name = true) :
    ∃ err, validateSafeOptionEntry name val = .error err := by
  unfold validateSafeOptionEntry
  by_cases hutf : Sym.validateUtf8SourceSafe (Sym.ofString name) = true
  · simp only [hutf, hb, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    exact ⟨_, rfl⟩
  · simp only [hutf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    exact ⟨_, rfl⟩

theorem validateSafeOptionEntry_rejects_autoImplicit (val : OptionVal) :
    ∃ err, validateSafeOptionEntry "autoImplicit" val = .error err :=
  validateSafeOptionEntry_rejects_banned (by decide)

theorem validateSafeOptionEntry_rejects_relaxedAutoImplicit (val : OptionVal) :
    ∃ err, validateSafeOptionEntry "relaxedAutoImplicit" val = .error err :=
  validateSafeOptionEntry_rejects_banned (by decide)

/-! ## Section 2: `ImportManifestV2` Structure & Well-Formedness -/

/-- `Ix 0.7` ("Gauss") extended import manifest building cleanly on frozen `ImportManifestV1`. -/
structure ImportManifestV2 where
  /-- Frozen `Ix 0.6` `ImportManifestV1` (sorted symbol dir, authenticated `IxParserEnv`,
      sorted TC/coercion buckets, `RoleTableV6` digest, `autoImplicitAllowed = false`). -/
  base          : ImportManifestV1
  /-- Optional 64-byte `B2M16` root of an authenticated `IrBundleV1` (for Tier-2 `MetaIr`). -/
  irRoot        : Option AddressV1 := none
  /-- Optional 64-byte `B2M16` root of authenticated parser/macro/simp/grind extension snapshots. -/
  extRoot       : Option AddressV1 := none
  /-- Lean 4.35–4.37 module visibility map (`ExportVisibility`, `ExportForm`, realization metadata). -/
  visibilityMap : List VisibilityEntry := []
  /-- Manifest-pinned safe `set_option` configuration entries. -/
  pinnedOptions : List (String × OptionVal) := []
  deriving BEq, Repr, Inhabited

namespace ImportManifestV2

/-- Structural wire well-formedness: every embedded `AddressV1` has exact width `64` bytes. -/
def WF (m : ImportManifestV2) : Prop :=
  m.base.dirRoot.hash.size = 64 ∧
  m.base.parserEnvRoot.hash.size = 64 ∧
  m.base.tcRoot.hash.size = 64 ∧
  m.base.roleTableDigest.hash.size = 64 ∧
  (∀ a, m.irRoot = some a → a.hash.size = 64) ∧
  (∀ a, m.extRoot = some a → a.hash.size = 64)

/-- Build a `VisibilityEnv` from `m.visibilityMap` for verifying module `currModule`. -/
def toVisibilityEnv (m : ImportManifestV2) (currModule : String)
    (isModuleFile : Bool := true)
    (accesses : List ModuleAccess := [])
    (hiddenTargets : List String := []) : VisibilityEnv :=
  { currModule
    isModuleFile
    moduleAccesses := accesses
    entries := m.visibilityMap
    hiddenTargets }

end ImportManifestV2

/-! ## Section 3: Canonical Binary Wire Codec (`List UInt8` Core + `ByteArray` API) -/

/-- Distinct 4-byte wire header for `ImportManifestV2` (`[0x49, 0x4D, 0x56, 0x32]` = `"IMV2"`). -/
def MANIFEST_V2_MAGIC : List UInt8 := [0x49, 0x4D, 0x56, 0x32]

/-- Canonical base-128 LEB128 varint encoder for arbitrary `Nat` (bijective, no `< 2^64` cap!). -/
def encodeVarNat (n : Nat) : List UInt8 :=
  if h : n < 128 then
    [UInt8.ofNat n]
  else
    UInt8.ofNat ((n % 128) + 128) :: encodeVarNat (n / 128)
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (by decide)

/-- Canonical base-128 LEB128 varint decoder rejecting non-canonical trailing zeros. -/
def decodeVarNatAux : Nat → List UInt8 → Except String (Nat × List UInt8)
  | 0, _ => .error "ImportManifestV2: varint fuel exhausted"
  | _ + 1, [] => .error "ImportManifestV2: unexpected EOF in varint"
  | fuel + 1, b :: rest =>
    if b.toNat < 128 then
      .ok (b.toNat, rest)
    else
      match decodeVarNatAux fuel rest with
      | .error e => .error e
      | .ok (hi, tail) =>
        if hi == 0 then
          .error "ImportManifestV2: non-canonical varint trailing zero"
        else
          .ok ((b.toNat - 128) + 128 * hi, tail)

def decodeVarNat (bs : List UInt8) : Except String (Nat × List UInt8) :=
  decodeVarNatAux (bs.length + 1) bs

private theorem decodeVarNatAux_encodeVarNat (n : Nat) (tail : List UInt8) (fuel : Nat)
    (hfuel : fuel ≥ (encodeVarNat n).length) :
    decodeVarNatAux fuel (encodeVarNat n ++ tail) = .ok (n, tail) := by
  induction n using Nat.strongRecOn generalizing fuel with
  | ind n ih =>
    unfold encodeVarNat
    split
    · rename_i hlt
      cases fuel with
      | zero =>
        simp only [encodeVarNat, hlt, ↓reduceDIte, List.length_cons, List.length_nil] at hfuel
        omega
      | succ f =>
        simp only [List.cons_append, List.nil_append, decodeVarNatAux]
        have hbn : (UInt8.ofNat n).toNat = n := by
          simp only [UInt8.toNat_ofNat']; omega
        simp [hbn, hlt]
    · rename_i hge
      have hlen : (encodeVarNat n).length = (encodeVarNat (n / 128)).length + 1 := by
        conv => lhs; unfold encodeVarNat
        simp [hge]
      cases fuel with
      | zero => omega
      | succ f =>
        have hf' : f ≥ (encodeVarNat (n / 128)).length := by omega
        have hdivLt : n / 128 < n := Nat.div_lt_self (by omega) (by decide)
        have hdivPos : n / 128 ≠ 0 := by omega
        have hrec := ih (n / 128) hdivLt f hf'
        simp only [List.cons_append, decodeVarNatAux]
        have hbyte : (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 := by
          simp only [UInt8.toNat_ofNat']; omega
        have hnotlt : ¬ (n % 128 + 128 < 128) := by omega
        have hbeq0 : (n / 128 == 0) = false := beq_false_of_ne hdivPos
        simp only [hbyte, hnotlt, ↓reduceIte, hrec, hbeq0, Bool.false_eq_true]
        have heq : (n % 128 + 128 - 128) + 128 * (n / 128) = n := by omega
        rw [heq]

theorem decodeVarNat_encodeVarNat (n : Nat) (tail : List UInt8) :
    decodeVarNat (encodeVarNat n ++ tail) = .ok (n, tail) := by
  unfold decodeVarNat
  apply decodeVarNatAux_encodeVarNat
  simp [List.length_append]
  omega

/-- Take exactly `k` bytes from a `List UInt8`, returning `(taken, rest)`. -/
def takeExactBytes : Nat → List UInt8 → Except String (List UInt8 × List UInt8)
  | 0, bs => .ok ([], bs)
  | _ + 1, [] => .error "ImportManifestV2: unexpected EOF while reading fixed bytes"
  | k + 1, b :: rest => do
    let (xs, tail) ← takeExactBytes k rest
    pure (b :: xs, tail)

theorem takeExactBytes_append (xs tail : List UInt8) :
    takeExactBytes xs.length (xs ++ tail) = .ok (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons, List.cons_append, takeExactBytes, ih, bind, Except.bind,
      pure, Except.pure]

def encodeBoolByte (b : Bool) : List UInt8 :=
  [if b then 1 else 0]

def decodeBoolByte : List UInt8 → Except String (Bool × List UInt8)
  | 0 :: rest => .ok (false, rest)
  | 1 :: rest => .ok (true, rest)
  | b :: _    => .error s!"ImportManifestV2: invalid Bool byte {b}"
  | []        => .error "ImportManifestV2: unexpected EOF reading Bool"

theorem decodeBoolByte_encodeBoolByte (b : Bool) (tail : List UInt8) :
    decodeBoolByte (encodeBoolByte b ++ tail) = .ok (b, tail) := by
  cases b <;> rfl

def encodeAddr64Bytes (a : AddressV1) : List UInt8 :=
  a.hash.data.toList

def decodeAddr64Bytes (bs : List UInt8) : Except String (AddressV1 × List UInt8) := do
  let (chunk, tail) ← takeExactBytes 64 bs
  pure (⟨ByteArray.mk (Array.mk chunk)⟩, tail)

theorem decodeAddr64Bytes_encodeAddr64Bytes (a : AddressV1) (hsz : a.hash.size = 64)
    (tail : List UInt8) :
    decodeAddr64Bytes (encodeAddr64Bytes a ++ tail) = .ok (a, tail) := by
  unfold decodeAddr64Bytes encodeAddr64Bytes
  have hlen : a.hash.data.toList.length = 64 := by
    rw [Array.length_toList]; exact hsz
  rw [← hlen, takeExactBytes_append]
  cases a with
  | mk h =>
    cases h with
    | mk d =>
      cases d with
      | mk l => rfl

def encodeOptAddr64Bytes : Option AddressV1 → List UInt8
  | none   => [0]
  | some a => 1 :: encodeAddr64Bytes a

def decodeOptAddr64Bytes : List UInt8 → Except String (Option AddressV1 × List UInt8)
  | 0 :: rest => .ok (none, rest)
  | 1 :: rest => do
    let (a, tail) ← decodeAddr64Bytes rest
    pure (some a, tail)
  | t :: _ => .error s!"ImportManifestV2: invalid Option AddressV1 tag {t}"
  | []     => .error "ImportManifestV2: unexpected EOF reading Option AddressV1"

theorem decodeOptAddr64Bytes_encodeOptAddr64Bytes (oa : Option AddressV1)
    (hsz : ∀ a, oa = some a → a.hash.size = 64) (tail : List UInt8) :
    decodeOptAddr64Bytes (encodeOptAddr64Bytes oa ++ tail) = .ok (oa, tail) := by
  cases oa with
  | none => rfl
  | some a =>
    unfold encodeOptAddr64Bytes decodeOptAddr64Bytes
    simp only [List.cons_append]
    rw [decodeAddr64Bytes_encodeAddr64Bytes a (hsz a rfl) tail]
    rfl

def encodeStringBytes (s : String) : List UInt8 :=
  let raw := s.toUTF8.data.toList
  encodeVarNat raw.length ++ raw

def decodeStringBytes (bs : List UInt8) : Except String (String × List UInt8) := do
  let (len, rest1) ← decodeVarNat bs
  let (raw, tail) ← takeExactBytes len rest1
  match String.fromUTF8? (ByteArray.mk (Array.mk raw)) with
  | some s => pure (s, tail)
  | none   => throw "ImportManifestV2: invalid UTF-8 string bytes"

private theorem string_fromUTF8?_roundtrip (s : String) :
    String.fromUTF8? (ByteArray.mk (Array.mk s.toUTF8.data.toList)) = some s := by
  have hba : ByteArray.mk (Array.mk s.toUTF8.data.toList) = s.toByteArray := rfl
  rw [hba, String.fromUTF8?]
  simp [s.isValidUTF8]

theorem decodeStringBytes_encodeStringBytes (s : String) (tail : List UInt8) :
    decodeStringBytes (encodeStringBytes s ++ tail) = .ok (s, tail) := by
  unfold encodeStringBytes decodeStringBytes
  rw [List.append_assoc, decodeVarNat_encodeVarNat]
  simp only [bind, Except.bind]
  rw [takeExactBytes_append]
  simp only [string_fromUTF8?_roundtrip, pure, Except.pure]

def encodeOptStringBytes : Option String → List UInt8
  | none   => [0]
  | some s => 1 :: encodeStringBytes s

def decodeOptStringBytes : List UInt8 → Except String (Option String × List UInt8)
  | 0 :: rest => .ok (none, rest)
  | 1 :: rest => do
    let (s, tail) ← decodeStringBytes rest
    pure (some s, tail)
  | t :: _ => .error s!"ImportManifestV2: invalid Option String tag {t}"
  | []     => .error "ImportManifestV2: unexpected EOF reading Option String"

theorem decodeOptStringBytes_encodeOptStringBytes (os : Option String) (tail : List UInt8) :
    decodeOptStringBytes (encodeOptStringBytes os ++ tail) = .ok (os, tail) := by
  cases os with
  | none => rfl
  | some s =>
    unfold encodeOptStringBytes decodeOptStringBytes
    simp only [List.cons_append]
    rw [decodeStringBytes_encodeStringBytes s tail]
    rfl

def encodeOptionValBytes : OptionVal → List UInt8
  | .ofBool b   => 0 :: encodeBoolByte b
  | .ofNat n    => 1 :: encodeVarNat n
  | .ofString s => 2 :: encodeStringBytes s

def decodeOptionValBytes : List UInt8 → Except String (OptionVal × List UInt8)
  | 0 :: rest => do
    let (b, tail) ← decodeBoolByte rest
    pure (.ofBool b, tail)
  | 1 :: rest => do
    let (n, tail) ← decodeVarNat rest
    pure (.ofNat n, tail)
  | 2 :: rest => do
    let (s, tail) ← decodeStringBytes rest
    pure (.ofString s, tail)
  | t :: _ => .error s!"ImportManifestV2: invalid OptionVal tag {t}"
  | []     => .error "ImportManifestV2: unexpected EOF reading OptionVal"

theorem decodeOptionValBytes_encodeOptionValBytes (v : OptionVal) (tail : List UInt8) :
    decodeOptionValBytes (encodeOptionValBytes v ++ tail) = .ok (v, tail) := by
  cases v with
  | ofBool b =>
    simp only [encodeOptionValBytes, List.cons_append, decodeOptionValBytes,
      decodeBoolByte_encodeBoolByte, bind, Except.bind, pure, Except.pure]
  | ofNat n =>
    simp only [encodeOptionValBytes, List.cons_append, decodeOptionValBytes,
      decodeVarNat_encodeVarNat, bind, Except.bind, pure, Except.pure]
  | ofString s =>
    simp only [encodeOptionValBytes, List.cons_append, decodeOptionValBytes,
      decodeStringBytes_encodeStringBytes, bind, Except.bind, pure, Except.pure]

def encodePinnedOptionBytes (kv : String × OptionVal) : List UInt8 :=
  encodeStringBytes kv.1 ++ encodeOptionValBytes kv.2

def decodePinnedOptionBytes (bs : List UInt8) :
    Except String ((String × OptionVal) × List UInt8) := do
  let (k, r1) ← decodeStringBytes bs
  let (v, r2) ← decodeOptionValBytes r1
  pure ((k, v), r2)

theorem decodePinnedOptionBytes_encodePinnedOptionBytes (kv : String × OptionVal)
    (tail : List UInt8) :
    decodePinnedOptionBytes (encodePinnedOptionBytes kv ++ tail) = .ok (kv, tail) := by
  cases kv with
  | mk k v =>
    unfold encodePinnedOptionBytes decodePinnedOptionBytes
    rw [List.append_assoc, decodeStringBytes_encodeStringBytes]
    simp only [bind, Except.bind]
    rw [decodeOptionValBytes_encodeOptionValBytes]
    rfl

def encodeVisibilityEntryBytes (e : VisibilityEntry) : List UInt8 :=
  encodeStringBytes e.constName ++
  encodeStringBytes e.ownerModule ++
  [e.visibility.toU8, e.exportForm.toU8] ++
  encodeBoolByte e.isRealized ++
  encodeOptStringBytes e.realizedFrom?

def decodeVisibilityEntryBytes (bs : List UInt8) :
    Except String (VisibilityEntry × List UInt8) := do
  let (constName, r1) ← decodeStringBytes bs
  let (ownerModule, r2) ← decodeStringBytes r1
  let (visByte, formByte, r3) ← match r2 with
    | vb :: fb :: rest => pure (vb, fb, rest)
    | _ => throw "ImportManifestV2: unexpected EOF reading VisibilityEntry tags"
  let some visibility := ExportVisibility.ofU8? visByte
    | throw s!"ImportManifestV2: invalid ExportVisibility tag {visByte}"
  let some exportForm := ExportForm.ofU8? formByte
    | throw s!"ImportManifestV2: invalid ExportForm tag {formByte}"
  let (isRealized, r4) ← decodeBoolByte r3
  let (realizedFrom?, r5) ← decodeOptStringBytes r4
  pure ({ constName, ownerModule, visibility, exportForm, isRealized, realizedFrom? }, r5)

theorem decodeVisibilityEntryBytes_encodeVisibilityEntryBytes (e : VisibilityEntry)
    (tail : List UInt8) :
    decodeVisibilityEntryBytes (encodeVisibilityEntryBytes e ++ tail) = .ok (e, tail) := by
  cases e with
  | mk cn om vis form isR rf =>
    unfold encodeVisibilityEntryBytes decodeVisibilityEntryBytes
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      pure, Except.pure, bind, Except.bind,
      decodeStringBytes_encodeStringBytes, ExportVisibility.ofU8?_toU8,
      ExportForm.ofU8?_toU8, decodeBoolByte_encodeBoolByte, decodeOptStringBytes_encodeOptStringBytes]

def encodeListElems {α : Type} (enc : α → List UInt8) : List α → List UInt8
  | []      => []
  | x :: xs => enc x ++ encodeListElems enc xs

def decodeListElems {α : Type} (dec : List UInt8 → Except String (α × List UInt8)) :
    Nat → List UInt8 → Except String (List α × List UInt8)
  | 0, bs => .ok ([], bs)
  | n + 1, bs => do
    let (x, r1) ← dec bs
    let (xs, r2) ← decodeListElems dec n r1
    pure (x :: xs, r2)

theorem decodeListElems_encodeListElems {α : Type}
    (enc : α → List UInt8) (dec : List UInt8 → Except String (α × List UInt8))
    (hElem : ∀ x tail, dec (enc x ++ tail) = .ok (x, tail))
    (xs : List α) (tail : List UInt8) :
    decodeListElems dec xs.length (encodeListElems enc xs ++ tail) = .ok (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.length_cons, encodeListElems, List.append_assoc, decodeListElems,
      hElem, bind, Except.bind, ih, pure, Except.pure]

def encodeListBytes {α : Type} (enc : α → List UInt8) (xs : List α) : List UInt8 :=
  encodeVarNat xs.length ++ encodeListElems enc xs

def decodeListBytes {α : Type} (dec : List UInt8 → Except String (α × List UInt8))
    (bs : List UInt8) : Except String (List α × List UInt8) := do
  let (len, r1) ← decodeVarNat bs
  decodeListElems dec len r1

theorem decodeListBytes_encodeListBytes {α : Type}
    (enc : α → List UInt8) (dec : List UInt8 → Except String (α × List UInt8))
    (hElem : ∀ x tail, dec (enc x ++ tail) = .ok (x, tail))
    (xs : List α) (tail : List UInt8) :
    decodeListBytes dec (encodeListBytes enc xs ++ tail) = .ok (xs, tail) := by
  unfold encodeListBytes decodeListBytes
  rw [List.append_assoc, decodeVarNat_encodeVarNat]
  simp only [bind, Except.bind]
  exact decodeListElems_encodeListElems enc dec hElem xs tail

def encodeImportManifestV1Bytes (m : ImportManifestV1) : List UInt8 :=
  [m.version.major, m.version.minor] ++
  encodeAddr64Bytes m.dirRoot ++
  encodeVarNat m.entryCount ++
  encodeAddr64Bytes m.parserEnvRoot ++
  encodeAddr64Bytes m.tcRoot ++
  encodeVarNat m.tcEntryCount ++
  encodeAddr64Bytes m.roleTableDigest ++
  encodeBoolByte m.autoImplicitAllowed ++
  encodeBoolByte m.relaxedAutoImplicitAllowed

def decodeImportManifestV1Bytes (bs : List UInt8) :
    Except String (ImportManifestV1 × List UInt8) := do
  let (maj, min, r0) ← match bs with
    | a :: b :: rest => pure (a, b, rest)
    | _ => throw "ImportManifestV2: unexpected EOF reading IxVersion"
  let (dirRoot, r1) ← decodeAddr64Bytes r0
  let (entryCount, r2) ← decodeVarNat r1
  let (parserEnvRoot, r3) ← decodeAddr64Bytes r2
  let (tcRoot, r4) ← decodeAddr64Bytes r3
  let (tcEntryCount, r5) ← decodeVarNat r4
  let (roleTableDigest, r6) ← decodeAddr64Bytes r5
  let (autoImplicitAllowed, r7) ← decodeBoolByte r6
  let (relaxedAutoImplicitAllowed, r8) ← decodeBoolByte r7
  pure ({
    version := ⟨maj, min⟩
    dirRoot
    entryCount
    parserEnvRoot
    tcRoot
    tcEntryCount
    roleTableDigest
    autoImplicitAllowed
    relaxedAutoImplicitAllowed
  }, r8)

theorem decodeImportManifestV1Bytes_encodeImportManifestV1Bytes (m : ImportManifestV1)
    (hdir : m.dirRoot.hash.size = 64)
    (hpenv : m.parserEnvRoot.hash.size = 64)
    (htc : m.tcRoot.hash.size = 64)
    (hrt : m.roleTableDigest.hash.size = 64)
    (tail : List UInt8) :
    decodeImportManifestV1Bytes (encodeImportManifestV1Bytes m ++ tail) = .ok (m, tail) := by
  cases m with
  | mk ver dir ec penv tc tcc rt autoI relaxI =>
    cases ver with
    | mk maj min =>
      unfold encodeImportManifestV1Bytes decodeImportManifestV1Bytes
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        pure, Except.pure, bind, Except.bind,
        decodeAddr64Bytes_encodeAddr64Bytes dir hdir,
        decodeVarNat_encodeVarNat,
        decodeAddr64Bytes_encodeAddr64Bytes penv hpenv,
        decodeAddr64Bytes_encodeAddr64Bytes tc htc,
        decodeAddr64Bytes_encodeAddr64Bytes rt hrt,
        decodeBoolByte_encodeBoolByte]

def encodeImportManifestV2Bytes (m : ImportManifestV2) : List UInt8 :=
  MANIFEST_V2_MAGIC ++
  encodeImportManifestV1Bytes m.base ++
  encodeOptAddr64Bytes m.irRoot ++
  encodeOptAddr64Bytes m.extRoot ++
  encodeListBytes encodeVisibilityEntryBytes m.visibilityMap ++
  encodeListBytes encodePinnedOptionBytes m.pinnedOptions

def decodeImportManifestV2Bytes (bs : List UInt8) : Except String ImportManifestV2 := do
  let r0 ← match bs with
    | 0x49 :: 0x4D :: 0x56 :: 0x32 :: rest => pure rest
    | _ => throw "ImportManifestV2: invalid wire magic (expected IMV2)"
  let (base, r1) ← decodeImportManifestV1Bytes r0
  let (irRoot, r2) ← decodeOptAddr64Bytes r1
  let (extRoot, r3) ← decodeOptAddr64Bytes r2
  let (visibilityMap, r4) ← decodeListBytes decodeVisibilityEntryBytes r3
  let (pinnedOptions, r5) ← decodeListBytes decodePinnedOptionBytes r4
  match r5 with
  | [] => pure { base, irRoot, extRoot, visibilityMap, pinnedOptions }
  | _  => throw "ImportManifestV2: trailing bytes after manifest payload"

/-- Canonical binary wire encoder for `ImportManifestV2`. -/
def encodeImportManifestV2 (m : ImportManifestV2) : ByteArray :=
  ByteArray.mk (Array.mk (encodeImportManifestV2Bytes m))

/-- Canonical binary wire decoder for `ImportManifestV2` (rejects bad magic, invalid UTF-8,
    non-canonical varints, invalid enum tags, and trailing bytes). -/
def decodeImportManifestV2 (bs : ByteArray) : Except String ImportManifestV2 :=
  decodeImportManifestV2Bytes bs.data.toList

/-- **Theorem (`importManifestV2_roundtrip`):** Canonical binary wire encoding and decoding
    of any well-formed `ImportManifestV2` (64-byte `B2M16` roots) round-trips identically! -/
theorem importManifestV2_roundtrip (m : ImportManifestV2) (hwf : m.WF) :
    decodeImportManifestV2 (encodeImportManifestV2 m) = .ok m := by
  rcases hwf with ⟨hdir, hpenv, htc, hrt, hir, hext⟩
  unfold decodeImportManifestV2 encodeImportManifestV2
  change decodeImportManifestV2Bytes (encodeImportManifestV2Bytes m) = .ok m
  have hpo := decodeListBytes_encodeListBytes encodePinnedOptionBytes decodePinnedOptionBytes
        decodePinnedOptionBytes_encodePinnedOptionBytes m.pinnedOptions []
  rw [List.append_nil] at hpo
  unfold encodeImportManifestV2Bytes decodeImportManifestV2Bytes MANIFEST_V2_MAGIC
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    pure, Except.pure, bind, Except.bind,
    decodeImportManifestV1Bytes_encodeImportManifestV1Bytes m.base hdir hpenv htc hrt,
    decodeOptAddr64Bytes_encodeOptAddr64Bytes m.irRoot hir,
    decodeOptAddr64Bytes_encodeOptAddr64Bytes m.extRoot hext,
    decodeListBytes_encodeListBytes encodeVisibilityEntryBytes decodeVisibilityEntryBytes
      decodeVisibilityEntryBytes_encodeVisibilityEntryBytes,
    hpo]

/-! ## Section 4: `B2M16` Commitment & Fail-Closed Validation (`validateManifestV2`) -/

/-- `64 B` `B2M16` commitment digest covering the ENTIRE canonical `ImportManifestV2`
    (base `ImportManifestV1`, `irRoot`, `extRoot`, `visibilityMap`, and `pinnedOptions`). -/
def ImportManifestV2.computeImportsAddrV2 (m : ImportManifestV2) : AddressV1 :=
  hashDomain "ix/elab/imp/v2\x00\x00" (encodeImportManifestV2 m)

theorem ImportManifestV2.computeImportsAddrV2_size (m : ImportManifestV2) :
    m.computeImportsAddrV2.hash.size = 64 :=
  AddressV1.b2m16Pure_size _

/-- Validate version compatibility for `ImportManifestV2`: accepts current `Ix 0.6.0` production
    version (`[0x00, 0x06]`) and `Ix 0.7.0` (`[0x00, 0x07]`), strictly rejecting `0xFF.*` dev
    versions and unsupported epochs. -/
def validateManifestV2Version (v : IxVersion) : Except String Unit := do
  if v.isDev then
    throw s!"ImportManifestV2: dev/experimental version [{v.major}, {v.minor}] rejected"
  unless v == IxVersion.current || v == ⟨0x00, 0x07⟩ do
    throw s!"ImportManifestV2: unsupported wire version [{v.major}, {v.minor}]"

/-- Fail-closed validation of `ImportManifestV2` against `expectedImportsAddr`:
    1. Valid production version (`[0x00, 0x06]` or `[0x00, 0x07]`, never `0xFF.*`).
    2. Pollack Defense 1: `autoImplicitAllowed = false` and `relaxedAutoImplicitAllowed = false`.
    3. All embedded `AddressV1` roots (`dirRoot`, `parserEnvRoot`, `tcRoot`, `roleTableDigest`,
       and optional `irRoot`/`extRoot`) have exact width `64` bytes; empty counts pin zero roots.
    4. Every `VisibilityEntry` has UTF-8 safe names, consistent `(privateOnly → absent)`, and no
       duplicate `(ownerModule, constName)`.
    5. Every `(optName, optVal)` in `pinnedOptions` passes `validateSafeOptionEntry` (hard-banning
       `autoImplicit`, `relaxedAutoImplicit`, `debug.*`, `compiler.*`, `unsafe*`) with no duplicate keys.
    6. Exact `64 B` `B2M16` digest match `m.computeImportsAddrV2 == expectedImportsAddr`. -/
def validateManifestV2 (m : ImportManifestV2) (expectedImportsAddr : AddressV1) :
    Except String Unit := do
  validateManifestV2Version m.base.version
  if m.base.autoImplicitAllowed || m.base.relaxedAutoImplicitAllowed then
    throw "Pollack Defense 1: ImportManifestV2 forbids autoImplicit/relaxedAutoImplicit"
  unless m.base.dirRoot.hash.size == 64 && m.base.parserEnvRoot.hash.size == 64 &&
         m.base.tcRoot.hash.size == 64 && m.base.roleTableDigest.hash.size == 64 do
    throw "ImportManifestV2: non-64B base sub-root digest"
  if let some ir := m.irRoot then
    unless ir.hash.size == 64 do
      throw "ImportManifestV2: non-64B irRoot digest"
  if let some ext := m.extRoot then
    unless ext.hash.size == 64 do
      throw "ImportManifestV2: non-64B extRoot digest"
  if m.base.entryCount == 0 && m.base.dirRoot != zeroAddressV1 then
    throw "ImportManifestV2: empty symbol directory must have zero dirRoot"
  if m.base.tcEntryCount == 0 && m.base.tcRoot != zeroAddressV1 then
    throw "ImportManifestV2: empty TC bucket must have zero tcRoot"
  -- Validate module visibility map entries.
  let mut seenVis : List (String × String) := []
  for ve in m.visibilityMap do
    unless Sym.validateUtf8SourceSafe (Sym.ofString ve.constName) do
      throw "Pollack Defense 2: banned UTF-8/bidi/invisible character in VisibilityEntry.constName"
    unless Sym.validateUtf8SourceSafe (Sym.ofString ve.ownerModule) do
      throw "Pollack Defense 2: banned UTF-8/bidi/invisible character in VisibilityEntry.ownerModule"
    if let some rf := ve.realizedFrom? then
      unless Sym.validateUtf8SourceSafe (Sym.ofString rf) do
        throw "Pollack Defense 2: banned UTF-8/bidi/invisible character in VisibilityEntry.realizedFrom?"
    unless ve.isConsistent do
      throw s!"ImportManifestV2: inconsistent privateOnly VisibilityEntry '{ve.constName}' (exportForm must be absent)"
    let pair := (ve.ownerModule, ve.constName)
    if seenVis.contains pair then
      throw s!"ImportManifestV2: duplicate visibility entry ({ve.ownerModule}, {ve.constName})"
    seenVis := pair :: seenVis
  -- Validate pinned options against safe allowlist (hard-banning autoImplicit/debug/compiler/unsafe).
  let mut seenOpts : List String := []
  for (optName, optVal) in m.pinnedOptions do
    validateSafeOptionEntry optName optVal
    if seenOpts.contains optName then
      throw s!"ImportManifestV2: duplicate pinned option '{optName}'"
    seenOpts := optName :: seenOpts
  let actual := m.computeImportsAddrV2
  unless actual == expectedImportsAddr do
    throw s!"ImportManifestV2: importsAddrV2 mismatch (got {actual}, expected {expectedImportsAddr})"
  pure ()

end Ix.Frontend.ImportManifestV2

end
