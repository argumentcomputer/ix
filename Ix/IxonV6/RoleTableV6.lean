module

public import Ix.Version
public import IxCK.Ixon.Codec
public import IxCK.Ixon.V6.Types

/-!
# Union Optional / Nullifiable `RoleTableV6` (Tag `E8 0C`, `IxVersion = [0x00, 0x06]`)

Replaces rigid `allRolesBoundB == 108` (`E8 03`, `u8`-capped) with a canonical
sparse union schema (`knownRoleCount = 112`):
* **Tier 0 (`31` mandatory core roles, slots `0..30`)**:
  `Nat(4), Bool(4), Eq(3), PUnit(3), Empty(2), False(2), Iff(3), Nonempty(3),
  Quot(5), propext, choice` — enforced by `coreRolesBoundB`.
* **Tier 1A (`7` demand-gated string-lit bundle, slots `31..37`)**:
  `string, stringOfList, list, listNil, listCons, char, charOfNat` — atomic
  optional bundle (`all` or `none`), checked by `hasStrLitSupportB`.
* **Tier 1B (`8` demand-gated inert/trust sub-bundles, slots `38..45`)**:
  `{sorryAx}`, `{true, trueIntro}`, `{trustCompiler}`,
  `{reduceBool, reduceNat, ofReduceBool, ofReduceNat}`.
* **Tier 2 (`66` optional accelerators, decisions & wrappers, slots `46..111`)**:
  bound optionally with zero shim required when omitted.

Wire format (zero `nullified[]` array, zero ASCII magic, `64 B` `Addr64`):
```text
0xE8 0x0C
version   : IxVersion ([0x00, 0x06])
nBound    : TagN0
bound     : nBound × (roleIdx : TagN0, addr : Addr64)
nEvidence : TagN0
evidence  : nEvidence × (roleIdx : TagN0, k : TagN0, ev[k])
ev        := 0x00 (defeq) | 0x01 || addr : Addr64 (proof)
```
Fail-closed on unknown `roleIdx >= 112`, wrong version, unsorted/duplicate
`roleIdx`, duplicate `Addr64`, non-64B address, partial Tier 1A / Tier 1B
sub-bundle, missing Tier 0 role, invalid evidence tag, or trailing bytes.
-/

@[expose] public section

namespace Ix.IxonV6.RoleTableV6

open Ixon
open Ixon.V6

/-- Wire header tag bytes (`TagN4(0xE, 20)` = `0xE8 0x0C`). -/
def TAG_BYTE_0 : UInt8 := 0xE8
def TAG_BYTE_1 : UInt8 := 0x0C

/-- Canonical `RoleTableV6` wire version (`IxVersion.current = [0x00, 0x06]`). -/
def wireVersion : IxVersion := IxVersion.current

/-- Exact tier counts forming the 112-slot sparse union. -/
def tier0Count  : Nat := 31
def tier1ACount : Nat := 7
def tier1BCount : Nat := 8
def tier2Count  : Nat := 66
def knownRoleCount : Nat := tier0Count + tier1ACount + tier1BCount + tier2Count -- 112

theorem knownRoleCount_eq : knownRoleCount = 112 := rfl

/-- Tier 0 mandatory core role indices (`0..30`, count = 31). -/
def tier0Slots : List Nat := List.range tier0Count

/-- Tier 1A atomic string-literal bundle indices (`31..37`, count = 7). -/
def tier1ASlots : List Nat := (List.range tier1ACount).map (· + tier0Count)

/-- Tier 1B demand-gated inert/trust sub-bundles (`38..45`, count = 8). -/
def tier1BSorrySlots : List Nat := [38]
def tier1BTrueSlots : List Nat := [39, 40]
def tier1BTrustCompilerSlots : List Nat := [41]
def tier1BReduceSlots : List Nat := [42, 43, 44, 45]

def tier1BSubBundles : List (List Nat) :=
  [tier1BSorrySlots, tier1BTrueSlots, tier1BTrustCompilerSlots, tier1BReduceSlots]

/-- Tier 2 optional role indices (`46..111`, count = 66). -/
def tier2Slots : List Nat := (List.range tier2Count).map (· + 46)

/-- Named canonical slot table (length 112). -/
def slotNames : Array String := #[
  -- Tier 0 (0..30): 31 mandatory core roles
  "Nat", "Nat.zero", "Nat.succ", "Nat.rec",
  "Bool", "Bool.false", "Bool.true", "Bool.rec",
  "Eq", "Eq.refl", "Eq.rec",
  "PUnit", "PUnit.unit", "PUnit.rec",
  "Empty", "Empty.rec",
  "False", "False.rec",
  "Iff", "Iff.intro", "Iff.rec",
  "Nonempty", "Nonempty.intro", "Nonempty.rec",
  "Quot", "Quot.mk", "Quot.lift", "Quot.ind", "Quot.sound",
  "propext", "Classical.choice",
  -- Tier 1A (31..37): 7 demand-gated string-lit roles
  "String", "String.ofList", "List", "List.nil", "List.cons", "Char", "Char.ofNat",
  -- Tier 1B (38..45): 8 demand-gated inert/trust roles
  "sorryAx", "True", "True.intro", "Lean.trustCompiler",
  "Lean.reduceBool", "Lean.reduceNat", "Lean.ofReduceBool", "Lean.ofReduceNat",
  -- Tier 2 (46..111): 66 optional accelerators, decisions & wrappers
  "And", "And.intro", "And.rec", "Not",
  "Nat.pred", "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow",
  "Nat.beq", "Nat.ble", "Nat.div", "Nat.mod", "Nat.gcd",
  "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
  "Nat.le", "Nat.decEq", "Nat.decLe", "Nat.decLt",
  "Decidable", "Decidable.isTrue", "Decidable.isFalse", "Decidable.decide",
  "of_decide_eq_true", "of_decide_eq_false",
  "Int", "Int.ofNat", "Int.negSucc", "Int.negOfNat", "Int.subNatNat",
  "Int.neg", "Int.add", "Int.sub", "Int.mul", "Int.natAbs",
  "Int.ediv", "Int.emod", "Int.pow", "Int.le", "Int.decEq", "Int.decLe", "Int.decLt",
  "Int.bmod", "Int.bdiv",
  "BitVec", "BitVec.ofNat", "BitVec.toNat", "BitVec.ult",
  "String.decEq", "String.toByteArray", "String.append", "String.utf8ByteSize", "String.back",
  "ByteArray", "ByteArray.empty", "List.append", "ite", "Char.utf8Size",
  "outParam", "optParam", "autoParam", "Decidable.struct"
]

theorem slotNames_size : slotNames.size = knownRoleCount := by decide

/-- Evidence entry carried in `RoleTableV6` (`64 B` `Addr64`). -/
inductive EvidenceV6 where
  | defeq
  | proof (addr : Addr64)
  deriving BEq, DecidableEq, Repr, Inhabited

namespace EvidenceV6

def isValid : EvidenceV6 → Bool
  | .defeq => true
  | .proof a => a.isValid

end EvidenceV6

/-- Sparse union `RoleTableV6` structure (no `nullified[]` field!). -/
structure RoleTableV6 where
  version : IxVersion := wireVersion
  bound : Array (Nat × Addr64)
  evidence : Array (Nat × Array EvidenceV6)
  deriving BEq, Repr, Inhabited

namespace RoleTableV6

def idxStrictlyAscending (xs : Array Nat) : Bool :=
  let rec go (i : Nat) : Bool :=
    if h : i < xs.size then
      if xs[i - 1]! < xs[i]! then go (i + 1) else false
    else true
  termination_by xs.size - i
  if xs.size ≤ 1 then true else go 1

/-- Check whether `roleIdx` is present in `bound`. -/
def isBound (t : RoleTableV6) (roleIdx : Nat) : Bool :=
  t.bound.any (·.1 == roleIdx)

/-- Look up the `Addr64` bound to `roleIdx`. -/
def addressOf? (t : RoleTableV6) (roleIdx : Nat) : Option Addr64 :=
  (t.bound.find? (·.1 == roleIdx)).map (·.2)

/-- Whether ALL 31 mandatory Tier 0 core roles are bound. -/
def coreRolesBoundB (t : RoleTableV6) : Bool :=
  tier0Slots.all t.isBound

/-- Whether the entire 7-role Tier 1A string-literal bundle is bound. -/
def hasStrLitSupportB (t : RoleTableV6) : Bool :=
  tier1ASlots.all t.isBound

/-- Whether Tier 1A is atomic (either all 7 bound or all 0 bound). -/
def tier1AAtomicB (t : RoleTableV6) : Bool :=
  let c := tier1ASlots.foldl (fun acc i => if t.isBound i then acc + 1 else acc) 0
  c == 0 || c == tier1ACount

/-- Whether every Tier 1B sub-bundle is atomic (all or none). -/
def tier1BAtomicB (t : RoleTableV6) : Bool :=
  tier1BSubBundles.all fun grp =>
    let c := grp.foldl (fun acc i => if t.isBound i then acc + 1 else acc) 0
    c == 0 || c == grp.length

/-- Wire format domain check (valid production `IxVersion`, strictly ascending `roleIdx < 112`, valid 64B addrs). -/
def wireWF (t : RoleTableV6) : Bool :=
  (IxVersion.validateProduction t.version).isOk &&
  t.bound.all (fun (r, a) => r < knownRoleCount && a.isValid) &&
  idxStrictlyAscending (t.bound.map (·.1)) &&
  t.evidence.all (fun (r, es) => r < knownRoleCount && es.all EvidenceV6.isValid) &&
  idxStrictlyAscending (t.evidence.map (·.1))

/-- Full fail-closed semantic admission check for `RoleTableV6`. -/
def check (t : RoleTableV6) : Except String Unit := do
  match IxVersion.validateProduction t.version with
  | .error e => throw s!"RoleTableV6: {e.toMessage}"
  | .ok _ => pure ()
  for (r, a) in t.bound do
    if r ≥ knownRoleCount then
      throw s!"RoleTableV6: unknown roleIdx {r} >= {knownRoleCount}"
    if !a.isValid then
      throw s!"RoleTableV6: roleIdx {r} has non-64B address ({a.hash.size})"
  if !idxStrictlyAscending (t.bound.map (·.1)) then
    throw "RoleTableV6: bound roleIdx list is not strictly ascending"
  -- Check address injectivity across bound slots.
  let mut seen : Array Addr64 := Array.mkEmpty t.bound.size
  for (_, a) in t.bound do
    if seen.contains a then
      throw "RoleTableV6: duplicate Addr64 bound to two roles"
    seen := seen.push a
  if !t.coreRolesBoundB then
    throw "RoleTableV6: missing mandatory Tier 0 core role"
  if !t.tier1AAtomicB then
    throw "RoleTableV6: partial Tier 1A string-literal bundle"
  if !t.tier1BAtomicB then
    throw "RoleTableV6: partial Tier 1B trust/inert sub-bundle"
  for (r, es) in t.evidence do
    if r ≥ knownRoleCount then
      throw s!"RoleTableV6: unknown evidence roleIdx {r} >= {knownRoleCount}"
    if !t.isBound r then
      throw s!"RoleTableV6: evidence supplied for unbound roleIdx {r}"
    for e in es do
      if !e.isValid then
        throw s!"RoleTableV6: evidence for roleIdx {r} has non-64B address"
  if !idxStrictlyAscending (t.evidence.map (·.1)) then
    throw "RoleTableV6: evidence roleIdx list is not strictly ascending"
  pure ()

/-- Demand-gated check for `STR` (`0x5`) opcode usage. -/
def requireStrLit (t : RoleTableV6) : Except String Unit :=
  if t.hasStrLitSupportB then .ok ()
  else .error "RoleTableV6: STR literal used while Tier 1A string bundle is unbound"

/-- Encode `RoleTableV6` to canonical `E8 0C` wire bytes. -/
def encode (t : RoleTableV6) : Except String ByteArray := do
  if !t.wireWF then
    throw "RoleTableV6.encode: table violates wireWF invariants"
  return runPut do
    putU8 TAG_BYTE_0
    putU8 TAG_BYTE_1
    putU8 t.version.major
    putU8 t.version.minor
    putTagN0 0 t.bound.size.toUInt64
    for (r, a) in t.bound do
      putTagN0 0 r.toUInt64
      putBytes a.hash
    putTagN0 0 t.evidence.size.toUInt64
    for (r, es) in t.evidence do
      putTagN0 0 r.toUInt64
      putTagN0 0 es.size.toUInt64
      for e in es do
        match e with
        | .defeq => putU8 0
        | .proof a =>
          putU8 1
          putBytes a.hash

/-- Decode and strictly validate `E8 0C` `RoleTableV6` wire bytes (rejects
trailing bytes, unknown `roleIdx >= 112`, unsorted indices, duplicate addresses,
missing Tier 0 core roles, partial Tier 1A/1B bundles, and non-canonical bytes). -/
def decode (bytes : ByteArray) : Except String RoleTableV6 := do
  let t ← runGetExact (do
    let b0 ← getU8
    let b1 ← getU8
    if b0 != TAG_BYTE_0 || b1 != TAG_BYTE_1 then
      throw s!"RoleTableV6.decode: expected [0xE8, 0x0C], got [{b0}, {b1}]"
    let maj ← getU8
    let min ← getU8
    let ver : IxVersion := ⟨maj, min⟩
    match IxVersion.validateProduction ver with
    | .error e => throw s!"RoleTableV6.decode: {e.toMessage}"
    | .ok _ => pure ()
    let nBound := (← getTagN0).value
    checkCount nBound 65
    let mut bound := Array.mkEmpty nBound.toNat
    for _ in [0:nBound.toNat] do
      let r := (← getTagN0).value.toNat
      if r ≥ knownRoleCount then
        throw s!"RoleTableV6.decode: unknown roleIdx {r} >= {knownRoleCount}"
      let a : Addr64 := ⟨← getBytes 64⟩
      bound := bound.push (r, a)
    let nEv := (← getTagN0).value
    checkCount nEv 2
    let mut evidence := Array.mkEmpty nEv.toNat
    for _ in [0:nEv.toNat] do
      let r := (← getTagN0).value.toNat
      if r ≥ knownRoleCount then
        throw s!"RoleTableV6.decode: unknown evidence roleIdx {r} >= {knownRoleCount}"
      let k := (← getTagN0).value
      checkCount k 1
      let mut es := Array.mkEmpty k.toNat
      for _ in [0:k.toNat] do
        let tag ← getU8
        match tag with
        | 0 => es := es.push .defeq
        | 1 => es := es.push (.proof ⟨← getBytes 64⟩)
        | _ => throw s!"RoleTableV6.decode: invalid evidence tag {tag}"
      evidence := evidence.push (r, es)
    pure { version := ver, bound, evidence }) bytes
  check t
  let re ← encode t
  if re != bytes then
    throw "RoleTableV6.decode: non-canonical encoding (re-encode mismatch)"
  pure t

/-- Canonicality: every accepted `E8 0C` byte array re-encodes identically. -/
theorem encode_decode {bytes : ByteArray} {t : RoleTableV6}
    (h : decode bytes = .ok t) : encode t = .ok bytes := by
  unfold decode at h
  simp only [bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i t0 ht0
    split at h
    · contradiction
    · split at h
      · contradiction
      · rename_i re hre
        split at h
        · contradiction
        · rename_i hneq
          have htEq : t0 = t := by
            simp only [pure, Except.pure, Except.ok.injEq] at h
            exact h
          have hbEq : re = bytes := by
            cases hb : (re != bytes) with
            | false => simpa [bne, hb] using hb
            | true => simp [hb] at hneq
          subst htEq hbEq
          exact hre

/-- Byte uniqueness for `RoleTableV6`. -/
theorem unique_bytes {b₁ b₂ : ByteArray} {t : RoleTableV6}
    (h₁ : decode b₁ = .ok t) (h₂ : decode b₂ = .ok t) : b₁ = b₂ := by
  have he₁ := encode_decode h₁
  have he₂ := encode_decode h₂
  rw [he₁] at he₂
  exact Except.ok.inj he₂

end RoleTableV6

end Ix.IxonV6.RoleTableV6
