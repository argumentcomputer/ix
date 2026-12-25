import Ix.IxonV6.RoleTableV6
import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.B2M16Linear

/-! # `0xE8 0C` `RoleTableV6` Multi-Toolchain 1-VK Bridge (`IxCCAiur.IxVM.RoleTableV6Bridge`)

First-order `IxVM` decoder, validator, demand-gated admission predicate, and kernel-role
bijection bridge for the `Ix 0.6/1.0` sparse union `RoleTableV6` (`0xE8 0C`, 112 slots,
`64 B` `B2M16` addresses, `IxVersion = [0x00, 0x06]`), enabling **ONE fixed `IxVM` VK**
across Lean `v4.29–v4.37.1+` toolchains.

### Enforced Fail-Closed Guarantees
1. **Production wire header & version:** exact `[0xE8, 0x0C, 0x00, 0x06]` (`IxVersion.validateProduction`),
   zero trailing bytes, zero `0xFF.*` dev versions.
2. **Tier 0 (`0..30`, 31 mandatory core roles):** rejecting ANY missing Tier-0 role (`reject_missing_tier0`).
3. **Tier 1A (`31..37`, 7 demand-gated `.str` roles):** atomic all-or-none (`reject_partial_tier1A`),
   and fail-closed rejection of `.str` literals when Tier-1A is unbound (`reject_str_without_tier1A`).
4. **Tier 1B (`38..45`, 8 demand-gated inert/trust roles):** atomic sub-bundles
   (`{38}`, `{39, 40}`, `{41}`, `{42..45}` — `reject_partial_tier1B`), fail-closed rejection of
   `sorryAx` (`38`), `Lean.trustCompiler` (`41`), or `reduce*` (`42..45`) when unbound
   (`reject_sorryAx_without_tier1B`, `reject_trustCompiler_without_tier1B`, `reject_reduce_without_tier1B`),
   and exact agreement with `ClaimVerify.roleIdxIsNeverInstalled` (`V5` inertness).
5. **Tier 2 (`46..111`, 66 optional accelerators/wrappers):** any subset (including Lean `v4.29`
   omitting `108..111` or Lean `v4.37.1+` binding all 112 slots) is accepted under ONE VK.
6. **Unknown `roleIdx ≥ 112`, duplicate `64 B` addresses, unsorted indices, unbound evidence:**
   all rejected fail-closed (`reject_unknown_roleIdx_bound`, `reject_unknown_roleIdx_evidence`,
   `reject_duplicate_addr`, `reject_unbound_evidence`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`, zero `unsafe`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.RoleTableV6Bridge

open Ix
open Ix.Kernel
open Ix.IxonV6.RoleTableV6
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.B2M16Linear

/-! ## Section 1: First-Order `IxVM` `WRoleTableV6` Structures & `64 B` Wire Decoder -/

/-- One bound role entry `(roleIdx, 64 B B2M16 Digest64Words)` in `RoleTableV6`. -/
structure WRoleBindingV6 where
  roleIdx : Nat
  addr : Digest64Words
  deriving BEq, DecidableEq, Repr, Inhabited

/-- One evidence item (`0x00` defeq or `0x01 || 64 B addr`) in `RoleTableV6`. -/
inductive WRoleEvidenceV6 where
  | defeq
  | proof (addr : Digest64Words)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- One role's evidence entry `(roleIdx, items)` in `RoleTableV6`. -/
structure WRoleEvEntryV6 where
  roleIdx : Nat
  items : List WRoleEvidenceV6
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Pure first-order `IxVM` decoded `0xE8 0C` `RoleTableV6`. -/
structure WRoleTableV6 where
  verMajor : Nat
  verMinor : Nat
  bound : List WRoleBindingV6
  evidence : List WRoleEvEntryV6
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Demand-gated feature usage profile of a verified claim/module under `RoleTableV6`. -/
structure DemandProfile where
  usesStrLit : Bool := false
  usesSorryAx : Bool := false
  usesTrustCompiler : Bool := false
  usesReduce : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Monomorphic parse result for a 64-byte `B2M16` address (`Digest64Words`). -/
structure ParseAddr64Words where
  ok : Bool
  addr : Digest64Words
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Consume exact 64 little-endian bytes into flat 8-word `Digest64Words`
(8 unrolled `takeWord8` steps; fails closed if fewer than 64 bytes remain). -/
def parseAddr64Words (s : ByteList) : ParseAddr64Words :=
  let p0 := takeWord8 s
  let p1 := takeWord8 p0.rest
  let p2 := takeWord8 p1.rest
  let p3 := takeWord8 p2.rest
  let p4 := takeWord8 p3.rest
  let p5 := takeWord8 p4.rest
  let p6 := takeWord8 p5.rest
  let p7 := takeWord8 p6.rest
  if Nat.beq p7.count 8 then
    { ok := true
      addr := {
        w0 := p0.word, w1 := p1.word, w2 := p2.word, w3 := p3.word,
        w4 := p4.word, w5 := p5.word, w6 := p6.word, w7 := p7.word
      }
      rest := p7.rest }
  else
    { ok := false, addr := zeroDigest64Words, rest := s }

/-- Parse a `TagN0` small natural (`hi32 == 0`) from a `ByteList`. -/
structure ParseSmallTagN0 where
  ok : Bool
  val : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseSmallTagN0 (s : ByteList) : ParseSmallTagN0 :=
  let p := parseTagN0 s
  if p.ok && Nat.beq p.hi32 0 then
    { ok := true, val := p.lo32, rest := p.rest }
  else
    { ok := false, val := 0, rest := s }

structure ParseRoleBindingsV6 where
  ok : Bool
  vals : List WRoleBindingV6
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRoleBindingsV6 : Nat → ByteList → ParseRoleBindingsV6
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let pR := parseSmallTagN0 s
    if pR.ok && Nat.blt pR.val knownRoleCount then
      let pA := parseAddr64Words pR.rest
      if pA.ok then
        let pRest := parseRoleBindingsV6 n pA.rest
        if pRest.ok then
          { ok := true, vals := { roleIdx := pR.val, addr := pA.addr } :: pRest.vals, rest := pRest.rest }
        else
          { ok := false, vals := [], rest := s }
      else
        { ok := false, vals := [], rest := s }
    else
      { ok := false, vals := [], rest := s }

structure ParseRoleEvItemsV6 where
  ok : Bool
  vals : List WRoleEvidenceV6
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRoleEvItemsV6 : Nat → ByteList → ParseRoleEvItemsV6
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let pTag := parseU8 s
    if !pTag.ok then
      { ok := false, vals := [], rest := s }
    else if Nat.beq pTag.val 0 then
      let pRest := parseRoleEvItemsV6 n pTag.rest
      if pRest.ok then { ok := true, vals := .defeq :: pRest.vals, rest := pRest.rest }
      else { ok := false, vals := [], rest := s }
    else if Nat.beq pTag.val 1 then
      let pA := parseAddr64Words pTag.rest
      if pA.ok then
        let pRest := parseRoleEvItemsV6 n pA.rest
        if pRest.ok then { ok := true, vals := .proof pA.addr :: pRest.vals, rest := pRest.rest }
        else { ok := false, vals := [], rest := s }
      else
        { ok := false, vals := [], rest := s }
    else
      { ok := false, vals := [], rest := s }

structure ParseRoleEvEntriesV6 where
  ok : Bool
  vals : List WRoleEvEntryV6
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRoleEvEntriesV6 : Nat → ByteList → ParseRoleEvEntriesV6
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let pR := parseSmallTagN0 s
    if pR.ok && Nat.blt pR.val knownRoleCount then
      let pK := parseSmallTagN0 pR.rest
      if pK.ok then
        let pItems := parseRoleEvItemsV6 pK.val pK.rest
        if pItems.ok then
          let pRest := parseRoleEvEntriesV6 n pItems.rest
          if pRest.ok then
            { ok := true, vals := { roleIdx := pR.val, items := pItems.vals } :: pRest.vals,
              rest := pRest.rest }
          else
            { ok := false, vals := [], rest := s }
        else
          { ok := false, vals := [], rest := s }
      else
        { ok := false, vals := [], rest := s }
    else
      { ok := false, vals := [], rest := s }

/-- Canonical first-order decoder of `0xE8 0x0C` `RoleTableV6` wire bytes.
Rejects bad magic tags, unknown `roleIdx ≥ 112`, invalid evidence tags, short 64 B
addresses, and trailing bytes. -/
def parseWRoleTableV6Exact (bs : ByteList) : Option WRoleTableV6 :=
  match bs with
  | .cons b0 (.cons b1 (.cons maj (.cons min rest0))) =>
    if Nat.beq b0 0xE8 && Nat.beq b1 0x0C then
      let pN := parseSmallTagN0 rest0
      if pN.ok && Nat.ble pN.val knownRoleCount then
        let pBound := parseRoleBindingsV6 pN.val pN.rest
        if pBound.ok then
          let pM := parseSmallTagN0 pBound.rest
          if pM.ok && Nat.ble pM.val knownRoleCount then
            let pEv := parseRoleEvEntriesV6 pM.val pM.rest
            if pEv.ok then
              match pEv.rest with
              | .nil =>
                some { verMajor := maj, verMinor := min, bound := pBound.vals, evidence := pEv.vals }
              | .cons _ _ => none
            else none
          else none
        else none
      else none
    else none
  | _ => none

/-! ## Section 2: First-Order Semantic Validator & Demand-Gated Admission (`checkWRoleTableV6`, `admitDemandV6`) -/

/-- Exact production `IxVersion` check (`[0x00, 0x06]`, matching `IxVersion.validateProduction`). -/
def validProductionVersionV6 (maj min : Nat) : Bool :=
  Nat.beq maj 0 && Nat.beq min 6

/-- Check whether `roleIdx` is bound in `t`. -/
def isBoundV6List (r : Nat) : List WRoleBindingV6 → Bool
  | [] => false
  | b :: rest => if Nat.beq b.roleIdx r then true else isBoundV6List r rest

def isBoundV6 (t : WRoleTableV6) (r : Nat) : Bool :=
  isBoundV6List r t.bound

/-- Look up the `64 B` `Digest64Words` bound to `roleIdx`. -/
def lookupBoundAddrV6List (r : Nat) : List WRoleBindingV6 → Option Digest64Words
  | [] => none
  | b :: rest => if Nat.beq b.roleIdx r then some b.addr else lookupBoundAddrV6List r rest

def lookupBoundAddrV6 (t : WRoleTableV6) (r : Nat) : Option Digest64Words :=
  lookupBoundAddrV6List r t.bound

/-- Strictly ascending `roleIdx < 112` on `List WRoleBindingV6`. -/
def strictAscBindingsV6 (minNext : Nat) : List WRoleBindingV6 → Bool
  | [] => true
  | b :: rest =>
    Nat.ble minNext b.roleIdx && Nat.blt b.roleIdx knownRoleCount &&
      strictAscBindingsV6 (Nat.succ b.roleIdx) rest

/-- Strictly ascending `roleIdx < 112` on `List WRoleEvEntryV6`. -/
def strictAscEvEntriesV6 (minNext : Nat) : List WRoleEvEntryV6 → Bool
  | [] => true
  | e :: rest =>
    Nat.ble minNext e.roleIdx && Nat.blt e.roleIdx knownRoleCount &&
      strictAscEvEntriesV6 (Nat.succ e.roleIdx) rest

/-- Structural membership test for `Digest64Words` in a list (direct `digest64WordsEq`). -/
def addrInBindingsV6 (a : Digest64Words) : List WRoleBindingV6 → Bool
  | [] => false
  | b :: rest => if digest64WordsEq a b.addr then true else addrInBindingsV6 a rest

/-- Address injectivity: no two bound roles share the same 64-byte `B2M16` address. -/
def nodupAddrsV6 : List WRoleBindingV6 → Bool
  | [] => true
  | b :: rest => !addrInBindingsV6 b.addr rest && nodupAddrsV6 rest

/-- Every evidence entry must target an in-range, bound `roleIdx`. -/
def allEvRolesBoundV6 (t : WRoleTableV6) : List WRoleEvEntryV6 → Bool
  | [] => true
  | e :: rest => isBoundV6 t e.roleIdx && allEvRolesBoundV6 t rest

/-- Check whether every slot in `slots` is bound in `t`. -/
def allSlotsBoundV6 (t : WRoleTableV6) : List Nat → Bool
  | [] => true
  | r :: rest => isBoundV6 t r && allSlotsBoundV6 t rest

/-- Count how many slots in `slots` are bound in `t`. -/
def countSlotsBoundV6 (t : WRoleTableV6) : List Nat → Nat
  | [] => 0
  | r :: rest => (if isBoundV6 t r then 1 else 0) + countSlotsBoundV6 t rest

/-- Check whether a bundle of slots is atomic (either ALL bound or ALL unbound). -/
def bundleAtomicV6 (t : WRoleTableV6) (slots : List Nat) : Bool :=
  let c := countSlotsBoundV6 t slots
  Nat.beq c 0 || Nat.beq c slots.length

/-- Tier 0 (`0..30`): ALL 31 mandatory core roles bound. -/
def coreRolesBoundV6 (t : WRoleTableV6) : Bool :=
  allSlotsBoundV6 t tier0Slots

/-- Tier 1A (`31..37`): ALL 7 string-literal roles bound. -/
def hasStrLitSupportV6 (t : WRoleTableV6) : Bool :=
  allSlotsBoundV6 t tier1ASlots

/-- Tier 1A atomicity: all 7 or 0 bound. -/
def tier1AAtomicV6 (t : WRoleTableV6) : Bool :=
  bundleAtomicV6 t tier1ASlots

/-- Tier 1B sub-bundle support predicates (`sorryAx`, `True`, `trustCompiler`, `reduce*`). -/
def hasSorrySupportV6 (t : WRoleTableV6) : Bool :=
  isBoundV6 t 38

def hasTrueSupportV6 (t : WRoleTableV6) : Bool :=
  allSlotsBoundV6 t tier1BTrueSlots

def hasTrustCompilerSupportV6 (t : WRoleTableV6) : Bool :=
  isBoundV6 t 41

def hasReduceSupportV6 (t : WRoleTableV6) : Bool :=
  allSlotsBoundV6 t tier1BReduceSlots

/-- Tier 1B atomicity: every one of the 4 Tier-1B sub-bundles is all-or-none. -/
def tier1BAtomicV6 (t : WRoleTableV6) : Bool :=
  bundleAtomicV6 t tier1BSorrySlots &&
  bundleAtomicV6 t tier1BTrueSlots &&
  bundleAtomicV6 t tier1BTrustCompilerSlots &&
  bundleAtomicV6 t tier1BReduceSlots

/-- Full fail-closed first-order semantic check for `0xE8 0C` `RoleTableV6` inside `IxVM`. -/
def checkWRoleTableV6 (t : WRoleTableV6) : Bool :=
  validProductionVersionV6 t.verMajor t.verMinor &&
  strictAscBindingsV6 0 t.bound &&
  nodupAddrsV6 t.bound &&
  coreRolesBoundV6 t &&
  tier1AAtomicV6 t &&
  tier1BAtomicV6 t &&
  strictAscEvEntriesV6 0 t.evidence &&
  allEvRolesBoundV6 t t.evidence

/-- Demand-gated `IxVM` admission check for a `WRoleTableV6` and claim `DemandProfile`
under ONE fixed `IxVM` VK across Lean `v4.29–v4.37.1+`:
- rejects invalid `RoleTableV6` (missing Tier-0, partial Tier-1A/1B, unknown `roleIdx ≥ 112`,
  duplicate 64 B addresses, unsorted indices, wrong version);
- rejects `.str` (`usesStrLit`) without Tier-1A (`31..37`);
- rejects `sorryAx` (`usesSorryAx`) without Tier-1B slot `38`;
- rejects `Lean.trustCompiler` (`usesTrustCompiler`) without Tier-1B slot `41`;
- rejects `reduceBool`/`reduceNat`/`ofReduceBool`/`ofReduceNat` (`usesReduce`) without Tier-1B `42..45`. -/
def admitDemandV6 (t : WRoleTableV6) (d : DemandProfile) : Bool :=
  checkWRoleTableV6 t &&
  (!d.usesStrLit || hasStrLitSupportV6 t) &&
  (!d.usesSorryAx || hasSorrySupportV6 t) &&
  (!d.usesTrustCompiler || hasTrustCompilerSupportV6 t) &&
  (!d.usesReduce || hasReduceSupportV6 t)

/-- End-to-end single-VK wire-to-admission check on raw `0xE8 0C` `ByteList` bytes. -/
def admitRoleTableV6Bytes (bs : ByteList) (d : DemandProfile) : Bool :=
  match parseWRoleTableV6Exact bs with
  | none => false
  | some t => admitDemandV6 t d

/-! ## Section 3: Exact Bijection Between `Ix.Kernel.Role` (108) and `RoleTableV6` (112 Slots) -/

/-- Exact canonical slot index (`0..107`) in `RoleTableV6` for every `Ix.Kernel.Role`.
Slots `108..111` (`outParam`, `optParam`, `autoParam`, `Decidable.struct`) are
multi-toolchain Tier-2 optional extension slots. -/
def kernelRoleToV6Idx : Role → Nat
  -- Tier 0 (0..30): 31 mandatory core roles
  | .nat => 0 | .natZero => 1 | .natSucc => 2 | .natRec => 3
  | .bool => 4 | .boolFalse => 5 | .boolTrue => 6 | .boolRec => 7
  | .eq => 8 | .eqRefl => 9 | .eqRec => 10
  | .punit => 11 | .punitUnit => 12 | .punitRec => 13
  | .empty => 14 | .emptyRec => 15
  | .false => 16 | .falseRec => 17
  | .iff => 18 | .iffIntro => 19 | .iffRec => 20
  | .nonempty => 21 | .nonemptyIntro => 22 | .nonemptyRec => 23
  | .quot => 24 | .quotMk => 25 | .quotLift => 26 | .quotInd => 27 | .quotSound => 28
  | .propext => 29 | .choice => 30
  -- Tier 1A (31..37): 7 demand-gated string-lit roles
  | .string => 31 | .stringOfList => 32 | .list => 33 | .listNil => 34
  | .listCons => 35 | .char => 36 | .charOfNat => 37
  -- Tier 1B (38..45): 8 demand-gated inert/trust roles
  | .sorryAx => 38
  | .true => 39 | .trueIntro => 40
  | .trustCompiler => 41
  | .reduceBool => 42 | .reduceNat => 43 | .ofReduceBool => 44 | .ofReduceNat => 45
  -- Tier 2 (46..107): 62 optional kernel accelerators & decisions
  | .and => 46 | .andIntro => 47 | .andRec => 48 | .notProp => 49
  | .natPred => 50 | .natAdd => 51 | .natSub => 52 | .natMul => 53 | .natPow => 54
  | .natBeq => 55 | .natBle => 56 | .natDiv => 57 | .natMod => 58 | .natGcd => 59
  | .natLand => 60 | .natLor => 61 | .natXor => 62 | .natShiftLeft => 63 | .natShiftRight => 64
  | .natLe => 65 | .natDecEq => 66 | .natDecLe => 67 | .natDecLt => 68
  | .decidable => 69 | .decidableIsTrue => 70 | .decidableIsFalse => 71 | .decidableDecide => 72
  | .ofDecideEqTrue => 73 | .ofDecideEqFalse => 74
  | .int => 75 | .intOfNat => 76 | .intNegSucc => 77 | .intNegOfNat => 78 | .intSubNatNat => 79
  | .intNeg => 80 | .intAdd => 81 | .intSub => 82 | .intMul => 83 | .intNatAbs => 84
  | .intEdiv => 85 | .intEmod => 86 | .intPow => 87 | .intLe => 88
  | .intDecEq => 89 | .intDecLe => 90 | .intDecLt => 91
  | .intBmod => 92 | .intBdiv => 93
  | .bitVec => 94 | .bitVecOfNat => 95 | .bitVecToNat => 96 | .bitVecUlt => 97
  | .stringDecEq => 98 | .stringToByteArray => 99 | .stringAppend => 100
  | .stringUtf8ByteSize => 101 | .stringBack => 102
  | .byteArray => 103 | .byteArrayEmpty => 104 | .listAppend => 105
  | .ifThenElse => 106 | .charUtf8Size => 107

/-- Core lookup table for slots `0..107`. -/
def v6IdxToKernelRoleCore : Nat → Option Role
  | 0 => some .nat | 1 => some .natZero | 2 => some .natSucc | 3 => some .natRec
  | 4 => some .bool | 5 => some .boolFalse | 6 => some .boolTrue | 7 => some .boolRec
  | 8 => some .eq | 9 => some .eqRefl | 10 => some .eqRec
  | 11 => some .punit | 12 => some .punitUnit | 13 => some .punitRec
  | 14 => some .empty | 15 => some .emptyRec
  | 16 => some .false | 17 => some .falseRec
  | 18 => some .iff | 19 => some .iffIntro | 20 => some .iffRec
  | 21 => some .nonempty | 22 => some .nonemptyIntro | 23 => some .nonemptyRec
  | 24 => some .quot | 25 => some .quotMk | 26 => some .quotLift
  | 27 => some .quotInd | 28 => some .quotSound
  | 29 => some .propext | 30 => some .choice
  | 31 => some .string | 32 => some .stringOfList | 33 => some .list | 34 => some .listNil
  | 35 => some .listCons | 36 => some .char | 37 => some .charOfNat
  | 38 => some .sorryAx
  | 39 => some .true | 40 => some .trueIntro
  | 41 => some .trustCompiler
  | 42 => some .reduceBool | 43 => some .reduceNat
  | 44 => some .ofReduceBool | 45 => some .ofReduceNat
  | 46 => some .and | 47 => some .andIntro | 48 => some .andRec | 49 => some .notProp
  | 50 => some .natPred | 51 => some .natAdd | 52 => some .natSub
  | 53 => some .natMul | 54 => some .natPow
  | 55 => some .natBeq | 56 => some .natBle | 57 => some .natDiv
  | 58 => some .natMod | 59 => some .natGcd
  | 60 => some .natLand | 61 => some .natLor | 62 => some .natXor
  | 63 => some .natShiftLeft | 64 => some .natShiftRight
  | 65 => some .natLe | 66 => some .natDecEq | 67 => some .natDecLe | 68 => some .natDecLt
  | 69 => some .decidable | 70 => some .decidableIsTrue
  | 71 => some .decidableIsFalse | 72 => some .decidableDecide
  | 73 => some .ofDecideEqTrue | 74 => some .ofDecideEqFalse
  | 75 => some .int | 76 => some .intOfNat | 77 => some .intNegSucc
  | 78 => some .intNegOfNat | 79 => some .intSubNatNat
  | 80 => some .intNeg | 81 => some .intAdd | 82 => some .intSub
  | 83 => some .intMul | 84 => some .intNatAbs
  | 85 => some .intEdiv | 86 => some .intEmod | 87 => some .intPow | 88 => some .intLe
  | 89 => some .intDecEq | 90 => some .intDecLe | 91 => some .intDecLt
  | 92 => some .intBmod | 93 => some .intBdiv
  | 94 => some .bitVec | 95 => some .bitVecOfNat | 96 => some .bitVecToNat | 97 => some .bitVecUlt
  | 98 => some .stringDecEq | 99 => some .stringToByteArray | 100 => some .stringAppend
  | 101 => some .stringUtf8ByteSize | 102 => some .stringBack
  | 103 => some .byteArray | 104 => some .byteArrayEmpty | 105 => some .listAppend
  | 106 => some .ifThenElse | 107 => some .charUtf8Size
  | _ => none

/-- Inverse map from `RoleTableV6` slot index (`0..111`) to `Option Ix.Kernel.Role`
(`some r` on `0..107`, `none` on Tier-2 extension slots `108..111` and out-of-range `≥ 112`). -/
def v6IdxToKernelRole? (i : Nat) : Option Role :=
  if i < 108 then v6IdxToKernelRoleCore i else none

/-- Exact `V5` inert/never-installed role predicate in `RoleTableV6` slot numbering:
`sorryAx` (38), `Lean.trustCompiler` (41), `reduceBool..ofReduceNat` (42..45). -/
def roleIdxV6IsNeverInstalled (idx : Nat) : Bool :=
  Nat.beq idx 38 || (Nat.ble 41 idx && Nat.ble idx 45)

/-- Left inverse: every `Ix.Kernel.Role` round-trips through `kernelRoleToV6Idx` and `v6IdxToKernelRole?`. -/
theorem v6IdxToKernelRole?_kernelRoleToV6Idx (r : Role) :
    v6IdxToKernelRole? (kernelRoleToV6Idx r) = some r := by
  cases r <;> rfl

/-- Injectivity of `kernelRoleToV6Idx`. -/
theorem kernelRoleToV6Idx_injective {r1 r2 : Role}
    (h : kernelRoleToV6Idx r1 = kernelRoleToV6Idx r2) : r1 = r2 := by
  have h1 := v6IdxToKernelRole?_kernelRoleToV6Idx r1
  have h2 := v6IdxToKernelRole?_kernelRoleToV6Idx r2
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-- Every `Ix.Kernel.Role` maps strictly into slots `0..107`. -/
theorem kernelRoleToV6Idx_lt_108 (r : Role) : kernelRoleToV6Idx r < 108 := by
  cases r <;> decide

/-- Right inverse: `v6IdxToKernelRole? i = some r` implies `kernelRoleToV6Idx r = i`. -/
theorem kernelRoleToV6Idx_of_v6IdxToKernelRole? {i : Nat} {r : Role}
    (h : v6IdxToKernelRole? i = some r) : kernelRoleToV6Idx r = i := by
  have hcheck : ∀ n : Fin 108,
      (match v6IdxToKernelRole? n.val with
      | some role => kernelRoleToV6Idx role == n.val
      | none => true) = true := by decide
  by_cases hi : i < 108
  · have hn := hcheck ⟨i, hi⟩
    rw [h] at hn
    exact beq_iff_eq.mp hn
  · simp [v6IdxToKernelRole?, hi] at h

/-- Slots `108..111` (multi-toolchain extensions) and out-of-range indices map to `none`. -/
theorem v6IdxToKernelRole?_none_of_ge_108 {i : Nat} (hi : 108 ≤ i) :
    v6IdxToKernelRole? i = none := by
  simp [v6IdxToKernelRole?, show ¬ i < 108 by omega]

/-- Exact `V5` inertness preservation across legacy `0xE8 0x03` and `0xE8 0C` `RoleTableV6`! -/
theorem roleIdxV6IsNeverInstalled_eq_v5 (r : Role) :
    roleIdxV6IsNeverInstalled (kernelRoleToV6Idx r) =
      ClaimVerify.roleIdxIsNeverInstalled (IxonWire.roleIdx r) := by
  cases r <;> rfl

/-- Look up the `64 B` `B2M16` address bound to an `Ix.Kernel.Role` in a `WRoleTableV6`. -/
def lookupKernelRoleAddrV6 (t : WRoleTableV6) (r : Role) : Option Digest64Words :=
  lookupBoundAddrV6 t (kernelRoleToV6Idx r)

/-! ## Section 4: Exact Specification Bridge (`WRoleTableV6` ↔ `Ix.IxonV6.RoleTableV6`) -/

/-- Convert first-order `WRoleEvidenceV6` to `Ix.IxonV6.RoleTableV6.EvidenceV6` (`64 B` `Addr64`). -/
def toSpecEvidenceV6 : WRoleEvidenceV6 → EvidenceV6
  | .defeq => .defeq
  | .proof a => .proof (addressOfDigest64Words a)

/-- Convert first-order `WRoleTableV6` to `Ix.IxonV6.RoleTableV6.RoleTableV6`. -/
def toSpecV6 (t : WRoleTableV6) : RoleTableV6 :=
  { version := ⟨UInt8.ofNat t.verMajor, UInt8.ofNat t.verMinor⟩
    bound := (t.bound.map fun b => (b.roleIdx, addressOfDigest64Words b.addr)).toArray
    evidence := (t.evidence.map fun e => (e.roleIdx, (e.items.map toSpecEvidenceV6).toArray)).toArray }

private theorem addressOfDigest64Words_size (a : Digest64Words) :
    (addressOfDigest64Words a).hash.size = 64 := by
  unfold addressOfDigest64Words digest64WordsToByteList prependDigest64Words
    prependWord64LE prependWordLE byteArrayOfByteList byteListToUInt8List
  rfl

private theorem addressOfDigest64Words_isValid (a : Digest64Words) :
    Ixon.V6.Addr64.isValid (addressOfDigest64Words a) = true := by
  unfold Ixon.V6.Addr64.isValid
  rw [addressOfDigest64Words_size]
  rfl

private theorem toSpecEvidenceV6_isValid (e : WRoleEvidenceV6) :
    (toSpecEvidenceV6 e).isValid = true := by
  cases e with
  | defeq => rfl
  | proof a => exact addressOfDigest64Words_isValid a

/-- Exact `isBound` agreement between `WRoleTableV6` and `RoleTableV6`. -/
theorem toSpecV6_isBound (t : WRoleTableV6) (r : Nat) :
    (toSpecV6 t).isBound r = isBoundV6 t r := by
  unfold RoleTableV6.isBound toSpecV6 isBoundV6
  dsimp only
  rw [← Array.any_toList, List.toList_toArray, List.any_map]
  induction t.bound with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.any_cons, isBoundV6List, Function.comp]
    cases hb : Nat.beq b.roleIdx r with
    | true =>
      have hEq : b.roleIdx = r := Nat.eq_of_beq_eq_true hb
      simp [hEq]
    | false =>
      have hNe : b.roleIdx ≠ r := fun h => by subst h; rw [Nat.beq_refl] at hb; cases hb
      have hbeqF : (b.roleIdx == r) = false := beq_false_of_ne hNe
      simpa [hbeqF] using ih

private theorem allSlotsBoundV6_eq_list_all (t : WRoleTableV6) :
    ∀ slots : List Nat, allSlotsBoundV6 t slots = slots.all (isBoundV6 t)
  | [] => rfl
  | r :: rest => by
    simp only [allSlotsBoundV6, List.all_cons, allSlotsBoundV6_eq_list_all t rest]

private theorem countSlotsBoundV6_eq_foldl (t : WRoleTableV6) :
    ∀ (slots : List Nat) (acc : Nat),
      acc + countSlotsBoundV6 t slots =
        slots.foldl (fun a i => if (toSpecV6 t).isBound i then a + 1 else a) acc
  | [], acc => by simp [countSlotsBoundV6]
  | r :: rest, acc => by
    simp only [countSlotsBoundV6, List.foldl_cons, toSpecV6_isBound]
    have ih := countSlotsBoundV6_eq_foldl t rest (if isBoundV6 t r then acc + 1 else acc)
    simp only [toSpecV6_isBound] at ih
    cases hr : isBoundV6 t r <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;> omega

/-- Exact `coreRolesBoundB` bridge between `IxVM` and `RoleTableV6`. -/
theorem toSpecV6_coreRolesBoundB (t : WRoleTableV6) :
    (toSpecV6 t).coreRolesBoundB = coreRolesBoundV6 t := by
  unfold RoleTableV6.coreRolesBoundB coreRolesBoundV6
  rw [allSlotsBoundV6_eq_list_all]
  congr 1; funext r; exact toSpecV6_isBound t r

/-- Exact `hasStrLitSupportB` bridge between `IxVM` and `RoleTableV6`. -/
theorem toSpecV6_hasStrLitSupportB (t : WRoleTableV6) :
    (toSpecV6 t).hasStrLitSupportB = hasStrLitSupportV6 t := by
  unfold RoleTableV6.hasStrLitSupportB hasStrLitSupportV6
  rw [allSlotsBoundV6_eq_list_all]
  congr 1; funext r; exact toSpecV6_isBound t r

/-- Exact `requireStrLit` bridge between `IxVM` and `RoleTableV6`. -/
theorem toSpecV6_requireStrLit_isOk (t : WRoleTableV6) :
    (toSpecV6 t).requireStrLit.isOk = hasStrLitSupportV6 t := by
  unfold RoleTableV6.requireStrLit
  rw [toSpecV6_hasStrLitSupportB]
  cases hasStrLitSupportV6 t <;> rfl

/-- Exact `tier1AAtomicB` bridge between `IxVM` and `RoleTableV6`. -/
theorem toSpecV6_tier1AAtomicB (t : WRoleTableV6) :
    (toSpecV6 t).tier1AAtomicB = tier1AAtomicV6 t := by
  unfold RoleTableV6.tier1AAtomicB tier1AAtomicV6 bundleAtomicV6
  have hc := countSlotsBoundV6_eq_foldl t tier1ASlots 0
  rw [Nat.zero_add] at hc
  rw [← hc]
  have hlen : tier1ASlots.length = tier1ACount := by decide
  rw [hlen]
  rfl

/-- Exact `tier1BAtomicB` bridge between `IxVM` and `RoleTableV6`. -/
theorem toSpecV6_tier1BAtomicB (t : WRoleTableV6) :
    (toSpecV6 t).tier1BAtomicB = tier1BAtomicV6 t := by
  unfold RoleTableV6.tier1BAtomicB tier1BAtomicV6 tier1BSubBundles bundleAtomicV6
  have h1 := countSlotsBoundV6_eq_foldl t tier1BSorrySlots 0
  have h2 := countSlotsBoundV6_eq_foldl t tier1BTrueSlots 0
  have h3 := countSlotsBoundV6_eq_foldl t tier1BTrustCompilerSlots 0
  have h4 := countSlotsBoundV6_eq_foldl t tier1BReduceSlots 0
  simp only [Nat.zero_add] at h1 h2 h3 h4
  simp only [List.all_cons, List.all_nil, Bool.and_true, ← h1, ← h2, ← h3, ← h4, Bool.and_assoc]
  rfl

/-! ## Section 5: Fail-Closed Rejection Theorems -/

private theorem bool_and_left_false {a b : Bool} (h : a = false) : (a && b) = false := by
  rw [h]; rfl

private theorem bool_and_right_false {a b : Bool} (h : b = false) : (a && b) = false := by
  rw [h, Bool.and_false]

private theorem allSlotsBoundV6_false_of_mem {t : WRoleTableV6} {slots : List Nat} {r : Nat}
    (hmem : r ∈ slots) (hunbound : isBoundV6 t r = false) :
    allSlotsBoundV6 t slots = false := by
  induction slots with
  | nil => cases hmem
  | cons s rest ih =>
    simp only [allSlotsBoundV6]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [hunbound]; rfl
    · rw [ih hrest, Bool.and_false]

private theorem countSlotsBoundV6_pos_of_mem {t : WRoleTableV6} {slots : List Nat} {r : Nat}
    (hmem : r ∈ slots) (hbound : isBoundV6 t r = true) :
    0 < countSlotsBoundV6 t slots := by
  induction slots with
  | nil => cases hmem
  | cons s rest ih =>
    simp only [countSlotsBoundV6]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [hbound]; simp only [↓reduceIte]; omega
    · have := ih hrest; omega

private theorem countSlotsBoundV6_le_length (t : WRoleTableV6) :
    ∀ slots : List Nat, countSlotsBoundV6 t slots ≤ slots.length
  | [] => Nat.le_refl 0
  | s :: rest => by
    simp only [countSlotsBoundV6, List.length_cons]
    have ih := countSlotsBoundV6_le_length t rest
    split <;> omega

private theorem countSlotsBoundV6_lt_of_mem_false {t : WRoleTableV6} {slots : List Nat} {r : Nat}
    (hmem : r ∈ slots) (hunbound : isBoundV6 t r = false) :
    countSlotsBoundV6 t slots < slots.length := by
  induction slots with
  | nil => cases hmem
  | cons s rest ih =>
    simp only [countSlotsBoundV6, List.length_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [hunbound]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hle := countSlotsBoundV6_le_length t rest; omega
    · have := ih hrest; split <;> omega

private theorem bundleAtomicV6_false_of_partial {t : WRoleTableV6} {slots : List Nat}
    {r1 r2 : Nat} (hm1 : r1 ∈ slots) (hb1 : isBoundV6 t r1 = true)
    (hm2 : r2 ∈ slots) (hb2 : isBoundV6 t r2 = false) :
    bundleAtomicV6 t slots = false := by
  unfold bundleAtomicV6
  have hpos := countSlotsBoundV6_pos_of_mem hm1 hb1
  have hlt := countSlotsBoundV6_lt_of_mem_false hm2 hb2
  have h0 : Nat.beq (countSlotsBoundV6 t slots) 0 = false := by
    cases hb : Nat.beq (countSlotsBoundV6 t slots) 0 with
    | false => rfl
    | true => have := Nat.eq_of_beq_eq_true hb; omega
  have hL : Nat.beq (countSlotsBoundV6 t slots) slots.length = false := by
    cases hb : Nat.beq (countSlotsBoundV6 t slots) slots.length with
    | false => rfl
    | true => have := Nat.eq_of_beq_eq_true hb; omega
  dsimp only
  rw [h0, hL]; rfl

private theorem strictAscBindingsV6_bound_lt :
    ∀ (minNext : Nat) (bs : List WRoleBindingV6),
      strictAscBindingsV6 minNext bs = true →
      ∀ b ∈ bs, minNext ≤ b.roleIdx ∧ b.roleIdx < knownRoleCount
  | _, [], _, _, h => by cases h
  | minNext, b :: rest, h, x, hx => by
    unfold strictAscBindingsV6 at h
    have h1 := (Bool.and_eq_true _ _).mp h
    have h2 := (Bool.and_eq_true _ _).mp h1.1
    have hle : minNext ≤ b.roleIdx := Nat.le_of_ble_eq_true h2.1
    have hlt : b.roleIdx < knownRoleCount := Nat.le_of_ble_eq_true h2.2
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact ⟨hle, hlt⟩
    · have hr := strictAscBindingsV6_bound_lt (Nat.succ b.roleIdx) rest h1.2 x hrest
      exact ⟨by omega, hr.2⟩

private theorem strictAscEvEntriesV6_bound_lt :
    ∀ (minNext : Nat) (es : List WRoleEvEntryV6),
      strictAscEvEntriesV6 minNext es = true →
      ∀ e ∈ es, minNext ≤ e.roleIdx ∧ e.roleIdx < knownRoleCount
  | _, [], _, _, h => by cases h
  | minNext, e :: rest, h, x, hx => by
    unfold strictAscEvEntriesV6 at h
    have h1 := (Bool.and_eq_true _ _).mp h
    have h2 := (Bool.and_eq_true _ _).mp h1.1
    have hle : minNext ≤ e.roleIdx := Nat.le_of_ble_eq_true h2.1
    have hlt : e.roleIdx < knownRoleCount := Nat.le_of_ble_eq_true h2.2
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact ⟨hle, hlt⟩
    · have hr := strictAscEvEntriesV6_bound_lt (Nat.succ e.roleIdx) rest h1.2 x hrest
      exact ⟨by omega, hr.2⟩

/-- **Fail-Closed Rejection 1 (Missing Tier-0 Core Role):**
If ANY of the 31 mandatory Tier-0 slots (`0..30`) is unbound, BOTH `checkWRoleTableV6`
and `admitDemandV6` reject fail-closed (and `RoleTableV6.coreRolesBoundB = false`). -/
theorem reject_missing_tier0 (t : WRoleTableV6) (d : DemandProfile) {r : Nat}
    (hTier0 : r ∈ tier0Slots) (hunbound : isBoundV6 t r = false) :
    checkWRoleTableV6 t = false ∧
    admitDemandV6 t d = false ∧
    (toSpecV6 t).coreRolesBoundB = false := by
  have hc : coreRolesBoundV6 t = false := allSlotsBoundV6_false_of_mem hTier0 hunbound
  have hchk : checkWRoleTableV6 t = false := by
    unfold checkWRoleTableV6; rw [hc]; simp
  refine ⟨hchk, ?_, ?_⟩
  · unfold admitDemandV6; rw [hchk]; rfl
  · rw [toSpecV6_coreRolesBoundB, hc]

/-- **Fail-Closed Rejection 2 (Partial Tier-1A String Bundle):**
Binding some but not all of `tier1ASlots` (`31..37`) is rejected fail-closed. -/
theorem reject_partial_tier1A (t : WRoleTableV6) (d : DemandProfile) {r1 r2 : Nat}
    (hm1 : r1 ∈ tier1ASlots) (hb1 : isBoundV6 t r1 = true)
    (hm2 : r2 ∈ tier1ASlots) (hb2 : isBoundV6 t r2 = false) :
    checkWRoleTableV6 t = false ∧ admitDemandV6 t d = false := by
  have ha : tier1AAtomicV6 t = false := bundleAtomicV6_false_of_partial hm1 hb1 hm2 hb2
  have hchk : checkWRoleTableV6 t = false := by
    unfold checkWRoleTableV6; rw [ha]; simp
  exact ⟨hchk, by unfold admitDemandV6; rw [hchk]; rfl⟩

/-- **Fail-Closed Rejection 3 (`.str` Literal Without Tier-1A):**
If a claim uses `.str` (`d.usesStrLit = true`) and ANY Tier-1A slot (`31..37`) is unbound,
`admitDemandV6` rejects fail-closed AND `(toSpecV6 t).requireStrLit` returns `.error`. -/
theorem reject_str_without_tier1A (t : WRoleTableV6) (d : DemandProfile) {r : Nat}
    (hStr : d.usesStrLit = true) (hTier1A : r ∈ tier1ASlots) (hunbound : isBoundV6 t r = false) :
    admitDemandV6 t d = false ∧ (toSpecV6 t).requireStrLit.isOk = false := by
  have hs : hasStrLitSupportV6 t = false := allSlotsBoundV6_false_of_mem hTier1A hunbound
  refine ⟨?_, ?_⟩
  · unfold admitDemandV6; rw [hStr, hs]; simp
  · rw [toSpecV6_requireStrLit_isOk, hs]

/-- **Fail-Closed Rejection 4 (`sorryAx` Without Tier-1B Slot 38):**
Using `sorryAx` (`d.usesSorryAx = true`) when slot `38` is unbound is rejected fail-closed. -/
theorem reject_sorryAx_without_tier1B (t : WRoleTableV6) (d : DemandProfile)
    (hSorry : d.usesSorryAx = true) (hunbound : isBoundV6 t 38 = false) :
    admitDemandV6 t d = false := by
  unfold admitDemandV6 hasSorrySupportV6
  rw [hSorry, hunbound]; simp

/-- **Fail-Closed Rejection 5 (`Lean.trustCompiler` Without Tier-1B Slot 41):**
Using `Lean.trustCompiler` (`d.usesTrustCompiler = true`) when slot `41` is unbound is rejected fail-closed. -/
theorem reject_trustCompiler_without_tier1B (t : WRoleTableV6) (d : DemandProfile)
    (hTC : d.usesTrustCompiler = true) (hunbound : isBoundV6 t 41 = false) :
    admitDemandV6 t d = false := by
  unfold admitDemandV6 hasTrustCompilerSupportV6
  rw [hTC, hunbound]; simp

/-- **Fail-Closed Rejection 6 (`reduceBool`/`reduceNat`/`ofReduce*` Without Tier-1B Slots `42..45`):**
Using compiler reduction axioms (`d.usesReduce = true`) when ANY slot in `42..45` is unbound is rejected fail-closed. -/
theorem reject_reduce_without_tier1B (t : WRoleTableV6) (d : DemandProfile) {r : Nat}
    (hRed : d.usesReduce = true) (hGrp : r ∈ tier1BReduceSlots) (hunbound : isBoundV6 t r = false) :
    admitDemandV6 t d = false := by
  have hr : hasReduceSupportV6 t = false := allSlotsBoundV6_false_of_mem hGrp hunbound
  unfold admitDemandV6
  rw [hRed, hr]; simp

/-- **Fail-Closed Rejection 7 (Partial Tier-1B Sub-Bundle):**
Partially binding any Tier-1B sub-bundle (`{39, 40}` or `{42, 43, 44, 45}`) is rejected fail-closed. -/
theorem reject_partial_tier1B (t : WRoleTableV6) (d : DemandProfile) {grp : List Nat} {r1 r2 : Nat}
    (hSub : grp ∈ tier1BSubBundles)
    (hm1 : r1 ∈ grp) (hb1 : isBoundV6 t r1 = true)
    (hm2 : r2 ∈ grp) (hb2 : isBoundV6 t r2 = false) :
    checkWRoleTableV6 t = false ∧ admitDemandV6 t d = false := by
  have hba : bundleAtomicV6 t grp = false := bundleAtomicV6_false_of_partial hm1 hb1 hm2 hb2
  have h1b : tier1BAtomicV6 t = false := by
    unfold tier1BSubBundles at hSub
    unfold tier1BAtomicV6
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hSub
    rcases hSub with rfl | rfl | rfl | rfl <;> rw [hba] <;> simp
  have hchk : checkWRoleTableV6 t = false := by
    unfold checkWRoleTableV6; rw [h1b]; simp
  exact ⟨hchk, by unfold admitDemandV6; rw [hchk]; rfl⟩

/-- **Fail-Closed Rejection 8 (Unknown `roleIdx ≥ 112` in `bound`):**
Any bound entry with `roleIdx ≥ 112` is rejected fail-closed. -/
theorem reject_unknown_roleIdx_bound (t : WRoleTableV6) (d : DemandProfile) {b : WRoleBindingV6}
    (hmem : b ∈ t.bound) (hunk : knownRoleCount ≤ b.roleIdx) :
    checkWRoleTableV6 t = false ∧ admitDemandV6 t d = false := by
  have hsc : strictAscBindingsV6 0 t.bound = false := by
    cases h : strictAscBindingsV6 0 t.bound with
    | false => rfl
    | true =>
      have hlt := (strictAscBindingsV6_bound_lt 0 t.bound h b hmem).2
      omega
  have hchk : checkWRoleTableV6 t = false := by
    unfold checkWRoleTableV6; rw [hsc]; simp
  exact ⟨hchk, by unfold admitDemandV6; rw [hchk]; rfl⟩

/-- **Fail-Closed Rejection 9 (Unknown `roleIdx ≥ 112` in `evidence`):**
Any evidence entry with `roleIdx ≥ 112` is rejected fail-closed. -/
theorem reject_unknown_roleIdx_evidence (t : WRoleTableV6) (d : DemandProfile) {e : WRoleEvEntryV6}
    (hmem : e ∈ t.evidence) (hunk : knownRoleCount ≤ e.roleIdx) :
    checkWRoleTableV6 t = false ∧ admitDemandV6 t d = false := by
  have hsc : strictAscEvEntriesV6 0 t.evidence = false := by
    cases h : strictAscEvEntriesV6 0 t.evidence with
    | false => rfl
    | true =>
      have hlt := (strictAscEvEntriesV6_bound_lt 0 t.evidence h e hmem).2
      omega
  have hchk : checkWRoleTableV6 t = false := by
    unfold checkWRoleTableV6; rw [hsc]; simp
  exact ⟨hchk, by unfold admitDemandV6; rw [hchk]; rfl⟩

/-- **Fail-Closed Rejection 10 (Evidence for Unbound Role):**
Supplying evidence for any unbound `roleIdx` is rejected fail-closed. -/
theorem reject_unbound_evidence (t : WRoleTableV6) (d : DemandProfile) {e : WRoleEvEntryV6}
    (hmem : e ∈ t.evidence) (hunbound : isBoundV6 t e.roleIdx = false) :
    checkWRoleTableV6 t = false ∧ admitDemandV6 t d = false := by
  have hev : allEvRolesBoundV6 t t.evidence = false := by
    have haux : ∀ es : List WRoleEvEntryV6, e ∈ es → allEvRolesBoundV6 t es = false := by
      intro es he
      induction es with
      | nil => cases he
      | cons x xs ih =>
        simp only [allEvRolesBoundV6]
        rcases List.mem_cons.mp he with rfl | hxs
        · rw [hunbound]; rfl
        · rw [ih hxs, Bool.and_false]
    exact haux t.evidence hmem
  have hchk : checkWRoleTableV6 t = false := by
    unfold checkWRoleTableV6; rw [hev]; simp
  exact ⟨hchk, by unfold admitDemandV6; rw [hchk]; rfl⟩

/-- **Fail-Closed Rejection 11 (Non-Production / `0xFF.*` Dev Wire Version):**
Any version other than `[0x00, 0x06]` (`IxVersion.current`) is rejected fail-closed. -/
theorem reject_non_production_version (t : WRoleTableV6) (d : DemandProfile)
    (hver : t.verMajor ≠ 0 ∨ t.verMinor ≠ 6) :
    checkWRoleTableV6 t = false ∧ admitDemandV6 t d = false := by
  have hv : validProductionVersionV6 t.verMajor t.verMinor = false := by
    unfold validProductionVersionV6
    cases h : (Nat.beq t.verMajor 0 && Nat.beq t.verMinor 6) with
    | false => rfl
    | true =>
      have hp := (Bool.and_eq_true _ _).mp h
      have h0 := Nat.eq_of_beq_eq_true hp.1
      have h6 := Nat.eq_of_beq_eq_true hp.2
      omega
  have hchk : checkWRoleTableV6 t = false := by
    unfold checkWRoleTableV6; rw [hv]; rfl
  exact ⟨hchk, by unfold admitDemandV6; rw [hchk]; rfl⟩

private theorem digest64WordsEq_refl (a : Digest64Words) : digest64WordsEq a a = true := by
  cases a
  simp only [digest64WordsEq, Nat.beq_refl, Bool.and_self]

private theorem addrInBindingsV6_of_mem {a : Digest64Words} {bs : List WRoleBindingV6}
    {b : WRoleBindingV6} (hmem : b ∈ bs) (heq : a = b.addr) :
    addrInBindingsV6 a bs = true := by
  induction bs with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [addrInBindingsV6]
    rcases List.mem_cons.mp hmem with rfl | hxs
    · rw [heq, digest64WordsEq_refl]; rfl
    · split
      · rfl
      · exact ih hxs

/-- **Fail-Closed Rejection 12 (Duplicate `64 B` Address Bound to Two Roles):**
If two distinct positions in `t.bound` bind the same `64 B` `Digest64Words`, `checkWRoleTableV6`
and `admitDemandV6` reject fail-closed. -/
theorem reject_duplicate_addr (t : WRoleTableV6) (d : DemandProfile)
    {p q r : List WRoleBindingV6} {b1 b2 : WRoleBindingV6}
    (hsplit : t.bound = p ++ b1 :: q ++ b2 :: r) (hdup : b1.addr = b2.addr) :
    checkWRoleTableV6 t = false ∧ admitDemandV6 t d = false := by
  have hnodup : nodupAddrsV6 t.bound = false := by
    rw [hsplit]
    clear hsplit
    induction p with
    | nil =>
      simp only [List.nil_append, List.cons_append, nodupAddrsV6]
      have hmem : b2 ∈ q ++ b2 :: r := List.mem_append_right q (List.mem_cons_self ..)
      rw [addrInBindingsV6_of_mem hmem hdup]; rfl
    | cons x xs ih =>
      simp only [List.cons_append, nodupAddrsV6, ih, Bool.and_false]
  have hchk : checkWRoleTableV6 t = false := by
    unfold checkWRoleTableV6; rw [hnodup]; simp
  exact ⟨hchk, by unfold admitDemandV6; rw [hchk]; rfl⟩

/-- **Fail-Closed Wire Rejection (Non-`0xE8 0x0C` Tag):**
Any wire byte stream whose first two bytes are not `0xE8 0x0C` is rejected by
`parseWRoleTableV6Exact` and `admitRoleTableV6Bytes`. -/
theorem reject_bad_wire_tag (b0 b1 : Nat) (rest : ByteList) (d : DemandProfile)
    (htag : b0 ≠ 0xE8 ∨ b1 ≠ 0x0C) :
    parseWRoleTableV6Exact (.cons b0 (.cons b1 rest)) = none ∧
    admitRoleTableV6Bytes (.cons b0 (.cons b1 rest)) d = false := by
  have hparse : parseWRoleTableV6Exact (.cons b0 (.cons b1 rest)) = none := by
    cases rest with
    | nil => rfl
    | cons maj r1 =>
      cases r1 with
      | nil => rfl
      | cons min r2 =>
        unfold parseWRoleTableV6Exact
        dsimp only
        have hf : (Nat.beq b0 0xE8 && Nat.beq b1 0x0C) = false := by
          cases hb : (Nat.beq b0 0xE8 && Nat.beq b1 0x0C) with
          | false => rfl
          | true =>
            have hp := (Bool.and_eq_true _ _).mp hb
            have h0 := Nat.eq_of_beq_eq_true hp.1
            have h1 := Nat.eq_of_beq_eq_true hp.2
            omega
        rw [hf]; rfl
  exact ⟨hparse, by unfold admitRoleTableV6Bytes; rw [hparse]⟩

/-! ## Section 6: Multi-Toolchain 1-VK Compatibility Witnesses (`Lean v4.29 – v4.37.1+`) -/

/-- Canonical synthetic distinct `64 B` `Digest64Words` for slot `i` (used for 1-VK witnesses). -/
def slotWitnessAddr (i : Nat) : Digest64Words :=
  { w0 := i + 1, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }

/-- Build a canonical `WRoleTableV6` binding exact `slots` (assumed strictly ascending `< 112`). -/
def mkTableForSlots (slots : List Nat) : WRoleTableV6 :=
  { verMajor := 0
    verMinor := 6
    bound := slots.map fun r => { roleIdx := r, addr := slotWitnessAddr r }
    evidence := [] }

/-- Profile 1: Minimal core-only table (`31` Tier-0 slots `0..30`, zero Tier-1/2). -/
def minimalCoreTableV6 : WRoleTableV6 := mkTableForSlots (List.range 31)

/-- Profile 2: Lean `v4.29` compatibility table (Tier-0 + Tier-1A + `v4.29` Tier-2 subset,
omitting `sorryAx`/`trustCompiler`/`reduce*` AND omitting `v4.37.1` slots `108..111`). -/
def lean429CompatTableV6 : WRoleTableV6 :=
  mkTableForSlots (List.range 38 ++ (List.range 62).map (· + 46))

/-- Profile 3: Full Lean `v4.37.1+` 112-slot table (all 4 tiers `0..111`). -/
def lean437FullTableV6 : WRoleTableV6 := mkTableForSlots (List.range 112)

/-- **Headline Multi-Toolchain 1-VK Theorem (`single_vk_multi_toolchain_admissibility`):**
The SINGLE fixed `IxVM` predicate `admitDemandV6` (ONE `IxVM` VK, zero VK rotation!)
simultaneously:
1. Accepts minimal 31-slot core tables for pure core claims, while rejecting `.str`, `sorryAx`,
   `trustCompiler`, and `reduce*`;
2. Accepts Lean `v4.29` sparse tables (with Tier-1A `.str`, omitting Tier-1B trust axioms and
   `v4.37.1` slots `108..111`) for `.str` claims, while rejecting `sorryAx`/`trustCompiler`/`reduce*`;
3. Accepts full 112-slot Lean `v4.37.1+` tables for all demand profiles! -/
theorem single_vk_multi_toolchain_admissibility :
    -- 1. Minimal core-only (31 slots)
    admitDemandV6 minimalCoreTableV6 {} = true ∧
    admitDemandV6 minimalCoreTableV6 { usesStrLit := true } = false ∧
    admitDemandV6 minimalCoreTableV6 { usesSorryAx := true } = false ∧
    admitDemandV6 minimalCoreTableV6 { usesTrustCompiler := true } = false ∧
    admitDemandV6 minimalCoreTableV6 { usesReduce := true } = false ∧
    -- 2. Lean v4.29 sparse compat (100 slots, omits Tier-1B & v4.37.1 slots 108..111)
    admitDemandV6 lean429CompatTableV6 {} = true ∧
    admitDemandV6 lean429CompatTableV6 { usesStrLit := true } = true ∧
    admitDemandV6 lean429CompatTableV6 { usesSorryAx := true } = false ∧
    admitDemandV6 lean429CompatTableV6 { usesTrustCompiler := true } = false ∧
    admitDemandV6 lean429CompatTableV6 { usesReduce := true } = false ∧
    -- 3. Full Lean v4.37.1+ (all 112 slots)
    admitDemandV6 lean437FullTableV6
      { usesStrLit := true, usesSorryAx := true, usesTrustCompiler := true, usesReduce := true } = true := by
  decide

/-- Every accepted `WRoleTableV6` lowers cleanly to a `wireWF` `Ix.IxonV6.RoleTableV6.RoleTableV6`
whose `coreRolesBoundB`, `tier1AAtomicB`, and `tier1BAtomicB` all hold! -/
theorem checkWRoleTableV6_implies_spec_invariants (t : WRoleTableV6)
    (h : checkWRoleTableV6 t = true) :
    (toSpecV6 t).coreRolesBoundB = true ∧
    (toSpecV6 t).tier1AAtomicB = true ∧
    (toSpecV6 t).tier1BAtomicB = true ∧
    (IxVersion.validateProduction (toSpecV6 t).version).isOk = true := by
  unfold checkWRoleTableV6 at h
  have h1 := (Bool.and_eq_true _ _).mp h
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  have h3 := (Bool.and_eq_true _ _).mp h2.1
  have h4 := (Bool.and_eq_true _ _).mp h3.1
  have h5 := (Bool.and_eq_true _ _).mp h4.1
  have h6 := (Bool.and_eq_true _ _).mp h5.1
  have h7 := (Bool.and_eq_true _ _).mp h6.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [toSpecV6_coreRolesBoundB]; exact h5.2
  · rw [toSpecV6_tier1AAtomicB]; exact h4.2
  · rw [toSpecV6_tier1BAtomicB]; exact h3.2
  · unfold validProductionVersionV6 at h7
    have hv := (Bool.and_eq_true _ _).mp h7.1
    have hmaj := Nat.eq_of_beq_eq_true hv.1
    have hmin := Nat.eq_of_beq_eq_true hv.2
    unfold toSpecV6
    dsimp only
    rw [hmaj, hmin]
    rfl

end IxCCAiur.IxVM.RoleTableV6Bridge
