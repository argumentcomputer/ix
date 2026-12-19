import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCK.Kernel.Checker
import IxCK.Kernel.Checker.Silent
import IxCK.Kernel.Checker.FinalCheck

/-! # Full Single-Source `IxVM::verify_claim` Verifier (`IxCCAiur.IxVM.ClaimVerify`)

Pure, total, Mathlib-free Lean 4 implementation of the complete `IxVM::verify_claim`
protocol over the 8-field Goldilocks public claim-digest ABI (`d0 .. d7 : Nat`),
invoking the **unmodified** certified kernel (`Ix.Kernel.checkDeclsPure`,
`Ix.Kernel.whnf`, `Ix.Kernel.isDefEqCore`, `Ix.Kernel.inferTypeCore`,
`Ix.Kernel.annotateCore`, `Ix.Kernel.ensureSortCore`). Hashing enters through a
`hashWordsFn` argument, instantiated with pure BLAKE3 by `IxCCAiur.IxVM.PureVerify`, which
holds the `*Store` loaders and the `IxCCAiur.IxVM.verify` entry point.

## Supported Claim Variants (`IxVM/IxVM/Source/KernelClaim.lean:1887-1959`)
* Variant `3` — `Eval` (`validator = 3`): checks input & output via unmodified
  `Ix.Kernel.checkDeclsPure`, checks output definition shape/type, reduces input
  to normal form via `Ix.Kernel.whnf` (`evalNfFuel`) and compares structurally.
* Variant `4` — `Check`: authenticates role table (`0xE8 0x03`, `checkWRoleTable`),
  optional assumption/axiom trees, transitively collects & authenticates all
  referenced constants & literal blobs, and checks via unmodified
  `Ix.Kernel.checkDeclsPure .verified`.
* Variant `5` — `CheckEnv`: authenticates non-empty owned assumption tree, enforces
  dependency containment within owned ∪ assumed leaves, and checks via unmodified
  `Ix.Kernel.checkDeclsPure .verified`.
* Variant `6` — `Reveal` (`validator = 0`): authenticates constant & binder section,
  verifies bitmask-selected fields and `expr_addr` digests byte-for-byte.
* Variant `7` — `Contains` (`validator = 0`): verifies channel-1 Merkle assumption
  tree root and leaf membership.
* Variant `9` — retired `resource-v1`: unconditionally rejected (`0`).
* Variant `10` — `Binding` (`validator = 3`): checks `specDigestBytes`, loads &
  validates channel-6 `RoleTable`, checks bound role constants via
  `Ix.Kernel.checkDeclsPure .verified` and role `.eqns` via `checkRoleEquationsStrictFO`.

Zero `Std.HashMap`, zero `Std.HashSet`, zero `USize`, zero `EStateM`, zero `Cached`,
zero `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`/`partial`/`unsafe`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ClaimVerify

open Ix.Kernel
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire

/-- Pure kernel fuel (`2^62 - 1`, matching `--preset ixvm`'s `fuelEraseMin = 2^62 - 1`) used for
`checkDeclsTrieFinalWithFinal` / `whnfFinal` inside `ClaimVerify` (enables exact `FuelErase`
at `minFuel = 2^62 - 1`). -/
def claimKernelFuel : Nat := 4611686018427387903

/-- DFS / transitive-collection step fuel (`2^62 - 1`, matching `--preset ixvm`'s `fuelEraseMin = 2^62 - 1`,
enables exact `FuelErase` at `minFuel = 2^62 - 1`). -/
def claimWalkFuel : Nat := 4611686018427387903

/-! ## Section 1: Claim Context & `Contains` (Variant 7) -/

/-- Parsed common claim context (`spec`, `binding`, optional `axioms`) as flat 8-word `DigestWords`. -/
structure ParseClaimContext where
  ok : Bool
  bindingAddr : DigestWords
  hasAxioms : Bool
  axiomsAddr : DigestWords
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Parse `(spec, binding, optAxioms)` and assert `spec == specDigestWords`
(`KernelClaim.lean:963-972`; flat `DigestWords`, 1-row `digestWordsEq`). -/
def parseClaimContext (s : ByteList) : ParseClaimContext :=
  let fail : ParseClaimContext :=
    { ok := false, bindingAddr := zeroDigestWords, hasAxioms := false,
      axiomsAddr := zeroDigestWords, rest := s }
  let pSpec := parseAddrWords s
  match pSpec.ok && digestWordsEq pSpec.addr specDigestWords with
  | false => fail
  | true =>
    let pBind := parseAddrWords pSpec.rest
    match pBind.ok with
    | false => fail
    | true =>
      let pAx := parseOptAddrWords pBind.rest
      match pAx.ok with
      | false => fail
      | true =>
        { ok := true
          bindingAddr := pBind.addr
          hasAxioms := pAx.hasAddr
          axiomsAddr := pAx.addr
          rest := pAx.rest }

/-- Monomorphic result of loading and authenticating a channel-1 `AssumptionTree`
(flat 8-word `DigestWordsList`, zero polymorphic `Option`). -/
structure ParseATreeLoad where
  ok : Bool
  leaves : DigestWordsList
  deriving BEq, DecidableEq, Repr

/-! ## Section 2: `Reveal` Claim Decoder & Checker (Variant 6) -/

/-- Monomorphic optional types for `Reveal` fields (keeps `ByteList` and scalar
fields unboxed under `ShapeInfer` — zero polymorphic `Option` `_obj` adapters). -/
inductive OptNat where
  | none
  | some (val : Nat)
  deriving BEq, DecidableEq, Repr

inductive OptBool where
  | none
  | some (val : Bool)
  deriving BEq, DecidableEq, Repr

inductive OptDigestWords where
  | none
  | some (val : DigestWords)
  deriving BEq, DecidableEq, Repr

inductive OptNatList where
  | none
  | some (val : NatList)
  deriving BEq, DecidableEq, Repr

inductive OptDefKind where
  | none
  | some (val : WDefKind)
  deriving BEq, DecidableEq, Repr

inductive OptDefSafety where
  | none
  | some (val : WDefSafety)
  deriving BEq, DecidableEq, Repr

inductive OptQuotKind where
  | none
  | some (val : Ix.Kernel.QuotKind)
  deriving BEq, DecidableEq, Repr

structure RevealRecRule where
  ruleIdx : Nat
  fields : Nat
  rhsAddr : DigestWords
  deriving BEq, DecidableEq, Repr

inductive OptRevealRules where
  | none
  | some (val : List RevealRecRule)
  deriving BEq, DecidableEq, Repr

structure RevealCtorInfo where
  optUnsafe : OptBool
  optLvls : OptNat
  optCidx : OptNat
  optParams : OptNat
  optFields : OptNat
  optTyp : OptDigestWords
  optFieldModes : OptNatList
  deriving BEq, DecidableEq, Repr

inductive OptRevealCtors where
  | none
  | some (val : List (Nat × RevealCtorInfo))
  deriving BEq, DecidableEq, Repr

inductive RevealMutInfo where
  | defn (optKind : OptDefKind) (optSafety : OptDefSafety)
      (optLvls : OptNat) (optTyp optVal : OptDigestWords) (optAsserts : OptNat)
  | indc (optUnsafe : OptBool) (optLvls optParams optIndices : OptNat)
      (optTyp : OptDigestWords) (optCtors : OptRevealCtors)
  | recr (optK optUnsafe : OptBool) (optLvls optParams optIndices optMotives optMinors : OptNat)
      (optTyp : OptDigestWords) (optRules : OptRevealRules)
  deriving BEq, DecidableEq, Repr

inductive RevealInfo where
  | defn (optKind : OptDefKind) (optSafety : OptDefSafety)
      (optLvls : OptNat) (optTyp optVal : OptDigestWords) (optAsserts : OptNat)
  | recr (optK optUnsafe : OptBool) (optLvls optParams optIndices optMotives optMinors : OptNat)
      (optTyp : OptDigestWords) (optRules : OptRevealRules)
  | axio (optUnsafe : OptBool) (optLvls : OptNat) (optTyp : OptDigestWords)
  | quot (optKind : OptQuotKind) (optLvls : OptNat) (optTyp : OptDigestWords)
  | cPrj (optIdx optCidx : OptNat) (optBlock : OptDigestWords)
  | rPrj (optIdx : OptNat) (optBlock : OptDigestWords)
  | iPrj (optIdx : OptNat) (optBlock : OptDigestWords)
  | dPrj (optIdx : OptNat) (optBlock : OptDigestWords)
  | muts (components : List (Nat × RevealMutInfo))
  deriving BEq, DecidableEq, Repr

/-- Extract bit `k` (`k < 9`) of a natural number `m` (`0` or `1`, host reference helper). -/
def natBit (m k : Nat) : Nat :=
  let shifted :=
    match k with
    | 0 => m
    | 1 => Nat.div m 2
    | 2 => Nat.div m 4
    | 3 => Nat.div m 8
    | 4 => Nat.div m 16
    | 5 => Nat.div m 32
    | 6 => Nat.div m 64
    | 7 => Nat.div m 128
    | 8 => Nat.div m 256
    | _ => 0
  Nat.mod shifted 2

structure ParseOptNat where
  ok : Bool
  val : OptNat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptNatMasked (bit : Bool) (s : ByteList) : ParseOptNat :=
  match bit with
  | false => { ok := true, val := .none, rest := s }
  | true =>
    let p := parseTagN0Small s
    match p.ok with
    | true => { ok := true, val := .some p.val, rest := p.rest }
    | false => { ok := false, val := .none, rest := s }

structure ParseOptBool where
  ok : Bool
  val : OptBool
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptBoolMasked (bit : Bool) (s : ByteList) : ParseOptBool :=
  match bit with
  | false => { ok := true, val := .none, rest := s }
  | true =>
    let p := parseU8 s
    match p.ok && Nat.ble p.val 1 with
    | true => { ok := true, val := .some (Nat.beq p.val 1), rest := p.rest }
    | false => { ok := false, val := .none, rest := s }

structure ParseOptAddrM where
  ok : Bool
  val : OptDigestWords
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptAddrMasked (bit : Bool) (s : ByteList) : ParseOptAddrM :=
  match bit with
  | false => { ok := true, val := .none, rest := s }
  | true =>
    let p := parseAddrWords s
    match p.ok with
    | true => { ok := true, val := .some p.addr, rest := p.rest }
    | false => { ok := false, val := .none, rest := s }

structure ParseOptDefKind where
  ok : Bool
  val : OptDefKind
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptDefKindMasked (bit : Bool) (s : ByteList) : ParseOptDefKind :=
  match bit with
  | false => { ok := true, val := .none, rest := s }
  | true =>
    let p := parseU8 s
    match p.ok with
    | false => { ok := false, val := .none, rest := s }
    | true =>
      match p.val with
      | 0 => { ok := true, val := .some .defn, rest := p.rest }
      | 1 => { ok := true, val := .some .opaq, rest := p.rest }
      | 2 => { ok := true, val := .some .thm, rest := p.rest }
      | _ => { ok := false, val := .none, rest := s }

structure ParseOptDefSafety where
  ok : Bool
  val : OptDefSafety
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptDefSafetyMasked (bit : Bool) (s : ByteList) : ParseOptDefSafety :=
  match bit with
  | false => { ok := true, val := .none, rest := s }
  | true =>
    let p := parseU8 s
    match p.ok with
    | false => { ok := false, val := .none, rest := s }
    | true =>
      match p.val with
      | 0 => { ok := true, val := .some .unsaf, rest := p.rest }
      | 1 => { ok := true, val := .some .safe, rest := p.rest }
      | 2 => { ok := true, val := .some .part, rest := p.rest }
      | _ => { ok := false, val := .none, rest := s }

structure ParseOptQuotKind where
  ok : Bool
  val : OptQuotKind
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptQuotKindMasked (bit : Bool) (s : ByteList) : ParseOptQuotKind :=
  match bit with
  | false => { ok := true, val := .none, rest := s }
  | true =>
    let p := parseU8 s
    match p.ok with
    | false => { ok := false, val := .none, rest := s }
    | true =>
      match p.val with
      | 0 => { ok := true, val := .some .type, rest := p.rest }
      | 1 => { ok := true, val := .some .ctor, rest := p.rest }
      | 2 => { ok := true, val := .some .lift, rest := p.rest }
      | 3 => { ok := true, val := .some .ind, rest := p.rest }
      | _ => { ok := false, val := .none, rest := s }

def parseOptAssertsMasked (bit : Bool) (s : ByteList) : ParseOptNat :=
  match bit with
  | false => { ok := true, val := .none, rest := s }
  | true =>
    let p := parseU8 s
    match p.ok && validDefAssertsCode p.val with
    | true => { ok := true, val := .some p.val, rest := p.rest }
    | false => { ok := false, val := .none, rest := s }

structure ParseOptNatList where
  ok : Bool
  val : OptNatList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRevealFieldModesAux (acc : NatList) : Nat → ByteList → ParseNatList
  | 0, s => { ok := true, vals := natListReverse acc, rest := s }
  | n + 1, s =>
    let p := parseU8 s
    match p.ok && Nat.ble p.val 1 with
    | false => { ok := false, vals := .nil, rest := s }
    | true => parseRevealFieldModesAux (.cons p.val acc) n p.rest

def parseOptFieldModesMasked (bit : Bool) (s : ByteList) : ParseOptNatList :=
  match bit with
  | false => { ok := true, val := .none, rest := s }
  | true =>
    let pCnt := parseTagN0Small s
    match pCnt.ok with
    | false => { ok := false, val := .none, rest := s }
    | true =>
      let pMs := parseRevealFieldModesAux .nil pCnt.val pCnt.rest
      match pMs.ok with
      | true => { ok := true, val := .some pMs.vals, rest := pMs.rest }
      | false => { ok := false, val := .none, rest := s }

structure ParseRevealRecRules where
  ok : Bool
  vals : List RevealRecRule
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRevealRecRules : Nat → ByteList → ParseRevealRecRules
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let pIdx := parseTagN0Small s
    match pIdx.ok with
    | false => { ok := false, vals := [], rest := s }
    | true =>
      let pF := parseTagN0Small pIdx.rest
      match pF.ok with
      | false => { ok := false, vals := [], rest := s }
      | true =>
        let pR := parseAddrWords pF.rest
        match pR.ok with
        | false => { ok := false, vals := [], rest := s }
        | true =>
          let pRest := parseRevealRecRules n pR.rest
          match pRest.ok with
          | true =>
            let item : RevealRecRule := { ruleIdx := pIdx.val, fields := pF.val, rhsAddr := pR.addr }
            { ok := true, vals := item :: pRest.vals, rest := pRest.rest }
          | false => { ok := false, vals := [], rest := s }

structure ParseOptRevealRules where
  ok : Bool
  val : OptRevealRules
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptRevealRulesMasked (bit : Bool) (s : ByteList) : ParseOptRevealRules :=
  match bit with
  | false => { ok := true, val := .none, rest := s }
  | true =>
    let pCnt := parseTagN0Small s
    match pCnt.ok with
    | false => { ok := false, val := .none, rest := s }
    | true =>
      let pRs := parseRevealRecRules pCnt.val pCnt.rest
      match pRs.ok with
      | true => { ok := true, val := .some pRs.vals, rest := pRs.rest }
      | false => { ok := false, val := .none, rest := s }

structure ParseRevealCtorEntries where
  ok : Bool
  vals : List (Nat × RevealCtorInfo)
  rest : ByteList
  deriving BEq, DecidableEq, Repr

structure ParseRevealCtorOne where
  ok : Bool
  val : RevealCtorInfo
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def dummyRevealCtor : RevealCtorInfo :=
  { optUnsafe := .none, optLvls := .none, optCidx := .none,
    optParams := .none, optFields := .none, optTyp := .none, optFieldModes := .none }

def parseRevealCtorOne (m : Nat) (s : ByteList) : ParseRevealCtorOne :=
  let fail : ParseRevealCtorOne := { ok := false, val := dummyRevealCtor, rest := s }
  match Nat.blt m 128 with
  | false => fail
  | true =>
    let bits := unpackBits9 m
    let p0 := parseOptBoolMasked bits.b0 s
    match p0.ok with
    | false => fail
    | true =>
      let p1 := parseOptNatMasked bits.b1 p0.rest
      match p1.ok with
      | false => fail
      | true =>
        let p2 := parseOptNatMasked bits.b2 p1.rest
        match p2.ok with
        | false => fail
        | true =>
          let p3 := parseOptNatMasked bits.b3 p2.rest
          match p3.ok with
          | false => fail
          | true =>
            let p4 := parseOptNatMasked bits.b4 p3.rest
            match p4.ok with
            | false => fail
            | true =>
              let p5 := parseOptAddrMasked bits.b5 p4.rest
              match p5.ok with
              | false => fail
              | true =>
                let p6 := parseOptFieldModesMasked bits.b6 p5.rest
                match p6.ok with
                | false => fail
                | true =>
                  { ok := true
                    val := {
                      optUnsafe := p0.val, optLvls := p1.val, optCidx := p2.val,
                      optParams := p3.val, optFields := p4.val,
                      optTyp := p5.val, optFieldModes := p6.val
                    }
                    rest := p6.rest }

def parseRevealCtorEntries : Nat → ByteList → ParseRevealCtorEntries
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let fail : ParseRevealCtorEntries := { ok := false, vals := [], rest := s }
    let pIdx := parseTagN0Small s
    match pIdx.ok with
    | false => fail
    | true =>
      let pMask := parseTagN0Small pIdx.rest
      match pMask.ok with
      | false => fail
      | true =>
        let pOne := parseRevealCtorOne pMask.val pMask.rest
        match pOne.ok with
        | false => fail
        | true =>
          let pRest := parseRevealCtorEntries n pOne.rest
          match pRest.ok with
          | false => fail
          | true =>
            { ok := true, vals := (pIdx.val, pOne.val) :: pRest.vals, rest := pRest.rest }

structure ParseOptRevealCtors where
  ok : Bool
  val : OptRevealCtors
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptRevealCtorsMasked (bit : Bool) (s : ByteList) : ParseOptRevealCtors :=
  match bit with
  | false => { ok := true, val := .none, rest := s }
  | true =>
    let pCnt := parseTagN0Small s
    match pCnt.ok with
    | false => { ok := false, val := .none, rest := s }
    | true =>
      let pCs := parseRevealCtorEntries pCnt.val pCnt.rest
      match pCs.ok with
      | true => { ok := true, val := .some pCs.vals, rest := pCs.rest }
      | false => { ok := false, val := .none, rest := s }

structure ParseRevealMutOne where
  ok : Bool
  val : RevealMutInfo
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def dummyRevealMut : RevealMutInfo := .defn .none .none .none .none .none .none

def parseRevealMutDefn (m : Nat) (s : ByteList) : ParseRevealMutOne :=
  let fail : ParseRevealMutOne := { ok := false, val := dummyRevealMut, rest := s }
  match Nat.blt m 64 with
  | false => fail
  | true =>
    let bits := unpackBits9 m
    let p0 := parseOptDefKindMasked bits.b0 s
    match p0.ok with
    | false => fail
    | true =>
      let p1 := parseOptDefSafetyMasked bits.b1 p0.rest
      match p1.ok with
      | false => fail
      | true =>
        let p2 := parseOptNatMasked bits.b2 p1.rest
        match p2.ok with
        | false => fail
        | true =>
          let p3 := parseOptAddrMasked bits.b3 p2.rest
          match p3.ok with
          | false => fail
          | true =>
            let p4 := parseOptAddrMasked bits.b4 p3.rest
            match p4.ok with
            | false => fail
            | true =>
              let p5 := parseOptAssertsMasked bits.b5 p4.rest
              match p5.ok with
              | false => fail
              | true =>
                { ok := true, val := .defn p0.val p1.val p2.val p3.val p4.val p5.val, rest := p5.rest }

def parseRevealMutIndc (m : Nat) (s : ByteList) : ParseRevealMutOne :=
  let fail : ParseRevealMutOne := { ok := false, val := dummyRevealMut, rest := s }
  match Nat.blt m 64 with
  | false => fail
  | true =>
    let bits := unpackBits9 m
    let p0 := parseOptBoolMasked bits.b0 s
    match p0.ok with
    | false => fail
    | true =>
      let p1 := parseOptNatMasked bits.b1 p0.rest
      match p1.ok with
      | false => fail
      | true =>
        let p2 := parseOptNatMasked bits.b2 p1.rest
        match p2.ok with
        | false => fail
        | true =>
          let p3 := parseOptNatMasked bits.b3 p2.rest
          match p3.ok with
          | false => fail
          | true =>
            let p4 := parseOptAddrMasked bits.b4 p3.rest
            match p4.ok with
            | false => fail
            | true =>
              let p5 := parseOptRevealCtorsMasked bits.b5 p4.rest
              match p5.ok with
              | false => fail
              | true =>
                { ok := true, val := .indc p0.val p1.val p2.val p3.val p4.val p5.val, rest := p5.rest }

def parseRevealMutRecr (m : Nat) (s : ByteList) : ParseRevealMutOne :=
  let fail : ParseRevealMutOne := { ok := false, val := dummyRevealMut, rest := s }
  match Nat.blt m 512 with
  | false => fail
  | true =>
    let bits := unpackBits9 m
    let p0 := parseOptBoolMasked bits.b0 s
    match p0.ok with
    | false => fail
    | true =>
      let p1 := parseOptBoolMasked bits.b1 p0.rest
      match p1.ok with
      | false => fail
      | true =>
        let p2 := parseOptNatMasked bits.b2 p1.rest
        match p2.ok with
        | false => fail
        | true =>
          let p3 := parseOptNatMasked bits.b3 p2.rest
          match p3.ok with
          | false => fail
          | true =>
            let p4 := parseOptNatMasked bits.b4 p3.rest
            match p4.ok with
            | false => fail
            | true =>
              let p5 := parseOptNatMasked bits.b5 p4.rest
              match p5.ok with
              | false => fail
              | true =>
                let p6 := parseOptNatMasked bits.b6 p5.rest
                match p6.ok with
                | false => fail
                | true =>
                  let p7 := parseOptAddrMasked bits.b7 p6.rest
                  match p7.ok with
                  | false => fail
                  | true =>
                    let p8 := parseOptRevealRulesMasked bits.b8 p7.rest
                    match p8.ok with
                    | false => fail
                    | true =>
                      { ok := true
                        val := .recr p0.val p1.val p2.val p3.val p4.val p5.val p6.val p7.val p8.val
                        rest := p8.rest }

structure ParseRevealMutEntries where
  ok : Bool
  vals : List (Nat × RevealMutInfo)
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRevealMutEntries : Nat → ByteList → ParseRevealMutEntries
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let fail : ParseRevealMutEntries := { ok := false, vals := [], rest := s }
    let pIdx := parseTagN0Small s
    match pIdx.ok with
    | false => fail
    | true =>
      let pVar := parseU8 pIdx.rest
      match pVar.ok with
      | false => fail
      | true =>
        let pMask := parseTagN0Small pVar.rest
        match pMask.ok with
        | false => fail
        | true =>
          let pOne : ParseRevealMutOne :=
            match pVar.val with
            | 0 => parseRevealMutDefn pMask.val pMask.rest
            | 1 => parseRevealMutIndc pMask.val pMask.rest
            | 2 => parseRevealMutRecr pMask.val pMask.rest
            | _ => { ok := false, val := dummyRevealMut, rest := s }
          match pOne.ok with
          | false => fail
          | true =>
            let pRest := parseRevealMutEntries n pOne.rest
            match pRest.ok with
            | false => fail
            | true =>
              { ok := true, vals := (pIdx.val, pOne.val) :: pRest.vals, rest := pRest.rest }

structure ParseRevealInfo where
  ok : Bool
  val : RevealInfo
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRevealInfoDefn (m : Nat) (s : ByteList) : ParseRevealInfo :=
  let p := parseRevealMutDefn m s
  match p.ok with
  | false => { ok := false, val := .muts [], rest := s }
  | true =>
    match p.val with
    | .defn a b c d e f => { ok := true, val := .defn a b c d e f, rest := p.rest }
    | .indc .. => { ok := false, val := .muts [], rest := s }
    | .recr .. => { ok := false, val := .muts [], rest := s }

def parseRevealInfoRecr (m : Nat) (s : ByteList) : ParseRevealInfo :=
  let p := parseRevealMutRecr m s
  match p.ok with
  | false => { ok := false, val := .muts [], rest := s }
  | true =>
    match p.val with
    | .recr a b c d e f g h i => { ok := true, val := .recr a b c d e f g h i, rest := p.rest }
    | .defn .. => { ok := false, val := .muts [], rest := s }
    | .indc .. => { ok := false, val := .muts [], rest := s }

def parseRevealInfoAxio (m : Nat) (s : ByteList) : ParseRevealInfo :=
  let fail : ParseRevealInfo := { ok := false, val := .muts [], rest := s }
  match Nat.blt m 8 with
  | false => fail
  | true =>
    let bits := unpackBits9 m
    let p0 := parseOptBoolMasked bits.b0 s
    match p0.ok with
    | false => fail
    | true =>
      let p1 := parseOptNatMasked bits.b1 p0.rest
      match p1.ok with
      | false => fail
      | true =>
        let p2 := parseOptAddrMasked bits.b2 p1.rest
        match p2.ok with
        | false => fail
        | true => { ok := true, val := .axio p0.val p1.val p2.val, rest := p2.rest }

def parseRevealInfoQuot (m : Nat) (s : ByteList) : ParseRevealInfo :=
  let fail : ParseRevealInfo := { ok := false, val := .muts [], rest := s }
  match Nat.blt m 8 with
  | false => fail
  | true =>
    let bits := unpackBits9 m
    let p0 := parseOptQuotKindMasked bits.b0 s
    match p0.ok with
    | false => fail
    | true =>
      let p1 := parseOptNatMasked bits.b1 p0.rest
      match p1.ok with
      | false => fail
      | true =>
        let p2 := parseOptAddrMasked bits.b2 p1.rest
        match p2.ok with
        | false => fail
        | true => { ok := true, val := .quot p0.val p1.val p2.val, rest := p2.rest }

def parseRevealInfoCPrj (m : Nat) (s : ByteList) : ParseRevealInfo :=
  let fail : ParseRevealInfo := { ok := false, val := .muts [], rest := s }
  match Nat.blt m 8 with
  | false => fail
  | true =>
    let bits := unpackBits9 m
    let p0 := parseOptNatMasked bits.b0 s
    match p0.ok with
    | false => fail
    | true =>
      let p1 := parseOptNatMasked bits.b1 p0.rest
      match p1.ok with
      | false => fail
      | true =>
        let p2 := parseOptAddrMasked bits.b2 p1.rest
        match p2.ok with
        | false => fail
        | true => { ok := true, val := .cPrj p0.val p1.val p2.val, rest := p2.rest }

def parseRevealInfoPrj (kindTag m : Nat) (s : ByteList) : ParseRevealInfo :=
  let fail : ParseRevealInfo := { ok := false, val := .muts [], rest := s }
  match Nat.blt m 4 with
  | false => fail
  | true =>
    let bits := unpackBits9 m
    let p0 := parseOptNatMasked bits.b0 s
    match p0.ok with
    | false => fail
    | true =>
      let p1 := parseOptAddrMasked bits.b1 p0.rest
      match p1.ok with
      | false => fail
      | true =>
        match kindTag with
        | 5 => { ok := true, val := .rPrj p0.val p1.val, rest := p1.rest }
        | 6 => { ok := true, val := .iPrj p0.val p1.val, rest := p1.rest }
        | 7 => { ok := true, val := .dPrj p0.val p1.val, rest := p1.rest }
        | _ => fail

def parseRevealInfoMuts (m : Nat) (s : ByteList) : ParseRevealInfo :=
  let fail : ParseRevealInfo := { ok := false, val := .muts [], rest := s }
  match m with
  | 0 => { ok := true, val := .muts [], rest := s }
  | 1 =>
    let pCnt := parseTagN0Small s
    match pCnt.ok with
    | false => fail
    | true =>
      let pMs := parseRevealMutEntries pCnt.val pCnt.rest
      match pMs.ok with
      | false => fail
      | true => { ok := true, val := .muts pMs.vals, rest := pMs.rest }
  | _ => fail

/-- Exact first-order decoder of `RevealConstantInfo` (`KernelClaim.lean:1255-1341`),
factored per variant with explicit 2-arm `match` (zero `else if` default-arm chains). -/
def parseRevealInfo (s : ByteList) : ParseRevealInfo :=
  let fail : ParseRevealInfo := { ok := false, val := .muts [], rest := s }
  let pVar := parseU8 s
  match pVar.ok with
  | false => fail
  | true =>
    let pMask := parseTagN0Small pVar.rest
    match pMask.ok with
    | false => fail
    | true =>
      match pVar.val with
      | 0 => parseRevealInfoDefn pMask.val pMask.rest
      | 1 => parseRevealInfoRecr pMask.val pMask.rest
      | 2 => parseRevealInfoAxio pMask.val pMask.rest
      | 3 => parseRevealInfoQuot pMask.val pMask.rest
      | 4 => parseRevealInfoCPrj pMask.val pMask.rest
      | 5 => parseRevealInfoPrj 5 pMask.val pMask.rest
      | 6 => parseRevealInfoPrj 6 pMask.val pMask.rest
      | 7 => parseRevealInfoPrj 7 pMask.val pMask.rest
      | 8 => parseRevealInfoMuts pMask.val pMask.rest
      | _ => fail

def boolEqDirect (a b : Bool) : Bool :=
  match a with
  | true => b
  | false => !b

def wDefKindTag : WDefKind → Nat
  | .defn => 0
  | .opaq => 1
  | .thm => 2

def wDefKindEq (a b : WDefKind) : Bool :=
  Nat.beq (wDefKindTag a) (wDefKindTag b)

def wDefSafetyTag : WDefSafety → Nat
  | .unsaf => 0
  | .safe => 1
  | .part => 2

def wDefSafetyEq (a b : WDefSafety) : Bool :=
  Nat.beq (wDefSafetyTag a) (wDefSafetyTag b)

def quotKindTag : Ix.Kernel.QuotKind → Nat
  | .type => 0
  | .ctor => 1
  | .lift => 2
  | .ind => 3
  | .sound => 4

def quotKindEq (a b : Ix.Kernel.QuotKind) : Bool :=
  Nat.beq (quotKindTag a) (quotKindTag b)

def checkOptNatEq (real : Nat) : OptNat → Bool
  | .none => true
  | .some c => Nat.beq real c

def checkOptBoolEq (real : Bool) : OptBool → Bool
  | .none => true
  | .some c => boolEqDirect real c

def checkOptDefKindEq (real : WDefKind) : OptDefKind → Bool
  | .none => true
  | .some c => wDefKindEq real c

def checkOptDefSafetyEq (real : WDefSafety) : OptDefSafety → Bool
  | .none => true
  | .some c => wDefSafetyEq real c

def checkOptQuotKindEq (real : Ix.Kernel.QuotKind) : OptQuotKind → Bool
  | .none => true
  | .some c => quotKindEq real c

def nthWCtor? (xs : List WCtor) (n : Nat) : Option WCtor :=
  match xs with
  | [] => none
  | x :: rest =>
    match n with
    | 0 => some x
    | n' + 1 => nthWCtor? rest n'

def nthWMutConst? (xs : List WMutConst) (n : Nat) : Option WMutConst :=
  match xs with
  | [] => none
  | x :: rest =>
    match n with
    | 0 => some x
    | n' + 1 => nthWMutConst? rest n'

def checkOptAddrEq (real : DigestWords) : OptDigestWords → Bool
  | .none => true
  | .some c => digestWordsEq real c

/-! ### Zero-Allocation Streaming Byte-Skip `Reveal` Verifier

Walks the authenticated channel-2 constant byte stream directly against `RevealInfo`:
* skips unrevealed expressions via `skipWExprFuel` (0 `WExpr` allocations, 0 `serWExpr`);
* hashes revealed expressions directly from their canonical raw byte slice via
  `blake3HashWords` (0 `WExpr` AST, 0 re-serialization, 1-row `digestWordsEq`);
* skips `sharing`, `refs`, and `univs` with zero allocations while validating exact
  Ixon v5 canonical framing;
* validates the `binders` section to EOF and hashes the raw binder slice directly when
  `hasBinders = true` (0 `WBinderBlock` allocations, 0 `serWBinderBlocks`). -/

def skipFieldModesAux (anyShared : Bool) : Nat → ByteList → SkipRes
  | 0, s => { ok := anyShared, rest := s }
  | n + 1, s =>
    let p := parseU8 s
    match p.ok && Nat.ble p.val 1 with
    | false => { ok := false, rest := s }
    | true => skipFieldModesAux (anyShared || Nat.beq p.val 1) n p.rest

def skipWDefStream (fuel : Nat) (s : ByteList) : SkipRes :=
  let fail : SkipRes := { ok := false, rest := s }
  let pFlags := parseU8 s
  match pFlags.ok with
  | false => fail
  | true =>
    let sp4 := splitTag4 pFlags.val
    let spQ := splitQuad sp4.r
    match Nat.ble spQ.q 2 && Nat.ble (quadVal spQ.r) 2 && validDefAssertsCode sp4.q with
    | false => fail
    | true =>
      let pLvls := parseTagN0Small pFlags.rest
      match pLvls.ok with
      | false => fail
      | true =>
        let skT := skipWExprFuel fuel pLvls.rest
        match skT.ok with
        | false => fail
        | true =>
          let skV := skipWExprFuel fuel skT.rest
          match skV.ok with
          | true => { ok := true, rest := skV.rest }
          | false => fail

def skipWRecRulesStream (fuel : Nat) : Nat → ByteList → SkipRes
  | 0, s => { ok := true, rest := s }
  | n + 1, s =>
    let pF := parseTagN0Small s
    match pF.ok with
    | false => { ok := false, rest := s }
    | true =>
      let skR := skipWExprFuel fuel pF.rest
      match skR.ok with
      | false => { ok := false, rest := s }
      | true => skipWRecRulesStream fuel n skR.rest

def skipWRecStream (fuel : Nat) (s : ByteList) : SkipRes :=
  let fail : SkipRes := { ok := false, rest := s }
  let pFlags := parseU8 s
  match pFlags.ok && Nat.ble pFlags.val 3 with
  | false => fail
  | true =>
    let pLvls := parseTagN0Small pFlags.rest
    match pLvls.ok with
    | false => fail
    | true =>
      let pParams := parseTagN0Small pLvls.rest
      match pParams.ok with
      | false => fail
      | true =>
        let pIndices := parseTagN0Small pParams.rest
        match pIndices.ok with
        | false => fail
        | true =>
          let pMotives := parseTagN0Small pIndices.rest
          match pMotives.ok with
          | false => fail
          | true =>
            let pMinors := parseTagN0Small pMotives.rest
            match pMinors.ok with
            | false => fail
            | true =>
              let skT := skipWExprFuel fuel pMinors.rest
              match skT.ok with
              | false => fail
              | true =>
                let pNum := parseTagN0Small skT.rest
                match pNum.ok with
                | false => fail
                | true => skipWRecRulesStream fuel pNum.val pNum.rest

def skipWCtorsStream (fuel : Nat) : Nat → ByteList → SkipRes
  | 0, s => { ok := true, rest := s }
  | n + 1, s =>
    let fail : SkipRes := { ok := false, rest := s }
    let pFlags := parseU8 s
    match pFlags.ok && Nat.ble pFlags.val 3 with
    | false => fail
    | true =>
      let listedModes := match pFlags.val with | 2 | 3 => true | _ => false
      let pLvls := parseTagN0Small pFlags.rest
      match pLvls.ok with
      | false => fail
      | true =>
        let pCidx := parseTagN0Small pLvls.rest
        match pCidx.ok with
        | false => fail
        | true =>
          let pParams := parseTagN0Small pCidx.rest
          match pParams.ok with
          | false => fail
          | true =>
            let pFields := parseTagN0Small pParams.rest
            match pFields.ok with
            | false => fail
            | true =>
              let pModes : SkipRes :=
                match listedModes with
                | true => skipFieldModesAux false pFields.val pFields.rest
                | false => { ok := true, rest := pFields.rest }
              match pModes.ok with
              | false => fail
              | true =>
                let skT := skipWExprFuel fuel pModes.rest
                match skT.ok with
                | false => fail
                | true => skipWCtorsStream fuel n skT.rest

def skipWIndStream (fuel : Nat) (s : ByteList) : SkipRes :=
  let fail : SkipRes := { ok := false, rest := s }
  let pU := parseU8 s
  match pU.ok && Nat.ble pU.val 1 with
  | false => fail
  | true =>
    let pLvls := parseTagN0Small pU.rest
    match pLvls.ok with
    | false => fail
    | true =>
      let pParams := parseTagN0Small pLvls.rest
      match pParams.ok with
      | false => fail
      | true =>
        let pIndices := parseTagN0Small pParams.rest
        match pIndices.ok with
        | false => fail
        | true =>
          let skT := skipWExprFuel fuel pIndices.rest
          match skT.ok with
          | false => fail
          | true =>
            let pNum := parseTagN0Small skT.rest
            match pNum.ok with
            | false => fail
            | true => skipWCtorsStream fuel pNum.val pNum.rest

def allCtorIdxLt (bound : Nat) : List (Nat × RevealCtorInfo) → Bool
  | [] => true
  | (idx, _) :: rest => Nat.blt idx bound && allCtorIdxLt bound rest

def ctorEntriesFor (pos : Nat) : List (Nat × RevealCtorInfo) → List RevealCtorInfo
  | [] => []
  | (idx, ci) :: rest =>
    match Nat.beq idx pos with
    | true => ci :: ctorEntriesFor pos rest
    | false => ctorEntriesFor pos rest

def anyCtorNeedsModes : List RevealCtorInfo → Bool
  | [] => false
  | ci :: rest =>
    match ci.optFieldModes with
    | .some _ => true
    | .none => anyCtorNeedsModes rest

def anyCtorNeedsTyp : List RevealCtorInfo → Bool
  | [] => false
  | ci :: rest =>
    match ci.optTyp with
    | .some _ => true
    | .none => anyCtorNeedsTyp rest

def checkCtorEntriesMatch (isUnsafe : Bool) (lvls cidx params fields : Nat)
    (modes : NatList) (typHash : DigestWords) : List RevealCtorInfo → Bool
  | [] => true
  | ci :: rest =>
    let modesOk := match ci.optFieldModes with
      | .none => true
      | .some cm => natListEq modes cm
    checkOptBoolEq isUnsafe ci.optUnsafe && checkOptNatEq lvls ci.optLvls &&
    checkOptNatEq cidx ci.optCidx && checkOptNatEq params ci.optParams &&
    checkOptNatEq fields ci.optFields && checkOptAddrEq typHash ci.optTyp &&
    modesOk && checkCtorEntriesMatch isUnsafe lvls cidx params fields modes typHash rest

def allMutIdxLt (bound : Nat) : List (Nat × RevealMutInfo) → Bool
  | [] => true
  | (idx, _) :: rest => Nat.blt idx bound && allMutIdxLt bound rest

def mutEntriesFor (pos : Nat) : List (Nat × RevealMutInfo) → List RevealMutInfo
  | [] => []
  | (idx, mi) :: rest =>
    match Nat.beq idx pos with
    | true => mi :: mutEntriesFor pos rest
    | false => mutEntriesFor pos rest

/-! ### Parsed-Constant `Reveal` Matcher -/

def checkOptExprHash (hashWordsFn : ByteList → DigestWords) (real : WExpr) : OptDigestWords → Bool
  | .none => true
  | .some c => digestWordsEq (hashWordsFn (serWExpr real)) c

def checkRevealRecRules (hashWordsFn : ByteList → DigestWords) (pos : Nat) :
    List WRecRule → List RevealRecRule → Bool
  | [], [] => true
  | rr :: rrs, cr :: crs =>
    Nat.beq cr.ruleIdx pos && Nat.beq rr.fields cr.fields &&
    digestWordsEq (hashWordsFn (serWExpr rr.rhs)) cr.rhsAddr &&
    checkRevealRecRules hashWordsFn (Nat.succ pos) rrs crs
  | _, _ => false

def checkRevealDef (hashWordsFn : ByteList → DigestWords) (d : WDef)
    (optK : OptDefKind) (optS : OptDefSafety) (optL : OptNat)
    (optT optV : OptDigestWords) (optA : OptNat) : Bool :=
  checkOptDefKindEq d.kind optK && checkOptDefSafetyEq d.safety optS && checkOptNatEq d.lvls optL &&
  checkOptExprHash hashWordsFn d.typ optT && checkOptExprHash hashWordsFn d.value optV &&
  checkOptNatEq d.assertsCode optA

def checkRevealRec (hashWordsFn : ByteList → DigestWords) (r : WRec)
    (optK optU : OptBool) (optL optP optI optM optMin : OptNat)
    (optT : OptDigestWords) (optRules : OptRevealRules) : Bool :=
  checkOptBoolEq r.k optK && checkOptBoolEq r.isUnsafe optU && checkOptNatEq r.lvls optL &&
  checkOptNatEq r.params optP && checkOptNatEq r.indices optI && checkOptNatEq r.motives optM &&
  checkOptNatEq r.minors optMin && checkOptExprHash hashWordsFn r.typ optT &&
  match optRules with
  | .none => true
  | .some rs => checkRevealRecRules hashWordsFn 0 r.rules rs

def checkRevealCtors (hashWordsFn : ByteList → DigestWords) (ctors : List WCtor) :
    List (Nat × RevealCtorInfo) → Bool
  | [] => true
  | (idx, ci) :: rest =>
    match nthWCtor? ctors idx with
    | none => false
    | some rc =>
      let modesOk := match ci.optFieldModes with
        | .none => true
        | .some cm => natListEq rc.fieldModes cm
      checkOptBoolEq rc.isUnsafe ci.optUnsafe && checkOptNatEq rc.lvls ci.optLvls &&
      checkOptNatEq rc.cidx ci.optCidx && checkOptNatEq rc.params ci.optParams &&
      checkOptNatEq rc.fields ci.optFields && checkOptExprHash hashWordsFn rc.typ ci.optTyp &&
      modesOk && checkRevealCtors hashWordsFn ctors rest

def checkRevealMutEntries (hashWordsFn : ByteList → DigestWords) (ms : List WMutConst) :
    List (Nat × RevealMutInfo) → Bool
  | [] => true
  | (idx, mi) :: rest =>
    match nthWMutConst? ms idx with
    | none => false
    | some rm =>
      let ok := match rm, mi with
        | .defn d, .defn okK okS okL okT okV okA => checkRevealDef hashWordsFn d okK okS okL okT okV okA
        | .indc i, .indc okU okL okP okI okT okCs =>
          checkOptBoolEq i.isUnsafe okU && checkOptNatEq i.lvls okL && checkOptNatEq i.params okP &&
          checkOptNatEq i.indices okI && checkOptExprHash hashWordsFn i.typ okT &&
          match okCs with
          | .none => true
          | .some cs => checkRevealCtors hashWordsFn i.ctors cs
        | .recr r, .recr okK okU okL okP okI okM okMin okT okRs =>
          checkRevealRec hashWordsFn r okK okU okL okP okI okM okMin okT okRs
        | _, _ => false
      ok && checkRevealMutEntries hashWordsFn ms rest

/-- `Reveal` matcher over an already parsed constant, parameterized by `hashWordsFn`. -/
def checkRevealConstant (hashWordsFn : ByteList → DigestWords) (c : WConstant)
    (info : RevealInfo) (hasBinders : Bool) (bindersAddr : DigestWords) : Bool :=
  let bindersOk :=
    match hasBinders with
    | false => true
    | true => digestWordsEq (hashWordsFn (serWBinderBlocks c.binders)) bindersAddr
  bindersOk &&
  match c.info, info with
  | .defn d, .defn okK okS okL okT okV okA => checkRevealDef hashWordsFn d okK okS okL okT okV okA
  | .recr r, .recr okK okU okL okP okI okM okMin okT okRs =>
    checkRevealRec hashWordsFn r okK okU okL okP okI okM okMin okT okRs
  | .axio a, .axio okU okL okT =>
    checkOptBoolEq a.isUnsafe okU && checkOptNatEq a.lvls okL && checkOptExprHash hashWordsFn a.typ okT
  | .quot q, .quot okK okL okT =>
    checkOptQuotKindEq q.kind okK && checkOptNatEq q.lvls okL && checkOptExprHash hashWordsFn q.typ okT
  | .cPrj i ci b, .cPrj okI okCI okB =>
    checkOptNatEq i okI && checkOptNatEq ci okCI && checkOptAddrEq b okB
  | .rPrj i b, .rPrj okI okB => checkOptNatEq i okI && checkOptAddrEq b okB
  | .iPrj i b, .iPrj okI okB => checkOptNatEq i okI && checkOptAddrEq b okB
  | .dPrj i b, .dPrj okI okB => checkOptNatEq i okI && checkOptAddrEq b okB
  | .muts ms, .muts cs => checkRevealMutEntries hashWordsFn ms cs
  | _, _ => false

/-- Streaming `Reveal` expression-digest check parameterized by `hashWordsFn`. -/
def checkOptExprStreamWith (hashWordsFn : ByteList → DigestWords) (fuel : Nat)
    (optExpected : OptDigestWords) (s : ByteList) : SkipRes :=
  let sk := skipWExprFuel fuel s
  match sk.ok with
  | false => { ok := false, rest := s }
  | true =>
    match optExpected with
    | .none => { ok := true, rest := sk.rest }
    | .some expected =>
      let pSlice := parseBytesN sk.nBytes s
      match pSlice.ok && digestWordsEq (hashWordsFn pSlice.bytes) expected with
      | true => { ok := true, rest := sk.rest }
      | false => { ok := false, rest := s }

def checkRevealDefStreamWith (hashWordsFn : ByteList → DigestWords) (fuel : Nat)
    (optK : OptDefKind) (optS : OptDefSafety) (optL : OptNat)
    (optT optV : OptDigestWords) (optA : OptNat) (s : ByteList) : SkipRes :=
  let fail : SkipRes := { ok := false, rest := s }
  let pFlags := parseU8 s
  if !pFlags.ok then fail else
  let sp4 := splitTag4 pFlags.val
  let spQ := splitQuad sp4.r
  let assertsCode := sp4.q
  let kindCode := spQ.q
  let safetyCode := quadVal spQ.r
  if !(Nat.ble kindCode 2 && Nat.ble safetyCode 2 && validDefAssertsCode assertsCode) then fail else
  let kind : WDefKind := match kindCode with | 0 => .defn | 1 => .opaq | _ => .thm
  let safety : WDefSafety := match spQ.r with | .q0 => .unsaf | .q1 => .safe | _ => .part
  if !(checkOptDefKindEq kind optK && checkOptDefSafetyEq safety optS && checkOptNatEq assertsCode optA) then fail else
  let pLvls := parseTagN0Small pFlags.rest
  if !(pLvls.ok && checkOptNatEq pLvls.val optL) then fail else
  let pT := checkOptExprStreamWith hashWordsFn fuel optT pLvls.rest
  if !pT.ok then fail else checkOptExprStreamWith hashWordsFn fuel optV pT.rest

def checkRevealRecRulesStreamWith (hashWordsFn : ByteList → DigestWords) (fuel pos : Nat) :
    Nat → List RevealRecRule → ByteList → SkipRes
  | 0, [], s => { ok := true, rest := s }
  | 0, _ :: _, s => { ok := false, rest := s }
  | _ + 1, [], s => { ok := false, rest := s }
  | n + 1, cr :: crs, s =>
    let pFields := parseTagN0Small s
    if !(pFields.ok && Nat.beq cr.ruleIdx pos && Nat.beq pFields.val cr.fields) then { ok := false, rest := s }
    else
      let pRhs := checkOptExprStreamWith hashWordsFn fuel (.some cr.rhsAddr) pFields.rest
      if !pRhs.ok then { ok := false, rest := s }
      else checkRevealRecRulesStreamWith hashWordsFn fuel (Nat.succ pos) n crs pRhs.rest

def checkRevealRecStreamWith (hashWordsFn : ByteList → DigestWords) (fuel : Nat)
    (optK optU : OptBool) (optL optP optI optM optMin : OptNat)
    (optT : OptDigestWords) (optRules : OptRevealRules) (s : ByteList) : SkipRes :=
  let fail : SkipRes := { ok := false, rest := s }
  let pFlags := parseU8 s
  if !(pFlags.ok && Nat.ble pFlags.val 3) then fail else
  let k := match pFlags.val with | 1 | 3 => true | _ => false
  let isUnsafe := match pFlags.val with | 2 | 3 => true | _ => false
  if !(checkOptBoolEq k optK && checkOptBoolEq isUnsafe optU) then fail else
  let pLvls := parseTagN0Small pFlags.rest
  if !(pLvls.ok && checkOptNatEq pLvls.val optL) then fail else
  let pParams := parseTagN0Small pLvls.rest
  if !(pParams.ok && checkOptNatEq pParams.val optP) then fail else
  let pIndices := parseTagN0Small pParams.rest
  if !(pIndices.ok && checkOptNatEq pIndices.val optI) then fail else
  let pMotives := parseTagN0Small pIndices.rest
  if !(pMotives.ok && checkOptNatEq pMotives.val optM) then fail else
  let pMinors := parseTagN0Small pMotives.rest
  if !(pMinors.ok && checkOptNatEq pMinors.val optMin) then fail else
  let pT := checkOptExprStreamWith hashWordsFn fuel optT pMinors.rest
  if !pT.ok then fail else
  let pNum := parseTagN0Small pT.rest
  if !pNum.ok then fail else
  match optRules with
  | .none => skipWRecRulesStream fuel pNum.val pNum.rest
  | .some rs => checkRevealRecRulesStreamWith hashWordsFn fuel 0 pNum.val rs pNum.rest

def checkRevealCtorsStreamWithAux (hashWordsFn : ByteList → DigestWords) (fuel pos : Nat)
    (claimed : List (Nat × RevealCtorInfo)) : Nat → ByteList → SkipRes
  | 0, s => { ok := true, rest := s }
  | n + 1, s =>
    let fail : SkipRes := { ok := false, rest := s }
    let entries := ctorEntriesFor pos claimed
    let pFlags := parseU8 s
    if !(pFlags.ok && Nat.ble pFlags.val 3) then fail else
    let isUnsafe := match pFlags.val with | 1 | 3 => true | _ => false
    let listedModes := match pFlags.val with | 2 | 3 => true | _ => false
    let pLvls := parseTagN0Small pFlags.rest
    if !pLvls.ok then fail else
    let pCidx := parseTagN0Small pLvls.rest
    if !pCidx.ok then fail else
    let pParams := parseTagN0Small pCidx.rest
    if !pParams.ok then fail else
    let pFields := parseTagN0Small pParams.rest
    if !pFields.ok then fail else
    let pModes : ParseFieldModes :=
      if !listedModes then { ok := true, anyShared := false, modes := .nil, rest := pFields.rest }
      else if anyCtorNeedsModes entries then parseFieldModesAux .nil false pFields.val pFields.rest
      else
        let skM := skipFieldModesAux false pFields.val pFields.rest
        { ok := skM.ok, anyShared := skM.ok, modes := .nil, rest := skM.rest }
    if !pModes.ok then fail else
    let skT := skipWExprFuel fuel pModes.rest
    if !skT.ok then fail else
    let typOkAndHash : Bool × DigestWords :=
      if anyCtorNeedsTyp entries then
        let pSlice := parseBytesN skT.nBytes pModes.rest
        if pSlice.ok then (true, hashWordsFn pSlice.bytes) else (false, zeroDigestWords)
      else (true, zeroDigestWords)
    if !(typOkAndHash.1 &&
         checkCtorEntriesMatch isUnsafe pLvls.val pCidx.val pParams.val pFields.val
           pModes.modes typOkAndHash.2 entries) then fail
    else checkRevealCtorsStreamWithAux hashWordsFn fuel (Nat.succ pos) claimed n skT.rest

def checkRevealIndStreamWith (hashWordsFn : ByteList → DigestWords) (fuel : Nat)
    (optU : OptBool) (optL optP optI : OptNat)
    (optT : OptDigestWords) (optCs : OptRevealCtors) (s : ByteList) : SkipRes :=
  let fail : SkipRes := { ok := false, rest := s }
  let pU := parseU8 s
  if !(pU.ok && Nat.ble pU.val 1 && checkOptBoolEq (Nat.beq pU.val 1) optU) then fail else
  let pLvls := parseTagN0Small pU.rest
  if !(pLvls.ok && checkOptNatEq pLvls.val optL) then fail else
  let pParams := parseTagN0Small pLvls.rest
  if !(pParams.ok && checkOptNatEq pParams.val optP) then fail else
  let pIndices := parseTagN0Small pParams.rest
  if !(pIndices.ok && checkOptNatEq pIndices.val optI) then fail else
  let pT := checkOptExprStreamWith hashWordsFn fuel optT pIndices.rest
  if !pT.ok then fail else
  let pNum := parseTagN0Small pT.rest
  if !pNum.ok then fail else
  match optCs with
  | .none => skipWCtorsStream fuel pNum.val pNum.rest
  | .some cs =>
    if !allCtorIdxLt pNum.val cs then fail
    else checkRevealCtorsStreamWithAux hashWordsFn fuel 0 cs pNum.val pNum.rest

def checkOneMutStreamWith (hashWordsFn : ByteList → DigestWords) (fuel tag : Nat)
    (mi : RevealMutInfo) (s : ByteList) : SkipRes :=
  match tag, mi with
  | 0, .defn okK okS okL okT okV okA => checkRevealDefStreamWith hashWordsFn fuel okK okS okL okT okV okA s
  | 1, .indc okU okL okP okI okT okCs => checkRevealIndStreamWith hashWordsFn fuel okU okL okP okI okT okCs s
  | 2, .recr okK okU okL okP okI okM okMin okT okRs =>
    checkRevealRecStreamWith hashWordsFn fuel okK okU okL okP okI okM okMin okT okRs s
  | _, _ => { ok := false, rest := s }

def checkRevealMutStreamWithAux (hashWordsFn : ByteList → DigestWords) (fuel pos : Nat)
    (claimed : List (Nat × RevealMutInfo)) : Nat → ByteList → SkipRes
  | 0, s => { ok := true, rest := s }
  | n + 1, s =>
    let fail : SkipRes := { ok := false, rest := s }
    let pTag := parseU8 s
    if !pTag.ok then fail else
    match mutEntriesFor pos claimed with
    | [] =>
      let sk := match pTag.val with
        | 0 => skipWDefStream fuel pTag.rest
        | 1 => skipWIndStream fuel pTag.rest
        | 2 => skipWRecStream fuel pTag.rest
        | _ => fail
      if !sk.ok then fail else checkRevealMutStreamWithAux hashWordsFn fuel (Nat.succ pos) claimed n sk.rest
    | mi :: more =>
      let r1 := checkOneMutStreamWith hashWordsFn fuel pTag.val mi pTag.rest
      if !r1.ok then fail else
      let rec checkMore : List RevealMutInfo → Bool
        | [] => true
        | m' :: ms => (checkOneMutStreamWith hashWordsFn fuel pTag.val m' pTag.rest).ok && checkMore ms
      if !checkMore more then fail
      else checkRevealMutStreamWithAux hashWordsFn fuel (Nat.succ pos) claimed n r1.rest

def verifyRevealStreamWith (hashWordsFn : ByteList → DigestWords) (cBytes : ByteList)
    (info : RevealInfo) (hasBinders : Bool) (bindersAddr : DigestWords) : Bool :=
  let fuel := wireParseFuel
  let t := parseTagN4 cBytes
  if !(t.ok && Nat.beq t.hi32 0) then false else
  let fail : SkipRes := { ok := false, rest := cBytes }
  let pInfo : SkipRes :=
    match t.flag with
    | 12 =>
      match info with
      | .muts cs =>
        if !allMutIdxLt t.lo32 cs then fail
        else checkRevealMutStreamWithAux hashWordsFn fuel 0 cs t.lo32 t.rest
      | _ => fail
    | 13 =>
      match t.lo32, info with
      | 0, .defn okK okS okL okT okV okA => checkRevealDefStreamWith hashWordsFn fuel okK okS okL okT okV okA t.rest
      | 1, .recr okK okU okL okP okI okM okMin okT okRs =>
        checkRevealRecStreamWith hashWordsFn fuel okK okU okL okP okI okM okMin okT okRs t.rest
      | 2, .axio okU okL okT =>
        let pU := parseU8 t.rest
        if !(pU.ok && Nat.ble pU.val 1 && checkOptBoolEq (Nat.beq pU.val 1) okU) then fail else
        let pLvls := parseTagN0Small pU.rest
        if !(pLvls.ok && checkOptNatEq pLvls.val okL) then fail else
        checkOptExprStreamWith hashWordsFn fuel okT pLvls.rest
      | 3, .quot okK okL okT =>
        let pK := parseU8 t.rest
        if !(pK.ok && Nat.ble pK.val 3) then fail else
        let kind : Ix.Kernel.QuotKind := match pK.val with | 0 => .type | 1 => .ctor | 2 => .lift | _ => .ind
        if !checkOptQuotKindEq kind okK then fail else
        let pLvls := parseTagN0Small pK.rest
        if !(pLvls.ok && checkOptNatEq pLvls.val okL) then fail else
        checkOptExprStreamWith hashWordsFn fuel okT pLvls.rest
      | 4, .cPrj okI okCI okB =>
        let pIdx := parseTagN0Small t.rest
        if !(pIdx.ok && checkOptNatEq pIdx.val okI) then fail else
        let pCidx := parseTagN0Small pIdx.rest
        if !(pCidx.ok && checkOptNatEq pCidx.val okCI) then fail else
        let pBlk := parseAddrWords pCidx.rest
        if pBlk.ok && checkOptAddrEq pBlk.addr okB then { ok := true, rest := pBlk.rest } else fail
      | 5, .rPrj okI okB =>
        let pIdx := parseTagN0Small t.rest
        if !(pIdx.ok && checkOptNatEq pIdx.val okI) then fail else
        let pBlk := parseAddrWords pIdx.rest
        if pBlk.ok && checkOptAddrEq pBlk.addr okB then { ok := true, rest := pBlk.rest } else fail
      | 6, .iPrj okI okB =>
        let pIdx := parseTagN0Small t.rest
        if !(pIdx.ok && checkOptNatEq pIdx.val okI) then fail else
        let pBlk := parseAddrWords pIdx.rest
        if pBlk.ok && checkOptAddrEq pBlk.addr okB then { ok := true, rest := pBlk.rest } else fail
      | 7, .dPrj okI okB =>
        let pIdx := parseTagN0Small t.rest
        if !(pIdx.ok && checkOptNatEq pIdx.val okI) then fail else
        let pBlk := parseAddrWords pIdx.rest
        if pBlk.ok && checkOptAddrEq pBlk.addr okB then { ok := true, rest := pBlk.rest } else fail
      | _, _ => fail
    | _ => fail
  if !pInfo.ok then false else
  match skipConstTailForReveal fuel pInfo.rest with
  | none => false
  | some bindersSlice =>
    if hasBinders then digestWordsEq (hashWordsFn bindersSlice) bindersAddr else true

/-! ## Section 3: Pure Radix-Indexed Transitive Collector & `Declaration .anon` Builder -/

/-- One authenticated, decoded Ixon constant record with its reducibility hint tag
and 1-pass collected `usedRefs` (flat 8-word `DigestWords` address). -/
structure LoadedConst where
  addr : DigestWords
  c : WConstant
  hintTag : Nat
  usedRefs : WConstRefs := emptyWConstRefs
  refsExact : Bool := false
  usedShare : Option IdxBoolTree := none
  deriving BEq, DecidableEq, Repr

/-- Collision bucket for `ConstTrie` (`DigestWords → LoadedConst`). -/
inductive ConstBucket where
  | nil
  | cons (key : DigestWords) (val : LoadedConst) (rest : ConstBucket)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Path-compressed 4-way radix trie mapping `DigestWords → LoadedConst` (`O(1)` lookup/insert). -/
inductive ConstTrie where
  | empty
  | leaf (key : DigestWords) (val : LoadedConst)
  | branch (c0 c1 c2 c3 : ConstTrie)
  | bucket (entries : ConstBucket)
  deriving BEq, DecidableEq, Repr, Inhabited

def constBucketLookup (k : DigestWords) : ConstBucket → Option LoadedConst
  | .nil => none
  | .cons ek ev rest =>
    match digestWordsEq ek k with
    | true => some ev
    | false => constBucketLookup k rest

def constBucketInsert (k : DigestWords) (v : LoadedConst) : ConstBucket → ConstBucket
  | .nil => .cons k v .nil
  | .cons ek ev rest =>
    match digestWordsEq ek k with
    | true => .cons ek v rest
    | false => .cons ek ev (constBucketInsert k v rest)

/-- Single 4-way radix step for `ConstTrie` (`2` input words `(c, t)` → `1` output word). -/
def constTriePick (c : Nat) : ConstTrie → ConstTrie
  | .branch c0 c1 c2 c3 =>
    match c with
    | 0 => c0
    | 1 => c1
    | 2 => c2
    | _ => c3
  | t => t

/-- Descend up to 6 radix-4 levels in `ConstTrie` using only `(w0, t)` (`2` input words vs `17`). -/
def constTrieLookupAux (w0 : Nat) (t : ConstTrie) : ConstTrie :=
  let c0 := Ix.Kernel.byteCrumbs4 (UInt8.ofNat w0)
  let t4 := constTriePick c0.c3 (constTriePick c0.c2 (constTriePick c0.c1 (constTriePick c0.c0 t)))
  match t4 with
  | .branch .. =>
    let c1 := Ix.Kernel.byteCrumbs4 (UInt8.ofNat (Nat.div w0 256))
    constTriePick c1.c1 (constTriePick c1.c0 t4)
  | _ => t4

/-- Leaf/bucket terminal check for `constTrieLookup`. -/
def constTrieLookupLeaf (t : ConstTrie) (k : DigestWords) : Option LoadedConst :=
  match t with
  | .empty => none
  | .leaf ek ev =>
    match digestWordsEq ek k with
    | true => some ev
    | false => none
  | .bucket es => constBucketLookup k es
  | .branch .. => none

def constTrieLookup (t : ConstTrie) (k : DigestWords) : Option LoadedConst :=
  match t with
  | .empty => none
  | .branch .. => constTrieLookupLeaf (constTrieLookupAux k.w0 t) k
  | _ => constTrieLookupLeaf t k

/-- Split two distinct `ConstTrie` leaves along remaining countdown `rem` (`≤ 6`). -/
def constTrieSplitLeaf (rk erk : RadixKey) (v ev : LoadedConst) (leafNew leafOld : ConstTrie) :
    Nat → ConstTrie
  | 0 =>
    match rk with
    | .mk k .. =>
      match erk with
      | .mk ek .. => .bucket (.cons k v (.cons ek ev .nil))
      | .dummy => leafNew
    | .dummy => leafOld
  | rem + 1 =>
    let q := radixKeyQuadAtRem rk rem
    let eq := radixKeyQuadAtRem erk rem
    match q with
    | .q0 =>
      match eq with
      | .q0 => .branch (constTrieSplitLeaf rk erk v ev leafNew leafOld rem) .empty .empty .empty
      | .q1 => .branch leafNew leafOld .empty .empty
      | .q2 => .branch leafNew .empty leafOld .empty
      | .q3 => .branch leafNew .empty .empty leafOld
    | .q1 =>
      match eq with
      | .q0 => .branch leafOld leafNew .empty .empty
      | .q1 => .branch .empty (constTrieSplitLeaf rk erk v ev leafNew leafOld rem) .empty .empty
      | .q2 => .branch .empty leafNew leafOld .empty
      | .q3 => .branch .empty leafNew .empty leafOld
    | .q2 =>
      match eq with
      | .q0 => .branch leafOld .empty leafNew .empty
      | .q1 => .branch .empty leafOld leafNew .empty
      | .q2 => .branch .empty .empty (constTrieSplitLeaf rk erk v ev leafNew leafOld rem) .empty
      | .q3 => .branch .empty .empty leafNew leafOld
    | .q3 =>
      match eq with
      | .q0 => .branch leafOld .empty .empty leafNew
      | .q1 => .branch .empty leafOld .empty leafNew
      | .q2 => .branch .empty .empty leafOld leafNew
      | .q3 => .branch .empty .empty .empty (constTrieSplitLeaf rk erk v ev leafNew leafOld rem)

/-- Terminal `.empty`/`.leaf`/`.bucket`/`rem = 0` handler outlined out of `constTrieInsertAux`. -/
def constTrieInsertLeaf (rk : RadixKey) (v : LoadedConst) : Nat → ConstTrie → ConstTrie
  | 0, t =>
    match rk with
    | .mk k .. =>
      match t with
      | .empty => .leaf k v
      | .leaf ek ev =>
        match digestWordsEq ek k with
        | true => .leaf ek v
        | false => .bucket (.cons k v (.cons ek ev .nil))
      | .bucket es => .bucket (constBucketInsert k v es)
      | .branch .. => t
    | .dummy => t
  | rem + 1, t =>
    match rk with
    | .mk k .. =>
      match t with
      | .empty => .leaf k v
      | .leaf ek ev =>
        match digestWordsEq ek k with
        | true => .leaf ek v
        | false => constTrieSplitLeaf rk (mkRadixKey ek) v ev (.leaf k v) t (rem + 1)
      | .bucket es => .bucket (constBucketInsert k v es)
      | .branch .. => t
    | .dummy => t

def constTrieInsertAux (rk : RadixKey) (v : LoadedConst) : Nat → ConstTrie → ConstTrie
  | 0, t => constTrieInsertLeaf rk v 0 t
  | rem + 1, t =>
    match t with
    | .branch c0 c1 c2 c3 =>
      match radixKeyQuadAtRem rk rem with
      | .q0 => .branch (constTrieInsertAux rk v rem c0) c1 c2 c3
      | .q1 => .branch c0 (constTrieInsertAux rk v rem c1) c2 c3
      | .q2 => .branch c0 c1 (constTrieInsertAux rk v rem c2) c3
      | .q3 => .branch c0 c1 c2 (constTrieInsertAux rk v rem c3)
    | _ => constTrieInsertLeaf rk v (rem + 1) t

def constTrieInsert (t : ConstTrie) (k : DigestWords) (v : LoadedConst) : ConstTrie :=
  match t with
  | .empty => .leaf k v
  | .leaf .. | .branch .. | .bucket .. => constTrieInsertAux (mkRadixKey k) v 6 t

/-- Collision bucket for `RecsTrie` (`indProjAddr ↦ List LoadedConst`). -/
inductive RecsBucket where
  | nil
  | cons (key : DigestWords) (val : List LoadedConst) (rest : RecsBucket)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Path-compressed 4-way radix trie mapping inductive projection `DigestWords` to its
standalone recursor `LoadedConst`s (`O(1)` lookup per inductive block, replacing $O(N^2)$ scan). -/
inductive RecsTrie where
  | empty
  | leaf (key : DigestWords) (val : List LoadedConst)
  | branch (c0 c1 c2 c3 : RecsTrie)
  | bucket (entries : RecsBucket)
  deriving BEq, DecidableEq, Repr, Inhabited

def recsBucketLookup (k : DigestWords) : RecsBucket → List LoadedConst
  | .nil => []
  | .cons ek ev rest =>
    match digestWordsEq ek k with
    | true => ev
    | false => recsBucketLookup k rest

def recsBucketCons (k : DigestWords) (lc : LoadedConst) : RecsBucket → RecsBucket
  | .nil => .cons k [lc] .nil
  | .cons ek ev rest =>
    match digestWordsEq ek k with
    | true => .cons ek (lc :: ev) rest
    | false => .cons ek ev (recsBucketCons k lc rest)

def recsTrieLookupAux (k : DigestWords) (r : SplitRadix6) (depth : Nat) : RecsTrie → List LoadedConst
  | .empty => []
  | .leaf ek ev =>
    match digestWordsEq ek k with
    | true => ev
    | false => []
  | .bucket es => recsBucketLookup k es
  | .branch c0 c1 c2 c3 =>
    let nd := Nat.succ depth
    match quadAt r depth with
    | .q0 => recsTrieLookupAux k r nd c0
    | .q1 => recsTrieLookupAux k r nd c1
    | .q2 => recsTrieLookupAux k r nd c2
    | .q3 => recsTrieLookupAux k r nd c3

def recsTrieLookup (t : RecsTrie) (k : DigestWords) : List LoadedConst :=
  match t with
  | .empty => []
  | .leaf ek ev =>
    match digestWordsEq ek k with
    | true => ev
    | false => []
  | .branch .. => recsTrieLookupAux k (splitRadix6Fast k.w0) 0 t
  | .bucket es => recsBucketLookup k es

def recsTrieConsAux (k : DigestWords) (lc : LoadedConst) (r : SplitRadix6) :
    Nat → Nat → RecsTrie → RecsTrie
  | 0, _, t =>
    match t with
    | .empty => .leaf k [lc]
    | .leaf ek ev =>
      match digestWordsEq ek k with
      | true => .leaf ek (lc :: ev)
      | false => .bucket (.cons k [lc] (.cons ek ev .nil))
    | .bucket es => .bucket (recsBucketCons k lc es)
    | .branch .. => t
  | rem + 1, depth, t =>
    match t with
    | .empty => .leaf k [lc]
    | .leaf ek ev =>
      match digestWordsEq ek k with
      | true => .leaf ek (lc :: ev)
      | false =>
        let eq := quadAt (splitRadix6Fast ek.w0) depth
        let c0 := match eq with | .q0 => .leaf ek ev | .q1 | .q2 | .q3 => .empty
        let c1 := match eq with | .q1 => .leaf ek ev | .q0 | .q2 | .q3 => .empty
        let c2 := match eq with | .q2 => .leaf ek ev | .q0 | .q1 | .q3 => .empty
        let c3 := match eq with | .q3 => .leaf ek ev | .q0 | .q1 | .q2 => .empty
        let nd := Nat.succ depth
        match quadAt r depth with
        | .q0 => .branch (recsTrieConsAux k lc r rem nd c0) c1 c2 c3
        | .q1 => .branch c0 (recsTrieConsAux k lc r rem nd c1) c2 c3
        | .q2 => .branch c0 c1 (recsTrieConsAux k lc r rem nd c2) c3
        | .q3 => .branch c0 c1 c2 (recsTrieConsAux k lc r rem nd c3)
    | .bucket es => .bucket (recsBucketCons k lc es)
    | .branch c0 c1 c2 c3 =>
      let nd := Nat.succ depth
      match quadAt r depth with
      | .q0 => .branch (recsTrieConsAux k lc r rem nd c0) c1 c2 c3
      | .q1 => .branch c0 (recsTrieConsAux k lc r rem nd c1) c2 c3
      | .q2 => .branch c0 c1 (recsTrieConsAux k lc r rem nd c2) c3
      | .q3 => .branch c0 c1 c2 (recsTrieConsAux k lc r rem nd c3)

def recsTrieCons (t : RecsTrie) (k : DigestWords) (lc : LoadedConst) : RecsTrie :=
  match t with
  | .empty => .leaf k [lc]
  | .leaf .. | .branch .. | .bucket .. => recsTrieConsAux k lc (splitRadix6Fast k.w0) 6 0 t

/-- Accumulated loaded environment (pure radix tries, zero `Std.HashMap`, zero $O(N^2)$ scans). -/
structure LoadedEnv where
  consts : ConstTrie := .empty
  blobs : BlobTrie := .empty
  recsByMajor : RecsTrie := .empty
  orderSet : AddrNatTrie := .empty
  /-- Unified topological post-order of all collected addresses (owned and assumed interleaved). -/
  order : List DigestWords := []
  /-- Subset of `order` marked assumed / behind-frontier (installed without re-checking when `optAsm = some _`). -/
  assumedSet : AddrNatTrie := .empty
  deriving BEq, DecidableEq, Inhabited

/-- Convert a channel-3 hint tag (`0 = opaque, 0xFFFFFFFF = abbrev, n+1 = regular n`,
matching `Tests/Ix/IxVM/PwHints.lean:468-472` and `KernelDefEq.lean:1242-1245`)
into an `Ix.Kernel.ReducibilityHint`. -/
def hintOfTag : Nat → ReducibilityHint
  | 0 => .opaque
  | n + 1 =>
    match Nat.beq n 4294967294 with
    | true => .abbrev
    | false => .regular n

/-- Collect constant-ref indices, blob-ref indices, and literal-kind flags used inside a `WExpr`
using `Nat` fuel (explicit 12-ctor match, out-of-line `IdxBoolTree` updates for minimal width). -/
def collectWExprRefsFuel : Nat → WConstRefs → WExpr → WConstRefs
  | 0, acc, _ => acc
  | fuel + 1, acc, e =>
    match e with
    | .sort _ => acc
    | .var _ => acc
    | .recur _ _ => acc
    | .share _ => acc
    | .ref idx _ => recordConstRefIdx acc idx
    | .prj tyIdx tail =>
      collectWExprRefsFuel fuel (recordConstRefIdx acc tyIdx) tail
    | .prjTail _ val =>
      collectWExprRefsFuel fuel acc val
    | .nat idx => recordNatBlobRefIdx acc idx
    | .str idx => recordStrBlobRefIdx acc idx
    | .app f a =>
      collectWExprRefsFuel fuel (collectWExprRefsFuel fuel acc f) a
    | .lam f a =>
      collectWExprRefsFuel fuel (collectWExprRefsFuel fuel acc f) a
    | .all f a =>
      collectWExprRefsFuel fuel (collectWExprRefsFuel fuel acc f) a
    | .letE _ args =>
      collectWExprRefsFuel fuel acc args
    | .letTail a b =>
      collectWExprRefsFuel fuel (collectWExprRefsFuel fuel acc a) b

def collectWExprRefs (acc : WConstRefs) (e : WExpr) : WConstRefs :=
  collectWExprRefsFuel wireParseFuel acc e

def collectWExprListRefs (acc : WConstRefs) : List WExpr → WConstRefs
  | [] => acc
  | e :: es => collectWExprListRefs (collectWExprRefs acc e) es

def collectWRecRulesRefs (acc : WConstRefs) : List WRecRule → WConstRefs
  | [] => acc
  | r :: rs => collectWRecRulesRefs (collectWExprRefs acc r.rhs) rs

def collectWCtorsRefs (acc : WConstRefs) : List WCtor → WConstRefs
  | [] => acc
  | c :: cs => collectWCtorsRefs (collectWExprRefs acc c.typ) cs

def collectWMutsRefs (acc : WConstRefs) : List WMutConst → WConstRefs
  | [] => acc
  | .defn d :: rest =>
    let a1 := collectWExprRefs acc d.typ
    collectWMutsRefs (collectWExprRefs a1 d.value) rest
  | .indc i :: rest =>
    let a1 := collectWExprRefs acc i.typ
    collectWMutsRefs (collectWCtorsRefs a1 i.ctors) rest
  | .recr r :: rest =>
    let a1 := collectWExprRefs acc r.typ
    collectWMutsRefs (collectWRecRulesRefs a1 r.rules) rest

/-- All constant/blob ref indices and literal-kind flags referenced by a `WConstant`. -/
def usedRefIdxsOfWConst (c : WConstant) : WConstRefs :=
  let a0 := collectWExprListRefs emptyWConstRefs c.sharing
  match c.info with
  | .defn d =>
    let a1 := collectWExprRefs a0 d.typ
    collectWExprRefs a1 d.value
  | .recr r =>
    let a1 := collectWExprRefs a0 r.typ
    collectWRecRulesRefs a1 r.rules
  | .axio a => collectWExprRefs a0 a.typ
  | .quot q => collectWExprRefs a0 q.typ
  | .muts ms => collectWMutsRefs a0 ms
  | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => a0

/-- Build a 4-slot block raw `IdxWExprTree` over `c.sharing` in one pass (`0 .. S-1`). -/
def buildRawWExprTreeAux (q : Nat) (acc : IdxWExprTree) : List WExpr → IdxWExprTree
  | [] => acc
  | [e0] => idxWExprBlockInsertFuel 17 acc q (.mk (some e0) none none none)
  | [e0, e1] => idxWExprBlockInsertFuel 17 acc q (.mk (some e0) (some e1) none none)
  | [e0, e1, e2] => idxWExprBlockInsertFuel 17 acc q (.mk (some e0) (some e1) (some e2) none)
  | e0 :: e1 :: e2 :: e3 :: rest =>
    buildRawWExprTreeAux (Nat.succ q)
      (idxWExprBlockInsertFuel 17 acc q (.mk (some e0) (some e1) (some e2) (some e3))) rest

def buildRawWExprTree : List WExpr → IdxWExprTree
  | [] => .empty
  | xs => buildRawWExprTreeAux 0 .empty xs

/-- State for share-following ref collection on assumed `.thm`/`.opaque` types
(skips proof bodies and unreached `c.sharing` entries). -/
structure FollowShareRefs where
  refs : WConstRefs
  visitedShare : IdxBoolTree

/-- Collect `constRefs`, `blobRefs`, and literal flags reachable from a `WExpr`,
following ONLY `.share i` entries reachable from that expression (memoized via `visitedShare`). -/
def collectWExprRefsFollowShareFuel (rawTree : IdxWExprTree) :
    Nat → FollowShareRefs → WExpr → FollowShareRefs
  | 0, st, _ => st
  | fuel + 1, st, e =>
    match e with
    | .sort _ => st
    | .var _ => st
    | .recur _ _ => st
    | .share idx =>
      match idxBoolLookup st.visitedShare idx with
      | true => st
      | false =>
        let st1 : FollowShareRefs := { st with visitedShare := idxBoolInsert st.visitedShare idx }
        match idxWExprLookup rawTree idx with
        | none => st1
        | some se => collectWExprRefsFollowShareFuel rawTree fuel st1 se
    | .ref idx _ => { st with refs := recordConstRefIdx st.refs idx }
    | .prj tyIdx tail =>
      collectWExprRefsFollowShareFuel rawTree fuel
        { st with refs := recordConstRefIdx st.refs tyIdx } tail
    | .prjTail _ val =>
      collectWExprRefsFollowShareFuel rawTree fuel st val
    | .nat idx => { st with refs := recordNatBlobRefIdx st.refs idx }
    | .str idx => { st with refs := recordStrBlobRefIdx st.refs idx }
    | .app f a =>
      collectWExprRefsFollowShareFuel rawTree fuel
        (collectWExprRefsFollowShareFuel rawTree fuel st f) a
    | .lam f a =>
      collectWExprRefsFollowShareFuel rawTree fuel
        (collectWExprRefsFollowShareFuel rawTree fuel st f) a
    | .all f a =>
      collectWExprRefsFollowShareFuel rawTree fuel
        (collectWExprRefsFollowShareFuel rawTree fuel st f) a
    | .letE _ args =>
      collectWExprRefsFollowShareFuel rawTree fuel st args
    | .letTail a b =>
      collectWExprRefsFollowShareFuel rawTree fuel
        (collectWExprRefsFollowShareFuel rawTree fuel st a) b

/-- Collect only `.share` indices reachable from `e` (for filtered `IdxShareSlotTree` on assumed `.thm`/`.opaque` types). -/
def collectUsedShareIdxsFuel (rawTree : IdxWExprTree) : Nat → IdxBoolTree → WExpr → IdxBoolTree
  | 0, vis, _ => vis
  | fuel + 1, vis, e =>
    match e with
    | .sort _ => vis
    | .var _ => vis
    | .ref _ _ => vis
    | .recur _ _ => vis
    | .nat _ => vis
    | .str _ => vis
    | .share idx =>
      match idxBoolLookup vis idx with
      | true => vis
      | false =>
        let vis1 := idxBoolInsert vis idx
        match idxWExprLookup rawTree idx with
        | none => vis1
        | some se => collectUsedShareIdxsFuel rawTree fuel vis1 se
    | .prj _ tail => collectUsedShareIdxsFuel rawTree fuel vis tail
    | .prjTail _ val => collectUsedShareIdxsFuel rawTree fuel vis val
    | .app f a =>
      collectUsedShareIdxsFuel rawTree fuel (collectUsedShareIdxsFuel rawTree fuel vis f) a
    | .lam f a =>
      collectUsedShareIdxsFuel rawTree fuel (collectUsedShareIdxsFuel rawTree fuel vis f) a
    | .all f a =>
      collectUsedShareIdxsFuel rawTree fuel (collectUsedShareIdxsFuel rawTree fuel vis f) a
    | .letE _ args => collectUsedShareIdxsFuel rawTree fuel vis args
    | .letTail a b =>
      collectUsedShareIdxsFuel rawTree fuel (collectUsedShareIdxsFuel rawTree fuel vis a) b

/-- State for share-following ref + `.recur` collection on a single assumed `.dPrj idx blockAddr`. -/
structure FollowShareRefsRecur where
  refs : WConstRefs
  recurIdxs : List Nat
  recurSet : IdxBoolTree
  visitedShare : IdxBoolTree

def recordRecurIdx (st : FollowShareRefsRecur) (idx : Nat) : FollowShareRefsRecur :=
  match idxBoolLookup st.recurSet idx with
  | true => st
  | false =>
    { st with recurIdxs := idx :: st.recurIdxs,
              recurSet := idxBoolInsert st.recurSet idx }

/-- Collect `constRefs`, `blobRefs`, literal flags, and `.recur j` indices reachable from `e`,
following ONLY `.share` entries reachable from `e`. -/
def collectWExprRefsAndRecurFollowShareFuel (rawTree : IdxWExprTree) :
    Nat → FollowShareRefsRecur → WExpr → FollowShareRefsRecur
  | 0, st, _ => st
  | fuel + 1, st, e =>
    match e with
    | .sort _ => st
    | .var _ => st
    | .recur rIdx _ => recordRecurIdx st rIdx
    | .share idx =>
      match idxBoolLookup st.visitedShare idx with
      | true => st
      | false =>
        let st1 : FollowShareRefsRecur := { st with visitedShare := idxBoolInsert st.visitedShare idx }
        match idxWExprLookup rawTree idx with
        | none => st1
        | some se => collectWExprRefsAndRecurFollowShareFuel rawTree fuel st1 se
    | .ref idx _ => { st with refs := recordConstRefIdx st.refs idx }
    | .prj tyIdx tail =>
      collectWExprRefsAndRecurFollowShareFuel rawTree fuel
        { st with refs := recordConstRefIdx st.refs tyIdx } tail
    | .prjTail _ val =>
      collectWExprRefsAndRecurFollowShareFuel rawTree fuel st val
    | .nat idx => { st with refs := recordNatBlobRefIdx st.refs idx }
    | .str idx => { st with refs := recordStrBlobRefIdx st.refs idx }
    | .app f a =>
      collectWExprRefsAndRecurFollowShareFuel rawTree fuel
        (collectWExprRefsAndRecurFollowShareFuel rawTree fuel st f) a
    | .lam f a =>
      collectWExprRefsAndRecurFollowShareFuel rawTree fuel
        (collectWExprRefsAndRecurFollowShareFuel rawTree fuel st f) a
    | .all f a =>
      collectWExprRefsAndRecurFollowShareFuel rawTree fuel
        (collectWExprRefsAndRecurFollowShareFuel rawTree fuel st f) a
    | .letE _ args =>
      collectWExprRefsAndRecurFollowShareFuel rawTree fuel st args
    | .letTail a b =>
      collectWExprRefsAndRecurFollowShareFuel rawTree fuel
        (collectWExprRefsAndRecurFollowShareFuel rawTree fuel st a) b

/-- State collecting ONLY reachable `.share` indices and `.recur j` indices for lazy conversion
of a single `.dPrj idx blockAddr` member. -/
structure ShareAndRecur where
  visitedShare : IdxBoolTree
  recurIdxs : List Nat
  recurSet : IdxBoolTree

def recordShareRecurIdx (st : ShareAndRecur) (idx : Nat) : ShareAndRecur :=
  match idxBoolLookup st.recurSet idx with
  | true => st
  | false =>
    { st with recurIdxs := idx :: st.recurIdxs,
              recurSet := idxBoolInsert st.recurSet idx }

def collectUsedShareAndRecurFuel (rawTree : IdxWExprTree) :
    Nat → ShareAndRecur → WExpr → ShareAndRecur
  | 0, st, _ => st
  | fuel + 1, st, e =>
    match e with
    | .sort _ => st
    | .var _ => st
    | .ref _ _ => st
    | .nat _ => st
    | .str _ => st
    | .recur rIdx _ => recordShareRecurIdx st rIdx
    | .share idx =>
      match idxBoolLookup st.visitedShare idx with
      | true => st
      | false =>
        let st1 : ShareAndRecur := { st with visitedShare := idxBoolInsert st.visitedShare idx }
        match idxWExprLookup rawTree idx with
        | none => st1
        | some se => collectUsedShareAndRecurFuel rawTree fuel st1 se
    | .prj _ tail => collectUsedShareAndRecurFuel rawTree fuel st tail
    | .prjTail _ val => collectUsedShareAndRecurFuel rawTree fuel st val
    | .app f a =>
      collectUsedShareAndRecurFuel rawTree fuel
        (collectUsedShareAndRecurFuel rawTree fuel st f) a
    | .lam f a =>
      collectUsedShareAndRecurFuel rawTree fuel
        (collectUsedShareAndRecurFuel rawTree fuel st f) a
    | .all f a =>
      collectUsedShareAndRecurFuel rawTree fuel
        (collectUsedShareAndRecurFuel rawTree fuel st f) a
    | .letE _ args =>
      collectUsedShareAndRecurFuel rawTree fuel st args
    | .letTail a b =>
      collectUsedShareAndRecurFuel rawTree fuel
        (collectUsedShareAndRecurFuel rawTree fuel st a) b

def collectWCtorsFollowShare (rawTree : IdxWExprTree) (st : FollowShareRefs) :
    List WCtor → FollowShareRefs
  | [] => st
  | ct :: cs =>
    collectWCtorsFollowShare rawTree
      (collectWExprRefsFollowShareFuel rawTree wExprDepthFuel st ct.typ) cs

/-- Collect refs/blobs ONLY from `.indc` (`i.typ` + `ct.typ`) members of an assumed `.muts`
inductive block, skipping all inline `.recr` members and their `.share` entries. -/
def collectWIndMutsOnlyRefs (rawTree : IdxWExprTree) (st : FollowShareRefs) :
    List WMutConst → FollowShareRefs
  | [] => st
  | m :: rest =>
    let st1 := match m with
      | .indc i =>
        let s1 := collectWExprRefsFollowShareFuel rawTree wExprDepthFuel st i.typ
        collectWCtorsFollowShare rawTree s1 i.ctors
      | .defn _ | .recr _ => st
    collectWIndMutsOnlyRefs rawTree st1 rest

def collectWRecRulesFollowShare (rawTree : IdxWExprTree) (st : FollowShareRefs) :
    List WRecRule → FollowShareRefs
  | [] => st
  | rr :: rs =>
    collectWRecRulesFollowShare rawTree
      (collectWExprRefsFollowShareFuel rawTree wExprDepthFuel st rr.rhs) rs

def collectWRecFollowShare (rawTree : IdxWExprTree) (st : FollowShareRefs) (r : WRec) :
    FollowShareRefs :=
  let s1 := collectWExprRefsFollowShareFuel rawTree wExprDepthFuel st r.typ
  collectWRecRulesFollowShare rawTree s1 r.rules

def collectWCtorsShareIdxs (rawTree : IdxWExprTree) (vis : IdxBoolTree) :
    List WCtor → IdxBoolTree
  | [] => vis
  | ct :: cs =>
    collectWCtorsShareIdxs rawTree
      (collectUsedShareIdxsFuel rawTree wExprDepthFuel vis ct.typ) cs

/-- Collect ONLY `.share` indices reachable from `.indc` (`i.typ` + `ct.typ`) members of `ms`. -/
def collectWIndMutsOnlyShareIdxs (rawTree : IdxWExprTree) (vis : IdxBoolTree) :
    List WMutConst → IdxBoolTree
  | [] => vis
  | m :: rest =>
    let vis1 := match m with
      | .indc i =>
        let v1 := collectUsedShareIdxsFuel rawTree wExprDepthFuel vis i.typ
        collectWCtorsShareIdxs rawTree v1 i.ctors
      | .defn _ | .recr _ => vis
    collectWIndMutsOnlyShareIdxs rawTree vis1 rest

def nthMutConst? : Nat → List WMutConst → Option WMutConst
  | _, [] => none
  | 0, m :: _ => some m
  | n + 1, _ :: rest => nthMutConst? n rest

def collectWMutsAssumedRefs (rawTree : IdxWExprTree) (st : FollowShareRefs) :
    List WMutConst → FollowShareRefs
  | [] => st
  | .defn d :: rest =>
    let s1 := collectWExprRefsFollowShareFuel rawTree wExprDepthFuel st d.typ
    let s2 := match d.kind with
      | .defn => collectWExprRefsFollowShareFuel rawTree wExprDepthFuel s1 d.value
      | .thm | .opaq => s1
    collectWMutsAssumedRefs rawTree s2 rest
  | .indc i :: rest =>
    let s1 := collectWExprRefsFollowShareFuel rawTree wExprDepthFuel st i.typ
    let rec goC (acc : FollowShareRefs) : List WCtor → FollowShareRefs
      | [] => acc
      | ct :: cs => goC (collectWExprRefsFollowShareFuel rawTree wExprDepthFuel acc ct.typ) cs
    collectWMutsAssumedRefs rawTree (goC s1 i.ctors) rest
  | .recr r :: rest =>
    let s1 := collectWExprRefsFollowShareFuel rawTree wExprDepthFuel st r.typ
    let rec goR (acc : FollowShareRefs) : List WRecRule → FollowShareRefs
      | [] => acc
      | rr :: rs => goR (collectWExprRefsFollowShareFuel rawTree wExprDepthFuel acc rr.rhs) rs
    collectWMutsAssumedRefs rawTree (goR s1 r.rules) rest

/-- True iff `ms` is a `muts` definition block containing at least one `.thm` or `.opaq`. -/
def mutsHasThmOrOpaq : List WMutConst → Bool
  | [] => false
  | .defn d :: rest =>
    match d.kind with
    | .thm | .opaq => true
    | .defn => mutsHasThmOrOpaq rest
  | _ :: rest => mutsHasThmOrOpaq rest

/-- Constant/blob ref indices needed for an **assumed / behind-frontier** `WConstant`:
for `.thm` and `.opaq`, inspects ONLY `d.typ` (following only `.share` nodes reachable from `d.typ`)
and completely skips `d.value` proof bodies! -/
def usedRefIdxsOfAssumedWConst (c : WConstant) : WConstRefs :=
  match c.info with
  | .defn d =>
    match d.kind with
    | .thm | .opaq =>
      let rawTree := buildRawWExprTree c.sharing
      let fs : FollowShareRefs := { refs := emptyWConstRefs, visitedShare := .empty }
      (collectWExprRefsFollowShareFuel rawTree wExprDepthFuel fs d.typ).refs
    | .defn => usedRefIdxsOfWConst c
  | .muts ms =>
    match mutsHasThmOrOpaq ms with
    | true =>
      let rawTree := buildRawWExprTree c.sharing
      let fs : FollowShareRefs := { refs := emptyWConstRefs, visitedShare := .empty }
      (collectWMutsAssumedRefs rawTree fs ms).refs
    | false => usedRefIdxsOfWConst c
  | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. =>
    usedRefIdxsOfWConst c

/-- Check whether a constant is unsafe or partial (`KernelClaim.lean:record_unsafe`). -/
def wDefIsUnsafe (d : WDef) : Bool :=
  match d.kind with
  | .thm => false
  | .opaq =>
    match d.safety with
    | .unsaf => true
    | _ => false
  | .defn =>
    match d.safety with
    | .safe => false
    | _ => true

def anyWCtorUnsafe : List WCtor → Bool
  | [] => false
  | ct :: rest =>
    match ct.isUnsafe with
    | true => true
    | false => anyWCtorUnsafe rest

def wMutIsUnsafe : WMutConst → Bool
  | .defn d => wDefIsUnsafe d
  | .indc i =>
    match i.isUnsafe with
    | true => true
    | false => anyWCtorUnsafe i.ctors
  | .recr r => r.isUnsafe

def anyWMutUnsafe : List WMutConst → Bool
  | [] => false
  | m :: ms =>
    match wMutIsUnsafe m with
    | true => true
    | false => anyWMutUnsafe ms

def wConstIsUnsafe (c : WConstant) : Bool :=
  match c.info with
  | .defn d => wDefIsUnsafe d
  | .recr r => r.isUnsafe
  | .axio a => a.isUnsafe
  | .muts ms => anyWMutUnsafe ms
  | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => false

/-- True iff role index `idx` is one of the 6 never-installed roles
(`sorryAx` 58, `trustCompiler` 103, `reduceBool` 104, `reduceNat` 105,
`ofReduceBool` 106, `ofReduceNat` 107). -/
def roleIdxIsNeverInstalled (idx : Nat) : Bool :=
  Nat.beq idx 58 || Nat.ble 103 idx

/-- True iff `addr` is bound to an inert or compiler-trust opaque role in `rt`
(`O(1)` `AddrNatTrie` lookup). -/
def addrIsInertRole (rt : WRoleTable) (addr : DigestWords) : Bool :=
  match addrNatLookup rt.byAddr addr with
  | 0 => false
  | idx + 1 => roleIdxIsNeverInstalled idx

def anyAddrIsInertRole (rt : WRoleTable) : List DigestWords → Bool
  | [] => false
  | a :: rest =>
    match addrIsInertRole rt a with
    | true => true
    | false => anyAddrIsInertRole rt rest

/-- True iff kernel key `k` is one of the 6 never-installed roles (`roleIdxIsNeverInstalled`). -/
def keyIsNeverInstalled : Key .anon → Bool
  | .role r => roleIdxIsNeverInstalled (roleIdx r)
  | .id _ | .aux _ _ => false

/-- True iff any constant info in `cis` targets a never-installed role key (`V5`). -/
def anyCiNeverInstalled : List (ConstantInfo .anon) → Bool
  | [] => false
  | ci :: rest =>
    match keyIsNeverInstalled ci.name with
    | true => true
    | false => anyCiNeverInstalled rest

/-- True iff any address in `xs` appears in `set` (`O(1)` per element via `AddrNatTrie`). -/
def anyDigestInSet (set : AddrNatTrie) : List DigestWords → Bool
  | [] => false
  | a :: rest =>
    match addrSetContains set a with
    | true => true
    | false => anyDigestInSet set rest

def collectEvProofItems : List WRoleEvidence → List DigestWords → List DigestWords
  | [], acc => acc
  | .defeq :: rest, acc => collectEvProofItems rest acc
  | .proof a :: rest, acc => a :: collectEvProofItems rest acc

def collectEvProofAddrs : List WRoleEvEntry → List DigestWords
  | [] => []
  | e :: rest => collectEvProofItems e.items (collectEvProofAddrs rest)

def lookupEvItemsForRole (rIdx : Nat) : List WRoleEvEntry → List WRoleEvidence
  | [] => []
  | e :: rest =>
    match Nat.beq e.roleIdx rIdx with
    | true => e.items
    | false => lookupEvItemsForRole rIdx rest

/-- True iff `r` is one of the 8 well-founded `Nat` operations checked by
`Ix.Kernel.checkDivModEvidence` (`IxCK/Kernel/Checker.lean:300`), dispatched via
contiguous `roleIdx` range `48 .. 55` (zero `Role.noConfusion` / `match_1`). -/
def isNatDivModRole (r : Role) : Bool :=
  let idx := roleIdx r
  Nat.ble 48 idx && Nat.ble idx 55

/-- Proof-evidence addresses required by `Ix.Kernel.checkDivModEvidence` only when
the constant at `addr` is bound to one of the 8 well-founded `Nat` operation roles. -/
def evProofAddrsForDivMod (rt : WRoleTable) (addr : DigestWords) : List DigestWords :=
  match lookupRoleByAddr rt addr with
  | none => []
  | some r =>
    match isNatDivModRole r with
    | false => []
    | true => collectEvProofItems (lookupEvItemsForRole (roleIdx r) rt.evidence) []

/-- Implicit prerequisite roles that `Ix.Kernel.checkDeclsPure` requires installed
ahead of `r` even when not explicitly referenced in `c.refs`, dispatched via
`roleIdx` ranges (zero `Role.noConfusion` / `match_1`). -/
def roleImplicitRoles (r : Role) : List Role :=
  let idx := roleIdx r
  match Nat.ble 32 idx && Nat.ble idx 36 with
  | true =>
    match Nat.beq idx 32 with
    | true => [.eq]
    | false => [.eq, .quot]
  | false =>
    match Nat.ble 48 idx && Nat.ble idx 57 with
    | false => []
    | true =>
      match Nat.ble idx 49 with
      | true => [.nat, .natPred, .natSub, .natBle, .bool, .boolTrue, .boolFalse, .eq]
      | false =>
        match Nat.beq idx 50 with
        | true => [.nat, .natBle, .natMod, .bool, .boolTrue, .boolFalse, .eq]
        | false =>
          match Nat.ble idx 53 with
          | true =>
            [.nat, .natAdd, .natMul, .natSub, .natBle, .natDiv, .natMod, .bool, .boolTrue, .boolFalse, .eq]
          | false =>
            match Nat.beq idx 54 with
            | true => [.nat, .natSub, .natMul, .natBle, .bool, .boolTrue, .boolFalse, .eq]
            | false =>
              match Nat.beq idx 55 with
              | true => [.nat, .natSub, .natBle, .natDiv, .bool, .boolTrue, .boolFalse, .eq]
              | false =>
                match Nat.beq idx 56 with
                | true => [.iff, .iffIntro, .iffRec, .eq]
                | false => [.nonempty, .nonemptyIntro, .nonemptyRec]

/-- Implicit literal-support roles required by `Ix.Kernel.Expr.constsResolve` when a
constant contains `.nat` or `.str` literal nodes (`IxCK/Kernel/Ixon/Reader.lean:1533-1541`). -/
def litImplicitRoles (hasNatLit hasStrLit : Bool) : List Role :=
  match hasStrLit with
  | true => [.nat, .string, .stringOfList, .list, .listNil, .listCons, .char, .charOfNat]
  | false =>
    match hasNatLit with
    | true => [.nat]
    | false => []

/-- Resolve a list of prerequisite roles through `rt` to their bound `DigestWords` (`O(1)` per role). -/
def lookupRoleListAddrs (rt : WRoleTable) : List Role → List DigestWords
  | [] => []
  | r :: rest =>
    let tail := lookupRoleListAddrs rt rest
    match lookupBoundAddr rt (roleIdx r) with
    | some a => a :: tail
    | none => tail

/-- Implicit prerequisite constant addresses for `(addr, hasNatLit, hasStrLit)` under `rt`. -/
def implicitDepsForConst (rt : WRoleTable) (addr : DigestWords)
    (hasNatLit hasStrLit : Bool) : List DigestWords :=
  let litAddrs := lookupRoleListAddrs rt (litImplicitRoles hasNatLit hasStrLit)
  let roleAddrs := match lookupRoleByAddr rt addr with
    | some r => lookupRoleListAddrs rt (roleImplicitRoles r)
    | none => []
  listAppendDigestWords litAddrs roleAddrs

/-- Prerequisite roles required by `Ix.Kernel.natOpGuard` when a `Nat` op role (`41..55`)
is assumed behind the frontier (`P0 F60`, keeping 4-arg `implicitDepsForAssumedConst`). -/
def natOpAssumedRoles (idx : Nat) : List Role :=
  match Nat.ble 41 idx && Nat.ble idx 55 with
  | false => []
  | true =>
    match Nat.ble idx 42 with
    | true => [.nat]
    | false =>
      match Nat.beq idx 43 with
      | true => [.nat, .natPred]
      | false =>
        match Nat.beq idx 44 with
        | true => [.nat, .natAdd]
        | false =>
          match Nat.beq idx 45 with
          | true => [.nat, .natAdd, .natMul]
          | false =>
            match Nat.ble idx 47 with
            | true => [.nat, .bool, .boolTrue, .boolFalse]
            | false =>
              match Nat.ble idx 49 with
              | true => [.nat, .natPred, .natSub, .natBle, .bool, .boolTrue, .boolFalse]
              | false =>
                match Nat.beq idx 50 with
                | true => [.nat, .natBle, .natMod, .bool, .boolTrue, .boolFalse]
                | false =>
                  match Nat.beq idx 52 with
                  | true => [.nat, .natAdd, .natSub, .natMul, .natBle, .natDiv, .natMod, .bool, .boolTrue, .boolFalse]
                  | false =>
                    match Nat.ble idx 53 with
                    | true => [.nat, .natAdd, .natMul, .natBle, .natDiv, .natMod, .bool, .boolTrue, .boolFalse]
                    | false =>
                      match Nat.beq idx 54 with
                      | true => [.nat, .natSub, .natMul, .natBle, .bool, .boolTrue, .boolFalse]
                      | false => [.nat, .natSub, .natBle, .natDiv, .bool, .boolTrue, .boolFalse]

def implicitDepsForAssumedConst (rt : WRoleTable) (addr : DigestWords)
    (hasNatLit hasStrLit : Bool) : List DigestWords :=
  let litAddrs := lookupRoleListAddrs rt (litImplicitRoles hasNatLit hasStrLit)
  let roleAddrs := match lookupRoleByAddr rt addr with
    | some r =>
      let idx := roleIdx r
      match Nat.ble 32 idx && Nat.ble idx 36 with
      | true => lookupRoleListAddrs rt [.eq]
      | false => lookupRoleListAddrs rt (natOpAssumedRoles idx)
    | none => []
  listAppendDigestWords litAddrs roleAddrs

/-- Resolve all indices `idxs` through `refsTree : IdxDigestTree` (`O(log_4 R)` per index). -/
def resolveRefAddrsTree (refsTree : IdxDigestTree) : List Nat → Option (List DigestWords)
  | [] => some []
  | i :: is =>
    match idxDigestLookup refsTree i with
    | none => none
    | some a =>
      match resolveRefAddrsTree refsTree is with
      | some as => some (a :: as)
      | none => none

/-- Follow top-level `.share` indirections inside a `WConstant`'s sharing table. -/
def wUnshareFuel (sharing : List WExpr) : Nat → WExpr → WExpr
  | 0, e => e
  | fuel + 1, .share i =>
    match nthWExpr? sharing i with
    | some e' => wUnshareFuel sharing fuel e'
    | none => .share i
  | _, e => e

/-- Strip `n` leading `WExpr.all` binders (unsharing along the way). -/
def wStripAllFuel (sharing : List WExpr) (unshareFuel : Nat) : Nat → WExpr → Option WExpr
  | 0, e => some (wUnshareFuel sharing unshareFuel e)
  | n + 1, e =>
    match wUnshareFuel sharing unshareFuel e with
    | .all _ b => wStripAllFuel sharing unshareFuel n b
    | _ => none

/-- Extract the application head of `e` (unsharing along the way). -/
def wAppHeadFuel (sharing : List WExpr) : Nat → WExpr → WExpr
  | 0, e => e
  | fuel + 1, e =>
    match wUnshareFuel sharing (sharing.length + 1) e with
    | .app f _ => wAppHeadFuel sharing fuel f
    | other => other

/-- Extract the flat 8-word address of the inductive family eliminated by a standalone
recursor `r` from the application head of its major premise domain. -/
def wRecMajorIndAddr? (c : WConstant) (r : WRec) : Option DigestWords :=
  let majorIdx := r.params + r.motives + r.minors + r.indices
  let uf := c.sharing.length + 1
  match wStripAllFuel c.sharing uf majorIdx r.typ with
  | none => none
  | some stripped =>
    match stripped with
    | .all dom _ =>
      match wAppHeadFuel c.sharing (64 + uf) dom with
      | .ref idx _ => nthDigestWords? c.refs idx
      | .sort _ | .var _ | .recur _ _ | .prj .. | .prjTail .. | .str _ | .nat _ | .app .. | .lam .. | .all .. | .letE .. | .letTail .. | .share _ => none
    | .sort _ | .var _ | .ref .. | .recur _ _ | .prj .. | .prjTail .. | .str _ | .nat _ | .app .. | .lam .. | .letE .. | .letTail .. | .share _ => none

/-- Count `.indc` members in a `muts` block. -/
def mutsIndcCount : List WMutConst → Nat
  | [] => 0
  | .indc _ :: rest => Nat.succ (mutsIndcCount rest)
  | _ :: rest => mutsIndcCount rest

/-- True iff `ms` is non-empty and every member is `.recr _`. -/
def mutsAllRecrAux : List WMutConst → Bool
  | [] => true
  | .recr _ :: rest => mutsAllRecrAux rest
  | .defn _ :: _ | .indc _ :: _ => false

def mutsAllRecr : List WMutConst → Bool
  | [] => false
  | .recr _ :: rest => mutsAllRecrAux rest
  | .defn _ :: _ | .indc _ :: _ => false

/-- True iff `ms` contains any inline `.recr _` member (`V3`). -/
def mutsHasRecr : List WMutConst → Bool
  | [] => false
  | .recr _ :: _ => true
  | .indc _ :: rest => mutsHasRecr rest
  | .defn _ :: rest => mutsHasRecr rest

/-- Extract the major inductive address of the first `.recr` member of a pure-recursor `muts` block. -/
def firstMutsRecMajorAddr? (c : WConstant) : List WMutConst → Option DigestWords
  | [] => none
  | .recr r :: rest =>
    match wRecMajorIndAddr? c r with
    | some a => some a
    | none => firstMutsRecMajorAddr? c rest
  | _ :: rest => firstMutsRecMajorAddr? c rest

/-- Record `lc` into `st.consts` (uniquely by `lc.addr`) and index standalone recursors
and pure-recursor `muts` blocks into `st.recsByMajor` ONCE at load time (`O(1)` lookup). -/
def recordLoadedConst (lc : LoadedConst) (st : LoadedEnv) : LoadedEnv :=
  match constTrieLookup st.consts lc.addr with
  | some _ => st
  | none =>
    let consts' := constTrieInsert st.consts lc.addr lc
    let recs' :=
      match lc.c.info with
      | .recr r =>
        match wRecMajorIndAddr? lc.c r with
        | some indAddr => recsTrieCons st.recsByMajor indAddr lc
        | none => st.recsByMajor
      | .muts ms =>
        match mutsAllRecr ms with
        | false => st.recsByMajor
        | true =>
          match firstMutsRecMajorAddr? lc.c ms with
          | some indAddr => recsTrieCons st.recsByMajor indAddr lc
          | none => st.recsByMajor
      | .defn _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. =>
        st.recsByMajor
    { st with consts := consts', recsByMajor := recs' }

/-- Look up the projection address of member `idx` of a `muts` block (host-parameterized). -/
def mutMemberProjAddr (hashWordsFn : ByteList → DigestWords) (blockAddr : DigestWords)
    (idx : Nat) : WMutConst → DigestWords
  | .defn _ => hashWordsFn (serWProjConstant 7 idx none blockAddr)
  | .indc _ => hashWordsFn (serWProjConstant 6 idx none blockAddr)
  | .recr _ => hashWordsFn (serWProjConstant 5 idx none blockAddr)

def mutCtorProjAddr (hashWordsFn : ByteList → DigestWords) (blockAddr : DigestWords)
    (idx cidx : Nat) : DigestWords :=
  hashWordsFn (serWProjConstant 4 idx (some cidx) blockAddr)

def mutRecurKeys (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (idx : Nat) : List WMutConst → List (Key .anon)
  | [] => []
  | m :: ms =>
    let a := mutMemberProjAddr hashWordsFn blockAddr idx m
    keyOfAddr rt a :: mutRecurKeys rt hashWordsFn blockAddr (Nat.succ idx) ms

/-- Remap positional level parameters of a large-eliminator recursor
(`rLvls == indLvls + 1`: param `0 ↦ indLvls`, param `k + 1 ↦ k`). -/
def remapLargeElimLevel (indLvls : Nat) : Ix.Kernel.Level → Ix.Kernel.Level
  | .zero => .zero
  | .succ u => .succ (remapLargeElimLevel indLvls u)
  | .max a b => .max (remapLargeElimLevel indLvls a) (remapLargeElimLevel indLvls b)
  | .imax a b => .imax (remapLargeElimLevel indLvls a) (remapLargeElimLevel indLvls b)
  | .param 0 => .param indLvls
  | .param (k + 1) => .param k

def mapWUnivsRec (large : Bool) (indLvls : Nat) : List WUniv → List Ix.Kernel.Level
  | [] => []
  | u :: rest =>
    let lv := wUnivToLevel u
    (if large then remapLargeElimLevel indLvls lv else lv) :: mapWUnivsRec large indLvls rest

def constantInfoNames : List (ConstantInfo .anon) → List (Key .anon)
  | [] => []
  | ci :: rest => ci.name :: constantInfoNames rest

/-- Build the `levelParams` list of a recursor (`indLvls :: [0..indLvls-1]` if large). -/
def recLevelParams (indLvls recLvls : Nat) : List LevelParam :=
  if Nat.beq recLvls (Nat.succ indLvls) then indLvls :: levelParamsRange indLvls
  else levelParamsRange recLvls

/-- Convert a list of `WCtor`s of inductive `indIdx` into `ConstantInfo.ctorInfo` entries
(host-parameterized `hashWordsFn`, packed `ConvCtx` & bottom-up DAG `shareTree`).
Enforces Gate G1 wire pins: `!ct.isUnsafe`, `ct.cidx == pos`, `ct.params == numParams`,
and `ct.lvls == indLvls` (matching `IxCK/Kernel/Ixon/Reader.lean`). -/
def convertWCtors (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (blockAddr : DigestWords)
    (indIdx indLvls numParams : Nat) (shareTree : IdxExprTree) (ctx : ConvCtx)
    (ctors : List WCtor) (pos : Nat := 0) :
    Option (List (ConstantInfo .anon)) :=
  match ctors with
  | [] => some []
  | ct :: rest =>
    match !ct.isUnsafe && Nat.beq ct.cidx pos && Nat.beq ct.params numParams &&
          Nat.beq ct.lvls indLvls with
    | false => none
    | true =>
      let cAddr := mutCtorProjAddr hashWordsFn blockAddr indIdx ct.cidx
      let cKey := keyOfAddr rt cAddr
      match wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel ct.typ with
      | none => none
      | some kty =>
        match convertWCtors rt hashWordsFn blockAddr indIdx indLvls numParams shareTree ctx rest (Nat.succ pos) with
        | some restInfos =>
          some (.ctorInfo ⟨cKey, levelParamsRange ct.lvls, kty⟩ ct.params ct.fields :: restInfos)
        | none => none

/-- Convert a recursor's rules paired with its inductive's constructor keys (packed `ConvCtx` + DAG `shareTree`),
forwarding the wire `kFlag` (`r.k`) onto every `RecRule` for Gate G1 `streamRecKCheckFO`. -/
def convertWRecRules (kFlag : Bool) (shareTree : IdxExprTree) (ctx : ConvCtx)
    (cKeys : List (Key .anon)) (rules : List WRecRule) :
    Option (List (RecRule .anon)) :=
  match cKeys with
  | [] =>
    match rules with
    | [] => some []
    | _ :: _ => none
  | ck :: cks =>
    match rules with
    | [] => none
    | rr :: rrs =>
      match wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel rr.rhs with
      | none => none
      | some krhs =>
        match convertWRecRules kFlag shareTree ctx cks rrs with
        | some rest =>
          some ({ ctor := ck, nfields := rr.fields, ctorParams := 0, fire := .inert,
                  rhs := krhs, k := kFlag } :: rest)
        | none => none

/-- Convert a `WRec` (either standalone or inside a `muts` block) into `ConstantInfo.recInfo`
using bottom-up DAG `buildSharingTreeAux` & packed `ConvCtx`.
Enforces Gate G1 wire pins: `!r.isUnsafe`, `!(r.k && r.rules.isEmpty)`, and passes `r.k` into rules. -/
def convertWRec (recKey : Key .anon) (indLvls : Nat)
    (ctorKeys : List (Key .anon)) (r : WRec)
    (sharing : List WExpr) (refsTree : IdxDigestTree) (refKeysTree recurKeysTree : IdxKeyTree)
    (rawUnivs : List WUniv) (blobs : BlobTrie) :
    Option (ConstantInfo .anon) :=
  let isEqRec := keyEqFO recKey eqRecName
  match r.isUnsafe || (r.k && r.rules.isEmpty) || (isEqRec && !r.k) with
  | true => none
  | false =>
    let large := Nat.beq r.lvls (Nat.succ indLvls)
    let univsTree := buildIdxLevelTree (mapWUnivsRec large indLvls rawUnivs)
    let ctx : ConvCtx := { refsTree, refKeysTree, recurKeysTree, univsTree, blobs }
    let shareTree : IdxExprTree :=
      match sharing with
      | [] => .empty
      | _ :: _ => buildSharingTreeAux ctx 0 .empty sharing
    match wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel r.typ with
    | none => none
    | some kty =>
      let ruleK := match isEqRec with | true => false | false => r.k
      match convertWRecRules ruleK shareTree ctx ctorKeys r.rules with
      | none => none
      | some kRules =>
        let majorIdx := r.params + r.motives + r.minors + r.indices
        let rulePrefix := r.params + r.motives + r.minors
        some (.recInfo ⟨recKey, recLevelParams indLvls r.lvls, kty⟩ majorIdx rulePrefix kRules)

def nthMutIndc? : Nat → List WMutConst → Option WInd
  | _, [] => none
  | 0, .indc ind :: _ => some ind
  | 0, _ :: _ => none
  | n + 1, _ :: rest => nthMutIndc? n rest

def wCtorKeys (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (mBlock : DigestWords) (mPos : Nat) : List WCtor → List (Key .anon)
  | [] => []
  | ct :: rest => keyOfAddr rt (mutCtorProjAddr hashWordsFn mBlock mPos ct.cidx) :: wCtorKeys rt hashWordsFn mBlock mPos rest

/-- Resolve the constructor keys of a recursor's major inductive strictly from loaded
records (`W1 S1` / `D8 §2.3`): rejects (`none`) whenever the major inductive ref, its
`.iPrj` record, or its owner `.muts` block is absent or malformed (no `fallbackCtors`). -/
def ctorKeysOfRecMajor (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (recC : WConstant) (r : WRec) :
    Option (List (Key .anon)) :=
  match wRecMajorIndAddr? recC r with
  | none => none
  | some majorIPrjAddr =>
    match constTrieLookup st.consts majorIPrjAddr with
    | none => none
    | some iPrjLC =>
      match iPrjLC.c.info with
      | .iPrj mPos mBlock =>
        match constTrieLookup st.consts mBlock with
        | none => none
        | some blkLC =>
          match blkLC.c.info with
          | .muts mMs =>
            match nthMutIndc? mPos mMs with
            | none => none
            | some mInd => some (wCtorKeys rt hashWordsFn mBlock mPos mInd.ctors)
          | _ => none
      | _ => none

def sumWRecRulesInMuts : List WMutConst → Option Nat
  | [] => some 0
  | .recr r :: rest =>
    match sumWRecRulesInMuts rest with
    | none => none
    | some n => some (Nat.add r.rules.length n)
  | .indc _ :: _ | .defn _ :: _ => none

def checkWRecWirePins (numParams numMotives totalMinors : Nat) (kExpect? : Option Bool) (r : WRec) : Bool :=
  !r.isUnsafe &&
  Nat.beq r.params numParams &&
  Nat.beq r.motives numMotives &&
  Nat.beq r.minors totalMinors &&
  match kExpect? with
  | none => true
  | some kE =>
    match kE with
    | true => r.k
    | false => !r.k

def checkMutsRecsWirePins (numParams numMotives totalMinors : Nat) (kExpect? : Option Bool) :
    List WMutConst → Bool
  | [] => true
  | .recr r :: rest =>
    checkWRecWirePins numParams numMotives totalMinors kExpect? r &&
    checkMutsRecsWirePins numParams numMotives totalMinors kExpect? rest
  | .indc _ :: _ | .defn _ :: _ => false

def listAppendConstInfo : List (ConstantInfo .anon) → List (ConstantInfo .anon) → List (ConstantInfo .anon)
  | [], ys => ys
  | x :: xs, ys => x :: listAppendConstInfo xs ys

def listAppendKey : List (Key .anon) → List (Key .anon) → List (Key .anon)
  | [], ys => ys
  | x :: xs, ys => x :: listAppendKey xs ys

def listRevPrependDecl : List (Declaration .anon) → List (Declaration .anon) → List (Declaration .anon)
  | [], acc => acc
  | d :: rest, acc => listRevPrependDecl rest (d :: acc)

def listReverseDecl (ds : List (Declaration .anon)) : List (Declaration .anon) :=
  listRevPrependDecl ds []

/-- Convert one loaded external recursor record (standalone `.recr r` OR pure-recursor
`.muts [.recr r_0, ..., .recr r_{m-1}]` for single, mutual, OR nested blocks) with
Gate G1 wire pins and strict `W1 S1` `ctorKeysOfRecMajor` lookup. -/
def convertLoadedRecLC (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (indLvls numParams numInds : Nat) (kSingle? : Option Bool)
    (firstIndAddr : DigestWords) (firstCtorKeys : List (Key .anon))
    (lc : LoadedConst) : Option (List (ConstantInfo .anon)) :=
  match wConstIsUnsafe lc.c with
  | true => none
  | false =>
    match lc.c.info with
    | .recr r =>
      let kExpect? : Option Bool :=
        match Nat.beq numInds 1 with
        | true => kSingle?
        | false => some false
      match checkWRecWirePins numParams 1 r.rules.length kExpect? r with
      | false => none
      | true =>
        let cKeysOpt : Option (List (Key .anon)) :=
          match ctorKeysOfRecMajor rt hashWordsFn st lc.c r with
          | some ks => some ks
          | none =>
            match Nat.beq numInds 1, wRecMajorIndAddr? lc.c r with
            | true, some ma =>
              if digestWordsEq ma firstIndAddr then some firstCtorKeys else none
            | _, _ => none
        match cKeysOpt with
        | none => none
        | some cKeys =>
          let rKey := keyOfAddr rt lc.addr
          let refsTree := buildIdxDigestTree lc.c.refs
          let rRefKeysTree := buildRefKeysTree rt lc.c.refs
          let rRecurKeysTree := idxKeyInsert .empty 0 rKey
          match convertWRec rKey indLvls cKeys r lc.c.sharing refsTree rRefKeysTree rRecurKeysTree lc.c.univs st.blobs with
          | none => none
          | some rInfo => some [rInfo]
    | .muts rms =>
      match rms with
      | [] => none
      | _ :: _ =>
        match sumWRecRulesInMuts rms with
        | none => none
        | some totalRules =>
          let numRecs := rms.length
          let kExpect? : Option Bool :=
            match Nat.beq numInds 1 && Nat.beq numRecs 1 with
            | true => kSingle?
            | false => some false
          match checkMutsRecsWirePins numParams numRecs totalRules kExpect? rms with
          | false => none
          | true =>
            let refsTree := buildIdxDigestTree lc.c.refs
            let rRefKeysTree := buildRefKeysTree rt lc.c.refs
            let rRecurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn lc.addr 0 rms)
            let rec go (j : Nat) : List WMutConst → Option (List (ConstantInfo .anon))
              | [] => some []
              | .recr r :: rest =>
                let rAddr := mutMemberProjAddr hashWordsFn lc.addr j (.recr r)
                let rKey := keyOfAddr rt rAddr
                match ctorKeysOfRecMajor rt hashWordsFn st lc.c r with
                | none => none
                | some cKeys =>
                  match convertWRec rKey indLvls cKeys r lc.c.sharing refsTree rRefKeysTree rRecurKeysTree lc.c.univs st.blobs,
                        go (Nat.succ j) rest with
                  | some rInfo, some restRs => some (rInfo :: restRs)
                  | _, _ => none
              | .indc _ :: _ | .defn _ :: _ => none
            go 0 rms
    | .defn _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => none

def collectExternalRecs (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (indLvls numParams numInds : Nat) (kSingle? : Option Bool)
    (firstIndAddr : DigestWords) (firstCtorKeys : List (Key .anon)) :
    List LoadedConst → Option (List (ConstantInfo .anon))
  | [] => some []
  | lc :: rest =>
    match convertLoadedRecLC rt hashWordsFn st indLvls numParams numInds kSingle? firstIndAddr firstCtorKeys lc with
    | none => none
    | some rInfos =>
      match collectExternalRecs rt hashWordsFn st indLvls numParams numInds kSingle? firstIndAddr firstCtorKeys rest with
      | none => none
      | some restRs => some (listAppendConstInfo rInfos restRs)

def levelParamsAsLevels : List LevelParam → List Ix.Kernel.Level
  | [] => []
  | p :: ps => .param p :: levelParamsAsLevels ps

/-- Basis-pin recursor fallback when a witness references a pinned basis inductive
(e.g. `PUnit` in `nat-add-comm.ixf`) without referencing its `.rec` constant.
Dispatches via `roleIdx` (`0=.nat`, `8=.eq`, `11=.punit`, `14=.empty`, `16=.false`,
zero `Role.noConfusion` / `match_1`). `Ix.Kernel.checkDeclsPure` still verifies
`ConstantInfo.canonEq` on every witness member before installing the pinned basis block. -/
def basisRecFallback? : Key .anon → Option (ConstantInfo .anon)
  | .id _ => none
  | .aux _ _ => none
  | .role r =>
    let idx := roleIdx r
    match Nat.beq idx 0 with
    | true => some natRecRaw
    | false =>
      match Nat.beq idx 8 with
      | true => some eqRecRaw
      | false =>
        match Nat.beq idx 11 with
        | true => some punitRecRaw
        | false =>
          match Nat.beq idx 14 with
          | true => some emptyRecRaw
          | false =>
            match Nat.beq idx 16 with
            | true => some falseRecRaw
            | false => none

/-- True iff standalone recursor record `lc` matches the canonical single-motive native
recursor shape `(indLvls, numParams, indIndices, numCtors)` for a 1-inductive block. -/
def isCanonicalNativeRecLC (indLvls numParams indIndices numCtors : Nat)
    (lc : LoadedConst) : Bool :=
  match lc.c.info with
  | .recr r =>
    Nat.beq r.motives 1 &&
    Nat.beq r.params numParams &&
    Nat.beq r.indices indIndices &&
    Nat.beq r.rules.length numCtors &&
    (Nat.beq r.lvls indLvls || Nat.beq r.lvls (Nat.succ indLvls))
  | .muts ms =>
    match ms with
    | [] => false
    | m :: more =>
      match more with
      | _ :: _ => false
      | [] =>
        match m with
        | .recr r =>
          Nat.beq r.motives 1 &&
          Nat.beq r.params numParams &&
          Nat.beq r.indices indIndices &&
          Nat.beq r.rules.length numCtors &&
          (Nat.beq r.lvls indLvls || Nat.beq r.lvls (Nat.succ indLvls))
        | .indc _ => false
        | .defn _ => false
  | .defn _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => false

def filterOwnedStandaloneRecs (assumedSet : AddrNatTrie) :
    List LoadedConst → List LoadedConst
  | [] => []
  | lc :: rest =>
    match addrSetContains assumedSet lc.addr with
    | true => filterOwnedStandaloneRecs assumedSet rest
    | false => lc :: filterOwnedStandaloneRecs assumedSet rest

def findFirstCanonicalAssumedRec (assumedSet : AddrNatTrie)
    (indLvls numParams indIndices numCtors : Nat) :
    List LoadedConst → Option LoadedConst
  | [] => none
  | lc :: rest =>
    match addrSetContains assumedSet lc.addr &&
          isCanonicalNativeRecLC indLvls numParams indIndices numCtors lc with
    | true => some lc
    | false => findFirstCanonicalAssumedRec assumedSet indLvls numParams indIndices numCtors rest

def overlayCisList (trie : FinalTrie .anon) : List (ConstantInfo .anon) → FinalTrie .anon
  | [] => trie
  | ci :: rest => overlayCisList (trie.overlay ci) rest

/-- Select external recursors for an inductive block:
- always retains every owned external recursor (standalone `.recr` or multi-recursor `.muts [.recr, ...]`),
- when both `blockRecs` and owned external recursors are empty and `numInds == 1`, picks at most one
  canonical assumed standalone recursor matching `(indLvls, numParams, indIndices, numCtors)`. -/
def selectRecsForInd (assumedSet : AddrNatTrie) (hasBlockRecs : Bool)
    (numInds indLvls numParams indIndices numCtors : Nat) (lcs : List LoadedConst) :
    List LoadedConst :=
  let ownedRecs := filterOwnedStandaloneRecs assumedSet lcs
  match hasBlockRecs with
  | true => ownedRecs
  | false =>
    match ownedRecs with
    | _ :: _ => ownedRecs
    | [] =>
      match Nat.beq numInds 1 with
      | false => []
      | true =>
        match findFirstCanonicalAssumedRec assumedSet indLvls numParams indIndices numCtors lcs with
        | some lc => [lc]
        | none => []

def recKindsAllSupported : List RecFieldKind → Bool
  | [] => true
  | .ordinary :: rest => recKindsAllSupported rest
  | .recursive :: rest => recKindsAllSupported rest
  | .reflexive :: rest => recKindsAllSupported rest
  | .negative :: _ => false
  | .unsupported :: _ => false

def recIdxOfPure (i : Nat) : List RecFieldKind → List Nat
  | [] => []
  | .recursive :: rest => i :: recIdxOfPure (Nat.succ i) rest
  | .reflexive :: rest => i :: recIdxOfPure (Nat.succ i) rest
  | _ :: rest => recIdxOfPure (Nat.succ i) rest

def extractIndCVs : List (ConstantInfo .anon) → Option (List (ConstantVal .anon))
  | [] => some []
  | .indInfo cv _ :: rest =>
    match extractIndCVs rest with
    | some rs => some (cv :: rs)
    | none => none
  | _ :: _ => none

def extractCtorListChecked (numParams : Nat) :
    List (ConstantInfo .anon) → Option (List (ConstantVal .anon × Nat))
  | [] => some []
  | .ctorInfo cv cnP nF :: rest =>
    match Nat.beq cnP numParams with
    | false => none
    | true =>
      match extractCtorListChecked numParams rest with
      | some rs => some ((cv, nF) :: rs)
      | none => none
  | _ :: _ => none

def extractCtorList : List (ConstantInfo .anon) → List (ConstantVal .anon × Nat)
  | [] => []
  | .ctorInfo cv _ nF :: rest => (cv, nF) :: extractCtorList rest
  | _ :: rest => extractCtorList rest

def classifyCtors4 (T : Key .anon) (lps : List LevelParam) (nP nIdx : Nat) :
    List (ConstantVal .anon × Nat) → Option (List (Key .anon × Nat × Ix.Kernel.Expr .anon × List Nat))
  | [] => some []
  | c :: rest =>
    match recCtorKindsFO T lps nP nIdx c with
    | none => none
    | some ks =>
      match recKindsAllSupported ks with
      | false => none
      | true =>
        match classifyCtors4 T lps nP nIdx rest with
        | none => none
        | some rest4 => some ((c.1.name, c.2, c.1.type, recIdxOfPure 0 ks) :: rest4)

def buildSynthRecRules (T : Key .anon) (lps : List LevelParam) (elim : LevelParam)
    (large kFlag : Bool) (nP nIdx : Nat)
    (tty : Ix.Kernel.Expr .anon)
    (ctors4 : List (Key .anon × Nat × Ix.Kernel.Expr .anon × List Nat))
    (recKey : Key .anon) (rlvls : List Ix.Kernel.Level) (j : Nat) :
    List (Key .anon × Nat × Ix.Kernel.Expr .anon × List Nat) → Option (List (RecRule .anon))
  | [] => some []
  | (cKey, nF, _, _) :: rest =>
    match structRecRhsRFast T lps elim large nP nIdx tty ctors4 recKey rlvls j with
    | none => none
    | some rhs =>
      match buildSynthRecRules T lps elim large kFlag nP nIdx tty ctors4 recKey rlvls (Nat.succ j) rest with
      | none => none
      | some restRs =>
        some ({ ctor := cKey, nfields := nF, ctorParams := 0, fire := .inert,
                rhs := Ix.Kernel.Expr.resetMeta rhs, k := kFlag } :: restRs)

/-- Synthesize a canonical recursor for a single-member non-nested block at exact Gate G5
elimination polarity `(elim, large, kFlag)`. -/
def synthRecFromParts (cvT : ConstantVal .anon) (tty : Ix.Kernel.Expr .anon)
    (numParams indIndices : Nat) (large kFlag : Bool)
    (cs : List (ConstantVal .anon × Nat)) :
    Option (List (ConstantInfo .anon)) :=
  match classifyCtors4 cvT.name cvT.levelParams numParams indIndices cs with
  | none => none
  | some ctors4 =>
    let recKey : Key .anon := .aux cvT.name .recursor
    let elim : LevelParam := match large with | true => cvT.levelParams.length | false => 0
    let rlps : List LevelParam := match large with | true => elim :: cvT.levelParams | false => cvT.levelParams
    let rlvls := levelParamsAsLevels rlps
    match structRecTyRFast cvT.name cvT.levelParams elim large numParams indIndices tty ctors4 with
    | none => none
    | some recTy =>
      match buildSynthRecRules cvT.name cvT.levelParams elim large kFlag numParams indIndices tty ctors4
              recKey rlvls 0 ctors4 with
      | none => none
      | some rules =>
        let rulePrefix := numParams + 1 + ctors4.length
        let majorIdx := rulePrefix + indIndices
        some [.recInfo ⟨recKey, rlps, recTy⟩ majorIdx rulePrefix rules]

/-- Fresh internal auxiliary recursor name for class `c` of a synthesized recursor family
(cannot collide with any `.id _` or `.role _` wire constant). -/
def synthRecName (firstKey : Key .anon) : Nat → Key .anon
  | 0 => .aux firstKey .recursor
  | c + 1 => .aux (.aux firstKey (.member c)) .recursor

def whnfPiCountFuel (trie : FinalTrie .anon) (natOps : Bool) :
    Nat → Nat → Ix.Kernel.Expr .anon → Option Nat
  | 0, _, _ => none
  | fuel + 1, d, e =>
    match whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) d e with
    | .error _ => none
    | .ok w =>
      match w with
      | .sort _ => some d
      | .forallE dom body _ =>
        whnfPiCountFuel trie natOps fuel (Nat.succ d) (instantiate1FO body (.fvar d dom))
      | .bvar _ | .fvar .. | .const .. | .app .. | .lam .. | .letE .. | .lit _ | .proj .. => none

def memberIdxCountSynth (trie : FinalTrie .anon) (nP : Nat) (cvT : ConstantVal .anon)
    (natOps : Bool) : Option Nat :=
  let pb := piBindersFO cvT.type
  match pb.2 with
  | .sort _ =>
    match Nat.ble nP pb.1.length with
    | true => some (Nat.sub pb.1.length nP)
    | false => none
  | .bvar _ | .fvar .. | .const .. | .app .. | .lam .. | .forallE .. | .letE .. | .lit _ | .proj .. =>
    match whnfPiCountFuel trie natOps 64 0 cvT.type with
    | none => none
    | some tot =>
      match Nat.ble nP tot with
      | true => some (Nat.sub tot nP)
      | false => none

def buildSynthMembers (trie : FinalTrie .anon) (nP : Nat) (natOps : Bool) :
    List (ConstantVal .anon) → List (List (ConstantVal .anon × Nat)) →
    Option (List (MemberShape .anon))
  | [], [] => some []
  | cvT :: restT, cs :: restC =>
    match memberIdxCountSynth trie nP cvT natOps with
    | none => none
    | some nIdx =>
      match buildSynthMembers trie nP natOps restT restC with
      | none => none
      | some more => some (⟨cvT, nIdx, cs⟩ :: more)
  | _, _ => none

def mkMemberClassKeys (blockLvls : List Ix.Kernel.Level) (params : List (Ix.Kernel.Expr .anon)) :
    List (Key .anon) → List (ClassKey .anon)
  | [] => []
  | n :: rest => ⟨n, blockLvls, params⟩ :: mkMemberClassKeys blockLvls params rest

def mkAuxClassKeys : List (AuxClassEntry .anon) → List (ClassKey .anon)
  | [] => []
  | a :: rest => ⟨a.ind, a.lvls, a.ds⟩ :: mkAuxClassKeys rest

def listAppendClassKey : List (ClassKey .anon) → List (ClassKey .anon) → List (ClassKey .anon)
  | [], ys => ys
  | x :: xs, ys => x :: listAppendClassKey xs ys

def listAppendClassSlot : List (ClassSlot .anon) → List (ClassSlot .anon) → List (ClassSlot .anon)
  | [], ys => ys
  | x :: xs, ys => x :: listAppendClassSlot xs ys

def synthMotiveSlots : List (TargetMajor .anon) → List (ClassSlot .anon)
  | [] => []
  | M :: rest => .motive ⟨M.ind, M.lvls, M.ds⟩ :: synthMotiveSlots rest

def synthFieldIhs (memberNames : List (Key .anon)) (blockLvls : List Ix.Kernel.Level)
    (nP : Nat) (params : List (Ix.Kernel.Expr .anon)) (auxList : List (AuxClassEntry .anon)) :
    Nat → List (Ix.Kernel.Expr .anon) → Option (List (Nat × Nat))
  | _, [] => some []
  | i, fv :: fvs =>
    let dom := fvarTypeDFO fv
    match nestOccFO memberNames 0 0 dom with
    | false => synthFieldIhs memberNames blockLvls nP params auxList (Nat.succ i) fvs
    | true =>
      let pb := piBindersFO dom
      match pb.2.getAppFn with
      | .const I us =>
        match auxTargetClassIdx?FO memberNames blockLvls nP params auxList I us pb.2.getAppArgsFast with
        | none => none
        | some t =>
          match synthFieldIhs memberNames blockLvls nP params auxList (Nat.succ i) fvs with
          | none => none
          | some rest => some ((i, t) :: rest)
      | .bvar _ | .fvar .. | .sort _ | .app .. | .lam .. | .forallE .. | .letE .. | .lit _ | .proj .. =>
        none

def synthClassMinorSlots (memberNames : List (Key .anon)) (blockLvls : List Ix.Kernel.Level)
    (nP k c : Nat) (params : List (Ix.Kernel.Expr .anon)) (auxList : List (AuxClassEntry .anon))
    (M : TargetMajor .anon) :
    List (ConstantVal .anon × Nat) → Option (List (ClassSlot .anon))
  | [] => some []
  | cA :: rest =>
    match filterNfsByCtorFO cA.1.name M.nfs with
    | [] => none
    | e0 :: _ =>
      match openPisAtFvarsFO cA.2 e0.ty (Nat.add nP k) with
      | none => none
      | some (fvs, _) =>
        match synthFieldIhs memberNames blockLvls nP params auxList 0 fvs with
        | none => none
        | some ihs =>
          match synthClassMinorSlots memberNames blockLvls nP k c params auxList M rest with
          | none => none
          | some more => some (.minor c cA.1.name ihs :: more)

def synthAllMinorSlots (memberNames : List (Key .anon)) (blockLvls : List Ix.Kernel.Level)
    (nP k : Nat) (params : List (Ix.Kernel.Expr .anon)) (auxList : List (AuxClassEntry .anon)) :
    Nat → List (TargetMajor .anon) → Option (List (ClassSlot .anon))
  | _, [] => some []
  | c, M :: rest =>
    match synthClassMinorSlots memberNames blockLvls nP k c params auxList M M.ctors with
    | none => none
    | some ms1 =>
      match synthAllMinorSlots memberNames blockLvls nP k params auxList (Nat.succ c) rest with
      | none => none
      | some ms2 => some (listAppendClassSlot ms1 ms2)

def natRangeFrom : Nat → Nat → List Nat
  | _, 0 => []
  | start, len + 1 => start :: natRangeFrom (Nat.succ start) len

def synthRecCVs (g : ClassGen .anon) (firstKey : Key .anon) (rlps : List LevelParam) :
    Nat → Nat → Option (List (ConstantVal .anon))
  | _, 0 => some []
  | c, rem + 1 =>
    match classGenRecTyFO g c with
    | none => none
    | some gty =>
      match synthRecCVs g firstKey rlps (Nat.succ c) rem with
      | none => none
      | some more => some (⟨synthRecName firstKey c, rlps, gty⟩ :: more)

def synthClassRecRules (g : ClassGen .anon) (recCls : List Nat)
    (cvGs : List (ConstantVal .anon)) (rlvls : List Ix.Kernel.Level)
    (c : Nat) (kFlag : Bool) :
    List (ClassCtor .anon) → Option (List (RecRule .anon))
  | [] => some []
  | x :: xs =>
    match classGenRuleFO g recCls cvGs rlvls c x with
    | none => none
    | some rhs =>
      match synthClassRecRules g recCls cvGs rlvls c kFlag xs with
      | none => none
      | some more =>
        some ({ ctor := x.cv.name, nfields := x.nF, ctorParams := 0, fire := .inert,
                rhs := Ix.Kernel.Expr.resetMeta rhs, k := kFlag } :: more)

def synthRecInfos (p : BlockShape .anon) (auxCount : Nat) (g : ClassGen .anon)
    (recCls : List Nat) (cvGsAll : List (ConstantVal .anon))
    (rlvls : List Ix.Kernel.Level) (rulePrefix : Nat) :
    Nat → List (ConstantVal .anon) → List (TargetMajor .anon) → Option (List (ConstantInfo .anon))
  | _, [], _ => some []
  | c, cvG :: restCV, Ms =>
    match Ms with
    | [] => none
    | M :: restM =>
      let kFlag := recKExpectedFO p auxCount M.member
      match synthClassRecRules g recCls cvGsAll rlvls c kFlag (g.ctors.getD c []) with
      | none => none
      | some rules =>
        let majorIdx := Nat.add rulePrefix M.nIdx
        match synthRecInfos p auxCount g recCls cvGsAll rlvls rulePrefix (Nat.succ c) restCV restM with
        | none => none
        | some more => some (.recInfo cvG majorIdx rulePrefix rules :: more)

/-- General zero-TCB canonical recursor synthesizer for ANY inductive block (single, mutual,
nested, def-headed, or 1-ctor `Prop` subsingleton) when the claim does not reference its
recursor record. Reuses `IxCK.UniformFast` to compute exact Lean auxiliary classes, Gate G5
elimination polarity, recursor types, and rule RHSs; unmodified `IxCK.checkBlockFast` still
checks the entire resulting `.indDecl` in full. -/
def synthBlockRecsGeneral (trie : FinalTrie .anon)
    (indInfos ctorInfos : List (ConstantInfo .anon))
    (numParams : Nat) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) :=
  match extractIndCVs indInfos with
  | none => none
  | some cvTs =>
    match cvTs with
    | [] => none
    | cvT0 :: _ =>
      match extractCtorListChecked numParams ctorInfos with
      | none => none
      | some cs =>
        let k := cvTs.length
        let lps := cvT0.levelParams
        let memberNames := constantInfoNames indInfos
        let groups := blockGroupsFO memberNames lps numParams k cs
        match buildSynthMembers trie numParams natOps cvTs groups with
        | none => none
        | some members =>
          let p₀ : BlockParts .anon :=
            { members, recs := [], nP := numParams, elim := 0,
              resSort := .zero, large := false, isProp := false }
          match checkBlockIndsFast Env.empty trie p₀ (blockRawRecFO p₀) natOps with
          | .error _ => none
          | .ok (env₁, cvTas, p₁) =>
            let trie₁ := overlayCisList trie env₁.consts
            let pC := p₀.complete p₁
            match checkBlockCtorsFast trie trie₁ pC.toBlockShape natOps pC.members cvTas with
            | .error _ => none
            | .ok (ctorsAs, _, singleCtorSub) =>
              match blockNestCtxFO pC.toBlockShape cvTas trie₁ with
              | .error _ => none
              | .ok (ctx, holes) =>
                let blockLvls := levelParamsToLevels lps
                match computeAuxClassesIdx trie₁ memberNames numParams ctx.params
                        (blockAllCtorsFO pC.members) 64 with
                | .error _ => none
                | .ok auxList =>
                  let rawKeys := listAppendClassKey
                    (mkMemberClassKeys blockLvls ctx.params memberNames)
                    (mkAuxClassKeys auxList)
                  match mapClassKeysOfFast trie₁ numParams ctx.params natOps rawKeys with
                  | .error _ => none
                  | .ok keys =>
                    match classMajorsFast trie₁ pC.toBlockShape ctorsAs ctx.params natOps keys with
                    | .error _ => none
                    | .ok Ms =>
                      match checkBlockPositivityFast trie₁ pC cvTas ctorsAs natOps with
                      | .error _ => none
                      | .ok (kinds, _, pos) =>
                        match nestSeedsFO ctx natOps (classSeedsFO ctx holes Ms) pos with
                        | .error _ => none
                        | .ok st =>
                          let tbl := st.ctorNfsRev.reverse
                          let nestedBit := blockNestedBitFO pC.toBlockShape kinds
                          let elimZero := blockElimOnlyAtZeroFO pC.toBlockShape auxList.length
                            (nestedBit || !auxList.isEmpty) singleCtorSub
                          let large := !elimZero
                          let elim : LevelParam := match large with | true => lps.length | false => 0
                          let rlps := match large with | true => elim :: lps | false => lps
                          let rlvls := levelParamsToLevels rlps
                          let elimLvl := structElimLevel elim large
                          let trie₂ := overlayCisList trie₁ (consBlockCtors numParams ctorsAs Env.empty).consts
                          let formerTys := mapCVTypesFO cvTas
                          match classesNfsFast trie₂ memberNames blockLvls k formerTys tbl natOps Ms with
                          | .error _ => none
                          | .ok Ms1 =>
                            match synthAllMinorSlots memberNames blockLvls numParams k ctx.params auxList 0 Ms1 with
                            | none => none
                            | some minSlots =>
                              let slots := listAppendClassSlot (synthMotiveSlots Ms1) minSlots
                              let recCls := natRangeFrom 0 Ms1.length
                              let rd : ClassRead .anon := { slots, recCls }
                              match classesCtorsFast trie₂ pC.toBlockShape memberNames blockLvls
                                      ctx.params auxList formerTys rd Ms1 natOps 0 Ms1 with
                              | .error _ => none
                              | .ok ctors =>
                                match classFormerTysIdx trie₂ cvTas Ms1 with
                                | .error _ => none
                                | .ok formerTysC =>
                                  let g0 : ClassGen .anon :=
                                    ⟨numParams, ctx.params, Ms1, formerTysC, slots, ctors, elimLvl, []⟩
                                  match classGenPrefixBindersFO g0 with
                                  | none => none
                                  | some pre =>
                                    let g := { g0 with pre }
                                    match synthRecCVs g cvT0.name rlps 0 Ms1.length with
                                    | none => none
                                    | some cvGs =>
                                      let rulePrefix := Nat.add numParams slots.length
                                      synthRecInfos pC.toBlockShape auxList.length g recCls cvGs
                                        rlvls rulePrefix 0 cvGs Ms1

/-- Synthesize canonical recursors for an inductive block whose witness does not reference
its recursor record (zero TCB: unmodified `Ix.Kernel.checkBlockFast` checks the entire
resulting `.indDecl`). Uses an O(1) fast path for plain single-member blocks whose Gate G5
elimination polarity is syntactically determined, and falls back to `synthBlockRecsGeneral`
for mutual, nested, def-headed, and 1-ctor `Prop` subsingleton blocks. -/
def synthBlockRecs (trieOpt : Option (FinalTrie .anon))
    (indInfos ctorInfos : List (ConstantInfo .anon))
    (numParams indIndices : Nat) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) :=
  let fastOpt : Option (List (ConstantInfo .anon)) :=
    match indInfos with
    | [.indInfo cvT _] =>
      match basisRecFallback? cvT.name with
      | some bRec => some [bRec]
      | none =>
        match hasLetFO cvT.type with
        | true => none
        | false =>
          let pb := piBindersFO cvT.type
          match pb.2 with
          | .sort resSort =>
            let cs := extractCtorList ctorInfos
            let polarityOpt : Option (Bool × Bool) :=
              match resSort.isNeverZero with
              | true => some (true, false)
              | false =>
                match cs with
                | [] => some (true, false)
                | [(_, 0)] =>
                  let isZ := match levelIsEquivFO resSort .zero with | some true => true | _ => false
                  some (true, isZ)
                | [(_, _ + 1)] => none
                | _ :: _ :: _ => some (false, false)
            match polarityOpt with
            | none => none
            | some (large, kFlag) =>
              synthRecFromParts cvT cvT.type numParams indIndices large kFlag cs
          | .bvar _ | .fvar .. | .const .. | .app .. | .lam .. | .forallE ..
          | .letE .. | .lit _ | .proj .. => none
    | _ => none
  match fastOpt with
  | some recs => some recs
  | none =>
    match trieOpt with
    | none => none
    | some trie => synthBlockRecsGeneral trie indInfos ctorInfos numParams natOps

def findFirstIndc (idx : Nat) : List WMutConst → Option (Nat × WInd)
  | [] => none
  | .indc ind :: _ => some (idx, ind)
  | _ :: rest => findFirstIndc (Nat.succ idx) rest

def addrSetInsertList (acc : AddrNatTrie) : List DigestWords → AddrNatTrie
  | [] => acc
  | d :: rest => addrSetInsertList (addrSetInsert acc d) rest

def countInlineRecsMuts : List WMutConst → Nat
  | [] => 0
  | .recr _ :: rest => Nat.succ (countInlineRecsMuts rest)
  | _ :: rest => countInlineRecsMuts rest

def sumInlineRecRulesMuts : List WMutConst → Nat
  | [] => 0
  | .recr r :: rest => Nat.add r.rules.length (sumInlineRecRulesMuts rest)
  | _ :: rest => sumInlineRecRulesMuts rest

/-- Convert a `.muts` inductive block (single, mutual, OR nested) into `Declaration.indDecl`,
enforcing Gate G1 wire pins (`isUnsafe = false`, consistent `params`/`lvls`, syntactic `indices`,
sequential `cidx`, recursor `params`/`motives`/`minors`/`k`) and resolving external recursor
families directly from `st.recsByMajor` (zero channel-7 advice). -/
def convertMutsIndBlock (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (trieOpt : Option (FinalTrie .anon)) (blockAddr : DigestWords)
    (c : WConstant) (ms : List WMutConst) (natOps : Bool := true) : Option (Declaration .anon) :=
  match wMutConstsNoDefn ms with
  | false => none
  | true =>
  match mutsHasRecr ms with
  | true => none
  | false =>
    match findFirstIndc 0 ms with
    | none => none
    | some (firstPos, firstInd) =>
      let numParams := firstInd.params
      let indIndices := firstInd.indices
      let indLvls := firstInd.lvls
      let firstIndAddr := mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd)
      let refsTree := buildIdxDigestTree c.refs
      let refKeysTree := buildRefKeysTree rt c.refs
      let recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn blockAddr 0 ms)
      let univsTree := buildIdxLevelTree (mapWUnivs c.univs)
      let ctx : ConvCtx := { refsTree, refKeysTree, recurKeysTree, univsTree, blobs := st.blobs }
      let shareTree : IdxExprTree :=
        match c.sharing with
        | [] => .empty
        | _ :: _ => buildSharingTreeAux ctx 0 .empty c.sharing
      let rec collectInds (idx : Nat) : List WMutConst →
          Option (List (ConstantInfo .anon) × List (ConstantInfo .anon) × List (Key .anon))
        | [] => some ([], [], [])
        | .indc ind :: rest =>
          match !ind.isUnsafe && Nat.beq ind.params numParams && Nat.beq ind.lvls indLvls with
          | false => none
          | true =>
            let iAddr := mutMemberProjAddr hashWordsFn blockAddr idx (.indc ind)
            let iKey := keyOfAddr rt iAddr
            match wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel ind.typ with
            | none => none
            | some kty =>
              let idxOk : Bool :=
                let pb := piBindersFO kty
                match pb.2 with
                | .sort _ => Nat.beq pb.1.length (Nat.add ind.params ind.indices)
                | _ => true
              match idxOk with
              | false => none
              | true =>
                match convertWCtors rt hashWordsFn blockAddr idx indLvls numParams shareTree ctx ind.ctors with
                | none => none
                | some ctorInfos =>
                  match collectInds (Nat.succ idx) rest with
                  | none => none
                  | some (restInds, restCtors, restCKeys) =>
                    let cKeys := constantInfoNames ctorInfos
                    some (.indInfo ⟨iKey, levelParamsRange ind.lvls, kty⟩ {} :: restInds,
                      listAppendConstInfo ctorInfos restCtors, listAppendKey cKeys restCKeys)
        | .recr _ :: rest => collectInds (Nat.succ idx) rest
        | .defn _ :: _ => none
      match collectInds 0 ms with
      | none => none
      | some (indInfos, ctorInfos, ctorKeys) =>
        let numInds := indInfos.length
        let kSingle? : Option Bool :=
          match indInfos, ctorInfos with
          | [.indInfo cvT _], [.ctorInfo _ _ 0] =>
            let pb := piBindersFO cvT.type
            match pb.2 with
            | .sort s =>
              some (match levelIsEquivFO s .zero with | some true => true | _ => false)
            | _ => none
          | _, _ => some false
        let numInline := countInlineRecsMuts ms
        let totalInlineRules := sumInlineRecRulesMuts ms
        let inlineK? : Option Bool :=
          match Nat.beq numInds 1 && Nat.beq numInline 1 with
          | true => kSingle?
          | false => some false
        let rec collectBlockRecs (idx : Nat) : List WMutConst → Option (List (ConstantInfo .anon))
          | [] => some []
          | .recr r :: rest =>
            match checkWRecWirePins numParams numInline totalInlineRules inlineK? r with
            | false => none
            | true =>
              let rAddr := mutMemberProjAddr hashWordsFn blockAddr idx (.recr r)
              let rKey := keyOfAddr rt rAddr
              match convertWRec rKey indLvls ctorKeys r c.sharing refsTree refKeysTree recurKeysTree c.univs st.blobs,
                    collectBlockRecs (Nat.succ idx) rest with
              | some rInfo, some restRs => some (rInfo :: restRs)
              | _, _ => none
          | .indc _ :: rest => collectBlockRecs (Nat.succ idx) rest
          | .defn _ :: _ => none
        match collectBlockRecs 0 ms with
        | none => none
        | some blockRecs =>
          let rawExtLCs := recsTrieLookup st.recsByMajor firstIndAddr
          let hasBlockRecs := match blockRecs with | [] => false | _ :: _ => true
          let extLCs := selectRecsForInd st.assumedSet hasBlockRecs
            numInds indLvls numParams indIndices ctorKeys.length rawExtLCs
          match collectExternalRecs rt hashWordsFn st indLvls numParams numInds kSingle?
                  firstIndAddr ctorKeys extLCs with
          | none => none
          | some extRecs =>
            let allRecs := listAppendConstInfo blockRecs extRecs
            match allRecs with
            | [] =>
              match synthBlockRecs trieOpt indInfos ctorInfos numParams indIndices natOps with
              | some sRecs =>
                some (.indDecl (listAppendConstInfo indInfos (listAppendConstInfo ctorInfos sRecs)) numParams)
              | none => none
            | _ :: _ =>
              some (.indDecl (listAppendConstInfo indInfos (listAppendConstInfo ctorInfos allRecs)) numParams)

/-- Convert a `muts` definition block (host-parameterized `hashWordsFn`, with Ixon v5 `BinderBlock` pre-annotation). -/
def convertMutsDefnBlock (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) :
    Option (List (Declaration .anon) × Bool) :=
  let conv : ConvCtx :=
    { refsTree := buildIdxDigestTree c.refs
      refKeysTree := buildRefKeysTree rt c.refs
      recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn blockAddr 0 ms)
      univsTree := buildIdxLevelTree (mapWUnivs c.univs)
      blobs := st.blobs }
  let rctx := mkRootConvCtx conv c.binders c.sharing
  let rec go (idx rootOff : Nat) : List WMutConst → Option (List (Declaration .anon) × Bool)
    | [] => some ([], true)
    | .defn d :: rest =>
      let mAddr := mutMemberProjAddr hashWordsFn blockAddr idx (.defn d)
      let mKey := keyOfAddr rt mAddr
      let hint := match constTrieLookup st.consts mAddr with
        | some lc => hintOfTag lc.hintTag
        | none => .regular 1
      let rTyp := convertRootSlotCtx rctx rootOff d.typ
      let rVal := convertRootSlotCtx rctx (Nat.succ rootOff) d.value
      let dOpt : Option (Declaration .anon × Bool) :=
        match rTyp.toExpr? with
        | none => none
        | some tyE =>
          match rVal.toExpr? with
          | none => none
          | some valE =>
            let preOk := rTyp.isPre && rVal.isPre
            match d.kind with
            | .defn =>
              match d.safety with
              | .safe => some (.defnDecl ⟨mKey, levelParamsRange d.lvls, tyE⟩ valE hint, preOk)
              | _ => none
            | .thm => some (.thmDecl ⟨mKey, levelParamsRange d.lvls, tyE⟩ valE, preOk)
            | .opaq =>
              match d.safety with
              | .unsaf => none
              | _ => some (.opaqueDecl ⟨mKey, levelParamsRange d.lvls, tyE⟩ valE, preOk)
      match dOpt with
      | none => none
      | some (decl, p1) =>
        match go (Nat.succ idx) (Nat.add rootOff 2) rest with
        | none => none
        | some (restDs, pRest) => some (decl :: restDs, p1 && pRest)
    | _ :: _ => none
  go 0 0 ms

/-- True iff any member of `ms` is an inductive former. -/
def mutsHasIndc : List WMutConst → Bool
  | [] => false
  | .indc _ :: _ => true
  | _ :: rest => mutsHasIndc rest

def mutConstRootCount : WMutConst → Nat
  | .defn _ => 2
  | .indc ind => Nat.succ ind.ctors.length
  | .recr r => Nat.succ r.rules.length

/-- Root expression offset of member `idx` in `ms` matching `Ix.CompileM.mutConstRootExprs`. -/
def mutMemberRootOff : Nat → List WMutConst → Nat
  | 0, _ => 0
  | _, [] => 0
  | n + 1, m :: rest => Nat.add (mutConstRootCount m) (mutMemberRootOff n rest)

def resolveEvItems (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv) :
    List WRoleEvidence → List (Evidence (Key .anon × Ix.Kernel.Expr .anon)) × Bool
  | [] => ([], true)
  | .defeq :: rest =>
    let tail := resolveEvItems rt hashWordsFn st rest
    (.defeq :: tail.1, tail.2)
  | .proof pAddr :: rest =>
    let tail := resolveEvItems rt hashWordsFn st rest
    match constTrieLookup st.consts pAddr with
    | none => tail
    | some lc =>
      let pKey := keyOfAddr rt pAddr
      match lc.c.info with
      | .defn d =>
        let conv : ConvCtx :=
          { refsTree := buildIdxDigestTree lc.c.refs
            refKeysTree := buildRefKeysTree rt lc.c.refs
            recurKeysTree := idxKeyInsert .empty 0 pKey
            univsTree := buildIdxLevelTree (mapWUnivs lc.c.univs)
            blobs := st.blobs }
        let rctx := mkRootConvCtx conv lc.c.binders lc.c.sharing
        match convertRootSlotCtx rctx 1 d.value with
        | .okPre valE => (.proof (pKey, valE) :: tail.1, tail.2)
        | .okUnannot valE => (.proof (pKey, valE) :: tail.1, false)
        | .fail => tail
      | .dPrj idx blk =>
        match constTrieLookup st.consts blk with
        | none => tail
        | some blc =>
          match blc.c.info with
          | .muts ms =>
            match nthWMutConst? ms idx with
            | none => tail
            | some mc =>
              match mc with
              | .defn d =>
                let conv : ConvCtx :=
                  { refsTree := buildIdxDigestTree blc.c.refs
                    refKeysTree := buildRefKeysTree rt blc.c.refs
                    recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn blk 0 ms)
                    univsTree := buildIdxLevelTree (mapWUnivs blc.c.univs)
                    blobs := st.blobs }
                let rctx := mkRootConvCtx conv blc.c.binders blc.c.sharing
                let rootOff := mutMemberRootOff idx ms
                match convertRootSlotCtx rctx (Nat.succ rootOff) d.value with
                | .okPre valE => (.proof (pKey, valE) :: tail.1, tail.2)
                | .okUnannot valE => (.proof (pKey, valE) :: tail.1, false)
                | .fail => tail
              | .indc _ | .recr _ => tail
          | _ => tail
      | _ => tail

def resolveEvEntries (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv) :
    List WRoleEvEntry → Evidences .anon × Bool
  | [] => ([], true)
  | entry :: rest =>
    let tail := resolveEvEntries rt hashWordsFn st rest
    match roleOfIdx? entry.roleIdx with
    | some r =>
      let items := resolveEvItems rt hashWordsFn st entry.items
      ((r, items.1) :: tail.1, items.2 && tail.2)
    | none => tail

/-- True iff `ds` contains any `Nat` div/mod/pow/shift role definition (`natDivModNames`)
that calls `checkDivModEvidenceFinal` and therefore inspects evidence proof `BinderMeta`. -/
def declsNeedEvPreOk : List (Declaration .anon) → Bool
  | [] => false
  | d :: rest =>
    match d with
    | .defnDecl cv _ _ =>
      match keyListContainsFO natDivModNames cv.name with
      | true => true
      | false => declsNeedEvPreOk rest
    | _ => declsNeedEvPreOk rest

/-- Effective `preAnnotated` flag for owned declaration batch `ds`: only gates on `evPreOk`
when `ds` contains a `natDivModNames` definition, preventing a missing evidence `BinderBlock`
from tainting every other declaration in the shard. -/
def effPreForDecls (preOk evPreOk : Bool) (ds : List (Declaration .anon)) : Bool :=
  match preOk with
  | false => false
  | true =>
    match evPreOk with
    | true => true
    | false => !declsNeedEvPreOk ds

/-! ### Section 3b: Compositional Assumption-Frontier Environment Builder (`3.6`) -/

/-- Bottom-up syntactic zeta-elimination for pre-annotated expressions (preserves
every `BinderMeta.pw` from Ixon v5 `BinderBlock`s and removes `.letE` nodes required
by `CoreFinal.{whnfCoreFinal, inferFinal, inferIOFinal}`).
- Skips let-free subtrees in O(1) via memoized `hasLetFO` (`(exprMetaFO e).hasLet`).
- Eliminates inner `.letE`s bottom-up before substituting `v`, avoiding O(N²)
  re-traversal of nested `let` towers (e.g. `IxVMPerf.context_tower`), and skips
  substituting unused `let` values (`!hasLooseBVarFO 0 b'`). -/
def zetaElimAssumedFuel : Nat → Ix.Kernel.Expr .anon → Ix.Kernel.Expr .anon
  | 0, e => e
  | fuel + 1, e =>
    match hasLetFO e with
    | false => e
    | true =>
      match e with
      | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => e
      | .app f a => .app (zetaElimAssumedFuel fuel f) (zetaElimAssumedFuel fuel a)
      | .lam t b m => .lam (zetaElimAssumedFuel fuel t) (zetaElimAssumedFuel fuel b) m
      | .forallE t b m => .forallE (zetaElimAssumedFuel fuel t) (zetaElimAssumedFuel fuel b) m
      | .proj s i x => .proj s i (zetaElimAssumedFuel fuel x)
      | .letE _ v b _ =>
        let b' := zetaElimAssumedFuel fuel b
        match Ix.Kernel.hasLooseBVarFO 0 b' with
        | true => instantiate1LiftFO b' (zetaElimAssumedFuel fuel v)
        | false => instantiate1LiftFO b' (.bvar 0)

/-- Finalize a converted assumed expression: if pre-annotated by v5 `BinderBlock`,
short-circuits in O(1) when `!hasLetFO` and otherwise zeta-eliminates
syntactically with zero kernel calls; otherwise annotates against `mkFinalEnvAt0 trie₀`
via `annotateFinal` (`preAnnotated := false`). -/
def finalizeAssumedExpr (trie₀ : FinalTrie .anon) (r : RootConvRes) (natOps : Bool := true) :
    Option (Ix.Kernel.Expr .anon) :=
  match r with
  | .fail => none
  | .okPre e =>
    match hasLetFO e with
    | false => some e
    | true => some (zetaElimAssumedFuel wExprDepthFuel e)
  | .okUnannot e =>
    match annotateFinal claimKernelFuel (mkFinalEnvAt0With natOps trie₀) false 0 e with
    | .ok eA => some eA
    | .error _ => none

/-- Match one of the 5 pinned inductive basis roles (`0=.natK`, `8=.eqK`, `11=.punitK`,
`14=.emptyK`, `16=.falseK`) via explicit `roleIdx` dispatch (zero `Role.noConfusion`). -/
def basisKindOfKey? : Key .anon → Option BasisKind
  | .id _ | .aux _ _ => none
  | .role r =>
    let idx := roleIdx r
    match Nat.beq idx 0 with
    | true => some .natK
    | false =>
      match Nat.beq idx 8 with
      | true => some .eqK
      | false =>
        match Nat.beq idx 11 with
        | true => some .punitK
        | false =>
          match Nat.beq idx 14 with
          | true => some .emptyK
          | false =>
            match Nat.beq idx 16 with
            | true => some .falseK
            | false => none

/-- Match any role belonging to one of the 6 pinned basis packages (`Nat`, `Eq`, `PUnit`,
`Empty`, `False`, `Quot`) via contiguous `roleIdx` ranges (zero `Role.noConfusion`). -/
def basisKindOfRoleIdx? (idx : Nat) : Option BasisKind :=
  match Nat.ble idx 3 with
  | true => some .natK
  | false =>
    match Nat.ble 8 idx && Nat.ble idx 10 with
    | true => some .eqK
    | false =>
      match Nat.ble 11 idx && Nat.ble idx 13 with
      | true => some .punitK
      | false =>
        match Nat.ble 14 idx && Nat.ble idx 15 with
        | true => some .emptyK
        | false =>
          match Nat.ble 16 idx && Nat.ble idx 17 with
          | true => some .falseK
          | false =>
            match Nat.ble 32 idx && Nat.ble idx 36 with
            | true => some .quotK
            | false => none

def basisKindOfRoleAddr? (rt : WRoleTable) (addr : DigestWords) : Option BasisKind :=
  match lookupRoleByAddr rt addr with
  | some r => basisKindOfRoleIdx? (roleIdx r)
  | none => none

/-- Match any basis package role key (`Nat/Eq/PUnit/Empty/False/Quot`, types, ctors, recs, sound). -/
def basisKindOfRoleKey? : Key .anon → Option BasisKind
  | .id _ | .aux _ _ => none
  | .role r => basisKindOfRoleIdx? (roleIdx r)

/-- O(1) first-order tag for `BasisKind`. -/
def basisKindTag : BasisKind → Nat
  | .natK => 0
  | .eqK => 1
  | .punitK => 2
  | .emptyK => 3
  | .falseK => 4
  | .quotK => 5

def basisKindEq (a b : BasisKind) : Bool :=
  Nat.beq (basisKindTag a) (basisKindTag b)

def expectedBasisParams : BasisKind → Nat
  | .eqK => 2
  | .natK => 0
  | .punitK => 0
  | .emptyK => 0
  | .falseK => 0
  | .quotK => 2

def basisRecPinOfKind? : BasisKind → Option (ConstantInfo .anon)
  | .natK => some natRecRaw
  | .eqK => some eqRecRaw
  | .punitK => some punitRecRaw
  | .emptyK => some emptyRecRaw
  | .falseK => some falseRecRaw
  | .quotK => none

def basisIndLvlsOfKind : BasisKind → Nat
  | .natK => 0
  | .eqK => 1
  | .punitK => 1
  | .emptyK => 0
  | .falseK => 0
  | .quotK => 1

def basisCtorKeysOfKind : BasisKind → List (Key .anon)
  | .natK => [natZeroName, natSuccName]
  | .eqK => [eqReflName]
  | .punitK => [punitUnitName]
  | .emptyK => []
  | .falseK => []
  | .quotK => [quotMkName]

/-- Whether a `.muts` block is the canonical basis block of kind `bk`. -/
def isCanonicalBasisMutsBlock (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (bk : BasisKind) (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) : Bool :=
  match wMutConstsNoDefn ms with
  | false => false
  | true =>
    match convertMutsIndBlock rt hashWordsFn default none blockAddr c ms with
    | none => false
    | some d =>
      match d with
      | .indDecl block nP =>
        match Nat.beq nP (expectedBasisParams bk) && indParamsOkFO nP block with
        | false => false
        | true =>
          match basisPinHitFO block with
          | some bk' => basisKindEq bk bk'
          | none => false
      | .axiomDecl _ | .defnDecl _ _ _ | .thmDecl _ _ | .opaqueDecl _ _ | .basisDecl _ | .quotDecl _ _ => false

def verifyBasisRecPin (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (bk : BasisKind) (blockAddr : DigestWords) (blkC : WConstant) (r : WRec) : Bool :=
  match basisRecPinOfKind? bk with
  | none => false
  | some bRec =>
    let rAddr := mutMemberProjAddr hashWordsFn blockAddr 0 (.recr r)
    let rKey := keyOfAddr rt rAddr
    let refsTree := buildIdxDigestTree blkC.refs
    let refKeysTree := buildRefKeysTree rt blkC.refs
    let recurKeysTree := idxKeyInsert .empty 0 rKey
    match convertWRec rKey (basisIndLvlsOfKind bk) (basisCtorKeysOfKind bk) r
            blkC.sharing refsTree refKeysTree recurKeysTree blkC.univs .empty with
    | none => false
    | some rInfo => canonInfoEqFO rInfo bRec

/-- **P0 F57:** Verify that a standalone `.recr r` bound to basis role `bk` matches
`basisRecPinOfKind? bk` via `canonInfoEqFO`. -/
def verifyBasisStandaloneRecPin (rt : WRoleTable) (bk : BasisKind)
    (addr : DigestWords) (recC : WConstant) (r : WRec) : Bool :=
  match basisRecPinOfKind? bk with
  | none => false
  | some bRec =>
    let rKey := keyOfAddr rt addr
    let refsTree := buildIdxDigestTree recC.refs
    let refKeysTree := buildRefKeysTree rt recC.refs
    let recurKeysTree := idxKeyInsert .empty 0 rKey
    match convertWRec rKey (basisIndLvlsOfKind bk) (basisCtorKeysOfKind bk) r
            recC.sharing refsTree refKeysTree recurKeysTree recC.univs .empty with
    | none => false
    | some rInfo => canonInfoEqFO rInfo bRec

/-- **P0 F57:** Verify that an assumed `.quot q` record matches `quotPinHitFO q.kind cv`. -/
def verifyAssumedQuotPin (rt : WRoleTable) (addr : DigestWords) (c : WConstant) (q : WQuot) : Bool :=
  let selfKey := keyOfAddr rt addr
  let conv : ConvCtx :=
    { refsTree := buildIdxDigestTree c.refs
      refKeysTree := buildRefKeysTree rt c.refs
      recurKeysTree := idxKeyInsert .empty 0 selfKey
      univsTree := buildIdxLevelTree (mapWUnivs c.univs)
      blobs := .empty }
  let rctx := mkRootConvCtx conv [] c.sharing
  match (convertRootSlotCtx rctx 0 q.typ).toExpr? with
  | none => false
  | some tyE => quotPinHitFO q.kind ⟨selfKey, levelParamsRange q.lvls, tyE⟩

/-- **P0 F57:** Verify that an assumed `Quot.sound` `.axio a` record is safe and matches
`quotSoundAxiomCanonEqFO cv`. -/
def verifyAssumedQuotSoundPin (rt : WRoleTable) (addr : DigestWords) (c : WConstant) (a : WAxiom) : Bool :=
  match a.isUnsafe with
  | true => false
  | false =>
    let selfKey := keyOfAddr rt addr
    let conv : ConvCtx :=
      { refsTree := buildIdxDigestTree c.refs
        refKeysTree := buildRefKeysTree rt c.refs
        recurKeysTree := idxKeyInsert .empty 0 selfKey
        univsTree := buildIdxLevelTree (mapWUnivs c.univs)
        blobs := .empty }
    let rctx := mkRootConvCtx conv [] c.sharing
    match (convertRootSlotCtx rctx 0 a.typ).toExpr? with
    | none => false
    | some tyE => quotSoundAxiomCanonEqFO ⟨selfKey, levelParamsRange a.lvls, tyE⟩

def listReverseConstInfoAux : List (ConstantInfo .anon) → List (ConstantInfo .anon) → List (ConstantInfo .anon)
  | [], acc => acc
  | ci :: rest, acc => listReverseConstInfoAux rest (ci :: acc)

def listReverseConstInfo (xs : List (ConstantInfo .anon)) : List (ConstantInfo .anon) :=
  listReverseConstInfoAux xs []

/-- Monomorphic prefix slice on `List (ConstantInfo .anon)`. -/
def listTakeConstInfo : Nat → List (ConstantInfo .anon) → List (ConstantInfo .anon)
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, ci :: rest => ci :: listTakeConstInfo n rest

def listReplicateLevel : Nat → Ix.Kernel.Level → List Ix.Kernel.Level
  | 0, _ => []
  | n + 1, lv => lv :: listReplicateLevel n lv

/-- Infer the sort of each of the `nF` fields of an assumed `Prop`-sorted 1-ctor structure
(`And`, `Iff`, `Exists`, `Nonempty`, etc.) over `ctx₀`. -/
def inferStructFieldSortsFields (ctx₀ : FinalEnv .anon) (depth : Nat) :
    Nat → Ix.Kernel.Expr .anon → Option (List Ix.Kernel.Level)
  | 0, _ => some []
  | rem + 1, .forallE dom body _ =>
    match inferFinal claimKernelFuel ctx₀ depth dom with
    | .error _ => none
    | .ok sTy =>
      match whnfFinal claimKernelFuel ctx₀ depth sTy with
      | .error _ => none
      | .ok w =>
        match w with
        | .sort u =>
          match inferStructFieldSortsFields ctx₀ (Nat.succ depth) rem
                  (instantiate1FO body (.fvar depth dom)) with
          | some rest => some (u :: rest)
          | none => none
        | .bvar _ | .fvar .. | .const .. | .app .. | .lam .. | .forallE .. | .letE .. | .lit _ | .proj .. => none
  | _ + 1, _ => none

def inferStructFieldSortsAssumedAux (ctx₀ : FinalEnv .anon) (depth : Nat) :
    Nat → Nat → Ix.Kernel.Expr .anon → Option (List Ix.Kernel.Level)
  | 0, nF, e => inferStructFieldSortsFields ctx₀ depth nF e
  | nP + 1, nF, .forallE dom body _ =>
    inferStructFieldSortsAssumedAux ctx₀ (Nat.succ depth) nP nF
      (instantiate1FO body (.fvar depth dom))
  | _ + 1, _, _ => none

def inferStructFieldSortsAssumed (trie₀ : FinalTrie .anon) (cty : Ix.Kernel.Expr .anon)
    (nP nF : Nat) (natOps : Bool := true) : Option (List Ix.Kernel.Level) :=
  inferStructFieldSortsAssumedAux (mkFinalEnvAt0With natOps trie₀) 0 nP nF cty

def lowerBVarsList (k : Nat) : List (Ix.Kernel.Expr .anon) → List (Ix.Kernel.Expr .anon)
  | [] => []
  | e :: rest => Ix.Kernel.Expr.lowerBVars k 0 e :: lowerBVarsList k rest

def liftBVarsEqList (k : Nat)
    (xs ys : List (Ix.Kernel.Expr .anon)) : Bool :=
  match xs with
  | [] =>
    match ys with
    | [] => true
    | _ :: _ => false
  | a :: as =>
    match ys with
    | [] => false
    | p :: ps =>
      match exprEqFO a (liftLooseBVarsFO k 0 p) with
      | true => liftBVarsEqList k as ps
      | false => false

def bvarsDescEq (k i : Nat) : List (Ix.Kernel.Expr .anon) → Bool
  | [] => Nat.beq i k
  | e :: rest =>
    match Nat.blt i k with
    | false => false
    | true =>
      match e with
      | .bvar n =>
        match Nat.beq n (Nat.sub (Nat.sub k 1) i) with
        | true => bvarsDescEq k (Nat.succ i) rest
        | false => false
      | .fvar .. | .sort _ | .const .. | .app .. | .lam .. | .forallE .. | .letE .. | .lit _ | .proj .. => false

/-- First-order `nestedRuleShape` for assumed nested-auxiliary recursors
(extracts `(lvls, pins)` directly from `tyA`). -/
def nestedRuleShapeAssumed (tyA : Ix.Kernel.Expr .anon) (mI rP cnP : Nat) :
    Option (List Ix.Kernel.Level × List (Ix.Kernel.Expr .anon)) :=
  match Nat.ble rP mI with
  | false => none
  | true =>
    match stripPisFO mI tyA with
    | none => none
    | some p =>
      match p.2 with
      | .forallE dom _ _ =>
        match dom.getAppFn with
        | .const _ lvls =>
          let args := dom.getAppArgsFast
          let k := Nat.sub mI rP
          match Nat.beq args.length (Nat.add cnP k) with
          | false => none
          | true =>
            let paramArgs := args.take cnP
            let idxArgs := args.drop cnP
            let pins := lowerBVarsList k paramArgs
            match liftBVarsEqList k paramArgs pins && bvarsDescEq k 0 idxArgs with
            | true => some (lvls, pins)
            | false => none
        | .bvar _ | .fvar .. | .sort _ | .app .. | .lam .. | .forallE .. | .letE .. | .lit _ | .proj .. => none
      | .bvar _ | .fvar .. | .sort _ | .const .. | .app .. | .lam .. | .letE .. | .lit _ | .proj .. => none

/-- Metadata of the major inductive family eliminated by a recursor `r`. -/
structure MajorIndInfo where
  blockAddr : DigestWords
  indPos : Nat
  firstIndAddr : DigestWords
  ownerHasInlineRec : Bool
  tKey : Key .anon
  indLvls : Nat
  nParams : Nat
  nIndices : Nat
  ctorKeys : List (Key .anon)

def majorIndInfo (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (recC : WConstant) (r : WRec) : Option MajorIndInfo :=
  match wRecMajorIndAddr? recC r with
  | none => none
  | some majorIPrjAddr =>
    match constTrieLookup st.consts majorIPrjAddr with
    | none => none
    | some iPrjLC =>
      match iPrjLC.c.info with
      | .iPrj mPos mBlock =>
        match constTrieLookup st.consts mBlock with
        | none => none
        | some blkLC =>
          match blkLC.c.info with
          | .muts mMs =>
            match nthMutIndc? mPos mMs, findFirstIndc 0 mMs with
            | some mInd, some (firstPos, firstInd) =>
              some {
                blockAddr := mBlock
                indPos := mPos
                firstIndAddr := mutMemberProjAddr hashWordsFn mBlock firstPos (.indc firstInd)
                ownerHasInlineRec := mutsHasRecr mMs
                tKey := keyOfAddr rt (mutMemberProjAddr hashWordsFn mBlock mPos (.indc mInd))
                indLvls := mInd.lvls
                nParams := mInd.params
                nIndices := mInd.indices
                ctorKeys := wCtorKeys rt hashWordsFn mBlock mPos mInd.ctors
              }
            | _, _ => none
          | _ => none
      | _ => none

/-- Convert & stamp `RecRule` list for an assumed recursor matching `IxCK.tgtStoredRules`
bit-for-bit (`ctorParams`, `fire`, `paramsBlind := true`, `recRuleBitsIdx`, and Gate G1
`k := false` on outside auxiliary recursors where `isMember = false`). -/
def buildAssumedRecRules
    (trie₀ trieRule : FinalTrie .anon)
    (rctx : RootConvCtx)
    (rKey : Key .anon) (kty : Ix.Kernel.Expr .anon)
    (majorIdx rulePrefix : Nat) (isMember : Bool)
    (rootIdx : Nat) (cKeys : List (Key .anon)) (rules : List WRecRule)
    (natOps : Bool := true) :
    Option (List (RecRule .anon)) :=
  match cKeys with
  | [] =>
    match rules with
    | [] => some []
    | _ :: _ => none
  | cKey :: cks =>
    match rules with
    | [] => none
    | rr :: rrs =>
      let rRhs := convertRootSlotCtx rctx rootIdx rr.rhs
      match finalizeAssumedExpr trieRule rRhs natOps with
      | none => none
      | some krhs =>
        match indexedFind? trie₀ 0 cKey with
        | none => none
        | some cInfo =>
          match cInfo with
          | .ctorInfo cvj cnP _ =>
            let fire : RecRuleFire .anon :=
              match isMember with
              | true =>
                match recRulePlainFO kty majorIdx rulePrefix cnP cvj.levelParams with
                | true => .plain
                | false => .inert
              | false =>
                match nestedRuleShapeAssumed kty majorIdx rulePrefix cnP with
                | some (lvls, pins) => .nested lvls pins
                | none => .inert
            let rl0 : RecRule .anon :=
              { ctor := cKey, nfields := rr.fields, ctorParams := cnP,
                fire := fire, rhs := krhs, paramsBlind := true }
            let rl1 := recRuleBitsIdx trie₀ rKey rl0
            let rl : RecRule .anon :=
              match isMember with
              | true => rl1
              | false => { rl1 with k := false }
            match buildAssumedRecRules trie₀ trieRule rctx rKey kty majorIdx rulePrefix isMember
                    (Nat.succ rootIdx) cks rrs natOps with
            | some rest => some (rl :: rest)
            | none => none
          | .axiomInfo _ | .defnInfo .. | .thmInfo .. | .indInfo .. | .recInfo .. | .projInfo _ => none

/-- Normalize an assumed inductive type former telescope: O(1) fast path via
`stripPisFO`, falling back to `checkSumTeleFast` on `def`-aliased inductive telescopes
(matching `checkBlockInds`). -/
def normAssumedIndType (trie : FinalTrie .anon) (cvT : ConstantVal .anon)
    (nTele : Nat) (natOps : Bool := true) : Option (ConstantVal .anon × Ix.Kernel.Level) :=
  match stripPisFO nTele cvT.type with
  | some p =>
    match p.2 with
    | .sort s => some (cvT, s)
    | .bvar _ | .fvar .. | .const .. | .app .. | .lam .. | .forallE .. | .letE .. | .lit _ | .proj .. =>
      match checkSumTeleFast trie cvT nTele cvT natOps with
      | .ok r => some r
      | .error _ => none
  | none =>
    match checkSumTeleFast trie cvT nTele cvT natOps with
    | .ok r => some r
    | .error _ => none

/-- Prepared header of one recursor inside an assumed `.muts [.recr, ...]` family. -/
structure PreparedAssumedRec where
  rKey : Key .anon
  cvR : ConstantVal .anon
  r : WRec
  majorIdx : Nat
  rulePrefix : Nat
  large : Bool
  isMember : Bool
  rootOff : Nat
  ctorKeys : List (Key .anon)

/-- Prepared inductive former inside an assumed `.muts` block. -/
structure PreparedAssumedInd where
  idx : Nat
  ind : WInd
  iKey : Key .anon
  cvT : ConstantVal .anon
  ctorsRootOff : Nat
  resSort : Ix.Kernel.Level := .zero
  ctorNames : List (Key .anon) := []

def pushAssumedCtorsLocal (tCur : FinalTrie .anon) (revAcc : List (ConstantInfo .anon)) :
    List (ConstantVal .anon × Nat × Nat) → FinalTrie .anon × List (ConstantInfo .anon)
  | [] => (tCur, revAcc)
  | (cvC, nP, nF) :: rest =>
    let ci : ConstantInfo .anon := .ctorInfo cvC nP nF
    pushAssumedCtorsLocal (tCur.overlay ci) (ci :: revAcc) rest

/-- Direct O(1) check for `quotSoundName` (role 36) without `Key.beq` / `DecidableEq`. -/
def isQuotSoundKey : Key .anon → Bool
  | .role r => Nat.beq (roleIdx r) 36
  | .id _ | .aux _ _ => false

/-- True iff `recs` contains at least one external recursor record NOT marked assumed. -/
def anyRecNotAssumed (assumedSet : AddrNatTrie) : List LoadedConst → Bool
  | [] => false
  | lc :: rest =>
    match addrSetContains assumedSet lc.addr with
    | false => true
    | true => anyRecNotAssumed assumedSet rest

/-- True iff `recs` contains a record at `targetAddr`. -/
def recsListContainsAddr (targetAddr : DigestWords) : List LoadedConst → Bool
  | [] => false
  | lc :: rest =>
    match digestWordsEq lc.addr targetAddr with
    | true => true
    | false => recsListContainsAddr targetAddr rest

/-- True iff `addr` is loaded in `st.consts` and NOT in `st.assumedSet`. -/
def isOwnedLoadedAddr (st : LoadedEnv) (addr : DigestWords) : Bool :=
  match addrSetContains st.assumedSet addr with
  | true => false
  | false => (constTrieLookup st.consts addr).isSome

def allRestMutsRecsMajorPresent (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (recC : WConstant) : List WMutConst → Bool
  | [] => true
  | .recr r :: rest =>
    match majorIndInfo rt hashWordsFn st recC r with
    | none => false
    | some _ => allRestMutsRecsMajorPresent rt hashWordsFn st recC rest
  | _ :: _ => false

def allMutsRecsMajorNoAsm (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (recBlockAddr : DigestWords) (recC : WConstant) : List WMutConst → Bool
  | [] => false
  | .recr r0 :: rest =>
    match majorIndInfo rt hashWordsFn st recC r0 with
    | none => false
    | some m0 =>
      Nat.beq m0.indPos 0 &&
      !m0.ownerHasInlineRec &&
      recsListContainsAddr recBlockAddr (recsTrieLookup st.recsByMajor m0.firstIndAddr) &&
      allRestMutsRecsMajorPresent rt hashWordsFn st recC rest
  | _ :: _ => false

def basisBlockMatchesKind (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (bk : BasisKind) (blockAddr : DigestWords) (blkC : WConstant) (allowSingletonRec : Bool) : Bool :=
  match blkC.info with
  | .muts ms =>
    if !wMutConstsNoDefn ms then false
    else if mutsHasIndc ms then
      isCanonicalBasisMutsBlock rt hashWordsFn bk blockAddr blkC ms
    else if allowSingletonRec then
      match ms with
      | [.recr r] =>
        match wRecMajorIndAddr? blkC r with
        | some indAddr =>
          match basisKindOfRoleAddr? rt indAddr with
          | some bk' => basisKindEq bk bk' && verifyBasisRecPin rt hashWordsFn bk blockAddr blkC r
          | none => false
        | none => false
      | _ => false
    else false
  | _ => false

/-- One pre-planned execution step for shard-immutable `execInterleavedFinalLoop`. -/
inductive InterleavedStep where
  | assumed (cis : List (ConstantInfo .anon))
  | owned (ds : List (Declaration .anon)) (preAnnotated : Bool)

def listReverseInterleavedStepAux :
    List InterleavedStep → List InterleavedStep → List InterleavedStep
  | [], acc => acc
  | s :: rest, acc => listReverseInterleavedStepAux rest (s :: acc)

def listReverseInterleavedStep (xs : List InterleavedStep) : List InterleavedStep :=
  listReverseInterleavedStepAux xs []

/-- Phase-1 planning accumulator for shard-immutable `FinalEnv` checking:
- `trie`: counter-`0` overlay trie representing the exact prefix environment so far;
- `env`: matching `Env .anon` (used by `.indDecl` calls to `checkBlockFast`);
- `revPlanned`: reversed chronological list of newly planned constants. -/
structure PlanAcc where
  trie : FinalTrie .anon
  env : Env .anon
  revPlanned : List (ConstantInfo .anon)
  natOps : Bool := true
  natAssumed : Bool := false

/-- Predict the annotated expression that `checkDeclTrieFinal` will store in `FinalTrie`:
- When `preAnnotated = true`: O(1) zero-allocation return `some e` if `!hasLetFO e`,
  otherwise syntactic `zetaElimAssumedFuel` (zero kernel calls).
- When `preAnnotated = false`: calls `annotateFinal` against `mkFinalEnvAt0With natOps planTrie`. -/
def planAnnotExpr (planTrie : FinalTrie .anon) (preAnnotated : Bool)
    (e : Ix.Kernel.Expr .anon) (natOps : Bool := true) : Option (Ix.Kernel.Expr .anon) :=
  match preAnnotated with
  | true =>
    match hasLetFO e with
    | false => some e
    | true => some (zetaElimAssumedFuel wExprDepthFuel e)
  | false =>
    match annotateFinal claimKernelFuel (mkFinalEnvAt0With natOps planTrie) false 0 e with
    | .ok e' => some e'
    | .error _ => none

/-- Idempotently push chronological `cis` into `PlanAcc` (matching `advanceAssumedIdempLoop`). -/
def planPushCisIdemp (acc : PlanAcc) : List (ConstantInfo .anon) → PlanAcc
  | [] => acc
  | ci :: rest =>
    match indexedFind? acc.trie 0 ci.name with
    | some _ => planPushCisIdemp acc rest
    | none =>
      planPushCisIdemp
        { acc with
          trie := acc.trie.overlay ci
          env := ⟨ci :: acc.env.consts⟩
          revPlanned := ci :: acc.revPlanned } rest

/-- Strictly push chronological `cis` into `PlanAcc` (fails if any key is already present,
matching `mkFinalTrie` + `slotAdvance?`). -/
def planPushCisStrict (acc : PlanAcc) : List (ConstantInfo .anon) → Option PlanAcc
  | [] => some acc
  | ci :: rest =>
    match indexedFind? acc.trie 0 ci.name with
    | some _ => none
    | none =>
      planPushCisStrict
        { acc with
          trie := acc.trie.overlay ci
          env := ⟨ci :: acc.env.consts⟩
          revPlanned := ci :: acc.revPlanned } rest

/-- Plan the exact chronological constants that `checkDeclTrieFinal` will install for `d`,
advancing `acc : PlanAcc`. For non-basis `.indDecl`, invokes the uniform checked inductive
installer `checkBlockFast` on `acc.env` so Phase 2 hits the exact same `(env, block, p)` call
via Aiur memoization while keeping the entire shard on ONE immutable `FinalEnv`. -/
def planDeclCisFinal (preAnnotated : Bool) (acc : PlanAcc) (d : Declaration .anon) :
    Option PlanAcc :=
  match declAnchorOkFO d with
  | false => none
  | true =>
  match d with
  | .defnDecl cv value hint =>
    match keyIsCompilerTrustFO cv.name with
    | true => none
    | false =>
      match planAnnotExpr acc.trie preAnnotated cv.type acc.natOps with
      | none => none
      | some type' =>
        match planAnnotExpr acc.trie preAnnotated value acc.natOps with
        | none => none
        | some jv =>
          planPushCisStrict acc [.defnInfo { cv with type := type' } jv hint]
  | .thmDecl cv value =>
    match keyIsCompilerTrustFO cv.name with
    | true => none
    | false =>
      match planAnnotExpr acc.trie preAnnotated cv.type acc.natOps with
      | none => none
      | some type' =>
        match planAnnotExpr acc.trie preAnnotated value acc.natOps with
        | none => none
        | some jv =>
          planPushCisStrict acc [.thmInfo { cv with type := type' } jv]
  | .opaqueDecl cv _ =>
    match keyIsCompilerTrustOpaqueFO cv.name with
    | true => some acc
    | false =>
      match keyIsCompilerTrustAxiomFO cv.name with
      | true => none
      | false =>
        match planAnnotExpr acc.trie preAnnotated cv.type acc.natOps with
        | none => none
        | some type' =>
          planPushCisStrict acc [.axiomInfo { cv with type := type' }]
  | .axiomDecl cv =>
    match keyEqFO cv.name quotSoundName with
    | true => some acc
    | false =>
      match keyIsCompilerTrustAxiomFO cv.name with
      | true => some acc
      | false =>
        match keyIsCompilerTrustOpaqueFO cv.name with
        | true => none
        | false =>
          match planAnnotExpr acc.trie preAnnotated cv.type acc.natOps with
          | none => none
          | some type' =>
            let cvA : ConstantVal .anon := { cv with type := type' }
            match stdAxiomOkIdx acc.trie 0 cvA with
            | true => planPushCisStrict acc [.axiomInfo cvA]
            | false =>
              match keyEqFO cvA.name propextName || keyEqFO cvA.name choiceName with
              | true => none
              | false =>
                match keyEqFO cvA.name sorryAxName with
                | true => some acc
                | false => none
  | .basisDecl kind =>
    planPushCisStrict acc kind.declsA
  | .indDecl block nP =>
    match indShapeOkIdx acc.trie 0 block with
    | false => none
    | true =>
      match basisPinHitFO block with
      | some kind => planPushCisStrict acc kind.declsA
      | none =>
        match indParamsOkFO nP block with
        | false => none
        | true =>
          match blockParts?FO nP block with
          | none => none
          | some p =>
            match checkBlockFast acc.env block p acc.natOps with
            | .error _ => none
            | .ok env' =>
              let k := Nat.sub env'.consts.length acc.env.consts.length
              let addedChron := listReverseConstInfo (listTakeConstInfo k env'.consts)
              planPushCisStrict acc addedChron
  | .quotDecl k cv =>
    match quotPinHitFO k cv with
    | false => none
    | true =>
      match k with
      | .type => planPushCisStrict acc BasisKind.quotK.declsA
      | .ctor => some acc
      | .lift => some acc
      | .ind => some acc
      | .sound => some acc

/-- Fold `planDeclCisFinal` over a declaration list `ds`. -/
def planDeclsFinalLoop (preAnnotated : Bool) (acc : PlanAcc) :
    List (Declaration .anon) → Option PlanAcc
  | [] => some acc
  | d :: rest =>
    match planDeclCisFinal preAnnotated acc d with
    | none => none
    | some acc' => planDeclsFinalLoop preAnnotated acc' rest

/-- Plan chronological new constants for `ds` starting from `(trie₀, env₀)`. -/
def planDeclsFinalFrom (preAnnotated : Bool) (trie₀ : FinalTrie .anon) (env₀ : Env .anon)
    (ds : List (Declaration .anon)) : Option (List (ConstantInfo .anon)) :=
  match planDeclsFinalLoop preAnnotated { trie := trie₀, env := env₀, revPlanned := [] } ds with
  | none => none
  | some acc => some (listReverseConstInfo acc.revPlanned)

/-- Syntactically eliminate `letE` if `hasLetFO e`, matching `finalizeAssumedExpr`'s `.okPre` path (`F42`). -/
def zetaElimIfHasLet (e : Ix.Kernel.Expr .anon) : Ix.Kernel.Expr .anon :=
  match hasLetFO e with
  | false => e
  | true => zetaElimAssumedFuel wExprDepthFuel e

/-- Verify that a `.okPre` type slot matches the kernel-annotated type stored in `postTrie` (`F42`). -/
def checkPreSlotType (postTrie : FinalTrie .anon) (selfKey : Key .anon) (rTyp : RootConvRes) : Bool :=
  match rTyp with
  | .okPre tyPre =>
    match indexedFind? postTrie 0 selfKey with
    | none => keyIsCompilerTrustFO selfKey || keyEqFO selfKey sorryAxName
    | some ci => exprEqFO (constantInfoToConstantValFO ci).type (zetaElimIfHasLet tyPre)
  | .okUnannot _ | .fail => true

/-- Check a definition value pre-slot against the post-check trie. -/
def checkPreSlotDefVal (postTrie : FinalTrie .anon) (selfKey : Key .anon) (rVal : RootConvRes) : Bool :=
  match rVal with
  | .okPre valPre =>
    match indexedFind? postTrie 0 selfKey with
    | none => keyIsCompilerTrustFO selfKey || keyEqFO selfKey sorryAxName
    | some ci =>
      match ci with
      | .defnInfo _ valA _ => exprEqFO valA (zetaElimIfHasLet valPre)
      | .thmInfo _ valA => exprEqFO valA (zetaElimIfHasLet valPre)
      | .axiomInfo _ => true
      | .indInfo _ _ | .ctorInfo _ _ _ | .recInfo _ _ _ _ | .projInfo _ => false
  | .okUnannot _ | .fail => true

def checkPreSlotsMutsDefnLoop (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (postTrie : FinalTrie .anon) (blockAddr : DigestWords) (rctx : RootConvCtx)
    (idx rootOff : Nat) : List WMutConst → Bool
  | [] => true
  | m :: rest =>
    match m with
    | .defn wd =>
      let mAddr := mutMemberProjAddr hashWordsFn blockAddr idx (.defn wd)
      let mKey := keyOfAddr rt mAddr
      let rTyp := convertRootSlotCtx rctx rootOff wd.typ
      let rVal := convertRootSlotCtx rctx (Nat.succ rootOff) wd.value
      match checkPreSlotType postTrie mKey rTyp &&
            checkPreSlotDefVal postTrie mKey rVal with
      | false => false
      | true =>
        checkPreSlotsMutsDefnLoop rt hashWordsFn postTrie blockAddr rctx
          (Nat.succ idx) (Nat.add rootOff 2) rest
    | .indc _ | .recr _ => false

/-- Check the binder pre-slots of the owned constant at `addr`. -/
def checkOwnedPreSlotsAt (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (postTrie : FinalTrie .anon) (addr : DigestWords) : Bool :=
  match constTrieLookup st.consts addr with
  | none => true
  | some lc =>
    let c := lc.c
    match c.binders with
    | [] => true
    | _ :: _ =>
      match c.info with
      | .defn wd =>
        let selfKey := keyOfAddr rt addr
        let conv : ConvCtx :=
          { refsTree := buildIdxDigestTree c.refs
            refKeysTree := buildRefKeysTree rt c.refs
            recurKeysTree := idxKeyInsert .empty 0 selfKey
            univsTree := buildIdxLevelTree (mapWUnivs c.univs)
            blobs := st.blobs }
        let rctx := mkRootConvCtx conv c.binders c.sharing
        let rTyp := convertRootSlotCtx rctx 0 wd.typ
        let rVal := convertRootSlotCtx rctx 1 wd.value
        checkPreSlotType postTrie selfKey rTyp &&
        checkPreSlotDefVal postTrie selfKey rVal
      | .axio a =>
        match a.isUnsafe with
        | true => true
        | false =>
          let selfKey := keyOfAddr rt addr
          match isQuotSoundKey selfKey with
          | true => true
          | false =>
            let conv : ConvCtx :=
              { refsTree := buildIdxDigestTree c.refs
                refKeysTree := buildRefKeysTree rt c.refs
                recurKeysTree := idxKeyInsert .empty 0 selfKey
                univsTree := buildIdxLevelTree (mapWUnivs c.univs)
                blobs := st.blobs }
            let rctx := mkRootConvCtx conv c.binders c.sharing
            checkPreSlotType postTrie selfKey (convertRootSlotCtx rctx 0 a.typ)
      | .muts ms =>
        match mutsHasIndc ms || mutsAllRecr ms with
        | true => true
        | false =>
          let conv : ConvCtx :=
            { refsTree := buildIdxDigestTree c.refs
              refKeysTree := buildRefKeysTree rt c.refs
              recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn addr 0 ms)
              univsTree := buildIdxLevelTree (mapWUnivs c.univs)
              blobs := st.blobs }
          let rctx := mkRootConvCtx conv c.binders c.sharing
          checkPreSlotsMutsDefnLoop rt hashWordsFn postTrie addr rctx 0 0 ms
      | .quot _ | .recr _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => true

def anyOwnedHasBinders (st : LoadedEnv) : List DigestWords → Bool
  | [] => false
  | addr :: rest =>
    match addrSetContains st.assumedSet addr with
    | true => anyOwnedHasBinders st rest
    | false =>
      match constTrieLookup st.consts addr with
      | none => anyOwnedHasBinders st rest
      | some lc =>
        match lc.c.binders with
        | [] => anyOwnedHasBinders st rest
        | _ :: _ => true

def verifyPreSlotsSelfContained (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (trie : FinalTrie .anon) : List DigestWords → Bool
  | [] => true
  | addr :: rest =>
    match addrSetContains st.assumedSet addr with
    | true => verifyPreSlotsSelfContained rt hashWordsFn st trie rest
    | false =>
      match checkOwnedPreSlotsAt rt hashWordsFn st trie addr with
      | false => false
      | true => verifyPreSlotsSelfContained rt hashWordsFn st trie rest

/-- Build the self-contained declaration list and evidences from a loaded environment. -/
def buildDeclsFromLoaded (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) : Option (List (Declaration .anon) × Evidences .anon × Bool) :=
  let rec buildList (emittedBlocks : AddrNatTrie) (revDs : List (Declaration .anon))
      (preOk : Bool) : List DigestWords → Option (List (Declaration .anon) × Bool)
    | [] => some (listReverseDecl revDs, preOk)
    | addr :: rest =>
      match addrSetContains st.assumedSet addr with
      | true => buildList emittedBlocks revDs preOk rest
      | false =>
        match constTrieLookup st.consts addr with
        | none => none
        | some lc =>
          match lc.c.info with
          | .defn _ | .axio _ | .quot _ =>
            match wSingletonToDeclPre rt addr lc.c (hintOfTag lc.hintTag) st.blobs with
            | none => none
            | some res => buildList emittedBlocks (res.1 :: revDs) (preOk && res.2) rest
          | .recr r =>
            match majorIndInfo rt hashWordsFn st lc.c r with
            | some m0 =>
              if Nat.beq m0.indPos 0 && !m0.ownerHasInlineRec &&
                 recsListContainsAddr addr (recsTrieLookup st.recsByMajor m0.firstIndAddr) then
                buildList emittedBlocks revDs preOk rest
              else none
            | none => none
          | .cPrj _ _ _ | .rPrj _ _ | .iPrj _ _ | .dPrj _ _ =>
            buildList emittedBlocks revDs preOk rest
          | .muts ms =>
            match addrSetContains emittedBlocks addr with
            | true => buildList emittedBlocks revDs preOk rest
            | false =>
              let emitted' := addrSetInsert emittedBlocks addr
              match mutsHasIndc ms with
              | true =>
                if !wMutConstsNoDefn ms then none else
                let dOpt : Option (Declaration .anon) :=
                  match convertMutsIndBlock rt hashWordsFn st none addr lc.c ms with
                  | some d => some d
                  | none =>
                    match planDeclsFinalLoop false
                            { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] }
                            (listReverseDecl revDs) with
                    | none => none
                    | some acc => convertMutsIndBlock rt hashWordsFn st (some acc.trie) addr lc.c ms
                match dOpt with
                | none => none
                | some d => buildList emitted' (d :: revDs) preOk rest
              | false =>
                match mutsAllRecr ms with
                | true =>
                  if allMutsRecsMajorNoAsm rt hashWordsFn st addr lc.c ms then
                    buildList emitted' revDs preOk rest
                  else none
                | false =>
                  match convertMutsDefnBlock rt hashWordsFn st addr lc.c ms with
                  | none => none
                  | some res =>
                    buildList emitted' (listRevPrependDecl res.1 revDs) (preOk && res.2) rest
  match buildList .empty [] true st.order with
  | none => none
  | some (ds, preOk) =>
    let evRes := resolveEvEntries rt hashWordsFn st rt.evidence
    let effPre := effPreForDecls preOk evRes.2 ds
    match !effPre && anyOwnedHasBinders st st.order with
    | false => some (ds, evRes.1, effPre)
    | true =>
      match planDeclsFinalLoop false
              { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } ds with
      | none => none
      | some acc =>
        match verifyPreSlotsSelfContained rt hashWordsFn st acc.trie st.order with
        | true => some (ds, evRes.1, effPre)
        | false => none

/-- **Phase 2 of unified interleaved checking (shard-immutable `FinalEnv` executor)**:
executes pre-planned `.assumed` (`advanceAssumedListFinal`) and `.owned`
(`checkDeclsTrieFinalLoop`) steps against ONE shard-wide immutable `FinalEnv` pointer
(zero `limit` column inside `CoreFinal`, full cross-declaration trace memoization). -/
def execInterleavedFinalLoop (ev : Evidences .anon) :
    FinalEnv .anon × Nat × Env .anon → List InterleavedStep →
    Option (FinalEnv .anon × Nat × Env .anon)
  | acc, [] => some acc
  | acc, step :: rest =>
    match step with
    | .assumed cis =>
      match advanceAssumedListFinal acc cis with
      | none => none
      | some acc' => execInterleavedFinalLoop ev acc' rest
    | .owned ds effPre =>
      match checkDeclsTrieFinalLoop claimKernelFuel effPre ev acc ds with
      | .error _ => none
      | .ok acc' => execInterleavedFinalLoop ev acc' rest

/-- True iff `final` contains any of the 10 equation-specified `Int` native ops. -/
def finalHasIntPrimOps (final : FinalTrie .anon) : Bool :=
  (final.find? intNegName).isSome ||
  (final.find? intAddName).isSome ||
  (final.find? intSubName).isSome ||
  (final.find? intMulName).isSome ||
  (final.find? intNatAbsName).isSome ||
  (final.find? intEdivName).isSome ||
  (final.find? intEmodName).isSome ||
  (final.find? intPowName).isSome ||
  (final.find? intBmodName).isSome ||
  (final.find? intBdivName).isSome

/-- True iff `final` contains either of the 2 equation-specified `BitVec` native ops. -/
def finalHasBitVecPrimOps (final : FinalTrie .anon) : Bool :=
  (final.find? bitVecToNatName).isSome ||
  (final.find? bitVecUltName).isSome

/-- True iff `final` contains any of the 6 equation-specified `String`/`Char` native ops. -/
def finalHasStrPrimOps (final : FinalTrie .anon) : Bool :=
  (final.find? stringDecEqName).isSome ||
  (final.find? stringToByteArrayName).isSome ||
  (final.find? stringAppendName).isSome ||
  (final.find? charUtf8SizeName).isSome ||
  (final.find? stringUtf8ByteSizeName).isSome ||
  (final.find? stringBackName).isSome

/-- Disable the equation-specified primitive family of `k` (if any) in `p`. -/
def primDisableByKey (p : PrimEnable) : Key .anon → PrimEnable
  | .role r =>
    let idx := r.toIdx
    if p.int && (Nat.beq idx 75 || Nat.beq idx 76 || Nat.beq idx 77 || Nat.beq idx 78 ||
        Nat.beq idx 79 || Nat.beq idx 80 || Nat.beq idx 81 || Nat.beq idx 82 ||
        Nat.beq idx 98 || Nat.beq idx 99) then { p with int := false }
    else if p.bitVec && (Nat.beq idx 85 || Nat.beq idx 86) then { p with bitVec := false }
    else if p.str && (Nat.beq idx 87 || Nat.beq idx 90 || Nat.beq idx 92 ||
        Nat.beq idx 100 || Nat.beq idx 101 || Nat.beq idx 102) then { p with str := false }
    else p
  | .id _ => p
  | .aux _ _ => p

/-- Disable any equation-specified primitive family touched by constants in `cis`. -/
def primDisableByConstList (p : PrimEnable) : List (ConstantInfo .anon) → PrimEnable
  | [] => p
  | ci :: rest => primDisableByConstList (primDisableByKey p ci.name) rest

/-- Disable any equation-specified primitive family touched by an owned declaration `d`. -/
def primDisableByDecl (p : PrimEnable) : Declaration .anon → PrimEnable
  | .axiomDecl cv => primDisableByKey p cv.name
  | .defnDecl cv _ _ => primDisableByKey p cv.name
  | .thmDecl cv _ => primDisableByKey p cv.name
  | .opaqueDecl cv _ => primDisableByKey p cv.name
  | .basisDecl _ => p
  | .indDecl block _ => primDisableByConstList p block
  | .quotDecl _ cv => primDisableByKey p cv.name

/-- Fold `primDisableByDecl` across an owned declaration list. -/
def primDisableByDecls (p : PrimEnable) : List (Declaration .anon) → PrimEnable
  | [] => p
  | d :: rest => primDisableByDecls (primDisableByDecl p d) rest

/-- Fold `primDisableByDecls` across `.owned` steps of an interleaved plan. -/
def primDisableBySteps (p : PrimEnable) : List InterleavedStep → PrimEnable
  | [] => p
  | step :: rest =>
    match step with
    | .assumed _ => primDisableBySteps p rest
    | .owned ds _ => primDisableBySteps (primDisableByDecls p ds) rest

/-- Compute the non-circular per-shard `PrimEnable` configuration for a planned interleaved
shard under assumed-binding validators (`4`/`11`, where a verified `Binding` claim certifies
assumed role operations including `Nat` ops `41..55`): enable each non-`Nat` primitive family
present in `final` unless an owned declaration in `steps` defines an equation-specified
operation of that family (`strOfList` needs no equation contract and is enabled whenever
`String.ofList` is present in `final`), and set `natAssumed := true` so `advanceAssumedListFinal`
preserves native `Nat`-op reduction (`Finding 55` disables `natOps` only on validators `3`/`10`,
which force `PrimEnable.none` with `natAssumed = false`). -/
def primEnableForPlan (final : FinalTrie .anon) (steps : List InterleavedStep) : PrimEnable :=
  let init : PrimEnable :=
    { int := finalHasIntPrimOps final
      bitVec := finalHasBitVecPrimOps final
      str := finalHasStrPrimOps final
      strOfList := (final.find? stringOfListName).isSome
      natOps := true
      natAssumed := true }
  if init.int || init.bitVec || init.str then primDisableBySteps init steps else init

/-- True iff `validator` assumes the role table (validators `4` and `11`, discharged
by a `Binding` claim during aggregation), permitting native `Int`/`BitVec`/`String`
reduction on assumed ops (`V1`/`R2-1`). Validators `3` and `10` force `PrimEnable.none`. -/
def validatorAllowsNativePrims (validator : Nat) : Bool :=
  Nat.beq validator 4 || Nat.beq validator 11

/-- Reject forged large-eliminating assumed recursors targeting a ≥2-ctor inductive
whose result sort can instantiate to `Prop` (`!s.isNeverZero`, `P1-2` / Gate G5). -/
def assumedRecLargeOk (trie : FinalTrie .anon) (indKey : Key .anon) (numCtors : Nat) (large : Bool) : Bool :=
  match large with
  | false => true
  | true =>
    match indexedFind? trie 0 indKey with
    | some (.indInfo cvT _) =>
      match piResultFO cvT.type with
      | .sort s => !( !s.isNeverZero && Nat.ble 2 numCtors )
      | _ => true
    | _ => true

/-- Constant infos installed for an assumed standalone recursor (uniform `tgtStoredRules` match). -/
def buildAssumedStandaloneRecCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (addr : DigestWords) (recC : WConstant) (r : WRec)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) :=
  let rKey := keyOfAddr rt addr
  match basisKindOfRoleKey? rKey with
  | some bk =>
    if verifyBasisStandaloneRecPin rt bk addr recC r && (indexedFind? trie 0 rKey).isSome then
      some []
    else none
  | none =>
  match indexedFind? trie 0 rKey with
  | some _ => some []
  | none =>
    if keyListContainsFO reservedBasisNames rKey || r.isUnsafe || (r.k && r.rules.isEmpty) then none else
    match majorIndInfo rt hashWordsFn st recC r with
    | none => none
    | some mInfo =>
      let indLvls := mInfo.indLvls
      if !(Nat.beq r.lvls indLvls || Nat.beq r.lvls (Nat.succ indLvls)) then none else
      let large := Nat.beq r.lvls (Nat.succ indLvls)
      if !assumedRecLargeOk trie mInfo.tKey mInfo.ctorKeys.length large then none else
      let conv : ConvCtx :=
        { refsTree := buildIdxDigestTree recC.refs
          refKeysTree := buildRefKeysTree rt recC.refs
          recurKeysTree := idxKeyInsert .empty 0 rKey
          univsTree := buildIdxLevelTree (mapWUnivsRec large indLvls recC.univs)
          blobs := st.blobs }
      let rctx := mkRootConvCtx conv [] recC.sharing
      let rTyp := convertRootSlotCtx rctx 0 r.typ
      match finalizeAssumedExpr trie rTyp natOps with
      | none => none
      | some kty =>
        let majorIdx := r.params + r.motives + r.minors + r.indices
        let rulePrefix := r.params + r.motives + r.minors
        let cvR : ConstantVal .anon := ⟨rKey, recLevelParams indLvls r.lvls, kty⟩
        let trieRule := trie.overlay (.recInfo cvR majorIdx rulePrefix [])
        match buildAssumedRecRules trie trieRule rctx rKey kty majorIdx rulePrefix
                true 1 mInfo.ctorKeys r.rules natOps with
        | none => none
        | some kRules => some [.recInfo cvR majorIdx rulePrefix kRules]

def findFirstMutsRecInfo (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (recC : WConstant) : List WMutConst → Option MajorIndInfo
  | [] => none
  | .recr r :: rest =>
    match majorIndInfo rt hashWordsFn st recC r with
    | some m => some m
    | none => findFirstMutsRecInfo rt hashWordsFn st recC rest
  | _ :: rest => findFirstMutsRecInfo rt hashWordsFn st recC rest

/-- Constant infos installed for an assumed `.muts [.recr, ...]` recursor family
(uniform `tgtStoredRules` match across single, mutual, and nested auxiliary recursors). -/
def buildAssumedMutsRecsCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (blockAddr : DigestWords) (recC : WConstant) (rms : List WMutConst)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) :=
  match findFirstMutsRecInfo rt hashWordsFn st recC rms with
  | none => none
  | some firstInfo =>
    let indLvls := firstInfo.indLvls
    let ownerBlock := firstInfo.blockAddr
    let refsTree := buildIdxDigestTree recC.refs
    let refKeysTree := buildRefKeysTree rt recC.refs
    let recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn blockAddr 0 rms)
    let rec prepAll (j rootOff : Nat) (trieRule : FinalTrie .anon) :
        List WMutConst → Option (FinalTrie .anon × List PreparedAssumedRec)
      | [] => some (trieRule, [])
      | .recr r :: rest =>
        let rAddr := mutMemberProjAddr hashWordsFn blockAddr j (.recr r)
        let rKey := keyOfAddr rt rAddr
        let nextOff := Nat.add rootOff (Nat.succ r.rules.length)
        match indexedFind? trie 0 rKey with
        | some _ =>
          match basisKindOfRoleKey? rKey with
          | some bk =>
            match rms with
            | [.recr _] =>
              if verifyBasisRecPin rt hashWordsFn bk blockAddr recC r then
                prepAll (Nat.succ j) nextOff trieRule rest
              else none
            | _ => none
          | none => prepAll (Nat.succ j) nextOff trieRule rest
        | none =>
          if keyListContainsFO reservedBasisNames rKey || r.isUnsafe ||
             (r.k && r.rules.isEmpty) || !Nat.beq r.motives rms.length then none else
          match majorIndInfo rt hashWordsFn st recC r with
          | none => none
          | some mInfo =>
            if !(Nat.beq r.lvls indLvls || Nat.beq r.lvls (Nat.succ indLvls)) then none else
            let large := Nat.beq r.lvls (Nat.succ indLvls)
            if !assumedRecLargeOk trie mInfo.tKey mInfo.ctorKeys.length large then none else
            let isMember := digestWordsEq mInfo.blockAddr ownerBlock
            let conv : ConvCtx :=
              { refsTree, refKeysTree, recurKeysTree
                univsTree := buildIdxLevelTree (mapWUnivsRec large indLvls recC.univs)
                blobs := st.blobs }
            let rctx := mkRootConvCtx conv [] recC.sharing
            let rTyp := convertRootSlotCtx rctx rootOff r.typ
            match finalizeAssumedExpr trie rTyp natOps with
            | none => none
            | some kty =>
              let majorIdx := r.params + r.motives + r.minors + r.indices
              let rulePrefix := r.params + r.motives + r.minors
              let cvR : ConstantVal .anon := ⟨rKey, recLevelParams indLvls r.lvls, kty⟩
              let trieRule' := trieRule.overlay (.recInfo cvR majorIdx rulePrefix [])
              let item : PreparedAssumedRec :=
                { rKey, cvR, r, majorIdx, rulePrefix, large, isMember, rootOff,
                  ctorKeys := mInfo.ctorKeys }
              match prepAll (Nat.succ j) nextOff trieRule' rest with
              | some (tFinal, items) => some (tFinal, item :: items)
              | none => none
      | _ :: _ => none
    match prepAll 0 0 trie rms with
    | none => none
    | some (trieRule, preps) =>
      let rec finishAll (tCur : FinalTrie .anon) (revAcc : List (ConstantInfo .anon)) :
          List PreparedAssumedRec → Option (List (ConstantInfo .anon))
        | [] => some (listReverseConstInfo revAcc)
        | p :: rest =>
          let conv : ConvCtx :=
            { refsTree, refKeysTree, recurKeysTree
              univsTree := buildIdxLevelTree (mapWUnivsRec p.large indLvls recC.univs)
              blobs := st.blobs }
          let rctx := mkRootConvCtx conv [] recC.sharing
          match buildAssumedRecRules tCur trieRule rctx p.rKey p.cvR.type p.majorIdx p.rulePrefix
                  p.isMember (Nat.succ p.rootOff) p.ctorKeys p.r.rules natOps with
          | none => none
          | some kRules =>
            let ci : ConstantInfo .anon := .recInfo p.cvR p.majorIdx p.rulePrefix kRules
            finishAll (tCur.overlay ci) (ci :: revAcc) rest
      finishAll trie [] preps

def convertAssumedCtors (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (indIdx indLvls indParams : Nat) (trieTmp : FinalTrie .anon)
    (rctx : RootConvCtx) (rootOff : Nat)
    (ctors : List WCtor) (natOps : Bool := true) (pos : Nat := 0) :
    Option (List (ConstantVal .anon × Nat × Nat)) :=
  match ctors with
  | [] => some []
  | ct :: rest =>
    match !ct.isUnsafe && Nat.beq ct.cidx pos && Nat.beq ct.lvls indLvls && Nat.beq ct.params indParams with
    | false => none
    | true =>
      let cAddr := mutCtorProjAddr hashWordsFn blockAddr indIdx ct.cidx
      let cKey := keyOfAddr rt cAddr
      let rTy := convertRootSlotCtx rctx rootOff ct.typ
      match finalizeAssumedExpr trieTmp rTy natOps with
      | none => none
      | some kty =>
        match convertAssumedCtors rt hashWordsFn blockAddr indIdx indLvls indParams trieTmp rctx
                (Nat.succ rootOff) rest natOps (Nat.succ pos) with
        | some restCs => some ((⟨cKey, levelParamsRange ct.lvls, kty⟩, ct.params, ct.fields) :: restCs)
        | none => none

def buildIndcRecurKeysTree (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (idx : Nat) (acc : IdxKeyTree) : List WMutConst → IdxKeyTree
  | [] => acc
  | m :: rest =>
    let acc' := match m with
      | .indc ind =>
        idxKeyInsert acc idx (keyOfAddr rt (mutMemberProjAddr hashWordsFn blockAddr idx (.indc ind)))
      | .defn _ | .recr _ => acc
    buildIndcRecurKeysTree rt hashWordsFn blockAddr (Nat.succ idx) acc' rest

def assumedCtorNamesOf (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (indIdx : Nat) : List WCtor → List (Key .anon)
  | [] => []
  | ct :: rest =>
    keyOfAddr rt (mutCtorProjAddr hashWordsFn blockAddr indIdx ct.cidx) ::
      assumedCtorNamesOf rt hashWordsFn blockAddr indIdx rest

def preparedIndNames : List PreparedAssumedInd → List (Key .anon)
  | [] => []
  | p :: rest => p.iKey :: preparedIndNames rest

def assumedRawCtorMentionsAny (memberNames : List (Key .anon)) (rctx : RootConvCtx)
    (rootOff : Nat) : List WCtor → Option Bool
  | [] => some false
  | ct :: rest =>
    match (convertRootSlotCtx rctx rootOff ct.typ).toExpr? with
    | none => none
    | some kty =>
      match piDomsMentionAnyFO memberNames kty with
      | true => some true
      | false => assumedRawCtorMentionsAny memberNames rctx (Nat.succ rootOff) rest

def assumedBlockRawRec (memberNames : List (Key .anon)) (rctx : RootConvCtx) :
    List PreparedAssumedInd → Option Bool
  | [] => some false
  | p :: rest =>
    match assumedRawCtorMentionsAny memberNames rctx p.ctorsRootOff p.ind.ctors with
    | none => none
    | some true => some true
    | some false => assumedBlockRawRec memberNames rctx rest

def assumedCapsAt (memberNames : List (Key .anon)) (k : Nat) (resSort : Ix.Kernel.Level)
    (isProp isRec : Bool) (p : PreparedAssumedInd) : IndCaps .anon :=
  match p.ind.ctors, p.ctorNames with
  | [ct], [cName] =>
    { eta := Nat.beq p.ind.indices 0 && !isProp && !isRec
      etaCtor := some cName
      etaParams := p.ind.params
      etaFields := ct.fields
      unitlike := Nat.beq p.ind.indices 0 && Nat.beq ct.fields 0 && !isRec
      unitParams := p.ind.params
      ruleK := Nat.beq k 1 && Nat.beq ct.fields 0 && isProp
      sortZ := Level.zeronessOf resSort
      all := memberNames
      nparams := p.ind.params
      ctors := [cName] }
  | _, cNames =>
    { all := memberNames
      nparams := p.ind.params
      ctors := cNames }

/-- Uniform assumed inductive block installer matching `IxCK.checkBlockFast` bit-for-bit across
ALL single, mutual, and nested inductive blocks:
- normalizes every member's type former telescope (`normAssumedIndType`);
- computes official raw syntactic `isRec` (`assumedBlockRawRec`, matching `blockRawRecFO`);
- installs `blockCapsAt`-identical `IndCaps` (including `all`, `nparams`, `ctors`, `eta`,
  `unitlike`, `ruleK`, `sortZ`) on every member so downstream owned nested blocks can inspect
  assumed containers;
- installs annotated declared constructors (NO `normCtorVal` mutation) in block order;
- installs `ProjTable` on every 0-index 1-constructor member (matching `checkBlockTablesFast`). -/
def buildAssumedMutsIndCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) :=
  if !wMutConstsNoDefn ms then none else
  if mutsHasRecr ms then none else
  match findFirstIndc 0 ms with
  | none => none
  | some (firstPos, firstInd) =>
    let firstKey := keyOfAddr rt (mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd))
    match basisKindOfKey? firstKey with
    | some bKind =>
      match isCanonicalBasisMutsBlock rt hashWordsFn bKind blockAddr c ms with
      | true => some bKind.declsA
      | false => none
    | none =>
      let conv : ConvCtx :=
        { refsTree := buildIdxDigestTree c.refs
          refKeysTree := buildRefKeysTree rt c.refs
          recurKeysTree := buildIndcRecurKeysTree rt hashWordsFn blockAddr 0 .empty ms
          univsTree := buildIdxLevelTree (mapWUnivs c.univs)
          blobs := st.blobs }
      let rctx : RootConvCtx := match c.sharing with
        | [] => mkRootConvCtx conv [] []
        | _ :: _ =>
          let rawTree := buildRawWExprTree c.sharing
          let usedS := collectWIndMutsOnlyShareIdxs rawTree .empty ms
          mkRootConvCtxFiltered usedS conv [] c.sharing
      let rec prepInds (idx rootOff : Nat) :
          List WMutConst → Option (List PreparedAssumedInd)
        | [] => some []
        | m :: rest =>
          let nextOff := Nat.add rootOff (mutConstRootCount m)
          match m with
          | .indc ind =>
            if ind.isUnsafe then none else
            let iAddr := mutMemberProjAddr hashWordsFn blockAddr idx (.indc ind)
            let iKey := keyOfAddr rt iAddr
            let rTy := convertRootSlotCtx rctx rootOff ind.typ
            match finalizeAssumedExpr trie rTy natOps with
            | none => none
            | some kty =>
              let cvT0 : ConstantVal .anon := ⟨iKey, levelParamsRange ind.lvls, kty⟩
              match normAssumedIndType trie cvT0 (Nat.add ind.params ind.indices) natOps with
              | none => none
              | some (cvTa, resSort) =>
                let cNames := assumedCtorNamesOf rt hashWordsFn blockAddr idx ind.ctors
                let item : PreparedAssumedInd :=
                  { idx, ind, iKey, cvT := cvTa, ctorsRootOff := Nat.succ rootOff,
                    resSort, ctorNames := cNames }
                match prepInds (Nat.succ idx) nextOff rest with
                | some items => some (item :: items)
                | none => none
          | .defn _ | .recr _ => prepInds (Nat.succ idx) nextOff rest
      match prepInds 0 0 ms with
      | none => none
      | some indPreps =>
        match indPreps with
        | [] => none
        | p0 :: _ =>
          let memberNames := preparedIndNames indPreps
          let k := indPreps.length
          let resSort0 := p0.resSort
          let isProp := match levelIsEquivFO resSort0 .zero with | some true => true | _ => false
          match assumedBlockRawRec memberNames rctx indPreps with
          | none => none
          | some isRec =>
            let rec pushInds (tCur : FinalTrie .anon) (revAcc : List (ConstantInfo .anon)) :
                List PreparedAssumedInd → FinalTrie .anon × List (ConstantInfo .anon)
              | [] => (tCur, revAcc)
              | p :: rest =>
                let caps := assumedCapsAt memberNames k resSort0 isProp isRec p
                let indCi : ConstantInfo .anon := .indInfo p.cvT caps
                pushInds (tCur.overlay indCi) (indCi :: revAcc) rest
            let (trie₁, revInds) := pushInds trie [] indPreps
            let rec buildCtors (tCur : FinalTrie .anon) (revAcc : List (ConstantInfo .anon)) :
                List PreparedAssumedInd →
                Option (FinalTrie .anon × List (ConstantInfo .anon) × List (PreparedAssumedInd × List (ConstantVal .anon × Nat × Nat)))
              | [] => some (tCur, revAcc, [])
              | p :: rest =>
                match convertAssumedCtors rt hashWordsFn blockAddr p.idx p.ind.lvls p.ind.params trie₁ rctx
                        p.ctorsRootOff p.ind.ctors natOps with
                | none => none
                | some ctorList =>
                  let (tNext, revNext) := pushAssumedCtorsLocal tCur revAcc ctorList
                  match buildCtors tNext revNext rest with
                  | none => none
                  | some (tFinal, revFinal, pairs) =>
                    some (tFinal, revFinal, (p, ctorList) :: pairs)
            match buildCtors trie₁ revInds indPreps with
            | none => none
            | some (trie₂, revWithCtors, memberCtorPairs) =>
              let rec buildTables (tCur : FinalTrie .anon) (revAcc : List (ConstantInfo .anon)) :
                  List (PreparedAssumedInd × List (ConstantVal .anon × Nat × Nat)) →
                  Option (List (ConstantInfo .anon))
                | [] => some (listReverseConstInfo revAcc)
                | (p, ctorList) :: rest =>
                  match ctorList with
                  | [(cvCa, _, nF)] =>
                    match Nat.beq p.ind.indices 0 with
                    | false => buildTables tCur revAcc rest
                    | true =>
                      match structProjBodiesFO p.iKey p.ind.params nF cvCa.type with
                      | none => buildTables tCur revAcc rest
                      | some bodies =>
                        let guardsOpt : Option (List Ix.Kernel.Level) :=
                          match Nat.beq resSort0.evalOne 0 with
                          | false => some (listReplicateLevel nF .zero)
                          | true =>
                            match inferStructFieldSortsAssumed trie₁ cvCa.type p.ind.params nF natOps with
                            | some sorts => some (structProjGuardsFO cvCa.type p.ind.params nF sorts)
                            | none => none
                        match guardsOpt with
                        | none => none
                        | some guards =>
                          let tbl : ProjTable .anon :=
                            ⟨p.iKey, p.cvT.levelParams, p.ind.params, cvCa.name, nF,
                             resSort0, bodies, guards, 1⟩
                          let pCi : ConstantInfo .anon := .projInfo tbl
                          buildTables (tCur.overlay pCi) (pCi :: revAcc) rest
                  | _ => buildTables tCur revAcc rest
              buildTables trie₂ revWithCtors memberCtorPairs

def buildAssumedInlineRecCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (addr : DigestWords) (idx : Nat) (blockAddr : DigestWords)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) :=
  match constTrieLookup st.consts blockAddr with
  | none => none
  | some blkLC =>
    match wConstIsUnsafe blkLC.c with
    | true => none
    | false =>
      match blkLC.c.info with
      | .muts ms =>
        if !wMutConstsNoDefn ms then none else
        if mutsHasRecr ms && mutsHasIndc ms then none else
        match mutsHasIndc ms with
        | false => some []
        | true =>
          let rKey := keyOfAddr rt addr
          match indexedFind? trie 0 rKey with
          | some _ => some []
          | none =>
            if keyListContainsFO reservedBasisNames rKey then none else
            match nthMutConst? idx ms with
            | some (.recr r) =>
              if r.isUnsafe || (r.k && r.rules.isEmpty) then none else
              match findFirstIndc 0 ms with
              | none => none
              | some (firstPos, firstInd) =>
                let indLvls := firstInd.lvls
                if !(Nat.beq r.lvls indLvls || Nat.beq r.lvls (Nat.succ indLvls)) then none else
                let large := Nat.beq r.lvls (Nat.succ indLvls)
                let firstIndKey := keyOfAddr rt (mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd))
                if !assumedRecLargeOk trie firstIndKey firstInd.ctors.length large then none else
                let cKeys := wCtorKeys rt hashWordsFn blockAddr firstPos firstInd.ctors
                let conv : ConvCtx :=
                  { refsTree := buildIdxDigestTree blkLC.c.refs
                    refKeysTree := buildRefKeysTree rt blkLC.c.refs
                    recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn blockAddr 0 ms)
                    univsTree := buildIdxLevelTree (mapWUnivsRec large indLvls blkLC.c.univs)
                    blobs := st.blobs }
                let rctx := mkRootConvCtx conv [] blkLC.c.sharing
                let rootOff := mutMemberRootOff idx ms
                let rTyp := convertRootSlotCtx rctx rootOff r.typ
                match finalizeAssumedExpr trie rTyp natOps with
                | none => none
                | some kty =>
                  let majorIdx := r.params + r.motives + r.minors + r.indices
                  let rulePrefix := r.params + r.motives + r.minors
                  let cvR : ConstantVal .anon := ⟨rKey, recLevelParams indLvls r.lvls, kty⟩
                  let trieRule := trie.overlay (.recInfo cvR majorIdx rulePrefix [])
                  match buildAssumedRecRules trie trieRule rctx rKey kty majorIdx rulePrefix
                          true (Nat.succ rootOff) cKeys r.rules natOps with
                  | none => none
                  | some kRules => some [.recInfo cvR majorIdx rulePrefix kRules]
            | some (.indc _) | some (.defn _) | none => none
      | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. =>
        some []

def buildRecurKeysForIdxs (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (selfIdx : Nat) (ms : List WMutConst)
    (acc : IdxKeyTree) : List Nat → Option IdxKeyTree
  | [] => some acc
  | j :: rest =>
    match Nat.beq j selfIdx with
    | true => buildRecurKeysForIdxs rt hashWordsFn blockAddr selfIdx ms acc rest
    | false =>
      match nthMutConst? j ms with
      | none => none
      | some m =>
        let mKey := keyOfAddr rt (mutMemberProjAddr hashWordsFn blockAddr j m)
        buildRecurKeysForIdxs rt hashWordsFn blockAddr selfIdx ms (idxKeyInsert acc j mKey) rest

def buildAssumedOneMutsDefnCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (addr : DigestWords) (lc : LoadedConst) (idx : Nat) (blockAddr : DigestWords)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) :=
  let selfKey := keyOfAddr rt addr
  if (basisKindOfRoleAddr? rt addr).isSome || keyListContainsFO reservedBasisNames selfKey then none else
  match indexedFind? trie 0 selfKey with
  | some _ => some []
  | none =>
    match constTrieLookup st.consts blockAddr with
    | none => none
    | some blkLC =>
      match wConstIsUnsafe blkLC.c with
      | true => none
      | false =>
        match blkLC.c.info with
        | .muts ms =>
          if mutsHasIndc ms || !wMutConstsAllDefn ms then none else
          match nthMutConst? idx ms with
          | some (.defn d) =>
            let rawTree := buildRawWExprTree blkLC.c.sharing
            let sr0 : ShareAndRecur := { visitedShare := .empty, recurIdxs := [], recurSet := .empty }
            let sr1 := collectUsedShareAndRecurFuel rawTree wExprDepthFuel sr0 d.typ
            let sr := match d.kind with
              | .defn => collectUsedShareAndRecurFuel rawTree wExprDepthFuel sr1 d.value
              | .thm | .opaq => sr1
            match buildRecurKeysForIdxs rt hashWordsFn blockAddr idx ms
                    (idxKeyInsert .empty idx selfKey) sr.recurIdxs with
            | none => none
            | some recurKeysTree =>
              let conv : ConvCtx :=
                { refsTree := buildIdxDigestTree blkLC.c.refs
                  refKeysTree := buildRefKeysTree rt blkLC.c.refs
                  recurKeysTree
                  univsTree := buildIdxLevelTree (mapWUnivs blkLC.c.univs)
                  blobs := st.blobs }
              let rctx := mkRootConvCtxFiltered sr.visitedShare conv blkLC.c.binders blkLC.c.sharing
              let rootOff := mutMemberRootOff idx ms
              let rTyp := convertRootSlotCtx rctx rootOff d.typ
              match finalizeAssumedExpr trie rTyp natOps with
              | none => none
              | some tyA =>
                let cv : ConstantVal .anon := ⟨selfKey, levelParamsRange d.lvls, tyA⟩
                match d.kind with
                | .thm => some [.thmInfo cv (.sort .zero)]
                | .opaq => some [.axiomInfo cv]
                | .defn =>
                  let rVal := convertRootSlotCtx rctx (Nat.succ rootOff) d.value
                  match finalizeAssumedExpr trie rVal natOps with
                  | none => none
                  | some valA => some [.defnInfo cv valA (hintOfTag lc.hintTag)]
          | some (.indc _) | some (.recr _) | none => none
        | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => none

def buildAssumedMutsDefnCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst)
    (trie : FinalTrie .anon) (natOps : Bool := true) (natAssumed : Bool := false) :
    Option (List (ConstantInfo .anon)) :=
  let conv : ConvCtx :=
    { refsTree := buildIdxDigestTree c.refs
      refKeysTree := buildRefKeysTree rt c.refs
      recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn blockAddr 0 ms)
      univsTree := buildIdxLevelTree (mapWUnivs c.univs)
      blobs := st.blobs }
  let rctx := mkRootConvCtx conv c.binders c.sharing
  let rec go (idx rootOff : Nat) (tCur : FinalTrie .anon) (curNatOps : Bool)
      (revAcc : List (ConstantInfo .anon)) :
      List WMutConst → Option (List (ConstantInfo .anon))
    | [] => some (listReverseConstInfo revAcc)
    | .defn d :: rest =>
      let mAddr := mutMemberProjAddr hashWordsFn blockAddr idx (.defn d)
      let mKey := keyOfAddr rt mAddr
      let nextOff := Nat.add rootOff 2
      if keyListContainsFO reservedBasisNames mKey then none else
      match indexedFind? tCur 0 mKey with
      | some _ => go (Nat.succ idx) nextOff tCur curNatOps revAcc rest
      | none =>
        let rTyp := convertRootSlotCtx rctx rootOff d.typ
        match finalizeAssumedExpr tCur rTyp curNatOps with
        | none => none
        | some tyA =>
          let cv : ConstantVal .anon := ⟨mKey, levelParamsRange d.lvls, tyA⟩
          match d.kind with
          | .thm =>
            let ci : ConstantInfo .anon := .thmInfo cv (.sort .zero)
            let nextNatOps := match !natAssumed && listHasNatOpRoleFO [ci] with
              | true => false
              | false => curNatOps
            go (Nat.succ idx) nextOff (tCur.overlay ci) nextNatOps (ci :: revAcc) rest
          | .opaq =>
            let ci : ConstantInfo .anon := .axiomInfo cv
            let nextNatOps := match !natAssumed && listHasNatOpRoleFO [ci] with
              | true => false
              | false => curNatOps
            go (Nat.succ idx) nextOff (tCur.overlay ci) nextNatOps (ci :: revAcc) rest
          | .defn =>
            let hint := match constTrieLookup st.consts mAddr with
              | some lc => hintOfTag lc.hintTag
              | none => .regular 1
            let rVal := convertRootSlotCtx rctx (Nat.succ rootOff) d.value
            match finalizeAssumedExpr tCur rVal curNatOps with
            | none => none
            | some valA =>
              let ci : ConstantInfo .anon := .defnInfo cv valA hint
              let nextNatOps := match !natAssumed && listHasNatOpRoleFO [ci] with
                | true => false
                | false => curNatOps
              go (Nat.succ idx) nextOff (tCur.overlay ci) nextNatOps (ci :: revAcc) rest
    | _ :: _ => none
  go 0 0 trie natOps [] ms

def buildAssumedSingletonCis (rt : WRoleTable) (_hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (addr : DigestWords) (lc : LoadedConst)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) :=
  let c := lc.c
  let selfKey := keyOfAddr rt addr
  match c.info with
  | .quot q =>
    match verifyAssumedQuotPin rt addr c q && optIsEqAFO (indexedFind? trie 0 eqName) with
    | true => some BasisKind.quotK.declsA
    | false => none
  | .axio a =>
    match isQuotSoundKey selfKey with
    | true =>
      match verifyAssumedQuotSoundPin rt addr c a && optIsEqAFO (indexedFind? trie 0 eqName) with
      | true => some BasisKind.quotK.declsA
      | false => none
    | false =>
      if keyListContainsFO reservedBasisNames selfKey then none else
      match indexedFind? trie 0 selfKey with
      | some _ => some []
      | none =>
        let conv : ConvCtx :=
          { refsTree := buildIdxDigestTree c.refs
            refKeysTree := buildRefKeysTree rt c.refs
            recurKeysTree := idxKeyInsert .empty 0 selfKey
            univsTree := buildIdxLevelTree (mapWUnivs c.univs)
            blobs := st.blobs }
        let rctx := mkRootConvCtx conv [] c.sharing
        let rTyp := convertRootSlotCtx rctx 0 a.typ
        match finalizeAssumedExpr trie rTyp natOps with
        | none => none
        | some tyA => some [.axiomInfo ⟨selfKey, levelParamsRange a.lvls, tyA⟩]
  | .defn d =>
    if keyListContainsFO reservedBasisNames selfKey then none else
    match indexedFind? trie 0 selfKey with
    | some _ => some []
    | none =>
      let conv : ConvCtx :=
        { refsTree := buildIdxDigestTree c.refs
          refKeysTree := buildRefKeysTree rt c.refs
          recurKeysTree := idxKeyInsert .empty 0 selfKey
          univsTree := buildIdxLevelTree (mapWUnivs c.univs)
          blobs := st.blobs }
      match d.kind with
      | .thm | .opaq =>
        let rctx : RootConvCtx := match c.sharing with
          | [] => mkRootConvCtx conv c.binders []
          | _ :: _ =>
            match lc.usedShare with
            | some .empty => mkRootConvCtx conv c.binders []
            | some usedS => mkRootConvCtxFiltered usedS conv c.binders c.sharing
            | none =>
              let rawTree := buildRawWExprTree c.sharing
              let usedS := collectUsedShareIdxsFuel rawTree wExprDepthFuel .empty d.typ
              mkRootConvCtxFiltered usedS conv c.binders c.sharing
        let rTyp := convertRootSlotCtx rctx 0 d.typ
        match finalizeAssumedExpr trie rTyp natOps with
        | none => none
        | some tyA =>
          let cv : ConstantVal .anon := ⟨selfKey, levelParamsRange d.lvls, tyA⟩
          match d.kind with
          | .thm => some [.thmInfo cv (.sort .zero)]
          | .opaq => some [.axiomInfo cv]
          | .defn => none
      | .defn =>
        let rctx := mkRootConvCtx conv c.binders c.sharing
        let rTyp := convertRootSlotCtx rctx 0 d.typ
        let rVal := convertRootSlotCtx rctx 1 d.value
        match finalizeAssumedExpr trie rTyp natOps with
        | none => none
        | some tyA =>
          let cv : ConstantVal .anon := ⟨selfKey, levelParamsRange d.lvls, tyA⟩
          match finalizeAssumedExpr trie rVal natOps with
          | none => none
          | some valA =>
            some [.defnInfo cv valA (hintOfTag lc.hintTag)]
  | .recr _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts _ => some []

/-- True iff an inductive block has any owned external recursor registered under its
first member's `.iPrj` (uniform across single, mutual, and nested blocks). -/
def hasOwnedStandaloneRec (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) (ms : List WMutConst) : Bool :=
  match mutsHasIndc ms && wMutConstsNoDefn ms && !mutsHasRecr ms with
  | false => false
  | true =>
    match findFirstIndc 0 ms with
    | none => false
    | some (firstPos, firstInd) =>
      let firstIndAddr := mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd)
      anyRecNotAssumed st.assumedSet (recsTrieLookup st.recsByMajor firstIndAddr)

def anyCtorOwned (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) (indPos : Nat) : List WCtor → Bool
  | [] => false
  | ct :: rest =>
    match isOwnedLoadedAddr st (mutCtorProjAddr hashWordsFn blockAddr indPos ct.cidx) with
    | true => true
    | false => anyCtorOwned hashWordsFn st blockAddr indPos rest

def anyMutIndMemberOwned (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) (idx : Nat) : List WMutConst → Bool
  | [] => false
  | m :: rest =>
    let hit : Bool := match m with
      | .indc ind =>
        isOwnedLoadedAddr st (mutMemberProjAddr hashWordsFn blockAddr idx (.indc ind)) ||
        anyCtorOwned hashWordsFn st blockAddr idx ind.ctors
      | .recr r =>
        isOwnedLoadedAddr st (mutMemberProjAddr hashWordsFn blockAddr idx (.recr r))
      | .defn _ => false
    match hit with
    | true => true
    | false => anyMutIndMemberOwned hashWordsFn st blockAddr (Nat.succ idx) rest

def hasOwnedIndProj (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) (ms : List WMutConst) : Bool :=
  match mutsHasIndc ms && wMutConstsNoDefn ms && !mutsHasRecr ms with
  | false => false
  | true => anyMutIndMemberOwned hashWordsFn st blockAddr 0 ms

/-- Uniformly promote an assumed inductive block to owned whenever any of its external
recursors or member/constructor projections is owned (`V3`/`V4`/`D2′`). -/
def blockPromotedToOwned (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) : Bool :=
  match constTrieLookup st.consts blockAddr with
  | none => false
  | some lc =>
    match lc.c.info with
    | .muts ms =>
      hasOwnedStandaloneRec hashWordsFn st blockAddr ms ||
      hasOwnedIndProj hashWordsFn st blockAddr ms
    | _ => false

def isAssumedStepNode (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv) (addr : DigestWords) : Bool :=
  match addrSetContains st.assumedSet addr with
  | true => !blockPromotedToOwned hashWordsFn st addr
  | false => false

def stepAssumedAt (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (emitted : AddrNatTrie) (addr : DigestWords) (trie : FinalTrie .anon)
    (natOps : Bool := true) (natAssumed : Bool := false) :
    Option (AddrNatTrie × List (ConstantInfo .anon)) :=
  match constTrieLookup st.consts addr with
  | none => none
  | some lc =>
    match addrIsInertRole rt addr || wConstIsUnsafe lc.c with
    | true => none
    | false =>
      let res : Option (AddrNatTrie × List (ConstantInfo .anon)) :=
        match lc.c.info with
        | .defn _ | .axio _ | .quot _ =>
          match buildAssumedSingletonCis rt hashWordsFn st addr lc trie natOps with
          | none => none
          | some cis => some (emitted, cis)
        | .recr r =>
          match buildAssumedStandaloneRecCis rt hashWordsFn st addr lc.c r trie natOps with
          | none => none
          | some cis => some (emitted, cis)
        | .rPrj idx blockAddr =>
          match buildAssumedInlineRecCis rt hashWordsFn st addr idx blockAddr trie natOps with
          | none => none
          | some cis => some (emitted, cis)
        | .dPrj idx blockAddr =>
          match buildAssumedOneMutsDefnCis rt hashWordsFn st addr lc idx blockAddr trie natOps with
          | none => none
          | some cis => some (emitted, cis)
        | .cPrj _ _ _ | .iPrj _ _ => some (emitted, [])
        | .muts ms =>
          match addrSetContains emitted addr with
          | true => some (emitted, [])
          | false =>
            let emitted' := addrSetInsert emitted addr
            match mutsHasIndc ms with
            | true =>
              match buildAssumedMutsIndCis rt hashWordsFn st addr lc.c ms trie natOps with
              | none => none
              | some cis => some (emitted', cis)
            | false =>
              match mutsAllRecr ms with
              | true =>
                match buildAssumedMutsRecsCis rt hashWordsFn st addr lc.c ms trie natOps with
                | none => none
                | some cis => some (emitted', cis)
              | false =>
                match buildAssumedMutsDefnCis rt hashWordsFn st addr lc.c ms trie natOps natAssumed with
                | none => none
                | some cis => some (emitted', cis)
      match res with
      | none => none
      | some p =>
        match anyCiNeverInstalled p.2 with
        | true => none
        | false => some p

def allMutsRecsMajorOk (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (recBlockAddr : DigestWords) (recC : WConstant) (checkAssumed : Bool) :
    List WMutConst → Bool
  | [] => false
  | .recr r0 :: rest =>
    match majorIndInfo rt hashWordsFn st recC r0 with
    | none => false
    | some m0 =>
      Nat.beq m0.indPos 0 &&
      !m0.ownerHasInlineRec &&
      recsListContainsAddr recBlockAddr (recsTrieLookup st.recsByMajor m0.firstIndAddr) &&
      allRestMutsRecsMajorPresent rt hashWordsFn st recC rest &&
      !(checkAssumed && addrSetContains st.assumedSet m0.blockAddr &&
        !blockPromotedToOwned hashWordsFn st m0.blockAddr)
  | _ :: _ => false

def buildOwnedDeclsAt (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (emitted : AddrNatTrie) (addr : DigestWords) (planTrie : FinalTrie .anon)
    (natOps : Bool := true) :
    Option (AddrNatTrie × List (Declaration .anon) × Bool) :=
  match constTrieLookup st.consts addr with
  | none => none
  | some lc =>
    match lc.c.info with
    | .defn _ | .axio _ | .quot _ =>
      match wSingletonToDeclPre rt addr lc.c (hintOfTag lc.hintTag) st.blobs with
      | some res => some (emitted, [res.1], res.2)
      | none => none
    | .recr r =>
      match majorIndInfo rt hashWordsFn st lc.c r with
      | some mInfo =>
        if !Nat.beq mInfo.indPos 0 || mInfo.ownerHasInlineRec ||
           !recsListContainsAddr addr (recsTrieLookup st.recsByMajor mInfo.firstIndAddr) then none
        else
          match addrSetContains st.assumedSet mInfo.blockAddr with
          | false => some (emitted, [], true)
          | true =>
            match blockPromotedToOwned hashWordsFn st mInfo.blockAddr with
            | true => some (emitted, [], true)
            | false => none
      | none => none
    | .cPrj _ _ b | .rPrj _ b | .iPrj _ b | .dPrj _ b =>
      match constTrieLookup st.consts b with
      | none => none
      | some blkLC =>
        match wConstIsUnsafe blkLC.c with
        | true => none
        | false =>
          match addrSetContains st.assumedSet b with
          | false => some (emitted, [], true)
          | true =>
            match blockPromotedToOwned hashWordsFn st b with
            | true => some (emitted, [], true)
            | false => none
    | .muts ms =>
      match addrSetContains emitted addr with
      | true => some (emitted, [], true)
      | false =>
        let emitted' := addrSetInsert emitted addr
        match mutsHasIndc ms with
        | true =>
          match wConstIsUnsafe lc.c with
          | true => none
          | false =>
            if !wMutConstsNoDefn ms then none else
            match convertMutsIndBlock rt hashWordsFn st (some planTrie) addr lc.c ms natOps with
            | some d => some (emitted', [d], false)
            | none => none
        | false =>
          match mutsAllRecr ms with
          | true =>
            if allMutsRecsMajorOk rt hashWordsFn st addr lc.c true ms then
              some (emitted', [], true)
            else none
          | false =>
            match convertMutsDefnBlock rt hashWordsFn st addr lc.c ms with
            | some res => some (emitted', res.1, res.2)
            | none => none

def planInterleavedLoop (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (evPreOk : Bool) :
    AddrNatTrie → PlanAcc → List InterleavedStep → List DigestWords →
    Option (List (ConstantInfo .anon) × List InterleavedStep)
  | _, acc, revSteps, [] =>
    some (listReverseConstInfo acc.revPlanned, listReverseInterleavedStep revSteps)
  | emitted, acc, revSteps, addr :: rest =>
    match isAssumedStepNode hashWordsFn st addr with
    | true =>
      match stepAssumedAt rt hashWordsFn st emitted addr acc.trie acc.natOps acc.natAssumed with
      | none => none
      | some (emitted', cis) =>
        let acc1 := planPushCisIdemp acc cis
        let acc' := match !acc1.natAssumed && listHasNatOpRoleFO cis with
          | true => { acc1 with natOps := false }
          | false => acc1
        let revSteps' := match cis with
          | [] => revSteps
          | _ :: _ => .assumed cis :: revSteps
        planInterleavedLoop rt hashWordsFn st evPreOk emitted' acc' revSteps' rest
    | false =>
      match buildOwnedDeclsAt rt hashWordsFn st emitted addr acc.trie acc.natOps with
      | none => none
      | some (emitted', ds, preOk) =>
        let effPre := effPreForDecls preOk evPreOk ds
        match planDeclsFinalLoop effPre acc ds with
        | none => none
        | some acc' =>
          let preSlotsOk := match effPre with
            | true => true
            | false => checkOwnedPreSlotsAt rt hashWordsFn st acc'.trie addr
          match preSlotsOk with
          | false => none
          | true =>
            let revSteps' := match ds with
              | [] => revSteps
              | _ :: _ => .owned ds effPre :: revSteps
            planInterleavedLoop rt hashWordsFn st evPreOk emitted' acc' revSteps' rest

/-- Unified interleaved compositional kernel runner over one shard-wide `FinalEnv`, gating native `Int`/`BitVec`/`String` ops on `allowNativePrims` (`V1`/`R2-1`). -/
def runInterleavedWith (allowNativePrims : Bool) (rt : WRoleTable)
    (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv) :
    Option (FinalEnv .anon × Env .anon) :=
  let evRes := resolveEvEntries rt hashWordsFn st rt.evidence
  match planInterleavedLoop rt hashWordsFn st evRes.2 .empty
          { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
            natOps := true, natAssumed := allowNativePrims } [] st.order with
  | none => none
  | some (planned, steps) =>
    let final := mkFinalTrie planned
    let prim := match allowNativePrims with
      | true => primEnableForPlan final steps
      | false => PrimEnable.none
    let ctx0 := mkFinalEnvWithPrim prim final 0
    match execInterleavedFinalLoop evRes.1 (ctx0, 0, Env.empty) steps with
    | none => none
    | some (ctx', limit', env') =>
      match Nat.beq limit' planned.length with
      | true => some (ctx', env')
      | false => none

/-- Legacy 3-arg alias for `runInterleavedWith true` (production `--assume-binding`). -/
def runInterleaved (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) : Option (FinalEnv .anon × Env .anon) :=
  runInterleavedWith true rt hashWordsFn st

/-! ## Section 4: Transitive-Collector Data Types -/

/-- Owner block dependency of a projection constant (explicit 9-arm match). -/
def constOwnerDeps : WConstInfo → List DigestWords
  | .cPrj _ _ b => [b]
  | .rPrj _ b => [b]
  | .iPrj _ b => [b]
  | .dPrj _ b => [b]
  | .defn _ => []
  | .recr _ => []
  | .axio _ => []
  | .quot _ => []
  | .muts _ => []

/-- Explicit iterative post-order DFS worklist item (flat 8-word `DigestWords`).
`fromAssumed = true` is set ONLY on edges leaving an assumed node (at or behind `asmSet`),
enforcing Property P across `V1–V4`: no owned-class edge can ever install a non-`asmSet` node
unchecked as assumed. -/
inductive WorkItem where
  | enter (addr : DigestWords) (enforceOwned : Bool) (fromAssumed : Bool)
  | exit (addr : DigestWords) (isAssumed : Bool)
  deriving BEq, DecidableEq

/-- Worklist items for edges leaving an owned-class node (`fromAssumed = false`). -/
def mkWorkItems (enforceOwned : Bool) : List DigestWords → List WorkItem
  | [] => []
  | a :: rest => .enter a enforceOwned false :: mkWorkItems enforceOwned rest

/-- Worklist items for edges leaving an assumed node (`enforceOwned = false, fromAssumed = true`). -/
def mkAssumedWorkItems : List DigestWords → List WorkItem
  | [] => []
  | a :: rest => .enter a false true :: mkAssumedWorkItems rest

def listAppendWorkItem : List WorkItem → List WorkItem → List WorkItem
  | [], ys => ys
  | x :: xs, ys => x :: listAppendWorkItem xs ys

/-- Monomorphic result of loading `.proof` evidence records for a well-founded `Nat`
operation (without emitting the proof theorems ahead of the operation itself). -/
structure EvProofLoad where
  ok : Bool
  st : LoadedEnv
  childDeps : List DigestWords
  deriving BEq, DecidableEq

/-- True iff `addr` appears as a `.proof` evidence address in `items`. -/
def evItemsContainAddr (addr : DigestWords) : List WRoleEvidence → Bool
  | [] => false
  | .defeq :: rest => evItemsContainAddr addr rest
  | .proof p :: rest =>
    match digestWordsEq addr p with
    | true => true
    | false => evItemsContainAddr addr rest

/-- True iff `addr` appears as a `.proof` evidence address in `entries`. -/
def evEntriesContainAddr (addr : DigestWords) : List WRoleEvEntry → Bool
  | [] => false
  | e :: rest =>
    match evItemsContainAddr addr e.items with
    | true => true
    | false => evEntriesContainAddr addr rest

/-- True iff `addr` is a role-table `.proof` evidence constant (whose proof body must be kept).
O(1) lookup against `rt.evProofSet` (populated in one pass by `parseWRoleTableExact`,
provably equivalent to `evEntriesContainAddr addr rt.evidence`). -/
def isEvProofAddr (rt : WRoleTable) (addr : DigestWords) : Bool :=
  addrSetContains rt.evProofSet addr

/-- Monomorphic result of loading/expanding one DFS node in `collectStoreFuel`. -/
structure CollectNodeStep where
  ok : Bool
  st : LoadedEnv
  nextTodo : List WorkItem

/-- Worklist item for order-independent owned-set pre-closure (`collectOwnedSetEnvStoreFuel`). -/
inductive OwnedSetItem where
  | enter (addr : DigestWords) (checkStrict : Bool)
  deriving BEq, DecidableEq

/-- Build `OwnedSetItem.enter` worklist items from a list of addresses. -/
def mkOwnedSetItems (checkStrict : Bool) : List DigestWords → List OwnedSetItem
  | [] => []
  | a :: rest => .enter a checkStrict :: mkOwnedSetItems checkStrict rest

/-- First-order list append for `OwnedSetItem`. -/
def listAppendOwnedSetItem : List OwnedSetItem → List OwnedSetItem → List OwnedSetItem
  | [], ys => ys
  | x :: xs, ys => x :: listAppendOwnedSetItem xs ys

def cacheAssumedSelf (alreadyCached : Bool) (addr : DigestWords) (c : WConstant)
    (s : LoadedEnv) : LoadedEnv :=
  match alreadyCached with
  | true => s
  | false => recordLoadedConst { addr, c, hintTag := 0 } s

/-- Check collected declarations using the shard-immutable `FinalEnv` certified kernel
`Ix.Kernel.checkDeclsTrieFinalWithFinal` (ONE shard-wide immutable `FinalTrie`, zero `limit`
inside `CoreFinal`, FuelErase-ready `CoreFinal` & `LevelFast`, closed-subterm `depth := 0`
rebasing, `SilentM` error erasure, `evidenceLocalIdx`, and optional `preAnnotated` Ixon v5
`BinderBlock` skip). -/
def runCertifiedKernelTrie (preAnnotated : Bool) (ev : Evidences .anon)
    (ds : List (Declaration .anon)) : Option (FinalEnv .anon × Env .anon) :=
  match planDeclsFinalFrom preAnnotated KeyTrie.empty Env.empty ds with
  | none => none
  | some planned =>
    match checkDeclsTrieFinalWithFinal claimKernelFuel preAnnotated ev planned ds with
    | .ok res => some res
    | .error _ => none

/-! ## Section 5: `Eval` Normal Form & Pure Role-Equation Checker -/

def listAppendExpr : List (Ix.Kernel.Expr .anon) → List (Ix.Kernel.Expr .anon) → List (Ix.Kernel.Expr .anon)
  | [], ys => ys
  | x :: xs, ys => x :: listAppendExpr xs ys

/-- Structural normal-form reducer calling FuelErase-ready `Ix.Kernel.whnfFinal` over
the shard-immutable `FinalEnv` (`KernelEval.lean:21-46`, O(log N) lookup, zero `limit`
column, zero `Msg`/`String`, pure 1-arg `match`). -/
def evalNfFuel (ctx : FinalEnv .anon) : Nat → Nat → Ix.Kernel.Expr .anon → Option (Ix.Kernel.Expr .anon)
  | 0, _, _ => none
  | fuel + 1, depth, e =>
    match Ix.Kernel.whnfFinal claimKernelFuel ctx depth e with
    | .error _ => none
    | .ok w =>
      match w with
      | .lam t b m =>
        match evalNfFuel ctx fuel depth t with
        | none => none
        | some nt =>
          match evalNfFuel ctx fuel (Nat.succ depth) (instantiate1FO b (.fvar depth t)) with
          | none => none
          | some nb => some (.lam nt (abstract1FO nb depth) m)
      | .forallE t b m =>
        match evalNfFuel ctx fuel depth t with
        | none => none
        | some nt =>
          match evalNfFuel ctx fuel (Nat.succ depth) (instantiate1FO b (.fvar depth t)) with
          | none => none
          | some nb => some (.forallE nt (abstract1FO nb depth) m)
      | .app f a =>
        match evalNfFuel ctx fuel depth f with
        | none => none
        | some nf =>
          match evalNfFuel ctx fuel depth a with
          | none => none
          | some na => some (.app nf na)
      | .proj s i x =>
        match evalNfFuel ctx fuel depth x with
        | none => none
        | some nx => some (.proj s i nx)
      | .bvar i => some (.bvar i)
      | .fvar i ty => some (.fvar i ty)
      | .sort u => some (.sort u)
      | .const k ls => some (.const k ls)
      | .letE t v b m => some (.letE t v b m)
      | .lit l => some (.lit l)

def closeRoleTelescopeAux (isLam : Bool) (idx : Nat) :
    List (Ix.Kernel.Expr .anon) → Ix.Kernel.Expr .anon → Ix.Kernel.Expr .anon
  | [], body => abstractRangeFO body 0 idx
  | dom :: rest, body =>
    let inner := closeRoleTelescopeAux isLam (Nat.succ idx) rest body
    let dom' := abstractRangeFO dom 0 idx
    match isLam with
    | true => .lam dom' inner default
    | false => .forallE dom' inner default

/-- Close a role-equation telescope (`IxCK/Kernel/RoleEquations.lean:19-25`),
strictly structural (zero `zipIdx`/`reverse`/`foldl` closures). -/
def closeRoleTelescopePure (isLam : Bool) (domains : List (Ix.Kernel.Expr .anon))
    (body : Ix.Kernel.Expr .anon) : Ix.Kernel.Expr .anon :=
  closeRoleTelescopeAux isLam 0 domains body

/-- Limit-free constant-resolution check over a completed shard-immutable `FinalEnv`
(uses `finalFind? ctx.trie` and O(1) `ctx.hasNat`/`ctx.hasStr` flags, valid on 1-based
`mkFinalTrie` slots). -/
def constsResolveFinal (ctx : FinalEnv .anon) : Ix.Kernel.Expr .anon → Bool
  | .bvar _ => true
  | .sort _ => true
  | .lit l =>
    match l with
    | .natVal _ => ctx.hasNat
    | .strVal _ => ctx.hasStr
  | .const n _ => (finalFind? ctx.trie n).isSome
  | .fvar _ ty => constsResolveFinal ctx ty
  | .app f a => constsResolveFinal ctx f && constsResolveFinal ctx a
  | .lam ty body _ => constsResolveFinal ctx ty && constsResolveFinal ctx body
  | .forallE ty body _ => constsResolveFinal ctx ty && constsResolveFinal ctx body
  | .letE ty val body _ =>
    constsResolveFinal ctx ty && constsResolveFinal ctx val && constsResolveFinal ctx body
  | .proj s _ e => (finalFind? ctx.trie s).isSome && constsResolveFinal ctx e

def guardClosedExpr (ctx : FinalEnv .anon) (params : List LevelParam) (t : Ix.Kernel.Expr .anon) : Bool :=
  looseBVarsBoundedFO 0 t && !hasFvarFO t && exprAllLevelParamsDefinedFO params t && constsResolveFinal ctx t

/-- Extract `(cv)` for a role-equation proof constant (theorem or opaque defn),
pure 1-arg `match` (zero OR-pattern `match_1` continuation). -/
def proofEvidenceConstVal? : Option (ConstantInfo .anon) → Option (ConstantVal .anon)
  | none => none
  | some ci =>
    match ci with
    | .thmInfo cv _ => some cv
    | .defnInfo cv _ h =>
      match h with
      | .opaque => some cv
      | .abbrev => none
      | .regular _ => none
    | .axiomInfo _ => none
    | .indInfo _ _ => none
    | .ctorInfo _ _ _ => none
    | .recInfo _ _ _ _ => none
    | .projInfo _ => none

/-- First-order beta-reduced equations for the 8 roles whose `Roles.lean` specs
use higher-order `natDecEqns` / `intDecEqns` / `natNatEqns` (`List.map` over
closure pairs). Verified 108/108 bit-exact against `Role.spec` in `Fixtures.lean`. -/
def natDecEqEqnsFO : List (Ix.Kernel.Equation .anon) :=
  let x : Ix.Kernel.Expr .anon := specVar 0 specNat
  let y : Ix.Kernel.Expr .anon := specVar 1 specNat
  [specEqn [specNat, specNat] specBool (specDecide (natEqP x y) (specNatOp .natDecEq x y)) (specNatOp .natBeq x y)]

def natDecLeEqnsFO : List (Ix.Kernel.Equation .anon) :=
  let x : Ix.Kernel.Expr .anon := specVar 0 specNat
  let y : Ix.Kernel.Expr .anon := specVar 1 specNat
  [specEqn [specNat, specNat] specBool (specDecide (natLeP x y) (specNatOp .natDecLe x y)) (specNatOp .natBle x y)]

def intAddEqnsFO : List (Ix.Kernel.Equation .anon) :=
  let x : Ix.Kernel.Expr .anon := specVar 0 specNat
  let y : Ix.Kernel.Expr .anon := specVar 1 specNat
  [specEqn [specNat, specNat] specInt (intOp .intAdd (specOfNat x) (specOfNat y)) (specOfNat (specNatOp .natAdd x y)),
   specEqn [specNat, specNat] specInt (intOp .intAdd (specOfNat x) (specNegSucc y)) (specNatOp .intSubNatNat x (specSucc y)),
   specEqn [specNat, specNat] specInt (intOp .intAdd (specNegSucc x) (specOfNat y)) (specNatOp .intSubNatNat y (specSucc x)),
   specEqn [specNat, specNat] specInt (intOp .intAdd (specNegSucc x) (specNegSucc y)) (specNegSucc (specSucc (specNatOp .natAdd x y)))]

def intMulEqnsFO : List (Ix.Kernel.Equation .anon) :=
  let x : Ix.Kernel.Expr .anon := specVar 0 specNat
  let y : Ix.Kernel.Expr .anon := specVar 1 specNat
  [specEqn [specNat, specNat] specInt (intOp .intMul (specOfNat x) (specOfNat y)) (specOfNat (specNatOp .natMul x y)),
   specEqn [specNat, specNat] specInt (intOp .intMul (specOfNat x) (specNegSucc y)) (.app (specC .intNegOfNat) (specNatOp .natMul x (specSucc y))),
   specEqn [specNat, specNat] specInt (intOp .intMul (specNegSucc x) (specOfNat y)) (.app (specC .intNegOfNat) (specNatOp .natMul (specSucc x) y)),
   specEqn [specNat, specNat] specInt (intOp .intMul (specNegSucc x) (specNegSucc y)) (specOfNat (specNatOp .natMul (specSucc x) (specSucc y)))]

def intEdivEqnsFO : List (Ix.Kernel.Equation .anon) :=
  let x : Ix.Kernel.Expr .anon := specVar 0 specNat
  let y : Ix.Kernel.Expr .anon := specVar 1 specNat
  [specEqn [specNat, specNat] specInt (intOp .intEdiv (specOfNat x) (specOfNat y)) (specOfNat (specNatOp .natDiv x y)),
   specEqn [specNat, specNat] specInt (intOp .intEdiv (specOfNat x) (specNegSucc y)) (.app (specC .intNeg) (specOfNat (specNatOp .natDiv x (specSucc y)))),
   specEqn [specNat] specInt (intOp .intEdiv (specNegSucc x) (specOfNat specZero)) (specOfNat specZero),
   specEqn [specNat, specNat] specInt (intOp .intEdiv (specNegSucc x) (specOfNat (specSucc y))) (specNegSucc (specNatOp .natDiv x (specSucc y))),
   specEqn [specNat, specNat] specInt (intOp .intEdiv (specNegSucc x) (specNegSucc y)) (specOfNat (specSucc (specNatOp .natDiv x (specSucc y))))]

def intEmodEqnsFO : List (Ix.Kernel.Equation .anon) :=
  let x : Ix.Kernel.Expr .anon := specVar 0 specNat
  let y : Ix.Kernel.Expr .anon := specVar 1 specNat
  [specEqn [specNat, specNat] specInt (intOp .intEmod (specOfNat x) (specOfNat y)) (specOfNat (specNatOp .natMod x y)),
   specEqn [specNat, specNat] specInt (intOp .intEmod (specOfNat x) (specNegSucc y)) (specOfNat (specNatOp .natMod x (specSucc y))),
   specEqn [specNat, specNat] specInt (intOp .intEmod (specNegSucc x) (specOfNat y)) (specNatOp .intSubNatNat y (specSucc (specNatOp .natMod x y))),
   specEqn [specNat, specNat] specInt (intOp .intEmod (specNegSucc x) (specNegSucc y)) (specNatOp .intSubNatNat (specSucc y) (specSucc (specNatOp .natMod x (specSucc y))))]

def intDecEqEqnsFO : List (Ix.Kernel.Equation .anon) :=
  let x : Ix.Kernel.Expr .anon := specVar 0 specNat
  let y : Ix.Kernel.Expr .anon := specVar 1 specNat
  [specEqn [specNat, specNat] specBool (specDecide (intEqP (specOfNat x) (specOfNat y)) (specNatOp .intDecEq (specOfNat x) (specOfNat y))) (specNatOp .natBeq x y),
   specEqn [specNat, specNat] specBool (specDecide (intEqP (specOfNat x) (specNegSucc y)) (specNatOp .intDecEq (specOfNat x) (specNegSucc y))) specFalse,
   specEqn [specNat, specNat] specBool (specDecide (intEqP (specNegSucc x) (specOfNat y)) (specNatOp .intDecEq (specNegSucc x) (specOfNat y))) specFalse,
   specEqn [specNat, specNat] specBool (specDecide (intEqP (specNegSucc x) (specNegSucc y)) (specNatOp .intDecEq (specNegSucc x) (specNegSucc y))) (specNatOp .natBeq x y)]

def intDecLeEqnsFO : List (Ix.Kernel.Equation .anon) :=
  let x : Ix.Kernel.Expr .anon := specVar 0 specNat
  let y : Ix.Kernel.Expr .anon := specVar 1 specNat
  [specEqn [specNat, specNat] specBool (specDecide (intLeP (specOfNat x) (specOfNat y)) (specNatOp .intDecLe (specOfNat x) (specOfNat y))) (specNatOp .natBle x y),
   specEqn [specNat, specNat] specBool (specDecide (intLeP (specOfNat x) (specNegSucc y)) (specNatOp .intDecLe (specOfNat x) (specNegSucc y))) specFalse,
   specEqn [specNat, specNat] specBool (specDecide (intLeP (specNegSucc x) (specOfNat y)) (specNatOp .intDecLe (specNegSucc x) (specOfNat y))) specTrue,
   specEqn [specNat, specNat] specBool (specDecide (intLeP (specNegSucc x) (specNegSucc y)) (specNatOp .intDecLe (specNegSucc x) (specNegSucc y))) (specNatOp .natBle y x)]

/-- First-order lookup of `.eqns levels _ eqs` by `roleIdx` (`0..107`),
bypassing `Role.spec`, `natOpEquations`, `divModCertStmts`, and `natNatEqns`
(`List.map` over closures) completely. -/
def roleEqnsSpec? (rIdx : Nat) : Option (Nat × List (Ix.Kernel.Equation .anon)) :=
  match Nat.blt rIdx 65 || Nat.ble 103 rIdx with
  | true => none
  | false =>
    match rIdx with
    | 65 => some (0, decideEqns)
    | 67 => some (0, natDecEqEqnsFO)
    | 68 => some (0, natDecLeEqnsFO)
    | 69 => some (0, natDecLtEqns)
    | 73 => some (0, intNegOfNatEqns)
    | 74 => some (0, intSubNatNatEqns)
    | 75 => some (0, intNegEqns)
    | 76 => some (0, intAddEqnsFO)
    | 77 => some (0, intSubEqns)
    | 78 => some (0, intMulEqnsFO)
    | 79 => some (0, intNatAbsEqns)
    | 80 => some (0, intEdivEqnsFO)
    | 81 => some (0, intEmodEqnsFO)
    | 82 => some (0, intPowEqns)
    | 85 => some (0, bitVecToNatEqns)
    | 86 => some (0, bitVecUltEqns)
    | 87 => some (0, stringDecEqEqns)
    | 90 => some (0, stringToByteArrayEqns)
    | 91 => some (1, listAppendEqns)
    | 92 => some (0, stringAppendEqns)
    | 93 => some (1, iteEqns)
    | 95 => some (0, intDecEqEqnsFO)
    | 96 => some (0, intDecLeEqnsFO)
    | 97 => some (0, intDecLtEqns)
    | 98 => some (0, intBmodEqns)
    | 99 => some (0, intBdivEqns)
    | 100 => some (0, charUtf8SizeEqns)
    | 101 => some (0, stringUtf8ByteSizeEqns)
    | 102 => some (0, stringBackEqns)
    | _ => none

/-- Strictly first-order check on the outermost annotated λ-binder's `PropWhen` tag
(`B2-6` / `#2920`: discharges `EqnCheckSideCond.defeqSidePw` with zero extra kernel calls). -/
def outerLamPwOkFO (e : Ix.Kernel.Expr .anon) (ℓ : Level) : Bool :=
  match e with
  | .lam _ _ mb => pwEqFO mb.pw (Level.zeronessOf ℓ)
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .forallE _ _ _ | .letE _ _ _ _ | .lit _ | .proj _ _ _ => false

/-- Strict first-order `.defeq` role-equation check (`#2920`), including `outerLamPwOkFO` on non-nullary annotated sides. -/
def checkOneRoleEqDefeqStrictFO (ctx : FinalEnv .anon) (params : List LevelParam)
    (eq : Ix.Kernel.Equation .anon) : Bool :=
  match eq.hyps with
  | _ :: _ => false
  | [] =>
    let lhs := closeRoleTelescopePure true eq.vars eq.lhs
    let rhs := closeRoleTelescopePure true eq.vars eq.rhs
    match guardClosedExpr ctx params lhs with
    | false => false
    | true =>
      match guardClosedExpr ctx params rhs with
      | false => false
      | true =>
        match annotateFinal claimKernelFuel ctx false 0 lhs with
        | .error _ => false
        | .ok lA =>
          match annotateFinal claimKernelFuel ctx false 0 rhs with
          | .error _ => false
          | .ok rA =>
            match inferFinal claimKernelFuel ctx 0 lA with
            | .error _ => false
            | .ok lTy =>
              match inferFinal claimKernelFuel ctx 0 rA with
              | .error _ => false
              | .ok rTy =>
                match isDefEqFinal claimKernelFuel ctx 0 lTy rTy with
                | .error _ => false
                | .ok eqTy =>
                  match eqTy with
                  | false => false
                  | true =>
                    match isDefEqFinal claimKernelFuel ctx 0 lA rA with
                    | .error _ => false
                    | .ok eqVal =>
                      match eqVal with
                      | false => false
                      | true =>
                        match eq.vars with
                        | [] => true
                        | _ :: _ => outerLamPwOkFO lA eq.level && outerLamPwOkFO rA eq.level

/-- Strict first-order `.proof` role-equation check (`#2920`): skips redundant `annotateFinal`
on already-stored `thmTy`, compares `thmTy` directly against `stmtA`, and verifies `valA` infers
a type defeq to `stmtA`. -/
def checkOneRoleEqProofDirectFO (ctx : FinalEnv .anon) (levels : Nat) (params : List LevelParam)
    (stmtA : Ix.Kernel.Expr .anon) (k : Key .anon) (val : Ix.Kernel.Expr .anon) : Bool :=
  match proofEvidenceConstVal? (finalFind? ctx.trie k) with
  | none => false
  | some cv =>
    match Nat.beq cv.levelParams.length levels with
    | false => false
    | true =>
      let us := levelParamsAsLevels params
      let thmTy := exprInstLevelParamsFO cv.levelParams us cv.type
      let valI := exprInstLevelParamsFO cv.levelParams us val
      match annotateFinal claimKernelFuel ctx false 0 valI with
      | .error _ => false
      | .ok valA =>
        match inferFinal claimKernelFuel ctx 0 valA with
        | .error _ => false
        | .ok vTy =>
          match isDefEqFinal claimKernelFuel ctx 0 thmTy stmtA with
          | .error _ => false
          | .ok eqTy =>
            match eqTy with
            | false => false
            | true =>
              match isDefEqFinal claimKernelFuel ctx 0 vTy stmtA with
              | .error _ => false
              | .ok eqVal => eqVal

def checkOneRoleEqPureStrictFO (ctx : FinalEnv .anon) (levels : Nat)
    (eq : Ix.Kernel.Equation .anon) (ev : Evidence (Key .anon × Ix.Kernel.Expr .anon)) : Bool :=
  let params := levelParamsRange levels
  let eqExpr : Ix.Kernel.Expr .anon :=
    .app (.app (.app (.const eqName [eq.level]) eq.carrier) eq.lhs) eq.rhs
  let stmt := closeRoleTelescopePure false (listAppendExpr eq.vars eq.hyps) eqExpr
  match guardClosedExpr ctx params stmt with
  | false => false
  | true =>
    match annotateFinal claimKernelFuel ctx false 0 stmt with
    | .error _ => false
    | .ok stmtA =>
      match inferFinal claimKernelFuel ctx 0 stmtA with
      | .error _ => false
      | .ok sTy =>
        match ensureSortFinal claimKernelFuel ctx 0 sTy with
        | .error _ => false
        | .ok _ =>
          match ev with
          | .defeq => checkOneRoleEqDefeqStrictFO ctx params eq
          | .proof p => checkOneRoleEqProofDirectFO ctx levels params stmtA p.1 p.2

def checkEqEvPairsStrictFO (ctx : FinalEnv .anon) (levels : Nat)
    (eqs : List (Ix.Kernel.Equation .anon))
    (evs : List (Evidence (Key .anon × Ix.Kernel.Expr .anon))) : Bool :=
  match eqs with
  | [] =>
    match evs with
    | [] => true
    | _ :: _ => false
  | eq :: eqs' =>
    match evs with
    | [] => false
    | e :: es' =>
      match checkOneRoleEqPureStrictFO ctx levels eq e with
      | false => false
      | true => checkEqEvPairsStrictFO ctx levels eqs' es'

def checkRoleEquationsAuxStrictFO (ctx : FinalEnv .anon) (evs : Evidences .anon) :
    List WRoleBinding → Bool
  | [] => true
  | b :: rest =>
    match roleOfIdx? b.roleIdx with
    | none => false
    | some r =>
      let ok := match roleEqnsSpec? b.roleIdx with
        | none => true
        | some p => checkEqEvPairsStrictFO ctx p.1 p.2 (evidencesOfFO r evs)
      match ok with
      | false => false
      | true => checkRoleEquationsAuxStrictFO ctx evs rest

/-- Complete zero-side-condition strictly first-order role-equation checker over `FinalEnv`
(`B2-6` / `#2920`). -/
def checkRoleEquationsStrictFO (ctx : FinalEnv .anon) (rt : WRoleTable)
    (evs : Evidences .anon) : Bool :=
  checkRoleEquationsAuxStrictFO ctx evs rt.bound

/-- Strictly first-order `FinalEnv`-backed mirror of `Ix.Kernel.natOpCod`. -/
def checkNatOpCodFinalFO (ctx : FinalEnv .anon) (c : Key .anon) (e : Ix.Kernel.Expr .anon) : Bool :=
  match keyEqFO c natBeqName || keyEqFO c natBleName with
  | true =>
    isConstNilFO boolName e &&
    (match finalFind? ctx.trie boolName with
     | none => false
     | some ci =>
       match ci.toConstantVal.levelParams with
       | [] => isSortOneFO ci.toConstantVal.type
       | _ :: _ => false)
  | false => isConstNilFO natName e

/-- Strictly first-order `FinalEnv`-backed mirror of `Ix.Kernel.natOpTyPinned`. -/
def checkNatOpTyPinnedFinalFO (ctx : FinalEnv .anon) (c : Key .anon) (ty : Ix.Kernel.Expr .anon) : Bool :=
  match keyEqFO c natPredName with
  | true =>
    match ty with
    | .forallE dom body _ => isConstNilFO natName dom && checkNatOpCodFinalFO ctx c body
    | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _ | .letE _ _ _ _ | .lit _ | .proj _ _ _ => false
  | false =>
    match ty with
    | .forallE dom inner _ =>
      isConstNilFO natName dom &&
      (match inner with
       | .forallE dom2 body _ => isConstNilFO natName dom2 && checkNatOpCodFinalFO ctx c body
       | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _ | .letE _ _ _ _ | .lit _ | .proj _ _ _ => false)
    | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _ | .letE _ _ _ _ | .lit _ | .proj _ _ _ => false

/-- Strictly first-order `FinalEnv`-backed mirror of `Ix.Kernel.natOpStoredOk`. -/
def checkNatOpStoredOkFinalFO (ctx : FinalEnv .anon) (n : Key .anon) : Bool :=
  match finalFind? ctx.trie n with
  | none => false
  | some ci =>
    match ci with
    | .defnInfo cv _ _ =>
      match cv.levelParams with
      | [] => checkNatOpTyPinnedFinalFO ctx n cv.type
      | _ :: _ => false
    | .axiomInfo _ | .thmInfo _ _ | .indInfo _ _ | .ctorInfo _ _ _ | .recInfo _ _ _ _ | .projInfo _ => false

/-- Strictly first-order check of `natPredName` and all 14 `Rules.natBinOpNames`. -/
def checkAllNatOpsStoredOkFO (ctx : FinalEnv .anon) : Bool :=
  checkNatOpStoredOkFinalFO ctx natPredName &&
  checkNatOpStoredOkFinalFO ctx natAddName &&
  checkNatOpStoredOkFinalFO ctx natSubName &&
  checkNatOpStoredOkFinalFO ctx natMulName &&
  checkNatOpStoredOkFinalFO ctx natPowName &&
  checkNatOpStoredOkFinalFO ctx natBeqName &&
  checkNatOpStoredOkFinalFO ctx natBleName &&
  checkNatOpStoredOkFinalFO ctx natDivName &&
  checkNatOpStoredOkFinalFO ctx natModName &&
  checkNatOpStoredOkFinalFO ctx natGcdName &&
  checkNatOpStoredOkFinalFO ctx natLandName &&
  checkNatOpStoredOkFinalFO ctx natLorName &&
  checkNatOpStoredOkFinalFO ctx natXorName &&
  checkNatOpStoredOkFinalFO ctx natShiftLeftName &&
  checkNatOpStoredOkFinalFO ctx natShiftRightName

/-- Strictly first-order 2-lookup check for `BoolCtorsTyped`. -/
def checkBoolCtorsTypedFinalFO (ctx : FinalEnv .anon) : Bool :=
  (match finalFind? ctx.trie boolTrueName with
   | none => false
   | some ci => isConstNilFO boolName ci.toConstantVal.type) &&
  (match finalFind? ctx.trie boolFalseName with
   | none => false
   | some ci => isConstNilFO boolName ci.toConstantVal.type)

/-- Strictly first-order 3-lookup check for `IffPinned`. -/
def checkIffPinnedFinalFO (ctx : FinalEnv .anon) : Bool :=
  (match finalFind? ctx.trie iffName with
   | none => false
   | some ci =>
     match ci with
     | .indInfo cvI _ => constantValMatchesPinFO cvI iffA.toConstantVal
     | .axiomInfo _ | .defnInfo _ _ _ | .thmInfo _ _ | .ctorInfo _ _ _ | .recInfo _ _ _ _ | .projInfo _ => false) &&
  (match finalFind? ctx.trie iffIntroName with
   | none => false
   | some ci =>
     match ci with
     | .ctorInfo cvIi np nf =>
       Nat.beq np 2 && Nat.beq nf 2 && constantValMatchesPinFO cvIi iffIntroA.toConstantVal
     | .axiomInfo _ | .defnInfo _ _ _ | .thmInfo _ _ | .indInfo _ _ | .recInfo _ _ _ _ | .projInfo _ => false) &&
  (match finalFind? ctx.trie iffRecName with
   | none => false
   | some ci =>
     match ci with
     | .recInfo cvIr np nf _ =>
       Nat.beq np 4 && Nat.beq nf 4 && constantValMatchesPinFO cvIr iffRecA.toConstantVal
     | .axiomInfo _ | .defnInfo _ _ _ | .thmInfo _ _ | .indInfo _ _ | .ctorInfo _ _ _ | .projInfo _ => false)

/-- Strictly first-order 3-lookup check for `NonemptyPinned`. -/
def checkNonemptyPinnedFinalFO (ctx : FinalEnv .anon) : Bool :=
  (match finalFind? ctx.trie nonemptyName with
   | none => false
   | some ci =>
     match ci with
     | .indInfo cvN _ => constantValMatchesPinFO cvN nonemptyA.toConstantVal
     | .axiomInfo _ | .defnInfo _ _ _ | .thmInfo _ _ | .ctorInfo _ _ _ | .recInfo _ _ _ _ | .projInfo _ => false) &&
  (match finalFind? ctx.trie nonemptyIntroName with
   | none => false
   | some ci =>
     match ci with
     | .ctorInfo cvNi np nf =>
       Nat.beq np 1 && Nat.beq nf 1 && constantValMatchesPinFO cvNi nonemptyIntroA.toConstantVal
     | .axiomInfo _ | .defnInfo _ _ _ | .thmInfo _ _ | .indInfo _ _ | .recInfo _ _ _ _ | .projInfo _ => false) &&
  (match finalFind? ctx.trie nonemptyRecName with
   | none => false
   | some ci =>
     match ci with
     | .recInfo cvNr np nf _ =>
       Nat.beq np 3 && Nat.beq nf 3 && constantValMatchesPinFO cvNr nonemptyRecA.toConstantVal
     | .axiomInfo _ | .defnInfo _ _ _ | .thmInfo _ _ | .indInfo _ _ | .ctorInfo _ _ _ | .projInfo _ => false)

/-- Set `BinderMeta` on leading `ForallE` binders (`EqnsKit.setOuterForallMeta`). -/
def setOuterForallMetaFO (m : BinderMeta) : Ix.Kernel.Expr .anon → Ix.Kernel.Expr .anon
  | .forallE d b _ => .forallE d (setOuterForallMetaFO m b) m
  | e => e

/-- Strictly first-order `(roleSpecLevels r, roleTypeExact r)` table for all 44 roles in
indices `59..102` (`decidable` through `stringBack`, zero `Role.spec`/`natDecSpecTy`/`intDecSpecTy` closures). -/
def roleExactTySpec? (rIdx : Nat) : Option (Nat × Ix.Kernel.Expr .anon) :=
  match Nat.blt rIdx 59 || Nat.ble 103 rIdx with
  | true => none
  | false =>
    match rIdx with
    | 59 => some (0, decidableSpecTy)
    | 60 => some (0, decidableIsTrueSpecTy)
    | 61 => some (0, decidableIsFalseSpecTy)
    | 62 => some (0, notSpecTy)
    | 63 => some (0, setOuterForallMetaFO { pw := .ifAllZero [] } ofDecideEqTrueSpecTy)
    | 64 => some (0, setOuterForallMetaFO { pw := .ifAllZero [] } ofDecideEqFalseSpecTy)
    | 65 => some (0, decideSpecTy)
    | 66 => some (0, natRelSpecTy)
    | 67 => some (0, BasisDSL.piA specNat (BasisDSL.piA specNat (specDec (natEqP (BasisDSL.bv 1) (BasisDSL.bv 0)))))
    | 68 => some (0, BasisDSL.piA specNat (BasisDSL.piA specNat (specDec (natLeP (BasisDSL.bv 1) (BasisDSL.bv 0)))))
    | 69 => some (0, BasisDSL.piA specNat (BasisDSL.piA specNat (specDec (natLeP (specSucc (BasisDSL.bv 1)) (BasisDSL.bv 0)))))
    | 70 => some (0, BasisDSL.type1)
    | 71 => some (0, natIntSpecTy)
    | 72 => some (0, natIntSpecTy)
    | 73 => some (0, natIntSpecTy)
    | 74 => some (0, natNatIntSpecTy)
    | 75 => some (0, intUnSpecTy)
    | 76 => some (0, intBinSpecTy)
    | 77 => some (0, intBinSpecTy)
    | 78 => some (0, intBinSpecTy)
    | 79 => some (0, BasisDSL.piA specInt specNat)
    | 80 => some (0, intBinSpecTy)
    | 81 => some (0, intBinSpecTy)
    | 82 => some (0, BasisDSL.piA specInt (BasisDSL.piA specNat specInt))
    | 83 => some (0, bitVecSpecTy)
    | 84 => some (0, bitVecOfNatSpecTy)
    | 85 => some (0, bitVecToNatSpecTy)
    | 86 => some (0, bitVecUltSpecTy)
    | 87 => some (0, stringDecEqSpecTy)
    | 88 => some (0, BasisDSL.type1)
    | 89 => some (0, specC .byteArray)
    | 90 => some (0, stringToByteArraySpecTy)
    | 91 => some (1, listAppendSpecTy)
    | 92 => some (0, BasisDSL.piA specString (BasisDSL.piA specString specString))
    | 93 => some (1, setOuterForallMetaFO { pw := .ifAllZero [0] } iteSpecTy)
    | 94 => some (0, BasisDSL.piA specInt (BasisDSL.piA specInt BasisDSL.prop))
    | 95 => some (0, BasisDSL.piA specInt (BasisDSL.piA specInt (specDec (intEqP (BasisDSL.bv 1) (BasisDSL.bv 0)))))
    | 96 => some (0, BasisDSL.piA specInt (BasisDSL.piA specInt (specDec (intLeP (BasisDSL.bv 1) (BasisDSL.bv 0)))))
    | 97 => some (0, BasisDSL.piA specInt (BasisDSL.piA specInt (specDec (intLtP (BasisDSL.bv 1) (BasisDSL.bv 0)))))
    | 98 => some (0, BasisDSL.piA specInt (BasisDSL.piA specNat specInt))
    | 99 => some (0, BasisDSL.piA specInt (BasisDSL.piA specNat specInt))
    | 100 => some (0, BasisDSL.piA specChar specNat)
    | 101 => some (0, BasisDSL.piA specString specNat)
    | 102 => some (0, BasisDSL.piA specString specChar)
    | _ => none

/-- Strictly first-order `RoleExactTy` check over `FinalEnv` for role index `rIdx ∈ 59..102`. -/
def checkRoleExactTyFinalFO (ctx : FinalEnv .anon) (rIdx : Nat) : Bool :=
  match roleOfIdx? rIdx with
  | none => false
  | some r =>
    match roleExactTySpec? rIdx with
    | none => false
    | some p =>
      match finalFind? ctx.trie (.role r) with
      | none => false
      | some ci =>
        let cv := ci.toConstantVal
        match Nat.beq cv.levelParams.length p.1 && constsResolveFinal ctx p.2 with
        | false => false
        | true =>
          let posTy := exprInstLevelParamsFO cv.levelParams
            (levelParamsAsLevels (levelParamsRange cv.levelParams.length)) cv.type
          match isDefEqFinal claimKernelFuel ctx 0 posTy p.2 with
          | .error _ => false
          | .ok b => b

def checkBindingRoleExactTysLoopFO (ctx : FinalEnv .anon) : Nat → Nat → Bool
  | _, 0 => true
  | idx, n + 1 =>
    match checkRoleExactTyFinalFO ctx idx with
    | false => false
    | true => checkBindingRoleExactTysLoopFO ctx (Nat.succ idx) n

/-- **F43 (7th conjunct of `checkBindingRoleShapesFO`):** validate standard axioms (`56, 57`),
absence of inert roles (`58, 103..107`), and exact shapes/anchor pins of `True` (`18`),
`True.intro` (`19`), `And` (`20`), `And.intro` (`21`), `And.rec` (`22`), `Bool.rec` (`7`). -/
def checkBindingAnchorsFinalFO (ctx : FinalEnv .anon) : Bool :=
  let okPropext := match finalFind? ctx.trie propextName with
    | some ci =>
      match ci with
      | .axiomInfo cv =>
        optIsEqAFO (finalFind? ctx.trie eqName) && checkIffPinnedFinalFO ctx &&
          constantValMatchesPinFO cv propextA && (anchorMismatch?FO cv).isNone
      | .defnInfo .. | .thmInfo .. | .indInfo .. | .ctorInfo .. | .recInfo .. | .projInfo _ => false
    | none => false
  let okChoice := match finalFind? ctx.trie choiceName with
    | some ci =>
      match ci with
      | .axiomInfo cv =>
        checkNonemptyPinnedFinalFO ctx && constantValMatchesPinFO cv choiceA &&
          (anchorMismatch?FO cv).isNone
      | .defnInfo .. | .thmInfo .. | .indInfo .. | .ctorInfo .. | .recInfo .. | .projInfo _ => false
    | none => false
  let okInert :=
    (finalFind? ctx.trie sorryAxName).isNone &&
    (finalFind? ctx.trie (roleKey .trustCompiler)).isNone &&
    (finalFind? ctx.trie (roleKey .reduceBool)).isNone &&
    (finalFind? ctx.trie (roleKey .reduceNat)).isNone &&
    (finalFind? ctx.trie (roleKey .ofReduceBool)).isNone &&
    (finalFind? ctx.trie (roleKey .ofReduceNat)).isNone
  let okTrue := match finalFind? ctx.trie trueName with
    | some ci =>
      match ci with
      | .indInfo cv _ => constantValMatchesPinFO cv trueCvA
      | .axiomInfo _ | .defnInfo .. | .thmInfo .. | .ctorInfo .. | .recInfo .. | .projInfo _ => false
    | none => false
  let okTrueIntro := match finalFind? ctx.trie trueIntroName with
    | some ci =>
      match ci with
      | .ctorInfo cv nP nF => Nat.beq nP 0 && Nat.beq nF 0 && constantValMatchesPinFO cv trueIntroCvA
      | .axiomInfo _ | .defnInfo .. | .thmInfo .. | .indInfo .. | .recInfo .. | .projInfo _ => false
    | none => false
  let okAnd := match finalFind? ctx.trie (roleKey .and) with
    | some ci =>
      match ci with
      | .indInfo cv _ => (anchorMismatch?FO cv).isNone
      | .axiomInfo _ | .defnInfo .. | .thmInfo .. | .ctorInfo .. | .recInfo .. | .projInfo _ => false
    | none => false
  let okAndIntro := match finalFind? ctx.trie (roleKey .andIntro) with
    | some ci =>
      match ci with
      | .ctorInfo cv nP nF => Nat.beq nP 2 && Nat.beq nF 2 && (anchorMismatch?FO cv).isNone
      | .axiomInfo _ | .defnInfo .. | .thmInfo .. | .indInfo .. | .recInfo .. | .projInfo _ => false
    | none => false
  let okAndRec := match finalFind? ctx.trie (roleKey .andRec) with
    | some ci =>
      match ci with
      | .recInfo cv mI rP _ => Nat.beq mI 4 && Nat.beq rP 4 && (anchorMismatch?FO cv).isNone
      | .axiomInfo _ | .defnInfo .. | .thmInfo .. | .indInfo .. | .ctorInfo .. | .projInfo _ => false
    | none => false
  let okBoolRec := match finalFind? ctx.trie (roleKey .boolRec) with
    | some ci =>
      match ci with
      | .recInfo cv mI rP _ => Nat.beq mI 3 && Nat.beq rP 3 && (anchorMismatch?FO cv).isNone
      | .axiomInfo _ | .defnInfo .. | .thmInfo .. | .indInfo .. | .ctorInfo .. | .projInfo _ => false
    | none => false
  okPropext && okChoice && okInert && okTrue && okTrueIntro && okAnd && okAndIntro && okAndRec && okBoolRec

def checkBindingRoleShapesFO (ctx : FinalEnv .anon) : Bool :=
  (finalFind? ctx.trie eqReflName).isSome &&
  checkAllNatOpsStoredOkFO ctx &&
  checkBoolCtorsTypedFinalFO ctx &&
  checkIffPinnedFinalFO ctx &&
  checkNonemptyPinnedFinalFO ctx &&
  checkBindingRoleExactTysLoopFO ctx 59 44 &&
  checkBindingAnchorsFinalFO ctx

/-! ## Section 6: Kernel-Claim Helpers for `Check`, `CheckEnv`, `Eval` & `Binding` -/

/-- Valid kernel-checking validator tags (`KernelRoles.lean:369-375`, `KernelClaim.lean:1899-1925`). -/
def isCheckValidator (v : Nat) : Bool :=
  Nat.beq v 3 || Nat.beq v 4 || Nat.beq v 10 || Nat.beq v 11

/-- Check trailing claim bytes after `optAsm`: validators `10`/`11` carry an
extra 32-byte `eval_root` address before EOF; others must end immediately at EOF. -/
def checkTrailingRest (validator : Nat) (rest : ByteList) : Bool :=
  match Nat.beq validator 10 || Nat.beq validator 11 with
  | true =>
    let pEval := skipAddrBytes rest
    match pEval.ok with
    | false => false
    | true =>
      match pEval.rest with
      | .nil => true
      | .cons _ _ => false
  | false =>
    match rest with
    | .nil => true
    | .cons _ _ => false

/-- Verify `anchorMismatch?FO == none` directly on an Ixon constant's raw `(lvls, typ)` (`F43`). -/
def verifyAnchorPinOnConst (rt : WRoleTable) (addr : DigestWords) (c : WConstant)
    (lvls : Nat) (typ : WExpr) : Bool :=
  let selfKey := keyOfAddr rt addr
  let conv : ConvCtx :=
    { refsTree := buildIdxDigestTree c.refs
      refKeysTree := buildRefKeysTree rt c.refs
      recurKeysTree := idxKeyInsert .empty 0 selfKey
      univsTree := buildIdxLevelTree (mapWUnivs c.univs)
      blobs := .empty }
  let rctx := mkRootConvCtx conv [] c.sharing
  match (convertRootSlotCtx rctx 0 typ).toExpr? with
  | none => false
  | some tyE => (anchorMismatch?FO ⟨selfKey, levelParamsRange lvls, tyE⟩).isNone

def roleBindingKindOk (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (b : WRoleBinding) : Bool :=
  let idx := b.roleIdx
  let isBasisInd := Nat.beq idx 0 || Nat.beq idx 8 || Nat.beq idx 11 || Nat.beq idx 14 || Nat.beq idx 16
  let isBasisCtor := Nat.beq idx 1 || Nat.beq idx 2 || Nat.beq idx 9 || Nat.beq idx 12
  let isBasisRec := Nat.beq idx 3 || Nat.beq idx 10 || Nat.beq idx 13 || Nat.beq idx 15 || Nat.beq idx 17
  let isOtherRec := Nat.beq idx 7 || Nat.beq idx 22 || Nat.beq idx 25 || Nat.beq idx 28
  let isBasisQuot := Nat.beq idx 32 || Nat.beq idx 33 || Nat.beq idx 34 || Nat.beq idx 35
  let isQuotSound := Nat.beq idx 36
  let isAnchorInd := Nat.beq idx 18 || Nat.beq idx 20
  let isAnchorCtor := Nat.beq idx 19 || Nat.beq idx 21
  let isStdAxiom := Nat.beq idx 56 || Nat.beq idx 57
  let isInertAxiom := Nat.beq idx 58 || Nat.beq idx 103 || Nat.beq idx 106 || Nat.beq idx 107
  let isInertOpaque := Nat.beq idx 104 || Nat.beq idx 105
  if !(isBasisInd || isBasisCtor || isBasisRec || isOtherRec || isBasisQuot || isQuotSound ||
       isAnchorInd || isAnchorCtor || isStdAxiom || isInertAxiom || isInertOpaque) then true
  else
    match constTrieLookup st.consts b.addr with
    | none => false
    | some lc =>
      if isBasisInd then
        match basisKindOfRoleIdx? idx with
        | none => false
        | some bk =>
          match lc.c.info with
          | .iPrj _ blk =>
            match constTrieLookup st.consts blk with
            | some blkLC => basisBlockMatchesKind rt hashWordsFn bk blk blkLC.c false
            | none => false
          | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .dPrj .. | .muts _ => false
      else if isBasisCtor then
        match basisKindOfRoleIdx? idx with
        | none => false
        | some bk =>
          match lc.c.info with
          | .cPrj _ _ blk =>
            match constTrieLookup st.consts blk with
            | some blkLC => basisBlockMatchesKind rt hashWordsFn bk blk blkLC.c false
            | none => false
          | .defn _ | .recr _ | .axio _ | .quot _ | .iPrj .. | .rPrj .. | .dPrj .. | .muts _ => false
      else if isBasisRec then
        match basisKindOfRoleIdx? idx with
        | none => false
        | some bk =>
          match lc.c.info with
          | .rPrj _ blk =>
            match constTrieLookup st.consts blk with
            | some blkLC => basisBlockMatchesKind rt hashWordsFn bk blk blkLC.c true
            | none => false
          | .recr r =>
            match wRecMajorIndAddr? lc.c r with
            | some indAddr =>
              match basisKindOfRoleAddr? rt indAddr with
              | some bk' => basisKindEq bk bk' && verifyBasisStandaloneRecPin rt bk b.addr lc.c r
              | none => false
            | none => false
          | .defn _ | .axio _ | .quot _ | .cPrj .. | .iPrj .. | .dPrj .. | .muts _ => false
      else if isOtherRec then
        match lc.c.info with
        | .rPrj _ _ | .recr _ => true
        | .defn _ | .axio _ | .quot _ | .cPrj .. | .iPrj .. | .dPrj .. | .muts _ => false
      else if isBasisQuot then
        match lc.c.info with
        | .quot q => verifyAssumedQuotPin rt b.addr lc.c q
        | .defn _ | .recr _ | .axio _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts _ => false
      else if isQuotSound then
        match lc.c.info with
        | .axio a => verifyAssumedQuotSoundPin rt b.addr lc.c a
        | .quot q => verifyAssumedQuotPin rt b.addr lc.c q
        | .defn _ | .recr _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts _ => false
      else if isAnchorInd then
        match lc.c.info with
        | .iPrj _ _ => true
        | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .dPrj .. | .muts _ => false
      else if isAnchorCtor then
        match lc.c.info with
        | .cPrj _ _ _ => true
        | .defn _ | .recr _ | .axio _ | .quot _ | .iPrj .. | .rPrj .. | .dPrj .. | .muts _ => false
      else if isStdAxiom then
        match lc.c.info with
        | .axio a => !a.isUnsafe
        | .defn _ | .recr _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts _ => false
      else if isInertAxiom then
        match lc.c.info with
        | .axio a => !a.isUnsafe && verifyAnchorPinOnConst rt b.addr lc.c a.lvls a.typ
        | .defn _ | .recr _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts _ => false
      else
        match lc.c.info with
        | .defn d =>
          match d.kind with
          | .opaq =>
            match d.safety with
            | .unsaf => false
            | .safe | .part => verifyAnchorPinOnConst rt b.addr lc.c d.lvls d.typ
          | .defn | .thm => false
        | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts _ => false

def checkRoleBindingKinds (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) : List WRoleBinding → Bool
  | [] => true
  | b :: rest =>
    match roleBindingKindOk rt hashWordsFn st b with
    | false => false
    | true => checkRoleBindingKinds rt hashWordsFn st rest

/-- Stored-seed checks (`D2`). -/
def seedCtorsStored (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (trie : FinalTrie .anon) (blockAddr : DigestWords) (idx : Nat) : List WCtor → Bool
  | [] => true
  | ct :: rest =>
    match (finalFind? trie (keyOfAddr rt (mutCtorProjAddr hashWordsFn blockAddr idx ct.cidx))).isSome with
    | false => false
    | true => seedCtorsStored rt hashWordsFn trie blockAddr idx rest

def seedMutsStored (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (trie : FinalTrie .anon) (blockAddr : DigestWords) (idx : Nat) : List WMutConst → Bool
  | [] => true
  | m :: rest =>
    let mAddr := mutMemberProjAddr hashWordsFn blockAddr idx m
    match (finalFind? trie (keyOfAddr rt mAddr)).isSome with
    | false => false
    | true =>
      let ctorsOk := match m with
        | .indc ind => seedCtorsStored rt hashWordsFn trie blockAddr idx ind.ctors
        | .defn _ | .recr _ => true
      match ctorsOk with
      | false => false
      | true => seedMutsStored rt hashWordsFn trie blockAddr (Nat.succ idx) rest

def seedStored (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (trie : FinalTrie .anon) (addr : DigestWords) : Bool :=
  match constTrieLookup st.consts addr with
  | none => false
  | some lc =>
    match lc.c.info with
    | .muts ms =>
      match ms with
      | [] => false
      | _ :: _ => seedMutsStored rt hashWordsFn trie addr 0 ms
    | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. =>
      (finalFind? trie (keyOfAddr rt addr)).isSome

def seedsStored (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (trie : FinalTrie .anon) : List DigestWords → Bool
  | [] => true
  | a :: rest =>
    match seedStored rt hashWordsFn st trie a with
    | false => false
    | true => seedsStored rt hashWordsFn st trie rest

/-- Bound addresses of all non-inert roles in `bs` (inert and compiler-trust opaque roles
`sorryAx`, `trustCompiler`, `reduceBool`, `reduceNat`, `ofReduceBool`, `ofReduceNat` are
intentionally never installed). -/
def nonInertBindingAddrs : List WRoleBinding → List DigestWords
  | [] => []
  | b :: rest =>
    match roleIdxIsNeverInstalled b.roleIdx with
    | true => nonInertBindingAddrs rest
    | false => b.addr :: nonInertBindingAddrs rest

/-- Prepared payload of a kernel-checked claim (`Check`, `CheckEnv`, `Eval`),
factoring out the common collection/decoding stage shared by the `*Store` verifiers
and their deterministic frontier extractors.
- `.selfContained rt st seeds ds ev preOk`: no assumption tree (`optAsm = none`), verified from
  `Env.empty` by `runCertifiedKernelTrie` followed by `D2` stored-seed checks on `seeds`.
- `.compositional rt st seeds`: non-empty assumption tree (`optAsm = some _`), verified in
  one unified interleaved topological post-order by `runInterleavedWith` over a
  single persistent `(trie, env)` (supports arbitrary non-convex shards `C → B → A`). -/
inductive PreparedKernelClaim where
  | selfContained (rt : WRoleTable) (st : LoadedEnv) (seeds : List DigestWords)
      (ds : List (Declaration .anon)) (ev : Evidences .anon) (preOk : Bool)
  | compositional (rt : WRoleTable) (st : LoadedEnv) (seeds : List DigestWords)

/-- Extract `(cv, val)` from an `Eval` input constant (defn or thm), pure 1-arg `match`. -/
def evalInputConst? : Option (ConstantInfo .anon) → Option (ConstantVal .anon × Ix.Kernel.Expr .anon)
  | none => none
  | some ci =>
    match ci with
    | .defnInfo cv v _ => some (cv, v)
    | .thmInfo cv v => some (cv, v)
    | .axiomInfo _ => none
    | .indInfo _ _ => none
    | .ctorInfo _ _ _ => none
    | .recInfo _ _ _ _ => none
    | .projInfo _ => none

/-- Extract `(cv, val)` from an `Eval` output constant (defn), pure 1-arg `match`. -/
def evalOutputConst? : Option (ConstantInfo .anon) → Option (ConstantVal .anon × Ix.Kernel.Expr .anon)
  | none => none
  | some ci =>
    match ci with
    | .defnInfo cv v _ => some (cv, v)
    | .thmInfo _ _ => none
    | .axiomInfo _ => none
    | .indInfo _ _ => none
    | .ctorInfo _ _ _ => none
    | .recInfo _ _ _ _ => none
    | .projInfo _ => none

/-- Check `Eval` normal-form equivalence of `(inKey, outKey)` in shard-immutable `ctx`
(O(log N) `finalFind?` lookup, FuelErase-ready `whnfFinal`) using exact syntactic equality
`exprEqFO` (`D6`, preserving binder `PropWhen` metadata so `EvalSound` gives unconditional
`DefEq`, `GroundedEval`, and set-theoretic model equality). -/
def checkEvalEnvPair (ctx : FinalEnv .anon) (inKey outKey : Key .anon) : Nat :=
  match evalInputConst? (finalFind? ctx.trie inKey) with
  | none => 0
  | some pIn =>
    match evalOutputConst? (finalFind? ctx.trie outKey) with
    | none => 0
    | some pOut =>
      match Nat.beq pIn.1.levelParams.length pOut.1.levelParams.length with
      | false => 0
      | true =>
        match exprEqFO pIn.1.type pOut.1.type with
        | false => 0
        | true =>
          match evalNfFuel ctx claimKernelFuel 0 pIn.2 with
          | none => 0
          | some nf =>
            match exprEqFO nf pOut.2 with
            | true => 1
            | false => 0

/-- Prepared payload of a Variant 3 (`Eval`) claim. -/
structure PreparedEvalClaim where
  kernel : PreparedKernelClaim
  inKey : Key .anon
  outKey : Key .anon

/-! ## Section 7: Shared Helpers & Negative Controls -/

def addrSetOfDigestList (acc : AddrNatTrie) : List DigestWords → AddrNatTrie
  | [] => acc
  | d :: rest => addrSetOfDigestList (addrSetInsert acc d) rest

def resolveRecurSiblingAddrs (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (selfIdx : Nat) (ms : List WMutConst) :
    List Nat → Option (List DigestWords)
  | [] => some []
  | j :: rest =>
    if Nat.beq j selfIdx then resolveRecurSiblingAddrs hashWordsFn blockAddr selfIdx ms rest
    else match nthMutConst? j ms with
    | none => none
    | some m =>
      match resolveRecurSiblingAddrs hashWordsFn blockAddr selfIdx ms rest with
      | none => none
      | some tail => some (mutMemberProjAddr hashWordsFn blockAddr j m :: tail)

#guard
  let dOther : Declaration .anon :=
    .defnDecl { name := natAddName, levelParams := [], type := .sort .zero } (.sort .zero) (.regular 1)
  let dDiv : Declaration .anon :=
    .defnDecl { name := natDivName, levelParams := [], type := .sort .zero } (.sort .zero) (.regular 1)
  effPreForDecls true false [dOther] == true &&
  effPreForDecls true false [dDiv] == false &&
  effPreForDecls true true [dDiv] == true &&
  effPreForDecls false true [dOther] == false

-- V1: only assumed-binding validators 4 and 11 permit native Int/BitVec/String ops
#guard
  !validatorAllowsNativePrims 0 &&
  !validatorAllowsNativePrims 3 &&
  validatorAllowsNativePrims 4 &&
  !validatorAllowsNativePrims 10 &&
  validatorAllowsNativePrims 11

-- V5: keyIsNeverInstalled matches the exact 6 inert/compiler-trust roles
#guard
  keyIsNeverInstalled (roleKey .sorryAx) &&
  keyIsNeverInstalled (roleKey .trustCompiler) &&
  keyIsNeverInstalled (roleKey .reduceBool) &&
  keyIsNeverInstalled (roleKey .reduceNat) &&
  keyIsNeverInstalled (roleKey .ofReduceBool) &&
  keyIsNeverInstalled (roleKey .ofReduceNat) &&
  !keyIsNeverInstalled (roleKey .propext) &&
  !keyIsNeverInstalled (roleKey .choice) &&
  !keyIsNeverInstalled (roleKey .nat)

-- B2-6 / #2920: roleExactTySpec? covers all 44 roles 59..102 and rejects outside 59..102
#guard
  (roleExactTySpec? 58).isNone &&
  (roleExactTySpec? 103).isNone &&
  ((List.range 44).all fun k => (roleExactTySpec? (59 + k)).isSome) &&
  outerLamPwOkFO (.lam (.sort .zero) (.bvar 0) { pw := .never }) (.succ .zero) &&
  !outerLamPwOkFO (.lam (.sort .zero) (.bvar 0) { pw := .ifAllZero [] }) (.succ .zero) &&
  outerLamPwOkFO (.lam (.sort .zero) (.bvar 0) { pw := .ifAllZero [0] }) (.param 0)

-- Finding 23 (Beta-12) & Finding 24 (Beta-13) defense-in-depth exploit rejection controls
-- across Layers 1, 2, 3, 4 (B_EMPTY mixed .indc+.defn, B_PUNIT mixed block rejection,
-- MR 2-recursor .muts drop, role-table basis kind hijack, and FinalCheck kernel guard).
#guard
  let rec hAcc (a b : Nat) : ByteList → Nat × Nat
    | .nil => (a, b)
    | .cons x xs => hAcc ((a * 131 + x + 1) % 4294967291) ((b * 257 + x + 7) % 4294967291) xs
  let hFn : ByteList → DigestWords := fun bs =>
    let p := hAcc 1 2 bs
    { w0 := p.1, w1 := p.2, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let falseAddr : DigestWords := { w0 := 101, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let bEmptyAddr : DigestWords := { w0 := 201, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let bPunitAddr : DigestWords := { w0 := 202, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let mrAddr : DigestWords := { w0 := 203, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let bHomDefAddr : DigestWords := { w0 := 204, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let punitCtor : WCtor :=
    { isUnsafe := false, lvls := 1, cidx := 0, params := 0, fields := 0,
      listedModes := false, fieldModes := .nil, typ := .recur 0 (.cons 1 .nil) }
  let punitInd : WInd :=
    { isUnsafe := false, lvls := 1, params := 0, indices := 0, typ := .sort 0, ctors := [punitCtor] }
  let emptyInd : WInd := { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 0, ctors := [] }
  let evilThm : WDef := { kind := .thm, safety := .safe, assertsCode := 0, lvls := 0, typ := .ref 0 .nil, value := .sort 0 }
  let bEmptyMs : List WMutConst := [.indc emptyInd, .defn evilThm]
  let bPunitMs : List WMutConst := [.indc punitInd, .defn evilThm]
  let bHomDefMs : List WMutConst := [.defn evilThm]
  let bEmptyC : WConstant := { info := .muts bEmptyMs, sharing := [], refs := [falseAddr], univs := [.succ .zero], binders := [] }
  let bPunitC : WConstant := { info := .muts bPunitMs, sharing := [], refs := [falseAddr], univs := [.succ (.var 0), .var 0], binders := [] }
  let bHomDefC : WConstant := { info := .muts bHomDefMs, sharing := [], refs := [falseAddr], univs := [.zero], binders := [] }
  let emptyAddr := mutMemberProjAddr hFn bEmptyAddr 0 (.indc emptyInd)
  let evilDPrjAddr := mutMemberProjAddr hFn bEmptyAddr 1 (.defn evilThm)
  let punitAddr := mutMemberProjAddr hFn bPunitAddr 0 (.indc punitInd)
  let punitUnitAddr := mutCtorProjAddr hFn bPunitAddr 0 0
  let homEvilAddr := mutMemberProjAddr hFn bHomDefAddr 0 (.defn evilThm)
  let rEvil : WRec := {
    k := false, isUnsafe := false, lvls := 0, params := 0, indices := 0, motives := 0, minors := 0,
    typ := .all (.ref 0 (.cons 0 .nil)) (.ref 1 .nil),
    rules := [{ fields := 0, rhs := .sort 0 }]
  }
  let mrMs : List WMutConst := [.recr rEvil, .recr rEvil]
  let mrC : WConstant := { info := .muts mrMs, sharing := [], refs := [punitAddr, falseAddr], univs := [.zero], binders := [] }
  let mrEvilAddr := mutMemberProjAddr hFn mrAddr 0 (.recr rEvil)
  let rt : WRoleTable := {
    version := 4,
    bound := [
      { roleIdx := 11, addr := punitAddr },
      { roleIdx := 12, addr := punitUnitAddr },
      { roleIdx := 14, addr := emptyAddr },
      { roleIdx := 15, addr := evilDPrjAddr },
      { roleIdx := 16, addr := falseAddr }
    ],
    evidence := [],
    byAddr :=
      addrNatInsert (addrNatInsert (addrNatInsert (addrNatInsert (addrNatInsert .empty
        punitAddr 12) punitUnitAddr 13) emptyAddr 15) evilDPrjAddr 16) falseAddr 17
  }
  let rtHom : WRoleTable := {
    version := 4,
    bound := [{ roleIdx := 15, addr := homEvilAddr }, { roleIdx := 16, addr := falseAddr }],
    evidence := [],
    byAddr := addrNatInsert (addrNatInsert .empty homEvilAddr 16) falseAddr 17
  }
  let rtMr : WRoleTable := {
    version := 4,
    bound := [
      { roleIdx := 11, addr := punitAddr },
      { roleIdx := 12, addr := punitUnitAddr },
      { roleIdx := 15, addr := mrEvilAddr },
      { roleIdx := 16, addr := falseAddr }
    ],
    evidence := [],
    byAddr :=
      addrNatInsert (addrNatInsert (addrNatInsert (addrNatInsert .empty
        punitAddr 12) punitUnitAddr 13) mrEvilAddr 16) falseAddr 17
  }
  let mkProjWC (info : WConstInfo) : WConstant :=
    { info, sharing := [], refs := [], univs := [], binders := [] }
  let evilLC : LoadedConst := { addr := evilDPrjAddr, c := mkProjWC (.dPrj 1 bEmptyAddr), hintTag := 0 }
  let homEvilLC : LoadedConst := { addr := homEvilAddr, c := mkProjWC (.dPrj 0 bHomDefAddr), hintTag := 0 }
  let mrLC : LoadedConst := { addr := mrAddr, c := mrC, hintTag := 0 }
  let mrEvilLC : LoadedConst := { addr := mrEvilAddr, c := mkProjWC (.rPrj 0 mrAddr), hintTag := 0 }
  let st : LoadedEnv :=
    recordLoadedConst { addr := bEmptyAddr, c := bEmptyC, hintTag := 0 }
      (recordLoadedConst { addr := bPunitAddr, c := bPunitC, hintTag := 0 }
        (recordLoadedConst { addr := bHomDefAddr, c := bHomDefC, hintTag := 0 }
          (recordLoadedConst evilLC
            (recordLoadedConst homEvilLC
              (recordLoadedConst mrLC
                (recordLoadedConst mrEvilLC
                  (recordLoadedConst { addr := punitAddr, c := mkProjWC (.iPrj 0 bPunitAddr), hintTag := 0 }
                    default)))))))
  let falseTrie : FinalTrie .anon := overlayCisList KeyTrie.empty BasisKind.falseK.declsA
  let punitFalseTrie : FinalTrie .anon := overlayCisList falseTrie BasisKind.punitK.declsA
  lookupRoleByAddr rt evilDPrjAddr == some .emptyRec &&
  lookupRoleByAddr rtHom homEvilAddr == some .emptyRec &&
  lookupRoleByAddr rtMr mrEvilAddr == some .emptyRec &&
  -- Layer 2: convertMutsIndBlock & buildOwnedDeclsAt reject mixed .indc+.defn blocks
  (convertMutsIndBlock rt hFn st none bEmptyAddr bEmptyC bEmptyMs).isNone &&
  (buildOwnedDeclsAt rt hFn st .empty bPunitAddr punitFalseTrie).isNone &&
  -- Layer 3: buildAssumedOneMutsDefnCis rejects .dPrj into mixed B_EMPTY & basis-role .dPrj
  (buildAssumedOneMutsDefnCis rt hFn st evilDPrjAddr evilLC 1 bEmptyAddr falseTrie).isNone &&
  (buildAssumedOneMutsDefnCis default hFn st evilDPrjAddr evilLC 1 bEmptyAddr falseTrie).isNone &&
  (buildAssumedOneMutsDefnCis rtHom hFn st homEvilAddr homEvilLC 0 bHomDefAddr falseTrie).isNone &&
  -- Layer 2: collectExternalRecs fails closed on malformed 2-recursor MR block
  (collectExternalRecs rtMr hFn st 0 0 1 (some false) punitAddr [punitUnitName] [mrLC]).isNone &&
  -- Layer 3: buildAssumedMutsRecsCis rejects forged emptyRec in MR
  (buildAssumedMutsRecsCis rtMr hFn st mrAddr mrC mrMs punitFalseTrie).isNone &&
  -- Layer 1/E: Binding role-kind check rejects role 15 bound to .dPrj and to 2-rec MR
  !roleBindingKindOk rt hFn st { roleIdx := 15, addr := evilDPrjAddr } &&
  !roleBindingKindOk rtMr hFn st { roleIdx := 15, addr := mrEvilAddr } &&
  -- Layer 4: IxCK advanceAssumedListFinal kernel guard rejects forged .thmInfo / .recInfo
  !assumedReservedBasisOkFO (md := .anon) (.thmInfo ⟨emptyRecName, [], .const falseName []⟩ (.sort .zero)) &&
  !assumedReservedBasisOkFO (md := .anon)
    (.recInfo ⟨emptyRecName, [], .forallE (.const punitName [.zero]) (.const falseName []) .leanNever⟩ 0 0 []) &&
  assumedReservedBasisListOkFO (BasisKind.emptyK.declsA (md := .anon)) &&
  assumedReservedBasisListOkFO (BasisKind.punitK.declsA (md := .anon))

-- Uniform assumed block capability & projection-table check (`blockCapsAt` + `checkBlockTablesFast`):
-- Under the uniform checked inductive installer, every assumed 0-index 1-ctor non-recursive member
-- populates `caps.all`, `caps.nparams`, `caps.ctors`, `eta`, `unitlike`, and `ProjTable` consistently
-- without any `blockIsModeled` branching.
#guard
  let rec hAcc (a b : Nat) : ByteList → Nat × Nat
    | .nil => (a, b)
    | .cons x xs => hAcc ((a * 131 + x + 1) % 4294967291) ((b * 257 + x + 7) % 4294967291) xs
  let hFn : ByteList → DigestWords := fun bs =>
    let p := hAcc 3 5 bs
    { w0 := p.1, w1 := p.2, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let blkAddr : DigestWords := { w0 := 303, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let ctor0 : WCtor :=
    { isUnsafe := false, lvls := 0, cidx := 0, params := 0, fields := 0,
      listedModes := false, fieldModes := .nil, typ := .recur 0 .nil }
  let ind0 : WInd :=
    { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 1, ctors := [ctor0] }
  let ms : List WMutConst := [.indc ind0]
  let blkC : WConstant :=
    { info := .muts ms, sharing := [], refs := [], univs := [.zero, .succ .zero], binders := [] }
  let tKey := keyOfAddr default (mutMemberProjAddr hFn blkAddr 0 (.indc ind0))
  let cKey := keyOfAddr default (mutCtorProjAddr hFn blkAddr 0 0)
  match buildAssumedMutsIndCis default hFn default blkAddr blkC ms .empty with
  | some [.indInfo _ caps, .ctorInfo _ _ _, .projInfo tbl] =>
    caps.unitlike && caps.eta && caps.all == [tKey] && caps.ctors == [cKey] &&
    caps.nparams == 0 && tbl.structName == tKey
  | _ => false

-- Finding 41 (Beta-23, P0) defense-in-depth exploit rejection controls:
-- Poisoned `WBinderBlock`s hashed into an assumed inductive block or assumed axiom MUST NEVER
-- be trusted verbatim: fresh `annotateFinal false 0` stamps `BinderMeta.leanNever` on `Nat → Evil`.
#guard
  let rec hAcc (a b : Nat) : ByteList → Nat × Nat
    | .nil => (a, b)
    | .cons x xs => hAcc ((a * 131 + x + 1) % 4294967291) ((b * 257 + x + 7) % 4294967291) xs
  let hFn : ByteList → DigestWords := fun bs =>
    let p := hAcc 7 11 bs
    { w0 := p.1, w1 := p.2, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let natAddr : DigestWords := { w0 := 401, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let bEvilAddr : DigestWords := { w0 := 402, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let axAddr : DigestWords := { w0 := 403, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let ctorTyp : WExpr := .all (.ref 0 .nil) (.recur 0 .nil)
  let c0 : WCtor := { isUnsafe := false, lvls := 0, cidx := 0, params := 0, fields := 1, listedModes := false, fieldModes := .nil, typ := ctorTyp }
  let c1 : WCtor := { isUnsafe := false, lvls := 0, cidx := 1, params := 0, fields := 1, listedModes := false, fieldModes := .nil, typ := ctorTyp }
  let evilInd : WInd := { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 0, ctors := [c0, c1] }
  let bEvilMs : List WMutConst := [.indc evilInd]
  let poisonedBlks : List WBinderBlock := [
    { shared := false, index := 1, variant := 0, nodes := [.zero 0] },
    { shared := false, index := 2, variant := 0, nodes := [.zero 0] }
  ]
  let bEvilC : WConstant :=
    { info := .muts bEvilMs, sharing := [], refs := [natAddr], univs := [.succ .zero], binders := poisonedBlks }
  let axPoisonC : WConstant :=
    { info := .axio ⟨false, 0, .all (.ref 0 .nil) (.ref 0 .nil)⟩, sharing := [], refs := [natAddr], univs := [],
      binders := [{ shared := false, index := 0, variant := 0, nodes := [.zero 0] }] }
  let rtNat : WRoleTable :=
    { version := 4, bound := [{ roleIdx := 0, addr := natAddr }], evidence := [],
      byAddr := addrNatInsert .empty natAddr 1 }
  let natTrie : FinalTrie .anon := overlayCisList KeyTrie.empty BasisKind.natK.declsA
  let stEvil : LoadedEnv :=
    recordLoadedConst { addr := bEvilAddr, c := bEvilC, hintTag := 0 } default
  let checkCtorNever : Option (List (ConstantInfo .anon)) → Bool
    | some [.indInfo _ _, .ctorInfo cv0 _ _, .ctorInfo cv1 _ _] =>
      match cv0.type, cv1.type with
      | .forallE _ _ mb0, .forallE _ _ mb1 =>
        Ix.Kernel.pwEqFO mb0.pw .never && Ix.Kernel.pwEqFO mb1.pw .never
      | _, _ => false
    | _ => false
  let checkAxNever : Option (List (ConstantInfo .anon)) → Bool
    | some [.axiomInfo cv] =>
      match cv.type with
      | .forallE _ _ mb => Ix.Kernel.pwEqFO mb.pw .never
      | _ => false
    | _ => false
  checkCtorNever (buildAssumedMutsIndCis rtNat hFn stEvil bEvilAddr bEvilC bEvilMs natTrie) &&
  checkAxNever (buildAssumedSingletonCis rtNat hFn stEvil axAddr { addr := axAddr, c := axPoisonC, hintTag := 0 } natTrie)

-- Nested-inductive multi-recursor `.muts [.recr, ...]` block regression & Finding 24 control:
-- Registered via `recordLoadedConst` in `st.recsByMajor`, a multi-recursor block targeting
-- owned `bNestedAddr` (with auxiliary major `bContAddr` assumed) passes, while unregistered
-- rogue 2-recr blocks and assumed-owner blocks fail closed.
#guard
  let rec hAcc (a b : Nat) : ByteList → Nat × Nat
    | .nil => (a, b)
    | .cons x xs => hAcc ((a * 131 + x + 1) % 4294967291) ((b * 257 + x + 7) % 4294967291) xs
  let hFn : ByteList → DigestWords := fun bs =>
    let p := hAcc 13 17 bs
    { w0 := p.1, w1 := p.2, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let bNestedAddr : DigestWords := { w0 := 501, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let bContAddr : DigestWords := { w0 := 503, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let recBlkAddr : DigestWords := { w0 := 505, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let rogueBlkAddr : DigestWords := { w0 := 506, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let mkIndBlk (typ : WExpr) : WConstant :=
    let ind : WInd := { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ, ctors := [] }
    { info := .muts [.indc ind], sharing := [], refs := [], univs := [.zero, .succ .zero], binders := [] }
  let ind0 : WInd := { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 1, ctors := [] }
  let nestedIPrj := mutMemberProjAddr hFn bNestedAddr 0 (.indc ind0)
  let contIPrj := mutMemberProjAddr hFn bContAddr 0 (.indc ind0)
  let mkProjWC (info : WConstInfo) : WConstant :=
    { info, sharing := [], refs := [], univs := [], binders := [] }
  let recPrimary : WRec :=
    { k := false, isUnsafe := false, lvls := 0, params := 0, indices := 0, motives := 2, minors := 0,
      typ := .all (.sort 0) (.all (.sort 0) (.all (.ref 0 .nil) (.sort 0))), rules := [] }
  let recAux : WRec :=
    { k := false, isUnsafe := false, lvls := 0, params := 0, indices := 0, motives := 2, minors := 0,
      typ := .all (.sort 0) (.all (.sort 0) (.all (.ref 1 .nil) (.sort 0))), rules := [] }
  let recMs : List WMutConst := [.recr recPrimary, .recr recAux]
  let recC : WConstant :=
    { info := .muts recMs, sharing := [], refs := [nestedIPrj, contIPrj], univs := [.zero], binders := [] }
  let stBase : LoadedEnv :=
    recordLoadedConst { addr := bNestedAddr, c := mkIndBlk (.sort 1), hintTag := 0 }
      (recordLoadedConst { addr := nestedIPrj, c := mkProjWC (.iPrj 0 bNestedAddr), hintTag := 0 }
        (recordLoadedConst { addr := bContAddr, c := mkIndBlk (.sort 1), hintTag := 0 }
          (recordLoadedConst { addr := contIPrj, c := mkProjWC (.iPrj 0 bContAddr), hintTag := 0 }
            { (default : LoadedEnv) with assumedSet := addrSetInsert .empty bContAddr })))
  let stBound : LoadedEnv :=
    recordLoadedConst { addr := recBlkAddr, c := recC, hintTag := 0 } stBase
  let stAssumedRecAndOwner : LoadedEnv :=
    { stBound with
      assumedSet := addrSetInsert (addrSetInsert stBound.assumedSet bNestedAddr) recBlkAddr }
  -- 1. Registered nested multi-recr block passes even though auxiliary major `bContAddr` is assumed
  allMutsRecsMajorNoAsm default hFn stBound recBlkAddr recC recMs &&
  allMutsRecsMajorOk default hFn stBound recBlkAddr recC true recMs &&
  -- 2. Unregistered / rogue multi-recr block fails closed
  !allMutsRecsMajorNoAsm default hFn stBase recBlkAddr recC recMs &&
  !allMutsRecsMajorNoAsm default hFn stBound rogueBlkAddr recC recMs &&
  !allMutsRecsMajorOk default hFn stBase recBlkAddr recC true recMs &&
  !allMutsRecsMajorOk default hFn stBound rogueBlkAddr recC true recMs &&
  -- 3. Assumed owner with assumed rec block (not promoted) fails closed when `checkAssumed = true`
  !allMutsRecsMajorOk default hFn stAssumedRecAndOwner recBlkAddr recC true recMs

-- IX-10 regression control: constructor `cidx` MUST equal its 0-based position in `ind.ctors`
-- across both walked (`convertWCtors` / `convertMutsIndBlock`) and assumed
-- (`convertAssumedCtors` / `buildAssumedMutsIndCis`) paths.
#guard
  let rec hAcc (a b : Nat) : ByteList → Nat × Nat
    | .nil => (a, b)
    | .cons x xs => hAcc ((a * 131 + x + 1) % 4294967291) ((b * 257 + x + 7) % 4294967291) xs
  let hFn : ByteList → DigestWords := fun bs =>
    let p := hAcc 19 23 bs
    { w0 := p.1, w1 := p.2, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let blkAddr : DigestWords := { w0 := 601, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let mkCtor (cidx : Nat) : WCtor :=
    { isUnsafe := false, lvls := 0, cidx, params := 0, fields := 0,
      listedModes := false, fieldModes := .nil, typ := .recur 0 .nil }
  let c0 := mkCtor 0
  let c1 := mkCtor 1
  let c2 := mkCtor 2
  let mkBlk (ctors : List WCtor) : WConstant × List WMutConst :=
    let ind : WInd :=
      { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 1, ctors }
    let recRules : List WRecRule := ctors.map (fun _ => { fields := 0, rhs := .sort 0 })
    let r : WRec :=
      { k := false, isUnsafe := false, lvls := 0, params := 0, indices := 0, motives := 1, minors := ctors.length,
        typ := .all (.recur 0 .nil) (.sort 0), rules := recRules }
    let ms : List WMutConst := [.indc ind, .recr r]
    ({ info := .muts ms, sharing := [], refs := [], univs := [.zero, .succ .zero], binders := [] }, ms)
  let (goodC, goodMs) := mkBlk [c0, c1]
  let (badStartC, badStartMs) := mkBlk [c1]
  let (badGapC, badGapMs) := mkBlk [c0, c2]
  let (badDupC, badDupMs) := mkBlk [c0, c0]
  let st : LoadedEnv := default
  (convertMutsIndBlock default hFn st none blkAddr goodC goodMs).isSome &&
  (buildAssumedMutsIndCis default hFn st blkAddr goodC goodMs .empty).isSome &&
  (convertMutsIndBlock default hFn st none blkAddr badStartC badStartMs).isNone &&
  (buildAssumedMutsIndCis default hFn st blkAddr badStartC badStartMs .empty).isNone &&
  (convertMutsIndBlock default hFn st none blkAddr badGapC badGapMs).isNone &&
  (buildAssumedMutsIndCis default hFn st blkAddr badGapC badGapMs .empty).isNone &&
  (convertMutsIndBlock default hFn st none blkAddr badDupC badDupMs).isNone &&
  (buildAssumedMutsIndCis default hFn st blkAddr badDupC badDupMs .empty).isNone

-- Uniform checked inductive installer negative controls in `planDeclCisFinal` (`checkBlockFast`):
-- 1. `Foo (α : Sort u) : Sort u | mk (a : α) : Foo α` with large eliminator REJECTS (Gate G5),
--    while small eliminator ACCEPTS.
-- 2. `MColor` / `MOther` with self-referential bare-rec rule `MColor.rec m1 m2 r b o MColor.r` REJECTS (#645),
--    while honest `MColor` / `MOther` ACCEPTS.
#guard
  let fooK : Key .anon := .id (addressOfWords 701 0 0 0 0 0 0 0)
  let fooMkK : Key .anon := .id (addressOfWords 702 0 0 0 0 0 0 0)
  let fooRecK : Key .anon := .id (addressOfWords 703 0 0 0 0 0 0 0)
  let u0 : Level := .param 0
  let v1 : Level := .param 1
  let fooTy : Ix.Kernel.Expr .anon := .forallE (.sort u0) (.sort u0) default
  let fooApp0 : Ix.Kernel.Expr .anon := .app (.const fooK [u0]) (.bvar 0)
  let fooApp1 : Ix.Kernel.Expr .anon := .app (.const fooK [u0]) (.bvar 1)
  let fooMkTy : Ix.Kernel.Expr .anon := .forallE (.sort u0) (.forallE (.bvar 0) fooApp1 default) default
  let mkFooRec (large : Bool) : ConstantInfo .anon :=
    let rlps := if large then [1, 0] else [0]
    let mlvl := if large then v1 else .zero
    let motTy : Ix.Kernel.Expr .anon := .forallE fooApp0 (.sort mlvl) default
    let mkApp : Ix.Kernel.Expr .anon := .app (.app (.const fooMkK [u0]) (.bvar 2)) (.bvar 0)
    let minTy : Ix.Kernel.Expr .anon := .forallE (.bvar 1) (.app (.bvar 1) mkApp) default
    let recTy : Ix.Kernel.Expr .anon :=
      .forallE (.sort u0) (.forallE motTy (.forallE minTy (.forallE (.app (.const fooK [u0]) (.bvar 2)) (.app (.bvar 2) (.bvar 0)) default) default) default) default
    let rhs : Ix.Kernel.Expr .anon :=
      .lam (.sort u0) (.lam motTy (.lam minTy (.lam (.bvar 2) (.app (.bvar 1) (.bvar 0)) default) default) default) default
    .recInfo ⟨fooRecK, rlps, recTy⟩ 3 3 [{ ctor := fooMkK, nfields := 1, ctorParams := 0, fire := .inert, rhs := rhs }]
  let fooSmall : Declaration .anon :=
    .indDecl [.indInfo ⟨fooK, [0], fooTy⟩ {}, .ctorInfo ⟨fooMkK, [0], fooMkTy⟩ 1 1, mkFooRec false] 1
  let fooBig : Declaration .anon :=
    .indDecl [.indInfo ⟨fooK, [0], fooTy⟩ {}, .ctorInfo ⟨fooMkK, [0], fooMkTy⟩ 1 1, mkFooRec true] 1
  let acc0 : PlanAcc := { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] }
  let mcK : Key .anon := .id (addressOfWords 711 0 0 0 0 0 0 0)
  let moK : Key .anon := .id (addressOfWords 712 0 0 0 0 0 0 0)
  let mcR : Key .anon := .id (addressOfWords 713 0 0 0 0 0 0 0)
  let mcB : Key .anon := .id (addressOfWords 714 0 0 0 0 0 0 0)
  let moX : Key .anon := .id (addressOfWords 715 0 0 0 0 0 0 0)
  let mcRecK : Key .anon := .id (addressOfWords 716 0 0 0 0 0 0 0)
  let moRecK : Key .anon := .id (addressOfWords 717 0 0 0 0 0 0 0)
  let t1 : Ix.Kernel.Expr .anon := .sort (.succ .zero)
  let mcE : Ix.Kernel.Expr .anon := .const mcK []
  let moE : Ix.Kernel.Expr .anon := .const moK []
  let motC : Ix.Kernel.Expr .anon := .forallE mcE (.sort (.param 0)) default
  let motO : Ix.Kernel.Expr .anon := .forallE moE (.sort (.param 0)) default
  let minR : Ix.Kernel.Expr .anon := .app (.bvar 1) (.const mcR [])
  let minB : Ix.Kernel.Expr .anon := .app (.bvar 2) (.const mcB [])
  let minX : Ix.Kernel.Expr .anon := .app (.bvar 2) (.const moX [])
  let wrapPre (e : Ix.Kernel.Expr .anon) (isLam : Bool) : Ix.Kernel.Expr .anon :=
    if isLam then
      .lam motC (.lam motO (.lam minR (.lam minB (.lam minX e default) default) default) default) default
    else
      .forallE motC (.forallE motO (.forallE minR (.forallE minB (.forallE minX e default) default) default) default) default
  let mcRecTy := wrapPre (.forallE mcE (.app (.bvar 5) (.bvar 0)) default) false
  let moRecTy := wrapPre (.forallE moE (.app (.bvar 4) (.bvar 0)) default) false
  let selfCallR : Ix.Kernel.Expr .anon :=
    .app (.app (.app (.app (.app (.app (.const mcRecK [.param 0]) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)) (.const mcR [])
  let mcHonestRec : ConstantInfo .anon :=
    .recInfo ⟨mcRecK, [0], mcRecTy⟩ 5 5
      [{ ctor := mcR, nfields := 0, ctorParams := 0, fire := .inert, rhs := wrapPre (.bvar 2) true },
       { ctor := mcB, nfields := 0, ctorParams := 0, fire := .inert, rhs := wrapPre (.bvar 1) true }]
  let mcForgedRec : ConstantInfo .anon :=
    .recInfo ⟨mcRecK, [0], mcRecTy⟩ 5 5
      [{ ctor := mcR, nfields := 0, ctorParams := 0, fire := .inert, rhs := wrapPre selfCallR true },
       { ctor := mcB, nfields := 0, ctorParams := 0, fire := .inert, rhs := wrapPre (.bvar 1) true }]
  let moRec : ConstantInfo .anon :=
    .recInfo ⟨moRecK, [0], moRecTy⟩ 5 5
      [{ ctor := moX, nfields := 0, ctorParams := 0, fire := .inert, rhs := wrapPre (.bvar 0) true }]
  let mcHonest : Declaration .anon :=
    .indDecl [.indInfo ⟨mcK, [], t1⟩ {}, .indInfo ⟨moK, [], t1⟩ {},
              .ctorInfo ⟨mcR, [], mcE⟩ 0 0, .ctorInfo ⟨mcB, [], mcE⟩ 0 0, .ctorInfo ⟨moX, [], moE⟩ 0 0,
              mcHonestRec, moRec] 0
  let mcForged : Declaration .anon :=
    .indDecl [.indInfo ⟨mcK, [], t1⟩ {}, .indInfo ⟨moK, [], t1⟩ {},
              .ctorInfo ⟨mcR, [], mcE⟩ 0 0, .ctorInfo ⟨mcB, [], mcE⟩ 0 0, .ctorInfo ⟨moX, [], moE⟩ 0 0,
              mcForgedRec, moRec] 0
  (planDeclCisFinal false acc0 fooSmall).isSome &&
  (planDeclCisFinal false acc0 fooBig).isNone &&
  (planDeclCisFinal false acc0 mcHonest).isSome &&
  (planDeclCisFinal false acc0 mcForged).isNone

/-! ## Section 11: Shared Step Driver (`W1 S8-a`) & Advice-Free Plain Decoder (`D8 §1.1`) -/

/-- Shared step-list execution driver parameterized by an initial `FinalEnv` (`W1 S8-a`).
Both `runInterleavedWith` (via `mkFinalEnvWithPrim`) and `runCertifiedKernelTrie` (via
`mkFinalEnv` on `[.owned ds pre]`) factor through this single step executor. -/
def runStepsFrom (ctx0 : FinalEnv .anon) (ev : Evidences .anon)
    (planned : List (ConstantInfo .anon)) (steps : List InterleavedStep) :
    Option (FinalEnv .anon × Env .anon) :=
  match execInterleavedFinalLoop ev (ctx0, 0, Env.empty) steps with
  | none => none
  | some (ctx', limit', env') =>
    match Nat.beq limit' planned.length with
    | true => some (ctx', env')
    | false => none

/-- Unified step-list execution driver (`D8 §1.1`, `W1 S8-a`): instantiates `runStepsFrom`
at `mkFinalEnvWithPrim prim (mkFinalTrie planned) 0`, matching the exact back half of
`runInterleavedWith` and (up to `FinalEnvCapsEquiv`, proved in `Soundness.lean`) of
`runCertifiedKernelTrie`. -/
def runSteps (prim : PrimEnable) (ev : Evidences .anon)
    (planned : List (ConstantInfo .anon)) (steps : List InterleavedStep) :
    Option (FinalEnv .anon × Env .anon) :=
  runStepsFrom (mkFinalEnvWithPrim prim (mkFinalTrie planned) 0) ev planned steps

/-- Extract the kernel `ConstantInfo` list of a plain decoded singleton `Declaration`.
Opaque declarations install as `.axiomInfo` (erasing proof/opaque bodies), and quotient
declarations install `BasisKind.quotK.declsA`, matching `StoredFromDecl`. -/
def plainDeclConsts : Declaration .anon → List (ConstantInfo .anon)
  | .defnDecl cv val hint => [.defnInfo cv val hint]
  | .thmDecl cv val => [.thmInfo cv val]
  | .opaqueDecl cv _ => [.axiomInfo cv]
  | .axiomDecl cv => [.axiomInfo cv]
  | .quotDecl _ _ => BasisKind.quotK.declsA
  | .basisDecl kind => kind.declsA
  | .indDecl cis _ => cis

/-- Advice-free plain singleton decoder (`D8 §1.1`): decodes a singleton `WConstant`
(`.defn`, `.axio`, `.quot`) using `modelKeys = .empty` and a canonical fixed hint
(`.opaque`; reducibility hints are channel-3 advice erased by `Installs`). -/
def plainSingleton (rt : WRoleTable) (blobs : BlobTrie) (a : DigestWords) (c : WConstant) :
    List (ConstantInfo .anon) :=
  match wSingletonToDeclPre rt a c .opaque blobs with
  | none => []
  | some res => plainDeclConsts res.1

/-- Advice-free, fallback-free constructor-key lookup for a recursor's major inductive (`D8 §1.1`, `§2.3`).
Reads strictly from the authenticated `consts` trie with zero fallback and zero advice. -/
def plainCtorKeysOfRecMajor (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (consts : ConstTrie) (recC : WConstant) (r : WRec) : Option (List (Key .anon)) :=
  match wRecMajorIndAddr? recC r with
  | none => none
  | some majorIPrjAddr =>
    match constTrieLookup consts majorIPrjAddr with
    | none => none
    | some iPrjLC =>
      match iPrjLC.c.info with
      | .iPrj mPos mBlock =>
        match constTrieLookup consts mBlock with
        | none => none
        | some blkLC =>
          match blkLC.c.info with
          | .muts mMs =>
            match nthMutIndc? mPos mMs with
            | none => none
            | some mInd => some (wCtorKeys rt hashWordsFn mBlock mPos mInd.ctors)
          | _ => none
      | _ => none

/-- Advice-free level-parameter count lookup for a recursor's major inductive (`D8 §1.1`). -/
def plainIndLvlsOfRecMajor (consts : ConstTrie) (recC : WConstant) (r : WRec) : Option Nat :=
  match wRecMajorIndAddr? recC r with
  | none => none
  | some majorIPrjAddr =>
    match constTrieLookup consts majorIPrjAddr with
    | none => none
    | some iPrjLC =>
      match iPrjLC.c.info with
      | .iPrj mPos mBlock =>
        match constTrieLookup consts mBlock with
        | none => none
        | some blkLC =>
          match blkLC.c.info with
          | .muts mMs =>
            match nthMutIndc? mPos mMs with
            | none => none
            | some mInd => some mInd.lvls
          | _ => none
      | _ => none

/-- Advice-free plain decoder for a standalone `.recr` record (`D8 §1.1`): uses only
`keyOfAddr rt` and `buildRefKeysTree rt`, reading major inductive metadata from `consts`. -/
def plainStandaloneRec (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (consts : ConstTrie) (blobs : BlobTrie) (a : DigestWords) (c : WConstant) :
    List (ConstantInfo .anon) :=
  match c.info with
  | .recr r =>
    let rKey := keyOfAddr rt a
    let refsTree := buildIdxDigestTree c.refs
    let refKeysTree := buildRefKeysTree rt c.refs
    let recurKeysTree := idxKeyInsert .empty 0 rKey
    match plainIndLvlsOfRecMajor consts c r, plainCtorKeysOfRecMajor rt hashWordsFn consts c r with
    | some indLvls, some cKeys =>
      match convertWRec rKey indLvls cKeys r c.sharing refsTree refKeysTree recurKeysTree c.univs blobs with
      | some ci => [ci]
      | none => []
    | _, _ => []
  | _ => []

/-- Advice-free plain decoder for the inductive members, constructors, and inline recursors of
a `.muts` inductive block (`D8 §1.1`): uses `keyOfAddr rt` and `buildRefKeysTree rt`, with
zero dependence on `modelKeys` or `modelRecBlocks`. -/
def plainIndMembers (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (_consts : ConstTrie) (blobs : BlobTrie) (a : DigestWords) (c : WConstant)
    (ms : List WMutConst) : List (ConstantInfo .anon) :=
  match wMutConstsNoDefn ms with
  | false => []
  | true =>
    let refsTree := buildIdxDigestTree c.refs
    let refKeysTree := buildRefKeysTree rt c.refs
    let recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn a 0 ms)
    let univsTree := buildIdxLevelTree (mapWUnivs c.univs)
    let ctx : ConvCtx := { refsTree, refKeysTree, recurKeysTree, univsTree, blobs }
    let shareTree : IdxExprTree :=
      match c.sharing with
      | [] => .empty
      | _ :: _ => buildSharingTreeAux ctx 0 .empty c.sharing
    let rec collectInds (idx : Nat) : List WMutConst →
        Option (List (ConstantInfo .anon) × List (ConstantInfo .anon) × List (Key .anon) × Nat)
      | [] => some ([], [], [], 0)
      | .indc ind :: rest =>
        let iAddr := mutMemberProjAddr hashWordsFn a idx (.indc ind)
        let iKey := keyOfAddr rt iAddr
        match wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel ind.typ with
        | none => none
        | some kty =>
          match convertWCtors rt hashWordsFn a idx ind.lvls ind.params shareTree ctx ind.ctors with
          | none => none
          | some ctorInfos =>
            match collectInds (Nat.succ idx) rest with
            | none => none
            | some (restInds, restCtors, restCKeys, _) =>
              let cKeys := constantInfoNames ctorInfos
              some (.indInfo ⟨iKey, levelParamsRange ind.lvls, kty⟩ {} :: restInds,
                listAppendConstInfo ctorInfos restCtors, listAppendKey cKeys restCKeys, ind.lvls)
      | .recr _ :: rest => collectInds (Nat.succ idx) rest
      | .defn _ :: _ => none
    match collectInds 0 ms with
    | none => []
    | some (indInfos, ctorInfos, ctorKeys, indLvls) =>
      let rec collectInlineRecs (idx : Nat) : List WMutConst → Option (List (ConstantInfo .anon))
        | [] => some []
        | .recr r :: rest =>
          let rAddr := mutMemberProjAddr hashWordsFn a idx (.recr r)
          let rKey := keyOfAddr rt rAddr
          match convertWRec rKey indLvls ctorKeys r c.sharing refsTree refKeysTree recurKeysTree c.univs blobs,
                collectInlineRecs (Nat.succ idx) rest with
          | some rInfo, some restRs => some (rInfo :: restRs)
          | _, _ => none
        | .indc _ :: rest => collectInlineRecs (Nat.succ idx) rest
        | .defn _ :: _ => none
      match collectInlineRecs 0 ms with
      | none => listAppendConstInfo indInfos ctorInfos
      | some inlineRecs => listAppendConstInfo indInfos (listAppendConstInfo ctorInfos inlineRecs)

/-- Advice-free plain decoder for a `.muts` recursor-family record (`D8 §1.1`): uses
`keyOfAddr rt` and `buildRefKeysTree rt`, resolving `firstIndLvls` from the first recursor's
major (matching `convertLoadedRecLC` and `buildAssumedMutsRecsCis` for nested auxiliary recursors)
and each member's constructor keys from its own major in `consts`. -/
def plainRecFamily (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (consts : ConstTrie) (blobs : BlobTrie) (a : DigestWords) (c : WConstant)
    (ms : List WMutConst) : List (ConstantInfo .anon) :=
  match ms with
  | .recr r0 :: _ =>
    match plainIndLvlsOfRecMajor consts c r0 with
    | none => []
    | some firstIndLvls =>
      let refsTree := buildIdxDigestTree c.refs
      let refKeysTree := buildRefKeysTree rt c.refs
      let recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn a 0 ms)
      let rec go (j : Nat) : List WMutConst → Option (List (ConstantInfo .anon))
        | [] => some []
        | .recr r :: rest =>
          let rAddr := mutMemberProjAddr hashWordsFn a j (.recr r)
          let rKey := keyOfAddr rt rAddr
          match plainCtorKeysOfRecMajor rt hashWordsFn consts c r with
          | some cKeys =>
            match convertWRec rKey firstIndLvls cKeys r c.sharing refsTree refKeysTree recurKeysTree c.univs blobs,
                  go (Nat.succ j) rest with
            | some rInfo, some restRs => some (rInfo :: restRs)
            | _, _ => none
          | none => none
        | _ :: _ => none
      match go 0 ms with
      | none => []
      | some recs => recs
  | _ => []

/-- Advice-free plain decoder for a `.muts` mutual-definition block (`D8 §1.1`): uses
`keyOfAddr rt` and `buildRefKeysTree rt` with canonical fixed hint `.opaque` (erased by
`Installs`). -/
def plainDefnMembers (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (blobs : BlobTrie) (a : DigestWords) (c : WConstant) (ms : List WMutConst) :
    List (ConstantInfo .anon) :=
  let conv : ConvCtx :=
    { refsTree := buildIdxDigestTree c.refs
      refKeysTree := buildRefKeysTree rt c.refs
      recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn a 0 ms)
      univsTree := buildIdxLevelTree (mapWUnivs c.univs)
      blobs }
  let rctx := mkRootConvCtx conv c.binders c.sharing
  let rec go (idx rootOff : Nat) : List WMutConst → Option (List (ConstantInfo .anon))
    | [] => some []
    | .defn d :: rest =>
      let mAddr := mutMemberProjAddr hashWordsFn a idx (.defn d)
      let mKey := keyOfAddr rt mAddr
      let rTyp := convertRootSlotCtx rctx rootOff d.typ
      let rVal := convertRootSlotCtx rctx (Nat.succ rootOff) d.value
      let ciOpt : Option (ConstantInfo .anon) :=
        match rTyp.toExpr?, rVal.toExpr? with
        | some tyE, some valE =>
          match d.kind with
          | .defn =>
            match d.safety with
            | .safe => some (.defnInfo ⟨mKey, levelParamsRange d.lvls, tyE⟩ valE .opaque)
            | .unsaf | .part => none
          | .thm => some (.thmInfo ⟨mKey, levelParamsRange d.lvls, tyE⟩ valE)
          | .opaq =>
            match d.safety with
            | .unsaf => none
            | .safe | .part => some (.axiomInfo ⟨mKey, levelParamsRange d.lvls, tyE⟩)
        | _, _ => none
      match ciOpt, go (Nat.succ idx) (Nat.add rootOff 2) rest with
      | some ci, some restCis => some (ci :: restCis)
      | _, _ => none
    | _ :: _ => none
  match go 0 0 ms with
  | none => []
  | some cis => cis

/-- **Advice-free plain decoder (`D8 §1.1`):** every public constant the authenticated record
at `a` defines before kernel checking. Its **type** takes only the role table, hash function,
and hash-authenticated `consts` / `blobs` tries — no channel-7 `modelKeys`, `adviceSet`,
`modelRecBlocks`, or channel-3 hints can enter it. -/
def plainConstsOf (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (consts : ConstTrie) (blobs : BlobTrie) (a : DigestWords) : List (ConstantInfo .anon) :=
  match constTrieLookup consts a with
  | none => []
  | some lc =>
    match lc.c.info with
    | .defn _ | .axio _ | .quot _ => plainSingleton rt blobs a lc.c
    | .recr _ => plainStandaloneRec rt hashWordsFn consts blobs a lc.c
    | .muts ms =>
      match mutsHasIndc ms, mutsAllRecr ms with
      | true, _ => plainIndMembers rt hashWordsFn consts blobs a lc.c ms
      | false, true => plainRecFamily rt hashWordsFn consts blobs a lc.c ms
      | false, false => plainDefnMembers rt hashWordsFn blobs a lc.c ms
    | .iPrj .. | .cPrj .. | .rPrj .. | .dPrj .. => []

end IxCCAiur.IxVM.ClaimVerify
