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
  /-- Channel-7 model advice records for owned modeled blocks (always treated as owned). -/
  adviceSet : AddrNatTrie := .empty
  /-- Channel-7 modeled-inductive key overrides (`modelAddr ↦ auxKey ... .model / .iota j`). -/
  modelKeys : AddrModelTrie := .empty
  /-- Channel-7 modeled-inductive recursor-family map (`indBlockAddr ↦ recBlockAddr`). -/
  modelRecBlocks : AddrDigestTrie := .empty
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
Enforces `ct.cidx == pos` matching `IxCK/Kernel/Ixon/Reader.lean`. -/
def convertWCtors (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (blockAddr : DigestWords)
    (indIdx : Nat) (shareTree : IdxExprTree) (ctx : ConvCtx)
    (ctors : List WCtor) (pos : Nat := 0) :
    Option (List (ConstantInfo .anon)) :=
  match ctors with
  | [] => some []
  | ct :: rest =>
    match Nat.beq ct.cidx pos with
    | false => none
    | true =>
      let cAddr := mutCtorProjAddr hashWordsFn blockAddr indIdx ct.cidx
      let cKey := keyOfAddr rt cAddr
      match wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel ct.typ with
      | none => none
      | some kty =>
        match convertWCtors rt hashWordsFn blockAddr indIdx shareTree ctx rest (Nat.succ pos) with
        | some restInfos =>
          some (.ctorInfo ⟨cKey, levelParamsRange ct.lvls, kty⟩ ct.params ct.fields :: restInfos)
        | none => none

/-- Convert a recursor's rules paired with its inductive's constructor keys (packed `ConvCtx` + DAG `shareTree`). -/
def convertWRecRules (shareTree : IdxExprTree) (ctx : ConvCtx)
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
        match convertWRecRules shareTree ctx cks rrs with
        | some rest =>
          some ({ ctor := ck, nfields := rr.fields, ctorParams := 0, fire := .inert, rhs := krhs } :: rest)
        | none => none

/-- Convert a `WRec` (either standalone or inside a `muts` block) into `ConstantInfo.recInfo`
using bottom-up DAG `buildSharingTreeAux` & packed `ConvCtx`. -/
def convertWRec (recKey : Key .anon) (indLvls : Nat)
    (ctorKeys : List (Key .anon)) (r : WRec)
    (sharing : List WExpr) (refsTree : IdxDigestTree) (refKeysTree recurKeysTree : IdxKeyTree)
    (rawUnivs : List WUniv) (blobs : BlobTrie) :
    Option (ConstantInfo .anon) :=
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
    match convertWRecRules shareTree ctx ctorKeys r.rules with
    | none => none
    | some kRules =>
      let majorIdx := r.params + r.motives + r.minors + r.indices
      let rulePrefix := r.params + r.motives + r.minors
      some (.recInfo ⟨recKey, recLevelParams indLvls r.lvls, kty⟩ majorIdx rulePrefix kRules)

def collectStandaloneRecs (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (modelKeys : AddrModelTrie) (indLvls : Nat)
    (ctorKeys : List (Key .anon)) (blobs : BlobTrie) :
    List LoadedConst → Option (List (ConstantInfo .anon))
  | [] => some []
  | lc :: rest =>
    match lc.c.info with
    | .recr r =>
      let rKey := keyOfAddrWith rt modelKeys lc.addr
      let refsTree := buildIdxDigestTree lc.c.refs
      let rRefKeysTree := buildRefKeysTreeWith rt modelKeys lc.c.refs
      let rRecurKeysTree := idxKeyInsert .empty 0 rKey
      match convertWRec rKey indLvls ctorKeys r lc.c.sharing refsTree rRefKeysTree rRecurKeysTree lc.c.univs blobs with
      | none => none
      | some rInfo =>
        match collectStandaloneRecs rt hashWordsFn modelKeys indLvls ctorKeys blobs rest with
        | some restRs => some (rInfo :: restRs)
        | none => none
    | .muts [.recr r] =>
      let rAddr := mutMemberProjAddr hashWordsFn lc.addr 0 (.recr r)
      let rKey := keyOfAddrWith rt modelKeys rAddr
      let refsTree := buildIdxDigestTree lc.c.refs
      let rRefKeysTree := buildRefKeysTreeWith rt modelKeys lc.c.refs
      let rRecurKeysTree := idxKeyInsert .empty 0 rKey
      match convertWRec rKey indLvls ctorKeys r lc.c.sharing refsTree rRefKeysTree rRecurKeysTree lc.c.univs blobs with
      | none => none
      | some rInfo =>
        match collectStandaloneRecs rt hashWordsFn modelKeys indLvls ctorKeys blobs rest with
        | some restRs => some (rInfo :: restRs)
        | none => none
    | _ => none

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

/-- Select standalone recursors for a non-modeled single-former inductive block:
- always retains every owned standalone recursor (preserving `D2′` kernel-checking),
- when both `blockRecs` and owned standalone recursors are empty, picks at most one canonical
  assumed standalone recursor matching `(indLvls, numParams, indIndices, numCtors)` so assumed
  nested-inductive auxiliary recursors targeting a container type (e.g. `Array`) do not collide. -/
def selectStandaloneRecsForInd (assumedSet : AddrNatTrie) (hasBlockRecs : Bool)
    (indLvls numParams indIndices numCtors : Nat) (lcs : List LoadedConst) :
    List LoadedConst :=
  let ownedRecs := filterOwnedStandaloneRecs assumedSet lcs
  match hasBlockRecs with
  | true => ownedRecs
  | false =>
    match ownedRecs with
    | _ :: _ => ownedRecs
    | [] =>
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

def buildSynthRecRules (T : Key .anon) (lps : List LevelParam) (nP nIdx : Nat)
    (tty : Ix.Kernel.Expr .anon)
    (ctors4 : List (Key .anon × Nat × Ix.Kernel.Expr .anon × List Nat))
    (recKey : Key .anon) (rlvls : List Ix.Kernel.Level) (j : Nat) :
    List (Key .anon × Nat × Ix.Kernel.Expr .anon × List Nat) → Option (List (RecRule .anon))
  | [] => some []
  | (cKey, nF, _, _) :: rest =>
    match structRecRhsRFast T lps 0 false nP nIdx tty ctors4 recKey rlvls j with
    | none => none
    | some rhs =>
      match buildSynthRecRules T lps nP nIdx tty ctors4 recKey rlvls (Nat.succ j) rest with
      | none => none
      | some restRs =>
        some ({ ctor := cKey, nfields := nF, ctorParams := 0, fire := .inert,
                rhs := Ix.Kernel.Expr.resetMeta rhs } :: restRs)

def normCtorListForSynth (trie : FinalTrie .anon) (T : Key .anon) (nP : Nat)
    (cs : List (ConstantVal .anon × Nat)) (natOps : Bool := true) :
    Option (List (ConstantVal .anon × Nat)) :=
  match cs with
  | [] => some []
  | (cvC, nF) :: rest =>
    match checkConstantValFast trie cvC natOps with
    | .error _ => none
    | .ok cvCa0 =>
      match normCtorValFast trie T nP nF cvC cvCa0 natOps with
      | .error _ => none
      | .ok cvCa =>
        match normCtorListForSynth trie T nP rest natOps with
        | none => none
        | some restN => some ((cvCa, nF) :: restN)

def synthRecFromParts (cvT : ConstantVal .anon) (tty : Ix.Kernel.Expr .anon)
    (numParams indIndices : Nat) (cs : List (ConstantVal .anon × Nat)) :
    Option (List (ConstantInfo .anon)) :=
  match classifyCtors4 cvT.name cvT.levelParams numParams indIndices cs with
  | none => none
  | some ctors4 =>
    let recKey : Key .anon := .aux cvT.name .recursor
    let rlvls := levelParamsAsLevels cvT.levelParams
    match structRecTyRFast cvT.name cvT.levelParams 0 false numParams indIndices tty ctors4 with
    | none => none
    | some recTy =>
      match buildSynthRecRules cvT.name cvT.levelParams numParams indIndices tty ctors4
              recKey rlvls 0 ctors4 with
      | none => none
      | some rules =>
        let rulePrefix := numParams + 1 + ctors4.length
        let majorIdx := rulePrefix + indIndices
        some [.recInfo ⟨recKey, cvT.levelParams, recTy⟩ majorIdx rulePrefix rules]

/-- Cold normalization fallback for `synthRecIfMissing`: unfolds `def`-hidden inductive
telescopes (e.g. `ObjectProperty D`, `MorphismProperty C`, `Presieve X`, `HomRel`) via
`checkConstantValFast` + `checkSumTeleFast` (`whnfTelescopeFast`), and normalizes `def`-hidden
recursive constructor field domains via `normCtorValFast` when needed. Zero TCB: unmodified
`Ix.Kernel.checkNativeFast` kernel-checks the resulting declaration in full. -/
def synthRecIfMissingFallback (trie : FinalTrie .anon) (cvT : ConstantVal .anon)
    (cs : List (ConstantVal .anon × Nat)) (numParams indIndices : Nat)
    (natOps : Bool := true) :
    Option (List (ConstantInfo .anon)) :=
  let nTele := Nat.add numParams indIndices
  match checkConstantValFast trie cvT natOps with
  | .error _ => none
  | .ok cvTa0 =>
    match checkSumTeleFast trie cvT nTele cvTa0 natOps with
    | .error _ => none
    | .ok (cvTa, _) =>
      let tty := cvTa.type
      match synthRecFromParts cvT tty numParams indIndices cs with
      | some recs => some recs
      | none =>
        let trie1 := trie.overlay (.indInfo cvTa {})
        match normCtorListForSynth trie1 cvT.name numParams cs natOps with
        | none => none
        | some csNorm => synthRecFromParts cvT tty numParams indIndices csNorm

/-- Synthesize a small (`Prop`-eliminating) canonical recursor for a single-former
inductive block whose witness does not reference its recursor (e.g. typeclass
structures `HAdd`, `Add`, `OfNat` or indexed predicate families ending in a `def`).
Unmodified `Ix.Kernel.checkDeclsPure` checks the entire inductive + constructors +
synthesized recursor + projection table (zero TCB). -/
def synthRecIfMissing (trieOpt : Option (FinalTrie .anon))
    (indInfos ctorInfos : List (ConstantInfo .anon))
    (numParams indIndices : Nat) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) :=
  match indInfos with
  | [] => none
  | firstCi :: moreInds =>
    match moreInds with
    | _ :: _ => none
    | [] =>
      match firstCi with
      | .indInfo cvT _ =>
        match basisRecFallback? cvT.name with
        | some bRec => some [bRec]
        | none =>
          let cs := extractCtorList ctorInfos
          let fastOpt : Option (List (ConstantInfo .anon)) :=
            match hasLetFO cvT.type with
            | true => none
            | false => synthRecFromParts cvT cvT.type numParams indIndices cs
          match fastOpt with
          | some recs => some recs
          | none =>
            match trieOpt with
            | none => none
            | some trie => synthRecIfMissingFallback trie cvT cs numParams indIndices natOps
      | .axiomInfo _ | .defnInfo .. | .thmInfo .. | .ctorInfo .. | .recInfo .. | .projInfo _ => none

/-! ### Channel-7 Modeled-Inductive Advice (`Ix/IxVM/Model.lean` & `KernelModeled.lean`) -/

def listAppendWExpr : List WExpr → List WExpr → List WExpr
  | [], ys => ys
  | x :: xs, ys => x :: listAppendWExpr xs ys

/-- `some true` iff `a` in `st.consts` is an inductive type projection (`.iPrj`),
`some false` iff `a` is loaded and NOT `.iPrj`, and `none` (fail closed!) if `a ∉ st.consts`. -/
def addrIsInductive (st : LoadedEnv) (a : DigestWords) : Option Bool :=
  match constTrieLookup st.consts a with
  | none => none
  | some lc =>
    match lc.c.info with
    | .iPrj _ _ => some true
    | _ => some false

/-- Tri-state result of scanning a `WExpr` for a nested external inductive application:
- `.no`: definitively no nested inductive application (every queried container ref was loaded and non-`.iPrj`);
- `.yes`: definitively found a loaded external `.iPrj` applied to an argument mentioning `self`;
- `.missing`: fail-closed sentinel — a queried container ref was absent from `st.consts` (or out-of-bounds/fuel exhausted). -/
inductive NestedScanRes where
  | no
  | yes
  | missing
  deriving BEq, DecidableEq

/-- Worklist check whether any `WExpr` in the stack mentions the block member `(selfPos, selfAddr)`. -/
def wExprMentionsSelfStackFuel (mentionsTree : IdxBoolTree) (refsTree : IdxDigestTree)
    (selfPos : Nat) (selfAddr : DigestWords) : Nat → List WExpr → Bool
  | 0, _ => false
  | _, [] => false
  | fuel + 1, e :: rest =>
    match e with
    | .recur rIdx _ =>
      match Nat.beq rIdx selfPos with
      | true => true
      | false => wExprMentionsSelfStackFuel mentionsTree refsTree selfPos selfAddr fuel rest
    | .ref rIdx _ =>
      let hit := match idxDigestLookup refsTree rIdx with
        | some a => digestWordsEq a selfAddr
        | none => false
      match hit with
      | true => true
      | false => wExprMentionsSelfStackFuel mentionsTree refsTree selfPos selfAddr fuel rest
    | .share i =>
      match idxBoolLookup mentionsTree i with
      | true => true
      | false => wExprMentionsSelfStackFuel mentionsTree refsTree selfPos selfAddr fuel rest
    | .app f a => wExprMentionsSelfStackFuel mentionsTree refsTree selfPos selfAddr fuel (f :: a :: rest)
    | .lam t b => wExprMentionsSelfStackFuel mentionsTree refsTree selfPos selfAddr fuel (t :: b :: rest)
    | .all t b => wExprMentionsSelfStackFuel mentionsTree refsTree selfPos selfAddr fuel (t :: b :: rest)
    | .letE _ args => wExprMentionsSelfStackFuel mentionsTree refsTree selfPos selfAddr fuel (args :: rest)
    | .letTail a b => wExprMentionsSelfStackFuel mentionsTree refsTree selfPos selfAddr fuel (a :: b :: rest)
    | .prj _ tail => wExprMentionsSelfStackFuel mentionsTree refsTree selfPos selfAddr fuel (tail :: rest)
    | .prjTail _ x => wExprMentionsSelfStackFuel mentionsTree refsTree selfPos selfAddr fuel (x :: rest)
    | .sort _ | .var _ | .nat _ | .str _ =>
      wExprMentionsSelfStackFuel mentionsTree refsTree selfPos selfAddr fuel rest

/-- Collect application spine `(head, args)` of a `WExpr`, unsharing `.share` heads via `rawTree`. -/
def collectWExprSpineFuel (rawTree : IdxWExprTree) :
    Nat → WExpr → List WExpr → WExpr × List WExpr
  | 0, e, args => (e, args)
  | fuel + 1, e, args =>
    match e with
    | .share i =>
      match idxWExprLookup rawTree i with
      | some se => collectWExprSpineFuel rawTree fuel se args
      | none => (e, args)
    | .app f a => collectWExprSpineFuel rawTree fuel f (a :: args)
    | other => (other, args)

/-- Worklist syntactic nested-occurrence scan matching `KernelModeled::nested_scan`:
returns `.yes` iff an application `I a⃗` of a loaded external inductive `I` has an argument mentioning
`(selfPos, selfAddr)`, `.missing` (fail-closed) if any queried container ref is absent from `st.consts`
(or out-of-bounds / fuel exhausted), and `.no` otherwise. -/
def wExprHasNestedStackFuel (rawTree : IdxWExprTree) (mentionsTree nestedTree missingTree : IdxBoolTree)
    (refsTree : IdxDigestTree) (st : LoadedEnv) (selfPos : Nat) (selfAddr : DigestWords) :
    Nat → List WExpr → NestedScanRes
  | 0, [] => .no
  | 0, _ :: _ => .missing
  | _ + 1, [] => .no
  | fuel + 1, e :: rest =>
    match e with
    | .share i =>
      match idxBoolLookup nestedTree i with
      | true => .yes
      | false =>
        match idxBoolLookup missingTree i with
        | true => .missing
        | false =>
          wExprHasNestedStackFuel rawTree mentionsTree nestedTree missingTree refsTree st selfPos selfAddr fuel rest
    | .app f a =>
      let (head, args) := collectWExprSpineFuel rawTree wExprDepthFuel (.app f a) []
      let here : NestedScanRes := match head with
        | .ref rIdx _ =>
          match idxDigestLookup refsTree rIdx with
          | none => .missing
          | some ha =>
            match digestWordsEq ha selfAddr with
            | true => .no
            | false =>
              match wExprMentionsSelfStackFuel mentionsTree refsTree selfPos selfAddr wExprDepthFuel args with
              | false => .no
              | true =>
                match addrIsInductive st ha with
                | none => .missing
                | some true => .yes
                | some false => .no
        | _ => .no
      match here with
      | .yes => .yes
      | .missing => .missing
      | .no =>
        let nextStack := match head with
          | .ref _ _ | .recur _ _ | .sort _ | .var _ | .nat _ | .str _ => listAppendWExpr args rest
          | _ => head :: listAppendWExpr args rest
        wExprHasNestedStackFuel rawTree mentionsTree nestedTree missingTree refsTree st selfPos selfAddr fuel nextStack
    | .lam t b =>
      wExprHasNestedStackFuel rawTree mentionsTree nestedTree missingTree refsTree st selfPos selfAddr fuel (t :: b :: rest)
    | .all t b =>
      wExprHasNestedStackFuel rawTree mentionsTree nestedTree missingTree refsTree st selfPos selfAddr fuel (t :: b :: rest)
    | .letE _ args =>
      wExprHasNestedStackFuel rawTree mentionsTree nestedTree missingTree refsTree st selfPos selfAddr fuel (args :: rest)
    | .letTail a b =>
      wExprHasNestedStackFuel rawTree mentionsTree nestedTree missingTree refsTree st selfPos selfAddr fuel (a :: b :: rest)
    | .prj _ tail =>
      wExprHasNestedStackFuel rawTree mentionsTree nestedTree missingTree refsTree st selfPos selfAddr fuel (tail :: rest)
    | .prjTail _ x =>
      wExprHasNestedStackFuel rawTree mentionsTree nestedTree missingTree refsTree st selfPos selfAddr fuel (x :: rest)
    | .sort _ | .var _ | .ref _ _ | .recur _ _ | .nat _ | .str _ =>
      wExprHasNestedStackFuel rawTree mentionsTree nestedTree missingTree refsTree st selfPos selfAddr fuel rest

/-- Peel `n` leading `.all` binders from a `WExpr` (unsharing `.share` & stepping past `.letE`). -/
def peelForallsWExprFuel (rawTree : IdxWExprTree) : Nat → Nat → WExpr → WExpr
  | 0, _, e => e
  | _, 0, e => e
  | fuel + 1, n, e =>
    match e with
    | .share i =>
      match idxWExprLookup rawTree i with
      | some se => peelForallsWExprFuel rawTree fuel n se
      | none => e
    | .all _ b => peelForallsWExprFuel rawTree fuel (Nat.sub n 1) b
    | .letE _ args =>
      match args with
      | .letTail _ tail2 =>
        match tail2 with
        | .letTail _ b => peelForallsWExprFuel rawTree fuel n b
        | _ => e
      | _ => e
    | other => other

/-- Precomputed bottom-up DAG tables for O(|sharing|) fail-closed nested-occurrence detection. -/
structure ModelScanTables where
  rawTree : IdxWExprTree
  mentionsTree : IdxBoolTree
  nestedTree : IdxBoolTree
  missingTree : IdxBoolTree

def buildModelScanTablesAux (refsTree : IdxDigestTree) (st : LoadedEnv)
    (selfPos : Nat) (selfAddr : DigestWords) (idx : Nat) (acc : ModelScanTables) :
    List WExpr → ModelScanTables
  | [] => acc
  | se :: rest =>
    let raw' := idxWExprInsert acc.rawTree idx se
    let m := wExprMentionsSelfStackFuel acc.mentionsTree refsTree selfPos selfAddr wExprDepthFuel [se]
    let n : NestedScanRes := match m with
      | false => .no
      | true =>
        wExprHasNestedStackFuel raw' acc.mentionsTree acc.nestedTree acc.missingTree refsTree st selfPos selfAddr wExprDepthFuel [se]
    let mTree' := match m with | true => idxBoolInsert acc.mentionsTree idx | false => acc.mentionsTree
    let nTree' := match n with | .yes => idxBoolInsert acc.nestedTree idx | .no | .missing => acc.nestedTree
    let missTree' := match n with | .missing => idxBoolInsert acc.missingTree idx | .no | .yes => acc.missingTree
    buildModelScanTablesAux refsTree st selfPos selfAddr (Nat.succ idx)
      { rawTree := raw', mentionsTree := mTree', nestedTree := nTree', missingTree := missTree' } rest

def ctorsHaveNested (scanT : ModelScanTables) (refsTree : IdxDigestTree) (st : LoadedEnv)
    (selfPos : Nat) (selfAddr : DigestWords) (nP : Nat) : List WCtor → Option Bool
  | [] => some false
  | ct :: rest =>
    let body := peelForallsWExprFuel scanT.rawTree wExprDepthFuel nP ct.typ
    let hit : NestedScanRes :=
      match wExprMentionsSelfStackFuel scanT.mentionsTree refsTree selfPos selfAddr wExprDepthFuel [body] with
      | false => .no
      | true =>
        wExprHasNestedStackFuel scanT.rawTree scanT.mentionsTree scanT.nestedTree scanT.missingTree
          refsTree st selfPos selfAddr wExprDepthFuel [body]
    match hit with
    | .yes => some true
    | .missing => none
    | .no => ctorsHaveNested scanT refsTree st selfPos selfAddr nP rest

def findFirstIndc (idx : Nat) : List WMutConst → Option (Nat × WInd)
  | [] => none
  | .indc ind :: _ => some (idx, ind)
  | _ :: rest => findFirstIndc (Nat.succ idx) rest

/-- Whether an inductive block is channel-7 modeled (`some true`), native (`some false`), or
undecidable from the loaded constants (`none`). -/
def blockIsModeled (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) : Option Bool :=
  let nInds := mutsIndcCount ms
  match Nat.ble 2 nInds with
  | true => some true
  | false =>
    match Nat.beq nInds 1 with
    | false => some false
    | true =>
      match findFirstIndc 0 ms with
      | none => none
      | some (pos, ind) =>
        let selfAddr := mutMemberProjAddr hashWordsFn blockAddr pos (.indc ind)
        let refsTree := buildIdxDigestTree c.refs
        let scanT := buildModelScanTablesAux refsTree st pos selfAddr 0
          { rawTree := .empty, mentionsTree := .empty, nestedTree := .empty, missingTree := .empty } c.sharing
        ctorsHaveNested scanT refsTree st pos selfAddr ind.params ind.ctors

/-- Purely syntactic DAG tables for collecting candidate nested-container refs (`ha ≠ selfAddr`
applied to a self-mentioning argument in `ind.ctors`) without reading `st.consts`. -/
structure NestedCandTables where
  rawTree : IdxWExprTree
  mentionsTree : IdxBoolTree

def buildNestedCandTablesAux (refsTree : IdxDigestTree)
    (selfPos : Nat) (selfAddr : DigestWords) (idx : Nat) (acc : NestedCandTables) :
    List WExpr → NestedCandTables
  | [] => acc
  | se :: rest =>
    let raw' := idxWExprInsert acc.rawTree idx se
    let m := wExprMentionsSelfStackFuel acc.mentionsTree refsTree selfPos selfAddr wExprDepthFuel [se]
    let mTree' := match m with | true => idxBoolInsert acc.mentionsTree idx | false => acc.mentionsTree
    buildNestedCandTablesAux refsTree selfPos selfAddr (Nat.succ idx)
      { rawTree := raw', mentionsTree := mTree' } rest

structure NestedCandAcc where
  visitedShare : IdxBoolTree
  seenAddrs : AddrNatTrie
  addrs : List DigestWords

def collectNestedRefsStackFuel (candT : NestedCandTables) (refsTree : IdxDigestTree)
    (selfPos : Nat) (selfAddr : DigestWords) :
    Nat → List WExpr → NestedCandAcc → Option NestedCandAcc
  | 0, [], acc => some acc
  | 0, _ :: _, _ => none
  | _ + 1, [], acc => some acc
  | fuel + 1, e :: rest, acc =>
    match e with
    | .share i =>
      match idxBoolLookup acc.visitedShare i || !idxBoolLookup candT.mentionsTree i with
      | true => collectNestedRefsStackFuel candT refsTree selfPos selfAddr fuel rest acc
      | false =>
        match idxWExprLookup candT.rawTree i with
        | none => none
        | some se =>
          let acc' := { acc with visitedShare := idxBoolInsert acc.visitedShare i }
          collectNestedRefsStackFuel candT refsTree selfPos selfAddr fuel (se :: rest) acc'
    | .app f a =>
      let (head, args) := collectWExprSpineFuel candT.rawTree wExprDepthFuel (.app f a) []
      let accOpt : Option NestedCandAcc := match head with
        | .ref rIdx _ =>
          match idxDigestLookup refsTree rIdx with
          | none => none
          | some ha =>
            match digestWordsEq ha selfAddr with
            | true => some acc
            | false =>
              match wExprMentionsSelfStackFuel candT.mentionsTree refsTree selfPos selfAddr wExprDepthFuel args with
              | false => some acc
              | true =>
                match addrSetContains acc.seenAddrs ha with
                | true => some acc
                | false =>
                  some { acc with
                    seenAddrs := addrSetInsert acc.seenAddrs ha
                    addrs := ha :: acc.addrs }
        | .sort _ | .var _ | .recur _ _ | .prj _ _ | .prjTail _ _ | .str _ | .nat _
        | .app _ _ | .lam _ _ | .all _ _ | .letE _ _ | .letTail _ _ | .share _ => some acc
      match accOpt with
      | none => none
      | some acc' =>
        let nextStack := match head with
          | .ref _ _ | .recur _ _ | .sort _ | .var _ | .nat _ | .str _ => listAppendWExpr args rest
          | _ => head :: listAppendWExpr args rest
        collectNestedRefsStackFuel candT refsTree selfPos selfAddr fuel nextStack acc'
    | .lam t b => collectNestedRefsStackFuel candT refsTree selfPos selfAddr fuel (t :: b :: rest) acc
    | .all t b => collectNestedRefsStackFuel candT refsTree selfPos selfAddr fuel (t :: b :: rest) acc
    | .letE _ args => collectNestedRefsStackFuel candT refsTree selfPos selfAddr fuel (args :: rest) acc
    | .letTail a b => collectNestedRefsStackFuel candT refsTree selfPos selfAddr fuel (a :: b :: rest) acc
    | .prj _ tail => collectNestedRefsStackFuel candT refsTree selfPos selfAddr fuel (tail :: rest) acc
    | .prjTail _ x => collectNestedRefsStackFuel candT refsTree selfPos selfAddr fuel (x :: rest) acc
    | .sort _ | .var _ | .ref _ _ | .recur _ _ | .nat _ | .str _ =>
      collectNestedRefsStackFuel candT refsTree selfPos selfAddr fuel rest acc

def collectCtorsNestedRefs (candT : NestedCandTables) (refsTree : IdxDigestTree)
    (selfPos : Nat) (selfAddr : DigestWords) (nP : Nat) (acc : NestedCandAcc) :
    List WCtor → Option (List DigestWords)
  | [] => some acc.addrs
  | ct :: rest =>
    let body := peelForallsWExprFuel candT.rawTree wExprDepthFuel nP ct.typ
    match wExprMentionsSelfStackFuel candT.mentionsTree refsTree selfPos selfAddr wExprDepthFuel [body] with
    | false => collectCtorsNestedRefs candT refsTree selfPos selfAddr nP acc rest
    | true =>
      match collectNestedRefsStackFuel candT refsTree selfPos selfAddr wExprDepthFuel [body] acc with
      | none => none
      | some acc' => collectCtorsNestedRefs candT refsTree selfPos selfAddr nP acc' rest

/-- Container references of the single inductive of a nested 1-inductive block. -/
def collectNestedContainerRefs (hashWordsFn : ByteList → DigestWords) (blockAddr : DigestWords)
    (c : WConstant) (ms : List WMutConst) : Option (List DigestWords) :=
  match Nat.beq (mutsIndcCount ms) 1 with
  | false => some []
  | true =>
    match findFirstIndc 0 ms with
    | none => none
    | some (pos, ind) =>
      let selfAddr := mutMemberProjAddr hashWordsFn blockAddr pos (.indc ind)
      let refsTree := buildIdxDigestTree c.refs
      let candT := buildNestedCandTablesAux refsTree pos selfAddr 0
        { rawTree := .empty, mentionsTree := .empty } c.sharing
      collectCtorsNestedRefs candT refsTree pos selfAddr ind.params
        { visitedShare := .empty, seenAddrs := .empty, addrs := [] } ind.ctors

/-- Parsed channel-7 outside-reference witness (`Ix/IxVM/Model.lean:556-560`). -/
inductive ModelWitness where
  | basisRole (x : DigestWords)
  | depPath (x : DigestWords) (steps : List Nat)
  | containerRec (x : DigestWords) (steps : List Nat)
  | memberProj (x : DigestWords) (steps : List Nat) (idx : Nat) (c1 : Nat)
  deriving BEq, DecidableEq

def parseTagN0SmallList : Nat → ByteList → Option (List Nat × ByteList)
  | 0, s => some ([], s)
  | n + 1, s =>
    let p := parseTagN0Small s
    match p.ok with
    | false => none
    | true =>
      match parseTagN0SmallList n p.rest with
      | none => none
      | some (restVals, rem) => some (p.val :: restVals, rem)

def parseModelWitnessList : Nat → ByteList → Option (List ModelWitness × ByteList)
  | 0, s => some ([], s)
  | n + 1, s =>
    let pAddr := parseAddrWords s
    match pAddr.ok with
    | false => none
    | true =>
      let pKind := parseU8 pAddr.rest
      match pKind.ok with
      | false => none
      | true =>
        let k := pKind.val
        match Nat.beq k 0 with
        | true =>
          match parseModelWitnessList n pKind.rest with
          | none => none
          | some (ws, rem) => some (.basisRole pAddr.addr :: ws, rem)
        | false =>
          match Nat.beq k 1 || Nat.beq k 2 with
          | true =>
            let pLen := parseTagN0Small pKind.rest
            match pLen.ok with
            | false => none
            | true =>
              match parseTagN0SmallList pLen.val pLen.rest with
              | none => none
              | some (steps, afterSteps) =>
                let w : ModelWitness :=
                  match Nat.beq k 1 with
                  | true => .depPath pAddr.addr steps
                  | false => .containerRec pAddr.addr steps
                match parseModelWitnessList n afterSteps with
                | none => none
                | some (ws, rem) => some (w :: ws, rem)
          | false =>
            match Nat.beq k 3 with
            | true =>
              let pLen := parseTagN0Small pKind.rest
              match pLen.ok with
              | false => none
              | true =>
                match parseTagN0SmallList pLen.val pLen.rest with
                | none => none
                | some (steps, afterSteps) =>
                  let pIdx := parseTagN0Small afterSteps
                  match pIdx.ok with
                  | false => none
                  | true =>
                    let pC1 := parseTagN0Small pIdx.rest
                    match pC1.ok with
                    | false => none
                    | true =>
                      match parseModelWitnessList n pC1.rest with
                      | none => none
                      | some (ws, rem) =>
                        some (.memberProj pAddr.addr steps pIdx.val pC1.val :: ws, rem)
            | false => none

/-- Parsed header of a channel-7 modeled-inductive advice payload (`Ix/IxVM/Model.lean:552-563`). -/
structure ParseModelPayloadHead where
  ok : Bool
  recBlock : DigestWords
  advice : List DigestWords
  witnesses : List ModelWitness := []
  tail : ByteList
  deriving BEq, DecidableEq

def parseModelPayloadHead (bs : ByteList) : ParseModelPayloadHead :=
  let fail : ParseModelPayloadHead :=
    { ok := false, recBlock := zeroDigestWords, advice := [], witnesses := [], tail := bs }
  let pRec := parseAddrWords bs
  match pRec.ok with
  | false => fail
  | true =>
    let pNA := parseTagN0Small pRec.rest
    match pNA.ok with
    | false => fail
    | true =>
      let pAdv := parseAddrWordsList pNA.val pNA.rest
      match pAdv.ok with
      | false => fail
      | true =>
        let pNW := parseTagN0Small pAdv.rest
        match pNW.ok with
        | false => fail
        | true =>
          match parseModelWitnessList pNW.val pNW.rest with
          | none => fail
          | some (ws, rem) =>
            { ok := true, recBlock := pRec.addr, advice := pAdv.vals, witnesses := ws, tail := rem }

structure ParseModelPayloadWitnessHead where
  ok : Bool
  recBlock : DigestWords
  advice : List DigestWords
  witnesses : List ModelWitness
  deriving BEq, DecidableEq

def parseModelPayloadWitnessHead (bs : ByteList) : ParseModelPayloadWitnessHead :=
  let fail : ParseModelPayloadWitnessHead :=
    { ok := false, recBlock := zeroDigestWords, advice := [], witnesses := [] }
  let pRec := parseAddrWords bs
  match pRec.ok with
  | false => fail
  | true =>
    let pNA := parseTagN0Small pRec.rest
    match pNA.ok with
    | false => fail
    | true =>
      let pAdv := parseAddrWordsList pNA.val pNA.rest
      match pAdv.ok with
      | false => fail
      | true =>
        let pNW := parseTagN0Small pAdv.rest
        match pNW.ok with
        | false => fail
        | true =>
          match parseModelWitnessList pNW.val pNW.rest with
          | none => fail
          | some (ws, _) =>
            { ok := true, recBlock := pRec.addr, advice := pAdv.vals, witnesses := ws }

/-- Parsed model-address tail of a channel-7 payload (`typeModels`, `ctorModels`, `recModels`, `iotas`, `tail`). -/
structure ParseModelPayloadTail where
  ok : Bool
  typeModels : List DigestWords
  ctorModels : List DigestWords
  recModels : List DigestWords
  iotas : List DigestWords
  tail : ByteList
  deriving BEq, DecidableEq

def parseModelPayloadTail (numInds totalCtors numRecs totalRules : Nat) (s : ByteList) :
    ParseModelPayloadTail :=
  let fail : ParseModelPayloadTail :=
    { ok := false, typeModels := [], ctorModels := [], recModels := [], iotas := [], tail := s }
  let pT := parseAddrWordsList numInds s
  match pT.ok with
  | false => fail
  | true =>
    let pC := parseAddrWordsList totalCtors pT.rest
    match pC.ok with
    | false => fail
    | true =>
      let pR := parseAddrWordsList numRecs pC.rest
      match pR.ok with
      | false => fail
      | true =>
        let pI := parseAddrWordsList totalRules pR.rest
        match pI.ok with
        | false => fail
        | true =>
          { ok := true, typeModels := pT.vals, ctorModels := pC.vals,
            recModels := pR.vals, iotas := pI.vals, tail := pI.rest }

/-- Metadata for one recursor in a channel-7 `recBlock` family. -/
structure ModelRecMeta where
  key : Key .anon
  numRules : Nat
  isLarge : Bool

def sumModelRecRules : List ModelRecMeta → Nat
  | [] => 0
  | m :: rest => Nat.add m.numRules (sumModelRecRules rest)

def collectBlockTypeAndCtorKeysAux (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (idx : Nat) :
    List WMutConst → List (Key .anon) × List (Key .anon)
  | [] => ([], [])
  | .indc ind :: rest =>
    let iKey := keyOfAddr rt (mutMemberProjAddr hashWordsFn blockAddr idx (.indc ind))
    let rec goCtors : List WCtor → List (Key .anon)
      | [] => []
      | ct :: cs => keyOfAddr rt (mutCtorProjAddr hashWordsFn blockAddr idx ct.cidx) :: goCtors cs
    let (restT, restC) := collectBlockTypeAndCtorKeysAux rt hashWordsFn blockAddr (Nat.succ idx) rest
    (iKey :: restT, listAppendKey (goCtors ind.ctors) restC)
  | _ :: rest => collectBlockTypeAndCtorKeysAux rt hashWordsFn blockAddr (Nat.succ idx) rest
where
  listAppendKey : List (Key .anon) → List (Key .anon) → List (Key .anon)
    | [], ys => ys
    | x :: xs, ys => x :: listAppendKey xs ys

def collectRecBlockMeta (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (recBlock : DigestWords) (indLvls : Nat) (recC : WConstant) : Option (List ModelRecMeta) :=
  match recC.info with
  | .recr r =>
    some [{ key := keyOfAddr rt recBlock, numRules := r.rules.length,
            isLarge := Nat.beq r.lvls (Nat.succ indLvls) }]
  | .muts rms =>
    let rec go (j : Nat) : List WMutConst → Option (List ModelRecMeta)
      | [] => some []
      | .recr r :: rest =>
        let rAddr := mutMemberProjAddr hashWordsFn recBlock j (.recr r)
        let entry : ModelRecMeta :=
          { key := keyOfAddr rt rAddr, numRules := r.rules.length,
            isLarge := Nat.beq r.lvls (Nat.succ indLvls) }
        match go (Nat.succ j) rest with
        | some rs => some (entry :: rs)
        | none => none
      | _ :: _ => none
    go 0 rms
  | _ => none

/-- Validate a single channel-7 model slot address (contained in `advSet`, disjoint from `asmSet`,
distinct from `blockAddr`/`recBlock`, and not already mapped in `acc`) and insert `entry`. -/
def insertModelSlot (advSet asmSet : AddrNatTrie) (blockAddr recBlock : DigestWords)
    (acc : AddrModelTrie) (a : DigestWords) (entry : ModelKeyEntry) : Option AddrModelTrie :=
  match addrSetContains advSet a && !addrSetContains asmSet a &&
        !digestWordsEq a blockAddr && !digestWordsEq a recBlock with
  | false => none
  | true =>
    match addrModelLookup acc a with
    | some _ => none
    | none => some (addrModelInsert acc a entry)

def insertSimpleModels (advSet asmSet : AddrNatTrie) (blockAddr recBlock : DigestWords)
    (acc : AddrModelTrie) (ks : List (Key .anon)) (as : List DigestWords) : Option AddrModelTrie :=
  match ks with
  | [] =>
    match as with
    | [] => some acc
    | _ :: _ => none
  | k :: ks' =>
    match as with
    | [] => none
    | a :: as' =>
      match insertModelSlot advSet asmSet blockAddr recBlock acc a
          { key := auxKey k .model, remapLarge := false, indLvls := 0 } with
      | none => none
      | some acc' => insertSimpleModels advSet asmSet blockAddr recBlock acc' ks' as'

def insertOneRecIotas (advSet asmSet : AddrNatTrie) (blockAddr recBlock : DigestWords)
    (acc : AddrModelTrie) (rKey : Key .anon)
    (isLarge : Bool) (indLvls : Nat) (j : Nat) :
    Nat → List DigestWords → Option (AddrModelTrie × List DigestWords)
  | 0, iotas => some (acc, iotas)
  | rem + 1, a :: rest =>
    let entry : ModelKeyEntry :=
      { key := auxKey (auxKey rKey .model) (.iota j), remapLarge := isLarge, indLvls := indLvls }
    match insertModelSlot advSet asmSet blockAddr recBlock acc a entry with
    | none => none
    | some acc' =>
      insertOneRecIotas advSet asmSet blockAddr recBlock acc' rKey isLarge indLvls (Nat.succ j) rem rest
  | _ + 1, [] => none

def insertRecAndIotaModels (advSet asmSet : AddrNatTrie) (blockAddr recBlock : DigestWords)
    (acc : AddrModelTrie) (indLvls : Nat) :
    List ModelRecMeta → List DigestWords → List DigestWords → Option AddrModelTrie
  | [], [], [] => some acc
  | m :: ms, rm :: rms, iotas =>
    match insertModelSlot advSet asmSet blockAddr recBlock acc rm
        { key := auxKey m.key .model, remapLarge := m.isLarge, indLvls := indLvls } with
    | none => none
    | some acc1 =>
      match insertOneRecIotas advSet asmSet blockAddr recBlock acc1 m.key m.isLarge indLvls 0 m.numRules iotas with
      | none => none
      | some (acc2, restIotas) =>
        insertRecAndIotaModels advSet asmSet blockAddr recBlock acc2 indLvls ms rms restIotas
  | _, _, _ => none

def insertProjModelPairsAux (advSet asmSet : AddrNatTrie) (blockAddr recBlock : DigestWords)
    (acc : AddrModelTrie) (tKey : Key .anon) (i : Nat) :
    List DigestWords → Option AddrModelTrie
  | [] => some acc
  | pAddr :: ioAddr :: rest =>
    let pKey := projModelName tKey i
    match insertModelSlot advSet asmSet blockAddr recBlock acc pAddr
        { key := pKey, remapLarge := false, indLvls := 0 } with
    | none => none
    | some acc1 =>
      match insertModelSlot advSet asmSet blockAddr recBlock acc1 ioAddr
          { key := auxKey pKey .projIota, remapLarge := false, indLvls := 0 } with
      | none => none
      | some acc2 => insertProjModelPairsAux advSet asmSet blockAddr recBlock acc2 tKey (Nat.succ i) rest
  | [_] => none

def nthWUniv? : List WUniv → Nat → Option WUniv
  | [], _ => none
  | u :: _, 0 => some u
  | _ :: rest, n + 1 => nthWUniv? rest n

def wUnivIsNotZero : WUniv → Bool
  | .zero => false
  | .var _ => false
  | .succ _ => true
  | .max a b => wUnivIsNotZero a || wUnivIsNotZero b
  | .imax _ b => wUnivIsNotZero b

def wIndTypeSortNever (c : WConstant) (nParams : Nat) (e : WExpr) : Bool :=
  match wStripAllFuel c.sharing (Nat.succ c.sharing.length) nParams e with
  | none => false
  | some body =>
    match body with
    | .sort uIdx =>
      match nthWUniv? c.univs uIdx with
      | some u => wUnivIsNotZero u
      | none => false
    | .var _ | .ref .. | .recur .. | .prj .. | .prjTail .. | .str _ | .nat _
    | .app .. | .lam .. | .all .. | .letE .. | .letTail .. | .share _ => false

def insertProjModelsLoop (advSet asmSet : AddrNatTrie) (blockAddr recBlock : DigestWords)
    (c : WConstant) (acc : AddrModelTrie)
    (typeKeys : List (Key .anon)) (ms : List WMutConst) (tail : ByteList) :
    Option AddrModelTrie :=
  match ms with
  | [] =>
    match tail with
    | .nil => some acc
    | .cons _ _ => none
  | m :: restMs =>
    match m with
    | .indc ind =>
      match typeKeys with
      | [] => none
      | tKey :: restKeys =>
        let eligFields : Option Nat :=
          match Nat.beq ind.indices 0 && wIndTypeSortNever c ind.params ind.typ with
          | false => none
          | true =>
            match ind.ctors with
            | [] => none
            | ct :: moreCtors =>
              match moreCtors with
              | _ :: _ => none
              | [] =>
                match Nat.beq ct.lvls ind.lvls && Nat.beq ct.params ind.params && Nat.blt 0 ct.fields with
                | true => some ct.fields
                | false => none
        match eligFields with
        | none => insertProjModelsLoop advSet asmSet blockAddr recBlock c acc restKeys restMs tail
        | some nF =>
          match tail with
          | .nil => none
          | .cons _ _ =>
            let pProjs := parseAddrWordsList (Nat.add nF nF) tail
            match pProjs.ok with
            | false => none
            | true =>
              match insertProjModelPairsAux advSet asmSet blockAddr recBlock acc tKey 0 pProjs.vals with
              | none => none
              | some acc' => insertProjModelsLoop advSet asmSet blockAddr recBlock c acc' restKeys restMs pProjs.rest
    | .defn _ => insertProjModelsLoop advSet asmSet blockAddr recBlock c acc typeKeys restMs tail
    | .recr _ => insertProjModelsLoop advSet asmSet blockAddr recBlock c acc typeKeys restMs tail

/-- For every projection-eligible member (single-constructor, 0-index, non-`Prop`, `fields > 0`,
matching `Ix/IxVM/Model.lean:ixonMemberProjEligible` for both single- and multi-type mutual blocks)
whose channel-7 payload carries trailing `(proj_i, proj_i.iota)` pairs, validate each slot and
register its key override in `modelKeys`. Fails closed (`none`) if a non-empty trailing section is
truncated or has unconsumed trailing bytes. -/
def insertProjModelsIfPresent (advSet asmSet : AddrNatTrie) (blockAddr recBlock : DigestWords)
    (c : WConstant) (acc : AddrModelTrie)
    (typeKeys : List (Key .anon)) (ms : List WMutConst) (tail : ByteList) :
    Option AddrModelTrie :=
  match tail with
  | .nil => some acc
  | .cons _ _ => insertProjModelsLoop advSet asmSet blockAddr recBlock c acc typeKeys ms tail

def addrSetInsertList (acc : AddrNatTrie) : List DigestWords → AddrNatTrie
  | [] => acc
  | d :: rest => addrSetInsertList (addrSetInsert acc d) rest

def indBlockHasPriorModelsInTrie (trie : FinalTrie .anon) : List (ConstantInfo .anon) → Bool
  | [] => true
  | ci :: rest =>
    match ci with
    | .indInfo cv _ =>
      match indexedFind? trie 0 (auxKey cv.name .model) with
      | some (.defnInfo _ _ _) => indBlockHasPriorModelsInTrie trie rest
      | some (.axiomInfo _) | some (.thmInfo ..) | some (.indInfo ..)
      | some (.ctorInfo ..) | some (.recInfo ..) | some (.projInfo _) | none => false
    | .axiomInfo _ | .defnInfo .. | .thmInfo .. | .ctorInfo .. | .recInfo .. | .projInfo _ =>
      indBlockHasPriorModelsInTrie trie rest

def indDeclHasPriorModelsInTrie (trie : FinalTrie .anon) : Declaration .anon → Bool
  | .indDecl block _ => indBlockHasPriorModelsInTrie trie block
  | .axiomDecl _ | .defnDecl .. | .thmDecl .. | .opaqueDecl .. | .basisDecl _ | .quotDecl .. => true

def indBlockHasPriorModelsInSeen (seenDefns : KeyTrie .anon Bool) :
    List (ConstantInfo .anon) → Bool
  | [] => true
  | ci :: rest =>
    match ci with
    | .indInfo cv _ =>
      match seenDefns.contains (auxKey cv.name .model) with
      | true => indBlockHasPriorModelsInSeen seenDefns rest
      | false => false
    | .axiomInfo _ | .defnInfo .. | .thmInfo .. | .ctorInfo .. | .recInfo .. | .projInfo _ =>
      indBlockHasPriorModelsInSeen seenDefns rest

def indDeclHasPriorModelsInSeen (seenDefns : KeyTrie .anon Bool) :
    Declaration .anon → Bool
  | .indDecl block _ => indBlockHasPriorModelsInSeen seenDefns block
  | .axiomDecl _ | .defnDecl .. | .thmDecl .. | .opaqueDecl .. | .basisDecl _ | .quotDecl .. => true

def recordSeenModelDefn (modelKeys : AddrModelTrie) (addr : DigestWords)
    (d : Declaration .anon) (seen : KeyTrie .anon Bool) : KeyTrie .anon Bool :=
  match addrModelLookup modelKeys addr with
  | none => seen
  | some _ =>
    match d with
    | .defnDecl cv _ _ => seen.insert cv.name true
    | .axiomDecl _ | .thmDecl .. | .opaqueDecl .. | .basisDecl _ | .indDecl .. | .quotDecl .. => seen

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

/-- True iff `e` mentions any key in `ks`. -/
def exprMentionsAnyKey (ks : List (Key .anon)) : Ix.Kernel.Expr .anon → Bool
  | .bvar _ | .sort _ | .lit _ => false
  | .fvar _ ty => exprMentionsAnyKey ks ty
  | .const k _ => keyListContainsFO ks k
  | .app f a => exprMentionsAnyKey ks f || exprMentionsAnyKey ks a
  | .lam t b _ => exprMentionsAnyKey ks t || exprMentionsAnyKey ks b
  | .forallE t b _ => exprMentionsAnyKey ks t || exprMentionsAnyKey ks b
  | .letE t v b _ => exprMentionsAnyKey ks t || exprMentionsAnyKey ks v || exprMentionsAnyKey ks b
  | .proj s _ e => keyListContainsFO ks s || exprMentionsAnyKey ks e

def bindersMentionAnyKey (ks : List (Key .anon)) :
    List (Ix.Kernel.Expr .anon × BinderMeta) → Bool
  | [] => false
  | p :: rest => exprMentionsAnyKey ks p.1 || bindersMentionAnyKey ks rest

def exprListMentionsAnyKey (ks : List (Key .anon)) : List (Ix.Kernel.Expr .anon) → Bool
  | [] => false
  | e :: rest => exprMentionsAnyKey ks e || exprListMentionsAnyKey ks rest

/-- Strip all leading `.lam` binders, counting them and rejecting any binder domain that
mentions a key in `recKeys`. -/
def stripAllLamsCount (recKeys : List (Key .anon)) (k : Nat) :
    Ix.Kernel.Expr .anon → Option (Nat × Ix.Kernel.Expr .anon)
  | .lam dom body _ =>
    match exprMentionsAnyKey recKeys dom with
    | true => none
    | false => stripAllLamsCount recKeys (Nat.succ k) body
  | e => some (k, e)

/-- True iff `es` is exactly `[.bvar (top - 1), ..., .bvar (top - count)]`. -/
def isBvarRangeRev (top : Nat) : Nat → List (Ix.Kernel.Expr .anon) → Bool
  | 0, [] => true
  | 0, _ :: _ => false
  | _ + 1, [] => false
  | count + 1, e :: rest =>
    let hi := Nat.sub top 1
    match e with
    | .bvar idx =>
      match Nat.beq idx hi with
      | true => isBvarRangeRev hi count rest
      | false => false
    | .fvar .. | .sort _ | .const .. | .app .. | .lam .. | .forallE ..
    | .letE .. | .lit _ | .proj .. => false

def splitTakeExpr : Nat → List (Ix.Kernel.Expr .anon) →
    Option (List (Ix.Kernel.Expr .anon) × List (Ix.Kernel.Expr .anon))
  | 0, xs => some ([], xs)
  | _ + 1, [] => none
  | n + 1, x :: xs =>
    match splitTakeExpr n xs with
    | none => none
    | some p => some (x :: p.1, p.2)

def splitInitLastExpr : List (Ix.Kernel.Expr .anon) →
    Option (List (Ix.Kernel.Expr .anon) × Ix.Kernel.Expr .anon)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: rest =>
    match splitInitLastExpr (y :: rest) with
    | none => none
    | some p => some (x :: p.1, p.2)

/-- Verify one inductive-hypothesis argument of a modeled recursor rule has Lean 4's canonical
shape `λ a⃗, R' p⃗' e⃗ (x_j a⃗)` where `R' ∈ recKeys` at `rlvls`, `p⃗'` are the lifted `rP` prefix
variables, `a⃗` binder domains and `e⃗` indices do not mention `recKeys`, and the major premise
is strictly a constructor field variable `x_j` applied to `a⃗`. Returns `some j` (`0 ≤ j < nF`). -/
def checkOneCanonicalIH (recKeys : List (Key .anon)) (rlvls : List Ix.Kernel.Level)
    (rP nF : Nat) (ih : Ix.Kernel.Expr .anon) : Option Nat :=
  match stripAllLamsCount recKeys 0 ih with
  | none => none
  | some pLam =>
    let k := pLam.1
    let ihBody := pLam.2
    match ihBody.getAppFn with
    | .const calleeKey calleeLvls =>
      match keyListContainsFO recKeys calleeKey && levelListEqFO calleeLvls rlvls with
      | false => none
      | true =>
        let ihArgs := ihBody.getAppArgsFast
        match splitTakeExpr rP ihArgs with
        | none => none
        | some pSplit =>
          match isBvarRangeRev (Nat.add (Nat.add k nF) rP) rP pSplit.1 with
          | false => none
          | true =>
            match splitInitLastExpr pSplit.2 with
            | none => none
            | some pTail =>
              match exprListMentionsAnyKey recKeys pTail.1 with
              | true => none
              | false =>
                let major := pTail.2
                match major.getAppFn with
                | .bvar mv =>
                  match Nat.ble k mv && Nat.blt mv (Nat.add k nF) with
                  | false => none
                  | true =>
                    match isBvarRangeRev k k major.getAppArgsFast with
                    | false => none
                    | true => some (Nat.sub (Nat.sub nF 1) (Nat.sub mv k))
                | .fvar .. | .sort _ | .const .. | .app .. | .lam .. | .forallE ..
                | .letE .. | .lit _ | .proj .. => none
    | .bvar _ | .fvar .. | .sort _ | .app .. | .lam .. | .forallE ..
    | .letE .. | .lit _ | .proj .. => none

def checkCanonicalIHList (recKeys : List (Key .anon)) (rlvls : List Ix.Kernel.Level)
    (rP nF minNext : Nat) : List (Ix.Kernel.Expr .anon) → Bool
  | [] => true
  | ih :: rest =>
    match checkOneCanonicalIH recKeys rlvls rP nF ih with
    | none => false
    | some fIdx =>
      match Nat.ble minNext fIdx with
      | false => false
      | true => checkCanonicalIHList recKeys rlvls rP nF (Nat.succ fIdx) rest

/-- Verify one modeled recursor rule has Lean 4's canonical shape
`λ p⃗ m⃗ h⃗ x⃗, h_s x⃗ (λ a⃗, R' p⃗ m⃗ h⃗ e⃗ (x_j a⃗))…`, returning `some s` (`0 ≤ s < minorBound`).
Blocks self-referential rules (e.g. `MColor.rec ... MColor.r`) and non-subterm recursive calls. -/
def modeledRuleCanonicalSlot? (recKeys : List (Key .anon)) (rlvls : List Ix.Kernel.Level)
    (rP minorBound : Nat) (rule : RecRule .anon) : Option Nat :=
  let nF := rule.nfields
  match stripLamsFO (Nat.add rP nF) rule.rhs with
  | none => none
  | some pLam =>
    match bindersMentionAnyKey recKeys pLam.1 with
    | true => none
    | false =>
      let body := pLam.2
      match body.getAppFn with
      | .bvar minorIdx =>
        match Nat.ble nF minorIdx && Nat.blt minorIdx (Nat.add nF minorBound) with
        | false => none
        | true =>
          let args := body.getAppArgsFast
          match splitTakeExpr nF args with
          | none => none
          | some pSplit =>
            match isBvarRangeRev nF nF pSplit.1 with
            | false => none
            | true =>
              match checkCanonicalIHList recKeys rlvls rP nF 0 pSplit.2 with
              | false => none
              | true => some (Nat.sub (Nat.sub (Nat.add nF minorBound) 1) minorIdx)
      | .fvar .. | .sort _ | .const .. | .app .. | .lam .. | .forallE ..
      | .letE .. | .lit _ | .proj .. => none

def modeledRulesCanonicalLoop (recKeys : List (Key .anon)) (rlvls : List Ix.Kernel.Level)
    (rP minorBound : Nat) (seen : List Nat) : List (RecRule .anon) → Option (List Nat)
  | [] => some seen
  | rule :: rest =>
    match modeledRuleCanonicalSlot? recKeys rlvls rP minorBound rule with
    | none => none
    | some slot =>
      match natListContainsFO seen slot with
      | true => none
      | false => modeledRulesCanonicalLoop recKeys rlvls rP minorBound (slot :: seen) rest

def collectRecKeys : List (ConstantInfo .anon) → List (Key .anon)
  | [] => []
  | .recInfo cv _ _ _ :: rest => cv.name :: collectRecKeys rest
  | .axiomInfo _ :: rest | .defnInfo .. :: rest | .thmInfo .. :: rest
  | .indInfo .. :: rest | .ctorInfo .. :: rest | .projInfo _ :: rest => collectRecKeys rest

def modeledRecInfosCanonicalLoop (recKeys : List (Key .anon)) (nP numRecs : Nat)
    (exactMinorsOpt : Option Nat) (seen : List Nat) : List (ConstantInfo .anon) → Bool
  | [] => true
  | ci :: rest =>
    match ci with
    | .recInfo cv _ rP rules =>
      let minorBoundOpt : Option Nat :=
        match exactMinorsOpt with
        | some nMin =>
          match Nat.ble nMin rP with
          | true => some nMin
          | false => none
        | none =>
          match Nat.ble (Nat.add nP numRecs) rP with
          | true => some (Nat.sub rP (Nat.add nP numRecs))
          | false => none
      match minorBoundOpt with
      | none => false
      | some minorBound =>
        match modeledRulesCanonicalLoop recKeys (levelParamsAsLevels cv.levelParams) rP minorBound seen rules with
        | none => false
        | some seen' => modeledRecInfosCanonicalLoop recKeys nP numRecs exactMinorsOpt seen' rest
    | .axiomInfo _ | .defnInfo .. | .thmInfo .. | .indInfo .. | .ctorInfo .. | .projInfo _ =>
      modeledRecInfosCanonicalLoop recKeys nP numRecs exactMinorsOpt seen rest

def wRecsFamilyShapeLoop (nP nM nMin : Nat) : List WMutConst → Bool
  | [] => true
  | .recr r :: rest =>
    Nat.beq r.params nP && Nat.beq r.motives nM && Nat.beq r.minors nMin &&
    wRecsFamilyShapeLoop nP nM nMin rest
  | .indc _ :: _ | .defn _ :: _ => false

def wRecsFamilyMinors? (rms : List WMutConst) : Option Nat :=
  match rms with
  | [] => none
  | .recr r0 :: rest =>
    match Nat.beq r0.motives rms.length && wRecsFamilyShapeLoop r0.params r0.motives r0.minors rest with
    | true => some r0.minors
    | false => none
  | .indc _ :: _ | .defn _ :: _ => none

def convertModelRecBlock (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (recBlock : DigestWords) (indLvls : Nat) :
    Option (List (ConstantInfo .anon)) :=
  match constTrieLookup st.consts recBlock with
  | none => none
  | some recLC =>
    let rRefsTree := buildIdxDigestTree recLC.c.refs
    let rRefKeysTree := buildRefKeysTreeWith rt st.modelKeys recLC.c.refs
    match recLC.c.info with
    | .recr r =>
      match Nat.beq r.motives 1 with
      | false => none
      | true =>
        let rKey := keyOfAddrWith rt st.modelKeys recBlock
        let rRecurKeysTree := idxKeyInsert .empty 0 rKey
        match ctorKeysOfRecMajor rt hashWordsFn st recLC.c r with
        | none => none
        | some cKeys =>
          match convertWRec rKey indLvls cKeys r recLC.c.sharing rRefsTree rRefKeysTree rRecurKeysTree recLC.c.univs st.blobs with
          | none => none
          | some rInfo =>
            match modeledRecInfosCanonicalLoop [rKey] r.params 1 (some r.minors) [] [rInfo] with
            | true => some [rInfo]
            | false => none
    | .muts rms =>
      match wRecsFamilyMinors? rms with
      | none => none
      | some nMin =>
        let rRecurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn recBlock 0 rms)
        let rec go (j : Nat) : List WMutConst → Option (List (ConstantInfo .anon))
          | [] => some []
          | .recr r :: rest =>
            let rAddr := mutMemberProjAddr hashWordsFn recBlock j (.recr r)
            let rKey := keyOfAddrWith rt st.modelKeys rAddr
            match ctorKeysOfRecMajor rt hashWordsFn st recLC.c r with
            | none => none
            | some cKeys =>
              match convertWRec rKey indLvls cKeys r recLC.c.sharing rRefsTree rRefKeysTree rRecurKeysTree recLC.c.univs st.blobs,
                    go (Nat.succ j) rest with
              | some rInfo, some restRs => some (rInfo :: restRs)
              | _, _ => none
          | _ :: _ => none
        match go 0 rms with
        | none => none
        | some recs =>
          match modeledRecInfosCanonicalLoop (collectRecKeys recs) 0 rms.length (some nMin) [] recs with
          | true => some recs
          | false => none
    | _ => none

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

/-- True iff every owned standalone recursor in `lcs` matches `expected` (`recBlock`). -/
def ownedStandaloneRecsMatchBlock (assumedSet : AddrNatTrie) (expected : DigestWords) :
    List LoadedConst → Bool
  | [] => true
  | lc :: rest =>
    match addrSetContains assumedSet lc.addr with
    | true => ownedStandaloneRecsMatchBlock assumedSet expected rest
    | false =>
      match digestWordsEq lc.addr expected with
      | true => ownedStandaloneRecsMatchBlock assumedSet expected rest
      | false => false

def allIndOwnedRecsMatchBlock (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (blockAddr recBlock : DigestWords) (idx : Nat) : List WMutConst → Bool
  | [] => true
  | .indc ind :: rest =>
    let iAddr := mutMemberProjAddr hashWordsFn blockAddr idx (.indc ind)
    match ownedStandaloneRecsMatchBlock st.assumedSet recBlock (recsTrieLookup st.recsByMajor iAddr) with
    | false => false
    | true => allIndOwnedRecsMatchBlock hashWordsFn st blockAddr recBlock (Nat.succ idx) rest
  | .recr _ :: rest => allIndOwnedRecsMatchBlock hashWordsFn st blockAddr recBlock (Nat.succ idx) rest
  | .defn _ :: _ => false

/-- Convert a `muts` inductive block (host-parameterized `hashWordsFn`).
Fails closed (`none`) if any `.defn` appears in `ms`, or if a modeled block has any rogue owned
standalone recursor outside `recBlock`. -/
def convertMutsIndBlock (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (trieOpt : Option (FinalTrie .anon)) (blockAddr : DigestWords)
    (c : WConstant) (ms : List WMutConst) (natOps : Bool := true) : Option (Declaration .anon) :=
  match wMutConstsNoDefn ms with
  | false => none
  | true =>
    let refsTree := buildIdxDigestTree c.refs
    let refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
    let recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn blockAddr 0 ms)
    let univsTree := buildIdxLevelTree (mapWUnivs c.univs)
    let ctx : ConvCtx := { refsTree, refKeysTree, recurKeysTree, univsTree, blobs := st.blobs }
    let shareTree : IdxExprTree :=
      match c.sharing with
      | [] => .empty
      | _ :: _ => buildSharingTreeAux ctx 0 .empty c.sharing
    let rec collectInds (idx : Nat) : List WMutConst →
        Option (List (ConstantInfo .anon) × List (ConstantInfo .anon) × List (Key .anon) × Nat × Nat × Nat × DigestWords)
      | [] => some ([], [], [], 0, 0, 0, zeroDigestWords)
      | .indc ind :: rest =>
        let iAddr := mutMemberProjAddr hashWordsFn blockAddr idx (.indc ind)
        let iKey := keyOfAddr rt iAddr
        match wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel ind.typ with
        | none => none
        | some kty =>
          match convertWCtors rt hashWordsFn blockAddr idx shareTree ctx ind.ctors with
          | none => none
          | some ctorInfos =>
            match collectInds (Nat.succ idx) rest with
            | none => none
            | some (restInds, restCtors, restCKeys, _, _, _, _) =>
              let cKeys := constantInfoNames ctorInfos
              some (.indInfo ⟨iKey, levelParamsRange ind.lvls, kty⟩ {} :: restInds,
                listAppendConstInfo ctorInfos restCtors, listAppendKey cKeys restCKeys,
                ind.params, ind.indices, ind.lvls, iAddr)
      | .recr _ :: rest => collectInds (Nat.succ idx) rest
      | .defn _ :: _ => none
    match collectInds 0 ms with
    | none => none
    | some (indInfos, ctorInfos, ctorKeys, numParams, indIndices, indLvls, firstIndAddr) =>
      match addrDigestLookup st.modelRecBlocks blockAddr with
      | some recBlock =>
        match mutsHasRecr ms with
        | true => none
        | false =>
          match allIndOwnedRecsMatchBlock hashWordsFn st blockAddr recBlock 0 ms with
          | false => none
          | true =>
            match convertModelRecBlock rt hashWordsFn st recBlock indLvls with
          | none => none
          | some modelRecs =>
            some (.indDecl (listAppendConstInfo indInfos (listAppendConstInfo ctorInfos modelRecs)) numParams)
      | none =>
        let rec collectBlockRecs (idx : Nat) : List WMutConst → Option (List (ConstantInfo .anon))
          | [] => some []
          | .recr r :: rest =>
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
          let rawStandaloneLCs := recsTrieLookup st.recsByMajor firstIndAddr
          let hasBlockRecs := match blockRecs with | [] => false | _ :: _ => true
          let standaloneLCs := selectStandaloneRecsForInd st.assumedSet hasBlockRecs
            indLvls numParams indIndices ctorKeys.length rawStandaloneLCs
          match collectStandaloneRecs rt hashWordsFn st.modelKeys indLvls ctorKeys st.blobs standaloneLCs with
          | none => none
          | some extRecs =>
            let allRecs := listAppendConstInfo blockRecs extRecs
            match allRecs with
            | [] =>
              match synthRecIfMissing trieOpt indInfos ctorInfos numParams indIndices natOps with
              | some sRecs =>
                some (.indDecl (listAppendConstInfo indInfos (listAppendConstInfo ctorInfos sRecs)) numParams)
              | none => none
            | _ :: _ =>
              some (.indDecl (listAppendConstInfo indInfos (listAppendConstInfo ctorInfos allRecs)) numParams)

/-- Whether a `.muts` block is the canonical `PUnit` basis block. -/
def isCanonicalPUnitMutsBlock (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (trieOpt : Option (FinalTrie .anon)) (blockAddr : DigestWords)
    (c : WConstant) (ms : List WMutConst) (natOps : Bool := true) : Bool :=
  match wMutConstsNoDefn ms with
  | false => false
  | true =>
    match convertMutsIndBlock rt hashWordsFn st trieOpt blockAddr c ms natOps with
    | none => false
    | some d =>
      match d with
      | .indDecl block nP =>
        match Nat.beq nP 0 with
        | false => false
        | true =>
          match basisPinHitFO block with
          | some .punitK => true
          | _ => false
      | _ => false

/-- Convert a `muts` definition block (host-parameterized `hashWordsFn`, with Ixon v5 `BinderBlock` pre-annotation). -/
def convertMutsDefnBlock (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) :
    Option (List (Declaration .anon) × Bool) :=
  let conv : ConvCtx :=
    { refsTree := buildIdxDigestTree c.refs
      refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
      recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn blockAddr 0 ms)
      univsTree := buildIdxLevelTree (mapWUnivs c.univs)
      blobs := st.blobs }
  let rctx := mkRootConvCtx conv c.binders false 0 c.sharing
  let rec go (idx rootOff : Nat) : List WMutConst → Option (List (Declaration .anon) × Bool)
    | [] => some ([], true)
    | .defn d :: rest =>
      let mAddr := mutMemberProjAddr hashWordsFn blockAddr idx (.defn d)
      let mKey := keyOfAddrWith rt st.modelKeys mAddr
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
        let rctx := mkRootConvCtx conv lc.c.binders false 0 lc.c.sharing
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
                let rctx := mkRootConvCtx conv blc.c.binders false 0 blc.c.sharing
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
    let refKeysTree := buildRefKeysTreeWith rt .empty blkC.refs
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
    let refKeysTree := buildRefKeysTreeWith rt .empty recC.refs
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
      refKeysTree := buildRefKeysTreeWith rt .empty c.refs
      recurKeysTree := idxKeyInsert .empty 0 selfKey
      univsTree := buildIdxLevelTree (mapWUnivs c.univs)
      blobs := .empty }
  let rctx := mkRootConvCtx conv [] false 0 c.sharing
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
        refKeysTree := buildRefKeysTreeWith rt .empty c.refs
        recurKeysTree := idxKeyInsert .empty 0 selfKey
        univsTree := buildIdxLevelTree (mapWUnivs c.univs)
        blobs := .empty }
    let rctx := mkRootConvCtx conv [] false 0 c.sharing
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

/-- Peel `nP` leading parameter Pis and check whether any of the next `nF` field domains
syntactically mentions `T` (first-order `is_rec` scan matching `nativeRawRec`). -/
def ctorFieldMentionsConstFields (T : Key .anon) : Nat → Ix.Kernel.Expr .anon → Bool
  | 0, _ => false
  | rem + 1, .forallE dom body _ =>
    match exprMentionsConstFO T dom with
    | true => true
    | false => ctorFieldMentionsConstFields T rem body
  | _ + 1, _ => false

def ctorFieldMentionsConst (T : Key .anon) : Nat → Nat → Ix.Kernel.Expr .anon → Bool
  | 0, nF, e => ctorFieldMentionsConstFields T nF e
  | nP + 1, nF, .forallE _ body _ => ctorFieldMentionsConst T nP nF body
  | _ + 1, _, _ => false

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
(extracts `(lvls, pins)` directly from `tyA`, zero channel-7 advice needed). -/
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
  tKey : Key .anon
  indLvls : Nat
  nParams : Nat
  nIndices : Nat
  ctorKeys : List (Key .anon)
  singleFormer : Bool

/-- Resolve only the major inductive `.muts` block address of a recursor (without running
`blockIsModeled*`), so `findAssumedModeledMajors*` can preload candidate container refs first. -/
def wRecMajorIndBlockAddr? (st : LoadedEnv) (recC : WConstant) (r : WRec) : Option DigestWords :=
  match wRecMajorIndAddr? recC r with
  | none => none
  | some majorIPrjAddr =>
    match constTrieLookup st.consts majorIPrjAddr with
    | none => none
    | some iPrjLC =>
      match iPrjLC.c.info with
      | .iPrj _ mBlock => some mBlock
      | _ => none

def findFirstMutsRecBlockAddr? (st : LoadedEnv) (recC : WConstant) :
    List WMutConst → Option DigestWords
  | [] => none
  | .recr r :: rest =>
    match wRecMajorIndBlockAddr? st recC r with
    | some blk => some blk
    | none => findFirstMutsRecBlockAddr? st recC rest
  | _ :: rest => findFirstMutsRecBlockAddr? st recC rest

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
            match nthMutIndc? mPos mMs with
            | none => none
            | some mInd =>
              let sfOpt : Option Bool :=
                match Nat.beq (mutsIndcCount mMs) 1 with
                | false => some false
                | true =>
                  match blockIsModeled hashWordsFn st mBlock blkLC.c mMs with
                  | none => none
                  | some isMod => some (!isMod)
              match sfOpt with
              | none => none
              | some sf =>
                some {
                  blockAddr := mBlock
                  tKey := keyOfAddr rt (mutMemberProjAddr hashWordsFn mBlock mPos (.indc mInd))
                  indLvls := mInd.lvls
                  nParams := mInd.params
                  nIndices := mInd.indices
                  ctorKeys := wCtorKeys rt hashWordsFn mBlock mPos mInd.ctors
                  singleFormer := sf
                }
          | _ => none
      | _ => none

/-- Convert & stamp `RecRule` list for an assumed recursor (`ctorParams`, `fire`, `paramsBlind`, `recRuleBits`). -/
def buildAssumedRecRules
    (trie₀ trieRule : FinalTrie .anon)
    (rctx : RootConvCtx)
    (rKey : Key .anon) (kty : Ix.Kernel.Expr .anon)
    (majorIdx rulePrefix : Nat) (singleFormer : Bool)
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
              match recRulePlainFO kty majorIdx rulePrefix cnP cvj.levelParams with
              | true => .plain
              | false =>
                match nestedRuleShapeAssumed kty majorIdx rulePrefix cnP with
                | some (lvls, pins) => .nested lvls pins
                | none => .inert
            let blind :=
              match fire with
              | .plain => singleFormer
              | .nested _ _ | .inert => false
            let rl0 : RecRule .anon :=
              { ctor := cKey, nfields := rr.fields, ctorParams := cnP,
                fire := fire, rhs := krhs, paramsBlind := blind }
            let rl := recRuleBitsIdx trie₀ rKey rl0
            match buildAssumedRecRules trie₀ trieRule rctx rKey kty majorIdx rulePrefix singleFormer
                    (Nat.succ rootIdx) cks rrs natOps with
            | some rest => some (rl :: rest)
            | none => none
          | .axiomInfo _ | .defnInfo .. | .thmInfo .. | .indInfo .. | .recInfo .. | .projInfo _ => none

/-- **F44 Gap 2:** Normalize a 1-inductive non-modeled type telescope: O(1) fast path via
`stripPisFO`, falling back to `checkSumTeleFast` on `def`-aliased inductive telescopes. -/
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

/-- **F44 Gap 3:** Normalize a 1-inductive non-modeled constructor type: O(1) fast path when
`!ctorFieldMentionsConst`, falling back to `normCtorValFast` on `def`-hidden recursive domains. -/
def normAssumedCtor (trie : FinalTrie .anon) (T : Key .anon) (nP nF : Nat)
    (cvC : ConstantVal .anon) (natOps : Bool := true) : Option (ConstantVal .anon) :=
  match ctorFieldMentionsConst T nP nF cvC.type with
  | false => some cvC
  | true =>
    match normCtorValFast trie T nP nF cvC cvC natOps with
    | .ok cvCa => some cvCa
    | .error _ => none

def normAssumedCtorList (trie : FinalTrie .anon) (T : Key .anon) (natOps : Bool := true) :
    List (ConstantVal .anon × Nat × Nat) → Option (List (ConstantVal .anon × Nat × Nat))
  | [] => some []
  | (cvC, nP, nF) :: rest =>
    match normAssumedCtor trie T nP nF cvC natOps with
    | none => none
    | some cvCa =>
      match normAssumedCtorList trie T natOps rest with
      | none => none
      | some restN => some ((cvCa, nP, nF) :: restN)

def lookupAssumedCtorsA (trie : FinalTrie .anon) (nP : Nat) :
    List (Key .anon) → Option (List (ConstantVal .anon × Nat))
  | [] => some []
  | cKey :: rest =>
    match indexedFind? trie 0 cKey with
    | none => none
    | some ci =>
      match ci with
      | .ctorInfo cvC cnP cnF =>
        match Nat.beq cnP nP with
        | false => none
        | true =>
          match lookupAssumedCtorsA trie nP rest with
          | none => none
          | some restCs => some ((cvC, cnF) :: restCs)
      | .axiomInfo _ | .defnInfo .. | .thmInfo .. | .indInfo .. | .recInfo .. | .projInfo _ => none

def buildNativeRecRhss (T : Key .anon) (lps : List LevelParam) (elim : LevelParam)
    (large : Bool) (nP nIdx : Nat) (tty : Ix.Kernel.Expr .anon)
    (ctors4 : List (Key .anon × Nat × Ix.Kernel.Expr .anon × List Nat))
    (recC : Key .anon) (rlvls : List Ix.Kernel.Level) :
    Nat → Nat → Option (List (Ix.Kernel.Expr .anon))
  | 0, _ => some []
  | k + 1, j =>
    match structRecRhsRFast T lps elim large nP nIdx tty ctors4 recC rlvls j with
    | none => none
    | some rhs =>
      match buildNativeRecRhss T lps elim large nP nIdx tty ctors4 recC rlvls k (Nat.succ j) with
      | none => none
      | some rest => some (rhs :: rest)

/-- **F44 Gap 4:** Build the exact canonical native recursor `ConstantInfo.recInfo` for a
1-inductive non-modeled family `(tKey, indLvls, nP, nIdx, ctorKeys)` using `IxCK`'s
`classifyFixKindsFast`, `nativeCtors4FO`, `structRecTyRFast`, `structRecRhsRFast`,
`allRecRulePlain`, and `sumRulesIdx` — bit-for-bit identical to `IxCK.checkNativeFast`. -/
def buildAssumedNativeRecCi (trie : FinalTrie .anon)
    (tKey rKey : Key .anon) (indLvls nP nIdx : Nat)
    (ctorKeys : List (Key .anon)) (r : WRec) : Option (List (ConstantInfo .anon)) :=
  match Nat.beq r.motives 1 && Nat.beq r.params nP && Nat.beq r.indices nIdx &&
        Nat.beq r.rules.length ctorKeys.length &&
        (Nat.beq r.lvls indLvls || Nat.beq r.lvls (Nat.succ indLvls)) with
  | false => none
  | true =>
    match indexedFind? trie 0 tKey with
    | none => none
    | some ciT =>
      match ciT with
      | .indInfo cvTa _ =>
        match stripPisFO (Nat.add nP nIdx) cvTa.type with
        | none => none
        | some sp =>
          match sp.2 with
          | .sort resSort =>
            match lookupAssumedCtorsA trie nP ctorKeys with
            | none => none
            | some ctorsA =>
              let large := Nat.beq r.lvls (Nat.succ indLvls)
              match large && !resSort.isNeverZero && Nat.ble 2 ctorsA.length with
              | true => none
              | false =>
                match classifyFixKindsFast tKey cvTa.levelParams nP nIdx ctorsA with
                | .error _ => none
                | .ok kinds =>
                  let ctors4 := nativeCtors4FO ctorsA kinds
                  let elim : LevelParam := match large with | true => indLvls | false => 0
                  let rlps := recLevelParams indLvls r.lvls
                  match structRecTyRFast tKey cvTa.levelParams elim large nP nIdx cvTa.type ctors4 with
                  | none => none
                  | some recTy =>
                    let rulePrefix := Nat.add (Nat.add nP 1) ctorsA.length
                    let majorIdx := Nat.add rulePrefix nIdx
                    match allRecRulePlain recTy majorIdx rulePrefix nP ctorsA with
                    | false => none
                    | true =>
                      match buildNativeRecRhss tKey cvTa.levelParams elim large nP nIdx cvTa.type ctors4
                              rKey (levelParamsToLevels rlps) ctors4.length 0 with
                      | none => none
                      | some rhss =>
                        let cvRa : ConstantVal .anon := ⟨rKey, rlps, recTy⟩
                        let rules := sumRulesIdx trie rKey nP majorIdx rulePrefix recTy ctorsA rhss
                        some [.recInfo cvRa majorIdx rulePrefix rules]
          | .bvar _ | .fvar .. | .const .. | .app .. | .lam .. | .forallE .. | .letE .. | .lit _ | .proj .. =>
            none
      | .axiomInfo _ | .defnInfo .. | .thmInfo .. | .ctorInfo .. | .recInfo .. | .projInfo _ => none

/-- Prepared header of one recursor inside an assumed `.muts [.recr, ...]` family.
1-inductive non-modeled recursors (`mInfo.singleFormer = true`) route directly through
`buildAssumedNativeRecCi` (`F44` Gap 4) so `.muts [.recr r]` agrees bit-for-bit with
`buildAssumedStandaloneRecCis*` and `IxCK.checkNativeFast`. -/
inductive PreparedAssumedRec where
  | native (ci : ConstantInfo .anon)
  | modeled (rKey : Key .anon) (cvR : ConstantVal .anon) (r : WRec)
      (majorIdx rulePrefix : Nat) (large : Bool) (rootOff : Nat)
      (ctorKeys : List (Key .anon))

/-- Prepared inductive former inside an assumed `.muts` block. -/
structure PreparedAssumedInd where
  idx : Nat
  ind : WInd
  iKey : Key .anon
  cvT : ConstantVal .anon
  ctorsRootOff : Nat
  resSort : Ix.Kernel.Level := .zero

def pushAssumedCtorsLocal (tCur : FinalTrie .anon) (revAcc : List (ConstantInfo .anon)) :
    List (ConstantVal .anon × Nat × Nat) → FinalTrie .anon × List (ConstantInfo .anon)
  | [] => (tCur, revAcc)
  | (cvC, nP, nF) :: rest =>
    let ci : ConstantInfo .anon := .ctorInfo cvC nP nF
    pushAssumedCtorsLocal (tCur.overlay ci) (ci :: revAcc) rest

/-- Fast O(1) zero-allocation pre-filter for `wProjDefnTarget?`: returns `0` if definitely not a
projection body, `1` if a `.share` node is encountered (needs `rawTree`), or `2` if `.prj` is reached. -/
def wExprProjQuickCheck : WExpr → Nat
  | .lam _ b => wExprProjQuickCheck b
  | .share _ => 1
  | .prj _ _ => 2
  | .var _ | .sort _ | .ref .. | .recur .. | .prjTail .. | .str _ | .nat _
  | .app .. | .all .. | .letE .. | .letTail .. => 0

/-- Peel leading `.lam` nodes from a `WExpr` (without resolving `.share`). -/
def peelLamsWExprNoShare : WExpr → WExpr
  | .lam _ b => peelLamsWExprNoShare b
  | other => other

/-- Peel leading `.lam` nodes from a `WExpr` (resolving `.share` via `rawTree`). -/
def peelLamsWExprFuel (rawTree : IdxWExprTree) : Nat → WExpr → WExpr
  | 0, e => e
  | fuel + 1, e =>
    match e with
    | .share i =>
      match idxWExprLookup rawTree i with
      | some se => peelLamsWExprFuel rawTree fuel se
      | none => e
    | .lam _ b => peelLamsWExprFuel rawTree fuel b
    | .var _ | .sort _ | .ref .. | .recur .. | .prj .. | .prjTail .. | .str _ | .nat _
    | .app .. | .all .. | .letE .. | .letTail .. => e

/-- True iff `e` (unshared via `rawTree`) is `.var 0`. -/
def wExprAsVar0Fuel (rawTree : IdxWExprTree) : Nat → WExpr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    match e with
    | .share i =>
      match idxWExprLookup rawTree i with
      | some se => wExprAsVar0Fuel rawTree fuel se
      | none => false
    | .var v => Nat.beq v 0
    | .sort _ | .ref .. | .recur .. | .prj .. | .prjTail .. | .str _ | .nat _
    | .app .. | .lam .. | .all .. | .letE .. | .letTail .. => false

/-- If `d` is a safe `.defn` whose value (under leading lambdas) is `.prj refIdx (.prjTail fidx (.var 0))`,
return `some (c.refs[refIdx], fidx)`. Returns `none` in O(1) with zero allocation for non-projection defs. -/
def wProjDefnTarget? (c : WConstant) (d : WDef) : Option (DigestWords × Nat) :=
  match d.kind with
  | .thm | .opaq => none
  | .defn =>
    match d.safety with
    | .unsaf | .part => none
    | .safe =>
      let qc := wExprProjQuickCheck d.value
      match Nat.beq qc 0 with
      | true => none
      | false =>
        match Nat.beq qc 2 with
        | true =>
          match peelLamsWExprNoShare d.value with
          | .prj refIdx tail =>
            match tail with
            | .prjTail fidx inner =>
              let isV0 : Bool :=
                match inner with
                | .var v => Nat.beq v 0
                | .share _ =>
                  let rawTree := buildRawWExprTree c.sharing
                  wExprAsVar0Fuel rawTree wExprDepthFuel inner
                | .sort _ | .ref .. | .recur .. | .prj .. | .prjTail .. | .str _ | .nat _
                | .app .. | .lam .. | .all .. | .letE .. | .letTail .. => false
              match isV0 with
              | false => none
              | true =>
                match nthDigestWords? c.refs refIdx with
                | some tAddr => some (tAddr, fidx)
                | none => none
            | .var _ | .sort _ | .ref .. | .recur .. | .prj .. | .str _ | .nat _
            | .app .. | .lam .. | .all .. | .letE .. | .letTail .. | .share _ => none
          | .var _ | .sort _ | .ref .. | .recur .. | .prjTail .. | .str _ | .nat _
          | .app .. | .lam .. | .all .. | .letE .. | .letTail .. | .share _ => none
        | false =>
          let rawTree := buildRawWExprTree c.sharing
          match peelLamsWExprFuel rawTree wExprDepthFuel d.value with
          | .prj refIdx tail =>
            match tail with
            | .prjTail fidx inner =>
              match wExprAsVar0Fuel rawTree wExprDepthFuel inner with
              | false => none
              | true =>
                match nthDigestWords? c.refs refIdx with
                | some tAddr => some (tAddr, fidx)
                | none => none
            | .var _ | .sort _ | .ref .. | .recur .. | .prj .. | .str _ | .nat _
            | .app .. | .lam .. | .all .. | .letE .. | .letTail .. | .share _ => none
          | .var _ | .sort _ | .ref .. | .recur .. | .prjTail .. | .str _ | .nat _
          | .app .. | .lam .. | .all .. | .letE .. | .letTail .. | .share _ => none

/-- First-order `stripPisAll` mirroring `Ix.Kernel.Frontend.stripPisAll`. -/
def projStripPisAllFO : Ix.Kernel.Expr .anon →
    List (Ix.Kernel.Expr .anon × BinderMeta) × Ix.Kernel.Expr .anon
  | .forallE ty b m =>
    let p := projStripPisAllFO b
    ((ty, m) :: p.1, p.2)
  | e => ([], e)

/-- First-order `mkLams` mirroring `Ix.Kernel.Frontend.mkLams`. -/
def projMkLamsFO : List (Ix.Kernel.Expr .anon × BinderMeta) →
    Ix.Kernel.Expr .anon → Ix.Kernel.Expr .anon
  | [], body => body
  | (ty, m) :: rest, body => .lam ty (projMkLamsFO rest body) m

/-- First-order `Expr.piResult`. -/
def projPiResultFO : Ix.Kernel.Expr .anon → Ix.Kernel.Expr .anon
  | .forallE _ b _ => projPiResultFO b
  | e => e

/-- First-order `Ix.Kernel.Frontend.projIotaLevel`: extracts `ℓ` from `∀ …, @Eq.{ℓ} α _ _`. -/
def projIotaLevelFO (ty : Ix.Kernel.Expr .anon) : Option Ix.Kernel.Level :=
  match (projPiResultFO ty).getAppFn with
  | .const n us =>
    match keyEqFO n eqName with
    | false => none
    | true =>
      match us with
      | [] => none
      | l :: rest =>
        match rest with
        | [] => some l
        | _ :: _ => none
  | .bvar _ | .fvar .. | .sort _ | .app .. | .lam .. | .forallE .. | .letE .. | .lit _ | .proj .. => none

/-- First-order `Ix.Kernel.Frontend.headIs`. -/
def projHeadIsFO (T : Key .anon) (e : Ix.Kernel.Expr .anon) : Bool :=
  match e.getAppFn with
  | .const n _ => keyEqFO n T
  | .bvar _ | .fvar .. | .sort _ | .app .. | .lam .. | .forallE .. | .letE .. | .lit _ | .proj .. => false

/-- First-order `Ix.Kernel.Frontend.instPisOpen`. -/
def projInstPisOpenFO : Ix.Kernel.Expr .anon → List (Ix.Kernel.Expr .anon) →
    Option (Ix.Kernel.Expr .anon)
  | e, [] => some e
  | .forallE _ body _, a :: as => projInstPisOpenFO (instantiate1LiftFO body a 0) as
  | .bvar _, _ :: _ | .fvar .., _ :: _ | .sort _, _ :: _ | .const .., _ :: _
  | .app .., _ :: _ | .lam .., _ :: _ | .letE .., _ :: _ | .lit _, _ :: _ | .proj .., _ :: _ => none

/-- Descending bound variables `[.bvar cur, .bvar (cur-1), …]` of length `count`. -/
def projBvarsDescFO (cur : Nat) : Nat → List (Ix.Kernel.Expr .anon)
  | 0 => []
  | rem + 1 => .bvar cur :: projBvarsDescFO (Nat.sub cur 1) rem

def projListLastExpr? : List (Ix.Kernel.Expr .anon) → Option (Ix.Kernel.Expr .anon)
  | [] => none
  | x :: rest =>
    match rest with
    | [] => some x
    | _ :: _ => projListLastExpr? rest

def projListAppendExpr : List (Ix.Kernel.Expr .anon) → List (Ix.Kernel.Expr .anon) →
    List (Ix.Kernel.Expr .anon)
  | [], ys => ys
  | x :: xs, ys => x :: projListAppendExpr xs ys

def projMkAppNFO : Ix.Kernel.Expr .anon → List (Ix.Kernel.Expr .anon) → Ix.Kernel.Expr .anon
  | fn, [] => fn
  | fn, a :: rest => projMkAppNFO (.app fn a) rest

/-- Build the `k` recursor motives for `projRecValueFO`: `fun t : T p⃗ => R` for `T`,
and constant `PUnit.{ℓ}` over each other motive's telescope. -/
def projBuildMotivesFO (T : Key .anon) (R : Ix.Kernel.Expr .anon) (ℓ : Ix.Kernel.Level) :
    Nat → Ix.Kernel.Expr .anon → Option (List (Ix.Kernel.Expr .anon) × Ix.Kernel.Expr .anon)
  | 0, e => some ([], e)
  | k + 1, .forallE dom body _ =>
    let p := projStripPisAllFO dom
    let bs := p.1
    match p.2 with
    | .sort _ =>
      let mot : Ix.Kernel.Expr .anon :=
        match bs with
        | [] => .const punitName [ℓ]
        | b0 :: more =>
          match more with
          | [] =>
            match projHeadIsFO T b0.1 with
            | true => .lam b0.1 (liftLooseBVarsFO 1 1 R) b0.2
            | false => .lam b0.1 (.const punitName [ℓ]) b0.2
          | _ :: _ => projMkLamsFO bs (.const punitName [ℓ])
      match projBuildMotivesFO T R ℓ k (instantiate1LiftFO body mot 0) with
      | none => none
      | some res => some (mot :: res.1, res.2)
    | .bvar _ | .fvar .. | .const .. | .app .. | .lam .. | .forallE .. | .letE .. | .lit _ | .proj .. => none
  | _ + 1, .bvar _ | _ + 1, .fvar .. | _ + 1, .sort _ | _ + 1, .const ..
  | _ + 1, .app .. | _ + 1, .lam .. | _ + 1, .letE .. | _ + 1, .lit _ | _ + 1, .proj .. => none

/-- Build the `k` recursor minors for `projRecValueFO`: project field `i` for `ctor`,
and return `PUnit.unit.{ℓ}` for every other constructor. -/
def projBuildMinorsFO (ctor : Key .anon) (i : Nat) (ℓ : Ix.Kernel.Level) :
    Nat → Ix.Kernel.Expr .anon → Option (List (Ix.Kernel.Expr .anon) × Ix.Kernel.Expr .anon)
  | 0, e => some ([], e)
  | k + 1, .forallE dom body _ =>
    let p := projStripPisAllFO dom
    let bs := p.1
    match projListLastExpr? p.2.getAppArgsFast with
    | none => none
    | some major =>
      let minorOpt : Option (Ix.Kernel.Expr .anon) :=
        match projHeadIsFO ctor major with
        | true =>
          match Nat.blt i bs.length with
          | true => some (projMkLamsFO bs (.bvar (Nat.sub (Nat.sub bs.length 1) i)))
          | false => none
        | false => some (projMkLamsFO bs (.const punitUnitName [ℓ]))
      match minorOpt with
      | none => none
      | some minTerm =>
        match projBuildMinorsFO ctor i ℓ k (instantiate1LiftFO body minTerm 0) with
        | none => none
        | some res => some (minTerm :: res.1, res.2)
  | _ + 1, .bvar _ | _ + 1, .fvar .. | _ + 1, .sort _ | _ + 1, .const ..
  | _ + 1, .app .. | _ + 1, .lam .. | _ + 1, .letE .. | _ + 1, .lit _ | _ + 1, .proj .. => none

/-- First-order mirror of `Ix.Kernel.Frontend.projRecValue`: rewrites
`fun p⃗ (self : T p⃗) => .proj T i self` on a modeled structure `T` to
`fun p⃗ (self : T p⃗) => T.rec.{ℓ, us} p⃗ motives minors self`. -/
def projRecValueFO (T : Key .anon) (lps : List LevelParam) (nP : Nat)
    (ctor : Key .anon) (nF : Nat)
    (recName : Key .anon) (recLps : List LevelParam) (recType : Ix.Kernel.Expr .anon)
    (numMotives numMinors : Nat) (ℓ : Ix.Kernel.Level)
    (ty val : Ix.Kernel.Expr .anon) (i : Nat) : Option (Ix.Kernel.Expr .anon) :=
  match stripLamsFO (Nat.succ nP) val with
  | none => none
  | some pLam =>
    match pLam.2 with
    | .proj bT bI bArg =>
      match keyEqFO bT T && Nat.beq bI i && Nat.blt i nF with
      | false => none
      | true =>
        match bArg with
        | .bvar v =>
          match Nat.beq v 0 with
          | false => none
          | true =>
            match stripPisFO (Nat.succ nP) ty with
            | none => none
            | some pPi =>
              let us := levelParamsAsLevels lps
              let rty0 := exprInstLevelParamsFO recLps (ℓ :: us) recType
              let params := projBvarsDescFO nP nP
              match projInstPisOpenFO rty0 params with
              | none => none
              | some rty1 =>
                match projBuildMotivesFO T pPi.2 ℓ numMotives rty1 with
                | none => none
                | some pMot =>
                  match projBuildMinorsFO ctor i ℓ numMinors pMot.2 with
                  | none => none
                  | some pMin =>
                    match pMin.2 with
                    | .forallE majDom _ _ =>
                      match projHeadIsFO T majDom with
                      | false => none
                      | true =>
                        let allArgs := projListAppendExpr params
                          (projListAppendExpr pMot.1
                            (projListAppendExpr pMin.1 [.bvar 0]))
                        let app := projMkAppNFO (.const recName (ℓ :: us)) allArgs
                        some (projMkLamsFO pLam.1 app)
                    | .bvar _ | .fvar .. | .sort _ | .const .. | .app ..
                    | .lam .. | .letE .. | .lit _ | .proj .. => none
        | .fvar .. | .sort _ | .const .. | .app .. | .lam ..
        | .forallE .. | .letE .. | .lit _ | .proj .. => none
    | .bvar _ | .fvar .. | .sort _ | .const .. | .app ..
    | .lam .. | .forallE .. | .letE .. | .lit _ => none

/-- Fallback field-sort inference from `ty : ∀ p⃗ (self : T p⃗), R` when `T._model.proj_i.iota`
is absent from `trie`. -/
def inferFieldSortFromType (trie : FinalTrie .anon) (nP : Nat)
    (ty : Ix.Kernel.Expr .anon) (natOps : Bool := true) : Option Ix.Kernel.Level :=
  let ctx0 := mkFinalEnvAt0With natOps trie
  match annotateFinal claimKernelFuel ctx0 false 0 ty with
  | .error _ => none
  | .ok tyA =>
    match openPisAtFvarsFO (Nat.succ nP) tyA 0 with
    | none => none
    | some pOpen =>
      match inferFinal claimKernelFuel ctx0 (Nat.succ nP) pOpen.2 with
      | .error _ => none
      | .ok rTy =>
        match ensureSortFinal claimKernelFuel ctx0 (Nat.succ nP) rTy with
        | .error _ => none
        | .ok lv => some lv

/-- Verify whether recursor `rKey` (with raw `WRec` metadata `r`) in `trie` is the large
eliminator whose major premise has head `T` with `nP` parameters and `0` indices. -/
def checkRecMatchesStruct (trie : FinalTrie .anon) (T : Key .anon) (lpsLen nP : Nat)
    (rKey : Key .anon) (r : WRec) :
    Option (Key .anon × List LevelParam × Ix.Kernel.Expr .anon × Nat × Nat) :=
  match Nat.beq r.params nP && Nat.beq r.indices 0 with
  | false => none
  | true =>
    match indexedFind? trie 0 rKey with
    | none => none
    | some ci =>
      match ci with
      | .recInfo cvR mI _ _ =>
        match Nat.beq cvR.levelParams.length (Nat.succ lpsLen) with
        | false => none
        | true =>
          match stripPisFO mI cvR.type with
          | none => none
          | some pMaj =>
            match pMaj.2 with
            | .forallE majDom _ _ =>
              match projHeadIsFO T majDom with
              | true => some (rKey, cvR.levelParams, cvR.type, r.motives, r.minors)
              | false => none
            | .bvar _ | .fvar .. | .sort _ | .const .. | .app ..
            | .lam .. | .letE .. | .lit _ | .proj .. => none
      | .axiomInfo _ | .defnInfo .. | .thmInfo .. | .indInfo .. | .ctorInfo .. | .projInfo _ => none

def findRecForStructMuts (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (trie : FinalTrie .anon)
    (T : Key .anon) (lpsLen nP : Nat) (recBlock : DigestWords) (j : Nat) :
    List WMutConst → Option (Key .anon × List LevelParam × Ix.Kernel.Expr .anon × Nat × Nat)
  | [] => none
  | m :: rest =>
    match m with
    | .recr r =>
      let rAddr := mutMemberProjAddr hashWordsFn recBlock j (.recr r)
      match checkRecMatchesStruct trie T lpsLen nP (keyOfAddrWith rt st.modelKeys rAddr) r with
      | some res => some res
      | none => findRecForStructMuts rt hashWordsFn st trie T lpsLen nP recBlock (Nat.succ j) rest
    | .indc _ | .defn _ =>
      findRecForStructMuts rt hashWordsFn st trie T lpsLen nP recBlock (Nat.succ j) rest

def findRecForStruct (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (trie : FinalTrie .anon)
    (T : Key .anon) (lpsLen nP : Nat) (recBlock : DigestWords) (recC : WConstant) :
    Option (Key .anon × List LevelParam × Ix.Kernel.Expr .anon × Nat × Nat) :=
  match recC.info with
  | .recr r =>
    checkRecMatchesStruct trie T lpsLen nP (keyOfAddrWith rt st.modelKeys recBlock) r
  | .muts rms =>
    findRecForStructMuts rt hashWordsFn st trie T lpsLen nP recBlock 0 rms
  | .defn _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => none

/-- Rewrite a projection definition into its kernel projection form when eligible. -/
def tryProjRewriteDefn (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (trie : FinalTrie .anon)
    (c : WConstant) (d : WDef) (cv : ConstantVal .anon) (valE : Ix.Kernel.Expr .anon)
    (natOps : Bool := true) :
    Option (Ix.Kernel.Expr .anon) :=
  match wProjDefnTarget? c d with
  | none => none
  | some pTgt =>
    let tAddr := pTgt.1
    let fidx := pTgt.2
    match constTrieLookup st.consts tAddr with
    | none => none
    | some tLC =>
      match tLC.c.info with
      | .iPrj pos blockAddr =>
        match addrDigestLookup st.modelRecBlocks blockAddr with
        | none => none
        | some recBlock =>
          match constTrieLookup st.consts blockAddr with
          | none => none
          | some blkLC =>
            match constTrieLookup st.consts recBlock with
            | none => none
            | some recLC =>
              match blkLC.c.info with
              | .muts ms =>
                match nthMutIndc? pos ms with
                | none => none
                | some ind =>
                  match Nat.beq ind.indices 0 && Nat.beq d.lvls ind.lvls &&
                        wIndTypeSortNever blkLC.c ind.params ind.typ with
                  | false => none
                  | true =>
                    match ind.ctors with
                    | [] => none
                    | ct :: moreCs =>
                      match moreCs with
                      | _ :: _ => none
                      | [] =>
                        match Nat.beq ct.params ind.params && Nat.blt fidx ct.fields with
                        | false => none
                        | true =>
                          let T := keyOfAddr rt tAddr
                          let C := keyOfAddr rt (mutCtorProjAddr hashWordsFn blockAddr pos ct.cidx)
                          let lps := levelParamsRange ind.lvls
                          match findRecForStruct rt hashWordsFn st trie T ind.lvls ind.params recBlock recLC.c with
                          | none => none
                          | some recInfo =>
                            let lvOpt : Option Ix.Kernel.Level :=
                              match indexedFind? trie 0 (auxKey (projModelName T fidx) .projIota) with
                              | none => inferFieldSortFromType trie ind.params cv.type natOps
                              | some ci =>
                                match ci with
                                | .thmInfo tcv _ =>
                                  match projIotaLevelFO tcv.type with
                                  | some lv => some lv
                                  | none => inferFieldSortFromType trie ind.params cv.type natOps
                                | .axiomInfo _ | .defnInfo .. | .indInfo .. | .ctorInfo ..
                                | .recInfo .. | .projInfo _ =>
                                  inferFieldSortFromType trie ind.params cv.type natOps
                            match lvOpt with
                            | none => none
                            | some lv =>
                              projRecValueFO T lps ind.params C ct.fields
                                recInfo.1 recInfo.2.1 recInfo.2.2.1 recInfo.2.2.2.1 recInfo.2.2.2.2
                                lv cv.type valE fidx
              | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => none
      | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .dPrj .. | .muts _ => none

def overlayCisList (trie : FinalTrie .anon) : List (ConstantInfo .anon) → FinalTrie .anon
  | [] => trie
  | ci :: rest => overlayCisList (trie.overlay ci) rest

/-- Apply `tryProjRewriteDefn` to the definitions of a `.muts` definition block. -/
def rewriteMutsDefnDecls (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (trie : FinalTrie .anon) (c : WConstant)
    (ms : List WMutConst) (ds : List (Declaration .anon)) (pre needPU : Bool)
    (natOps : Bool := true) :
    List (Declaration .anon) × Bool × Bool :=
  match ms with
  | [] => (ds, pre, needPU)
  | m :: msRest =>
    match ds with
    | [] => ([], pre, needPU)
    | d :: dsRest =>
      let res := rewriteMutsDefnDecls rt hashWordsFn st trie c msRest dsRest pre needPU natOps
      match m with
      | .defn wd =>
        match d with
        | .defnDecl cv valE hint =>
          match tryProjRewriteDefn rt hashWordsFn st trie c wd cv valE natOps with
          | some valR =>
            let pu := (indexedFind? trie 0 punitName).isNone
            (.defnDecl cv valR hint :: res.1, false, res.2.2 || pu)
          | none => (.defnDecl cv valE hint :: res.1, res.2.1, res.2.2)
        | .axiomDecl _ | .thmDecl .. | .opaqueDecl .. | .basisDecl _ | .indDecl .. | .quotDecl .. =>
          (d :: res.1, res.2.1, res.2.2)
      | .indc _ | .recr _ => (d :: res.1, res.2.1, res.2.2)

/-- True iff `idx` is one of the pinned basis roles allowed in Channel-7 `basisRole` witnesses
(`Nat` 0..3, `Eq` 8..10, `PUnit` 11..13, `Quot` 32..36). -/
def isModelBasisRoleIdx (idx : Nat) : Bool :=
  Nat.ble idx 3 || (Nat.ble 8 idx && Nat.ble idx 13) || (Nat.ble 32 idx && Nat.ble idx 36)

def addrIsModelBasisRole (rt : WRoleTable) (addr : DigestWords) : Bool :=
  let r1 := addrNatLookup rt.byAddr addr
  match Nat.beq r1 0 with
  | true => false
  | false => isModelBasisRoleIdx (Nat.sub r1 1)

def natListContains (x : Nat) : List Nat → Bool
  | [] => false
  | h :: t =>
    match Nat.beq h x with
    | true => true
    | false => natListContains x t

def wConstOwnerBlock? : WConstInfo → Option DigestWords
  | .iPrj _ b => some b
  | .cPrj _ _ b => some b
  | .rPrj _ b => some b
  | .dPrj _ b => some b
  | .defn _ | .recr _ | .axio _ | .quot _ | .muts _ => none

def wConstInfoIsMuts : WConstInfo → Bool
  | .muts _ => true
  | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => false

def wConstIsNonDefnDefn : WConstInfo → Bool
  | .defn d =>
    match d.kind with
    | .defn => false
    | .thm | .opaq => true
  | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts _ => false

def wCtorsHasCidx (cidx : Nat) : List WCtor → Bool
  | [] => false
  | ct :: rest =>
    match Nat.beq ct.cidx cidx with
    | true => true
    | false => wCtorsHasCidx cidx rest

def wConstIsValidProjInBlock (info : WConstInfo) (blkC : WConstant) : Bool :=
  match blkC.info with
  | .muts ms =>
    match wMutConstsHomogeneous ms with
    | false => false
    | true =>
      match info with
      | .iPrj pos _ => (nthMutIndc? pos ms).isSome
      | .cPrj pos cidx _ =>
        match nthMutIndc? pos ms with
        | none => false
        | some ind => wCtorsHasCidx cidx ind.ctors
      | .rPrj pos _ =>
        match nthMutConst? pos ms with
        | some (.recr _) => true
        | some (.indc _) | some (.defn _) | none => false
      | .dPrj pos _ =>
        match nthMutConst? pos ms with
        | some (.defn _) => true
        | some (.indc _) | some (.recr _) | none => false
      | .defn _ | .recr _ | .axio _ | .quot _ | .muts _ => true
  | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => false

def constUsedRefsOf (lc : LoadedConst) : List Nat :=
  match lc.refsExact with
  | true => lc.usedRefs.constRefs
  | false => (usedRefIdxsOfWConst lc.c).constRefs

/-- True iff member `pos` of `.muts` block `blkC` is a projection-eligible 1-ctor, 0-index,
non-`Prop` structure with `fidx < fields` and `ind.lvls == dLvls`. -/
def wProjDefnEligibleInBlock (blkC : WConstant) (pos fidx dLvls : Nat) : Bool :=
  match blkC.info with
  | .muts ms =>
    match nthMutIndc? pos ms with
    | none => false
    | some ind =>
      match Nat.beq ind.indices 0 && Nat.beq ind.lvls dLvls &&
            wIndTypeSortNever blkC ind.params ind.typ with
      | false => false
      | true =>
        match ind.ctors with
        | [] => false
        | ct :: moreCs =>
          match moreCs with
          | _ :: _ => false
          | [] => Nat.beq ct.params ind.params && Nat.blt fidx ct.fields
  | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => false

def insertIndCtorsProjs (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (indIdx : Nat) (acc : AddrNatTrie) :
    List WCtor → AddrNatTrie
  | [] => acc
  | ct :: rest =>
    let cAddr := mutCtorProjAddr hashWordsFn blockAddr indIdx ct.cidx
    insertIndCtorsProjs hashWordsFn blockAddr indIdx (addrSetInsert acc cAddr) rest

def insertBlockIndCtorProjs (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (idx : Nat) (acc : AddrNatTrie) :
    List WMutConst → AddrNatTrie
  | [] => acc
  | m :: rest =>
    let acc' := match m with
      | .indc ind =>
        let iAddr := mutMemberProjAddr hashWordsFn blockAddr idx (.indc ind)
        insertIndCtorsProjs hashWordsFn blockAddr idx (addrSetInsert acc iAddr) ind.ctors
      | .defn _ | .recr _ => acc
    insertBlockIndCtorProjs hashWordsFn blockAddr (Nat.succ idx) acc' rest

/-- Fast pre-filter: true iff `d` is a projection definition targeting a modeled block in
`st.modelRecBlocks`. -/
def isModeledProjDefn (st : LoadedEnv) (c : WConstant) (d : WDef) : Bool :=
  match wProjDefnTarget? c d with
  | none => false
  | some pTgt =>
    match constTrieLookup st.consts pTgt.1 with
    | none => false
    | some tLC =>
      match tLC.c.info with
      | .iPrj _ blk => (addrDigestLookup st.modelRecBlocks blk).isSome
      | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .dPrj .. | .muts _ => false

/-- Fast pre-filter: true iff any `.defn` member of `.muts` block `ms` targets a modeled block in
`st.modelRecBlocks`. -/
def mutsHasModeledProjDefn (st : LoadedEnv) (c : WConstant) : List WMutConst → Bool
  | [] => false
  | m :: rest =>
    match m with
    | .defn d =>
      match isModeledProjDefn st c d with
      | true => true
      | false => mutsHasModeledProjDefn st c rest
    | .indc _ | .recr _ => mutsHasModeledProjDefn st c rest

/-- Direct O(1) check for `quotSoundName` (role 36) without `Key.beq` / `DecidableEq`. -/
def isQuotSoundKey : Key .anon → Bool
  | .role r => Nat.beq (roleIdx r) 36
  | .id _ | .aux _ _ => false

/-- True iff `recs` contains at least one standalone recursor record NOT marked assumed. -/
def anyRecNotAssumed (assumedSet : AddrNatTrie) : List LoadedConst → Bool
  | [] => false
  | lc :: rest =>
    match addrSetContains assumedSet lc.addr with
    | false => true
    | true => anyRecNotAssumed assumedSet rest

/-- True iff `addr` is loaded in `st.consts` and NOT in `st.assumedSet`. -/
def isOwnedLoadedAddr (st : LoadedEnv) (addr : DigestWords) : Bool :=
  match addrSetContains st.assumedSet addr with
  | true => false
  | false => (constTrieLookup st.consts addr).isSome

def allMutsRecsMajorNoAsmAux (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (recBlockAddr : DigestWords) (recC : WConstant) (foundOwner : Bool) :
    List WMutConst → Bool
  | [] => foundOwner
  | .recr r :: rest =>
    match majorIndInfo rt hashWordsFn st recC r with
    | none => false
    | some mInfo =>
      let isOwner :=
        match addrDigestLookup st.modelRecBlocks mInfo.blockAddr with
        | some rb => digestWordsEq rb recBlockAddr
        | none => false
      allMutsRecsMajorNoAsmAux rt hashWordsFn st recBlockAddr recC (foundOwner || isOwner) rest
  | _ :: _ => false

def allMutsRecsMajorNoAsm (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (recBlockAddr : DigestWords) (recC : WConstant) : List WMutConst → Bool
  | [] => false
  | .recr r :: rest =>
    match majorIndInfo rt hashWordsFn st recC r with
    | none => false
    | some mInfo =>
      match rest with
      | [] => true
      | _ :: _ =>
        let isOwner :=
          match addrDigestLookup st.modelRecBlocks mInfo.blockAddr with
          | some rb => digestWordsEq rb recBlockAddr
          | none => false
        allMutsRecsMajorNoAsmAux rt hashWordsFn st recBlockAddr recC isOwner rest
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
- `env`: matching `Env .anon` (used by `.indDecl` calls to `checkNativeFast`/`checkModeledFO`);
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

/-- Build `[.bvar (top - 1), ..., .bvar (top - count)]` (first-order). -/
def mkBvarRangeRev : Nat → Nat → List (Ix.Kernel.Expr .anon)
  | _, 0 => []
  | top, count + 1 =>
    let hi := Nat.sub top 1
    .bvar hi :: mkBvarRangeRev hi count

def binderDomsEqNoMeta :
    List (Ix.Kernel.Expr .anon × BinderMeta) → List (Ix.Kernel.Expr .anon × BinderMeta) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    match exprEqFO (Ix.Kernel.Expr.resetMeta a.1) (Ix.Kernel.Expr.resetMeta b.1) with
    | true => binderDomsEqNoMeta as bs
    | false => false

/-- Syntactically validate one `(T._model.proj_i, T._model.proj_i.iota)` advice pair against
member `tKey`, its unique constructor `cKey` (`nP` params, `nF` fields), and `C._model`'s
binder domains: verifies level parameters, binder domains, `Eq` head, `lhs = proj_i p⃗ (C._model p⃗ x⃗)`,
and exact `rhs = bvar (nF - 1 - i)` (closing swapped `projModels` advice). -/
def checkOneProjModelPair (ciP ciIo : ConstantInfo .anon) (tKey cKey : Key .anon)
    (lps : List LevelParam) (nP nF i : Nat)
    (cModBinders : Option (List (Ix.Kernel.Expr .anon × BinderMeta))) : Bool :=
  match ciP with
  | .defnInfo mcv _ _ =>
    match ciIo with
    | .thmInfo tcv _ =>
      match natListEqFO mcv.levelParams lps && natListEqFO tcv.levelParams lps with
      | false => false
      | true =>
        match cModBinders with
        | none => false
        | some cbs =>
          let depth := Nat.add nP nF
          match stripPisFO depth tcv.type with
          | none => false
          | some pPi =>
            match binderDomsEqNoMeta pPi.1 cbs with
            | false => false
            | true =>
              match pPi.2 with
              | .app (.app (.app (.const eqC eqLvls) _) lhsC) rhsC =>
                match eqLvls with
                | [_] =>
                  match keyEqFO eqC eqName && exprEqFO rhsC (.bvar (Nat.sub (Nat.sub nF 1) i)) with
                  | false => false
                  | true =>
                    let lvls := levelParamsAsLevels lps
                    let pArgs := mkBvarRangeRev depth nP
                    let xArgs := mkBvarRangeRev nF nF
                    let mkSpine := Ix.Kernel.Expr.mkAppN
                      (.const (auxKey cKey .model) lvls) (projListAppendExpr pArgs xArgs)
                    let lhsS := Ix.Kernel.Expr.mkAppN
                      (.const (projModelName tKey i) lvls) (projListAppendExpr pArgs [mkSpine])
                    exprEqFO lhsC lhsS
                | [] | _ :: _ :: _ => false
              | _ => false
    | .axiomInfo _ | .defnInfo .. | .indInfo .. | .ctorInfo .. | .recInfo .. | .projInfo _ => false
  | .axiomInfo _ | .thmInfo .. | .indInfo .. | .ctorInfo .. | .recInfo .. | .projInfo _ => false

def checkMemberProjModelsLoop (trie : FinalTrie .anon)
    (tKey cKey : Key .anon) (lps : List LevelParam) (nP nF : Nat)
    (cModBinders : Option (List (Ix.Kernel.Expr .anon × BinderMeta))) : Nat → Nat → Bool
  | _, 0 => true
  | i, rem + 1 =>
    let pKey := projModelName tKey i
    let ioKey := auxKey pKey .projIota
    match indexedFind? trie 0 pKey, indexedFind? trie 0 ioKey with
    | none, none => checkMemberProjModelsLoop trie tKey cKey lps nP nF cModBinders (Nat.succ i) rem
    | some ciP, some ciIo =>
      match checkOneProjModelPair ciP ciIo tKey cKey lps nP nF i cModBinders with
      | true => checkMemberProjModelsLoop trie tKey cKey lps nP nF cModBinders (Nat.succ i) rem
      | false => false
    | some _, none => false
    | none, some _ => false

/-- Collect constructors in `block` whose result head (after `cnP + cnF` Π binders) is `tKey`. -/
def ctorsTargetingInd (tKey : Key .anon) :
    List (ConstantInfo .anon) → List (ConstantVal .anon × Nat × Nat)
  | [] => []
  | .ctorInfo cvC cnP cnF :: rest =>
    let hit : Bool :=
      match stripPisFO (Nat.add cnP cnF) cvC.type with
      | none => false
      | some p =>
        match p.2.getAppFn with
        | .const hKey _ => keyEqFO hKey tKey
        | .bvar _ | .fvar .. | .sort _ | .app .. | .lam .. | .forallE ..
        | .letE .. | .lit _ | .proj .. => false
    match hit with
    | true => (cvC, cnP, cnF) :: ctorsTargetingInd tKey rest
    | false => ctorsTargetingInd tKey rest
  | .axiomInfo _ :: rest | .defnInfo .. :: rest | .thmInfo .. :: rest
  | .indInfo .. :: rest | .recInfo .. :: rest | .projInfo _ :: rest => ctorsTargetingInd tKey rest

def modeledBlockProjModelsLoop (trie : FinalTrie .anon) (nP : Nat)
    (block : List (ConstantInfo .anon)) : List (ConstantInfo .anon) → Bool
  | [] => true
  | ci :: rest =>
    match ci with
    | .indInfo cvT _ =>
      let okMember : Bool :=
        match ctorsTargetingInd cvT.name block with
        | [(cvC, cnP, cnF)] =>
          match Nat.beq cnP nP && natListEqFO cvC.levelParams cvT.levelParams && Nat.blt 0 cnF with
          | true =>
            let cModBinders : Option (List (Ix.Kernel.Expr .anon × BinderMeta)) :=
              match indexedFind? trie 0 (auxKey cvC.name .model) with
              | some (.defnInfo cvm _ _) =>
                match stripPisFO (Nat.add cnP cnF) cvm.type with
                | some p => some p.1
                | none => none
              | _ => none
            checkMemberProjModelsLoop trie cvT.name cvC.name cvT.levelParams cnP cnF cModBinders 0 cnF
          | false =>
            (indexedFind? trie 0 (projModelName cvT.name 0)).isNone &&
            (indexedFind? trie 0 (auxKey (projModelName cvT.name 0) .projIota)).isNone
        | [] | _ :: _ :: _ =>
          (indexedFind? trie 0 (projModelName cvT.name 0)).isNone &&
          (indexedFind? trie 0 (auxKey (projModelName cvT.name 0) .projIota)).isNone
      match okMember with
      | true => modeledBlockProjModelsLoop trie nP block rest
      | false => false
    | .axiomInfo _ | .defnInfo .. | .thmInfo .. | .ctorInfo .. | .recInfo .. | .projInfo _ =>
      modeledBlockProjModelsLoop trie nP block rest

/-- Combined pre-check for modeled inductive blocks in `planDeclCisFinal`:
1. Every recursor rule matches Lean 4's canonical non-self-referential shape.
2. Every present `(projModelName T i, .projIota)` advice pair binds field `i` syntactically. -/
def modeledBlockGuardsOk (trie : FinalTrie .anon) (nP : Nat)
    (block : List (ConstantInfo .anon)) : Bool :=
  let recKeys := collectRecKeys block
  modeledRecInfosCanonicalLoop recKeys nP recKeys.length none [] block &&
  modeledBlockProjModelsLoop trie nP block block

/-- Fast syntactic extraction of the final `Sort s` of an inductive type former. -/
def peelToSortSyntactic : Ix.Kernel.Expr .anon → Option Ix.Kernel.Level
  | .sort s => some s
  | .forallE _ body _ => peelToSortSyntactic body
  | .bvar _ | .fvar .. | .const .. | .app .. | .lam .. | .letE .. | .lit _ | .proj .. => none

/-- Cold `whnfFinal` fallback for `def`-hidden inductive telescopes. -/
def peelToSortFuel (trie : FinalTrie .anon) (natOps : Bool) :
    Nat → Nat → Ix.Kernel.Expr .anon → Option Ix.Kernel.Level
  | 0, _, _ => none
  | fuel + 1, d, e =>
    match e with
    | .sort s => some s
    | .forallE dom body _ =>
      peelToSortFuel trie natOps fuel (Nat.succ d) (instantiate1FO body (.fvar d dom))
    | .bvar _ | .fvar .. | .const .. | .app .. | .lam .. | .letE .. | .lit _ | .proj .. =>
      match whnfFinal claimKernelFuel (mkFinalEnvAt0With natOps trie) d e with
      | .error _ => none
      | .ok w =>
        match w with
        | .sort s => some s
        | .forallE dom body _ =>
          peelToSortFuel trie natOps fuel (Nat.succ d) (instantiate1FO body (.fvar d dom))
        | .bvar _ | .fvar .. | .const .. | .app .. | .lam .. | .letE .. | .lit _ | .proj .. => none

def indResultSort? (trie : FinalTrie .anon) (natOps : Bool)
    (ty : Ix.Kernel.Expr .anon) : Option Ix.Kernel.Level :=
  match peelToSortSyntactic ty with
  | some s => some s
  | none => peelToSortFuel trie natOps 64 0 ty

def splitIndBlockCis : List (ConstantInfo .anon) →
    List (ConstantVal .anon × IndCaps .anon) × List (ConstantVal .anon × Nat × Nat) × List (ConstantVal .anon)
  | [] => ([], [], [])
  | ci :: rest =>
    let p := splitIndBlockCis rest
    match ci with
    | .indInfo cv caps => ((cv, caps) :: p.1, p.2.1, p.2.2)
    | .ctorInfo cv cnP cnF => (p.1, (cv, cnP, cnF) :: p.2.1, p.2.2)
    | .recInfo cv _ _ _ => (p.1, p.2.1, cv :: p.2.2)
    | .axiomInfo _ | .defnInfo .. | .thmInfo .. | .projInfo _ => p

def anyRecLarge (indLvls : Nat) : List (ConstantVal .anon) → Bool
  | [] => false
  | cvR :: rest =>
    match Nat.blt indLvls cvR.levelParams.length with
    | true => true
    | false => anyRecLarge indLvls rest

def checkIndLargeElimAll (triePre : FinalTrie .anon) (natOps : Bool)
    (nInds nRecs : Nat) (ctors : List (ConstantVal .anon × Nat × Nat))
    (recs : List (ConstantVal .anon)) : List (ConstantVal .anon × IndCaps .anon) → Bool
  | [] => true
  | ind :: rest =>
    let cvTa := ind.1
    let caps := ind.2
    match anyRecLarge cvTa.levelParams.length recs with
    | false => checkIndLargeElimAll triePre natOps nInds nRecs ctors recs rest
    | true =>
      match indResultSort? triePre natOps cvTa.type with
      | none => false
      | some resSort =>
        match resSort.isNeverZero with
        | true => checkIndLargeElimAll triePre natOps nInds nRecs ctors recs rest
        | false =>
          match Nat.beq nInds 1 && Nat.beq nRecs 1 with
          | false => false
          | true =>
            match ctors with
            | [] => checkIndLargeElimAll triePre natOps nInds nRecs ctors recs rest
            | _ :: _ :: _ => false
            | [(cvCa, cnP, cnF)] =>
              match Nat.beq cnF 0 with
              | true => checkIndLargeElimAll triePre natOps nInds nRecs ctors recs rest
              | false =>
                match openPisAtFvarsFO cnP cvCa.type 0 with
                | none => false
                | some cq =>
                  match openPisAtFvarsFO cnF cq.2 cnP with
                  | none => false
                  | some xq =>
                    match splitTakeExpr cnP xq.2.getAppArgsFast with
                    | none => false
                    | some pIdx =>
                      let trieInd := triePre.overlay (.indInfo cvTa caps)
                      match checkStructFieldSortsIFast trieInd true true resSort cnP xq.1 pIdx.2 natOps cnF with
                      | .ok _ => checkIndLargeElimAll triePre natOps nInds nRecs ctors recs rest
                      | .error _ => false

/-- Enforce Lean 4's `elim_only_at_universe_zero` on both native and modeled inductive blocks:
when a recursor is large (`cvR.levelParams.length > cvT.levelParams.length`) and the inductive's
result sort may be `Prop` (`!resSort.isNeverZero`), reject multi-type / multi-recursor / `≥ 2`-ctor
blocks and enforce the subsingleton-elimination field rule (`Prop` or index arg) on 1-ctor blocks
even when `resSort` is a polymorphic sort such as `Sort u` (`Foo.rec.{v,u}`). -/
def indBlockLargeElimOk (triePre : FinalTrie .anon) (natOps : Bool)
    (addedChron : List (ConstantInfo .anon)) : Bool :=
  let sp := splitIndBlockCis addedChron
  checkIndLargeElimAll triePre natOps sp.1.length sp.2.2.length sp.2.1 sp.2.2 sp.1

/-- Plan the exact chronological constants that `checkDeclTrieFinal` will install for `d`,
advancing `acc : PlanAcc`. For non-basis `.indDecl`, invokes `checkNativeFast`/`checkModeledFO`
on `acc.env` so Phase 2 hits the exact same `(env, p)` / `(env, block)` call via Aiur memoization
while keeping the entire shard on ONE immutable `FinalEnv`. -/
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
          let res : SilentM .anon (Env .anon) :=
            match nativeParts?FO nP block with
            | some p =>
              match (indexedFind? acc.trie 0 (auxKey p.cvT.name .model)).isSome with
              | true =>
                match modeledBlockGuardsOk acc.trie nP block with
                | true => checkModeledFO acc.env block acc.natOps
                | false => .error ()
              | false => checkNativeFast acc.env p acc.natOps
            | none =>
              match modeledBlockGuardsOk acc.trie nP block with
              | true => checkModeledFO acc.env block acc.natOps
              | false => .error ()
          match res with
          | .error _ => none
          | .ok env' =>
            let k := Nat.sub env'.consts.length acc.env.consts.length
            let addedChron := listReverseConstInfo (listTakeConstInfo k env'.consts)
            match indBlockLargeElimOk acc.trie acc.natOps addedChron with
            | false => none
            | true => planPushCisStrict acc addedChron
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
def checkPreSlotDefVal (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (preTrie postTrie : FinalTrie .anon) (natOps : Bool) (c : WConstant) (wd : WDef)
    (selfKey : Key .anon) (rVal : RootConvRes) : Bool :=
  match rVal with
  | .okPre valPre =>
    match indexedFind? postTrie 0 selfKey with
    | none => keyIsCompilerTrustFO selfKey || keyEqFO selfKey sorryAxName
    | some ci =>
      match ci with
      | .defnInfo cvA valA _ =>
        match isModeledProjDefn st c wd with
        | true =>
          match tryProjRewriteDefn rt hashWordsFn st preTrie c wd cvA valPre natOps with
          | some _ => true
          | none => exprEqFO valA (zetaElimIfHasLet valPre)
        | false => exprEqFO valA (zetaElimIfHasLet valPre)
      | .thmInfo _ valA => exprEqFO valA (zetaElimIfHasLet valPre)
      | .axiomInfo _ => true
      | .indInfo _ _ | .ctorInfo _ _ _ | .recInfo _ _ _ _ | .projInfo _ => false
  | .okUnannot _ | .fail => true

def checkPreSlotsMutsDefnLoop (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (preTrie postTrie : FinalTrie .anon) (natOps : Bool)
    (blockAddr : DigestWords) (c : WConstant) (rctx : RootConvCtx)
    (idx rootOff : Nat) : List WMutConst → Bool
  | [] => true
  | m :: rest =>
    match m with
    | .defn wd =>
      let mAddr := mutMemberProjAddr hashWordsFn blockAddr idx (.defn wd)
      let mKey := keyOfAddrWith rt st.modelKeys mAddr
      let rTyp := convertRootSlotCtx rctx rootOff wd.typ
      let rVal := convertRootSlotCtx rctx (Nat.succ rootOff) wd.value
      match checkPreSlotType postTrie mKey rTyp &&
            checkPreSlotDefVal rt hashWordsFn st preTrie postTrie natOps c wd mKey rVal with
      | false => false
      | true =>
        checkPreSlotsMutsDefnLoop rt hashWordsFn st preTrie postTrie natOps blockAddr c rctx
          (Nat.succ idx) (Nat.add rootOff 2) rest
    | .indc _ | .recr _ => false

/-- Check the binder pre-slots of the owned constant at `addr`. -/
def checkOwnedPreSlotsAt (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (preTrie postTrie : FinalTrie .anon) (natOps : Bool) (addr : DigestWords) : Bool :=
  match constTrieLookup st.consts addr with
  | none => true
  | some lc =>
    let c := lc.c
    match c.binders with
    | [] => true
    | _ :: _ =>
      match c.info with
      | .defn wd =>
        let (selfKey, remapLarge, indLvls) := match addrModelLookup st.modelKeys addr with
          | some entry => (entry.key, entry.remapLarge, entry.indLvls)
          | none => (keyOfAddr rt addr, false, 0)
        let conv : ConvCtx :=
          { refsTree := buildIdxDigestTree c.refs
            refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
            recurKeysTree := idxKeyInsert .empty 0 selfKey
            univsTree := buildIdxLevelTree (match remapLarge with
              | true => mapWUnivsLargeIxon indLvls c.univs
              | false => mapWUnivs c.univs)
            blobs := st.blobs }
        let rctx := mkRootConvCtx conv c.binders remapLarge indLvls c.sharing
        let rTyp := convertRootSlotCtx rctx 0 wd.typ
        let rVal := convertRootSlotCtx rctx 1 wd.value
        checkPreSlotType postTrie selfKey rTyp &&
        checkPreSlotDefVal rt hashWordsFn st preTrie postTrie natOps c wd selfKey rVal
      | .axio a =>
        match a.isUnsafe with
        | true => true
        | false =>
          let selfKey := keyOfAddrWith rt st.modelKeys addr
          match isQuotSoundKey selfKey with
          | true => true
          | false =>
            let conv : ConvCtx :=
              { refsTree := buildIdxDigestTree c.refs
                refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
                recurKeysTree := idxKeyInsert .empty 0 selfKey
                univsTree := buildIdxLevelTree (mapWUnivs c.univs)
                blobs := st.blobs }
            let rctx := mkRootConvCtx conv c.binders false 0 c.sharing
            checkPreSlotType postTrie selfKey (convertRootSlotCtx rctx 0 a.typ)
      | .muts ms =>
        match mutsHasIndc ms || mutsAllRecr ms with
        | true => true
        | false =>
          let conv : ConvCtx :=
            { refsTree := buildIdxDigestTree c.refs
              refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
              recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn addr 0 ms)
              univsTree := buildIdxLevelTree (mapWUnivs c.univs)
              blobs := st.blobs }
          let rctx := mkRootConvCtx conv c.binders false 0 c.sharing
          checkPreSlotsMutsDefnLoop rt hashWordsFn st preTrie postTrie natOps addr c rctx 0 0 ms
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
      match checkOwnedPreSlotsAt rt hashWordsFn st trie trie true addr with
      | false => false
      | true => verifyPreSlotsSelfContained rt hashWordsFn st trie rest

/-- Build the self-contained declaration list and evidences from a loaded environment. -/
def buildDeclsFromLoaded (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) : Option (List (Declaration .anon) × Evidences .anon × Bool) :=
  let rec buildList (emittedBlocks : AddrNatTrie) (revDs : List (Declaration .anon))
      (preOk punitAuto : Bool) (seenModelDefns : KeyTrie .anon Bool) :
      List DigestWords → Option (List (Declaration .anon) × Bool)
    | [] => some (listReverseDecl revDs, preOk)
    | addr :: rest =>
      match addrSetContains st.assumedSet addr with
      | true => buildList emittedBlocks revDs preOk punitAuto seenModelDefns rest
      | false =>
        match constTrieLookup st.consts addr with
        | none => none
        | some lc =>
          match lc.c.info with
          | .defn wd =>
            match wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs with
            | none => none
            | some res =>
              let d := res.1
              let p1 := res.2
              let seen' := recordSeenModelDefn st.modelKeys addr d seenModelDefns
              match isModeledProjDefn st lc.c wd with
              | false => buildList emittedBlocks (d :: revDs) (preOk && p1) punitAuto seen' rest
              | true =>
                match d with
                | .defnDecl cv valE hint =>
                  match planDeclsFinalLoop false
                          { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] }
                          (listReverseDecl revDs) with
                  | none => none
                  | some acc =>
                    match tryProjRewriteDefn rt hashWordsFn st acc.trie lc.c wd cv valE with
                    | some valR =>
                      match (indexedFind? acc.trie 0 punitName).isNone with
                      | true =>
                        buildList emittedBlocks (.defnDecl cv valR hint :: .basisDecl .punitK :: revDs)
                          false true seen' rest
                      | false =>
                        buildList emittedBlocks (.defnDecl cv valR hint :: revDs) false punitAuto seen' rest
                    | none => buildList emittedBlocks (d :: revDs) (preOk && p1) punitAuto seen' rest
                | .axiomDecl _ | .thmDecl .. | .opaqueDecl .. | .basisDecl _ | .indDecl .. | .quotDecl .. =>
                  buildList emittedBlocks (d :: revDs) (preOk && p1) punitAuto seen' rest
          | .axio _ | .quot _ =>
            match wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs with
            | none => none
            | some res => buildList emittedBlocks (res.1 :: revDs) (preOk && res.2) punitAuto seenModelDefns rest
          | .recr r =>
            match majorIndInfo rt hashWordsFn st lc.c r with
            | some _ => buildList emittedBlocks revDs preOk punitAuto seenModelDefns rest
            | none => none
          | .cPrj _ _ _ | .rPrj _ _ | .iPrj _ _ | .dPrj _ _ =>
            buildList emittedBlocks revDs preOk punitAuto seenModelDefns rest
          | .muts ms =>
            match addrSetContains emittedBlocks addr with
            | true => buildList emittedBlocks revDs preOk punitAuto seenModelDefns rest
            | false =>
              let emitted' := addrSetInsert emittedBlocks addr
              match mutsHasIndc ms with
              | true =>
                if !wMutConstsNoDefn ms then none else
                let skipPU : Bool :=
                  match punitAuto with
                  | false => false
                  | true =>
                    match findFirstIndc 0 ms with
                    | some pFirst =>
                      keyEqFO (keyOfAddr rt (mutMemberProjAddr hashWordsFn addr pFirst.1 (.indc pFirst.2))) punitName
                    | none => false
                match skipPU with
                | true =>
                  if isCanonicalPUnitMutsBlock rt hashWordsFn st none addr lc.c ms then
                    buildList emitted' revDs preOk punitAuto seenModelDefns rest
                  else none
                | false =>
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
                  | some d =>
                    match addrDigestLookup st.modelRecBlocks addr with
                    | none => buildList emitted' (d :: revDs) preOk punitAuto seenModelDefns rest
                    | some _ =>
                      match indDeclHasPriorModelsInSeen seenModelDefns d with
                      | true => buildList emitted' (d :: revDs) preOk punitAuto seenModelDefns rest
                      | false => none
              | false =>
                match mutsAllRecr ms with
                | true =>
                  if allMutsRecsMajorNoAsm rt hashWordsFn st addr lc.c ms then
                    buildList emitted' revDs preOk punitAuto seenModelDefns rest
                  else none
                | false =>
                  match convertMutsDefnBlock rt hashWordsFn st addr lc.c ms with
                  | none => none
                  | some res =>
                    let ds1 := res.1
                    let p1 := res.2
                    match mutsHasModeledProjDefn st lc.c ms with
                    | false => buildList emitted' (listRevPrependDecl ds1 revDs) (preOk && p1) punitAuto seenModelDefns rest
                    | true =>
                      match planDeclsFinalLoop false
                              { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] }
                              (listReverseDecl revDs) with
                      | none => none
                      | some acc =>
                        let rw := rewriteMutsDefnDecls rt hashWordsFn st acc.trie lc.c ms ds1 p1 false
                        match rw.2.2 with
                        | true =>
                          buildList emitted' (listRevPrependDecl rw.1 (.basisDecl .punitK :: revDs))
                            (preOk && rw.2.1) true seenModelDefns rest
                        | false =>
                          buildList emitted' (listRevPrependDecl rw.1 revDs) (preOk && rw.2.1) punitAuto seenModelDefns rest
  match buildList .empty [] true false KeyTrie.empty st.order with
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

/-- Constant infos installed for an assumed standalone recursor. -/
def buildAssumedStandaloneRecCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (addr : DigestWords) (recC : WConstant) (r : WRec)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) :=
  let rKey := keyOfAddrWith rt st.modelKeys addr
  match basisKindOfRoleKey? rKey with
  | some bk =>
    if verifyBasisStandaloneRecPin rt bk addr recC r && (indexedFind? trie 0 rKey).isSome then
      some []
    else none
  | none =>
  match indexedFind? trie 0 rKey with
  | some _ => some []
  | none =>
    if keyListContainsFO reservedBasisNames rKey then none else
    match majorIndInfo rt hashWordsFn st recC r with
    | none => none
    | some mInfo =>
      match mInfo.singleFormer with
      | true =>
        buildAssumedNativeRecCi trie mInfo.tKey rKey mInfo.indLvls mInfo.nParams mInfo.nIndices mInfo.ctorKeys r
      | false =>
      let indLvls := mInfo.indLvls
      if !(Nat.beq r.lvls indLvls || Nat.beq r.lvls (Nat.succ indLvls)) then none else
      let large := Nat.beq r.lvls (Nat.succ indLvls)
      let conv : ConvCtx :=
        { refsTree := buildIdxDigestTree recC.refs
          refKeysTree := buildRefKeysTreeWith rt st.modelKeys recC.refs
          recurKeysTree := idxKeyInsert .empty 0 rKey
          univsTree := buildIdxLevelTree (mapWUnivsRec large indLvls recC.univs)
          blobs := st.blobs }
      let rctx := mkRootConvCtx conv [] large indLvls recC.sharing
      let rTyp := convertRootSlotCtx rctx 0 r.typ
      match finalizeAssumedExpr trie rTyp natOps with
      | none => none
      | some kty =>
        let majorIdx := r.params + r.motives + r.minors + r.indices
        let rulePrefix := r.params + r.motives + r.minors
        let cvR : ConstantVal .anon := ⟨rKey, recLevelParams indLvls r.lvls, kty⟩
        let trieRule := trie.overlay (.recInfo cvR majorIdx rulePrefix [])
        match buildAssumedRecRules trie trieRule rctx rKey kty majorIdx rulePrefix
                mInfo.singleFormer 1 mInfo.ctorKeys r.rules natOps with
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

def buildAssumedMutsRecsCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (blockAddr : DigestWords) (recC : WConstant) (rms : List WMutConst)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) :=
  match findFirstMutsRecInfo rt hashWordsFn st recC rms with
  | none => none
  | some firstInfo =>
    let indLvls := firstInfo.indLvls
    let refsTree := buildIdxDigestTree recC.refs
    let refKeysTree := buildRefKeysTreeWith rt st.modelKeys recC.refs
    let recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn blockAddr 0 rms)
    let rec prepAll (j rootOff : Nat) (trieRule : FinalTrie .anon) :
        List WMutConst → Option (FinalTrie .anon × List PreparedAssumedRec)
      | [] => some (trieRule, [])
      | .recr r :: rest =>
        let rAddr := mutMemberProjAddr hashWordsFn blockAddr j (.recr r)
        let rKey := keyOfAddrWith rt st.modelKeys rAddr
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
          if keyListContainsFO reservedBasisNames rKey then none else
          match majorIndInfo rt hashWordsFn st recC r with
          | none => none
          | some mInfo =>
            let useNative := match rms with
              | [_] => mInfo.singleFormer
              | _ => mInfo.singleFormer && Nat.beq r.motives 1
            match useNative with
            | true =>
              match buildAssumedNativeRecCi trie mInfo.tKey rKey mInfo.indLvls mInfo.nParams
                      mInfo.nIndices mInfo.ctorKeys r with
              | none => none
              | some nativeCis =>
                match nativeCis with
                | [] => none
                | ci :: more =>
                  match more with
                  | _ :: _ => none
                  | [] =>
                    let trieRule' := trieRule.overlay ci
                    match prepAll (Nat.succ j) nextOff trieRule' rest with
                    | some (tFinal, items) => some (tFinal, .native ci :: items)
                    | none => none
            | false =>
              if !(Nat.beq r.lvls indLvls || Nat.beq r.lvls (Nat.succ indLvls)) then none else
              let large := Nat.beq r.lvls (Nat.succ indLvls)
              let conv : ConvCtx :=
                { refsTree, refKeysTree, recurKeysTree
                  univsTree := buildIdxLevelTree (mapWUnivsRec large indLvls recC.univs)
                  blobs := st.blobs }
              let rctx := mkRootConvCtx conv [] large indLvls recC.sharing
              let rTyp := convertRootSlotCtx rctx rootOff r.typ
              match finalizeAssumedExpr trie rTyp natOps with
              | none => none
              | some kty =>
                let majorIdx := r.params + r.motives + r.minors + r.indices
                let rulePrefix := r.params + r.motives + r.minors
                let cvR : ConstantVal .anon := ⟨rKey, recLevelParams indLvls r.lvls, kty⟩
                let trieRule' := trieRule.overlay (.recInfo cvR majorIdx rulePrefix [])
                let item : PreparedAssumedRec :=
                  .modeled rKey cvR r majorIdx rulePrefix large rootOff mInfo.ctorKeys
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
          match p with
          | .native ci =>
            finishAll (tCur.overlay ci) (ci :: revAcc) rest
          | .modeled rKey cvR r majorIdx rulePrefix large rootOff ctorKeys =>
            let conv : ConvCtx :=
              { refsTree, refKeysTree, recurKeysTree
                univsTree := buildIdxLevelTree (mapWUnivsRec large indLvls recC.univs)
                blobs := st.blobs }
            let rctx := mkRootConvCtx conv [] large indLvls recC.sharing
            match buildAssumedRecRules tCur trieRule rctx rKey cvR.type majorIdx rulePrefix
                    false (Nat.succ rootOff) ctorKeys r.rules natOps with
            | none => none
            | some kRules =>
              let ci : ConstantInfo .anon := .recInfo cvR majorIdx rulePrefix kRules
              finishAll (tCur.overlay ci) (ci :: revAcc) rest
      finishAll trie [] preps

def convertAssumedCtors (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (indIdx : Nat) (trieTmp : FinalTrie .anon)
    (rctx : RootConvCtx) (rootOff : Nat)
    (ctors : List WCtor) (natOps : Bool := true) (pos : Nat := 0) :
    Option (List (ConstantVal .anon × Nat × Nat)) :=
  match ctors with
  | [] => some []
  | ct :: rest =>
    match Nat.beq ct.cidx pos with
    | false => none
    | true =>
      let cAddr := mutCtorProjAddr hashWordsFn blockAddr indIdx ct.cidx
      let cKey := keyOfAddr rt cAddr
      let rTy := convertRootSlotCtx rctx rootOff ct.typ
      match finalizeAssumedExpr trieTmp rTy natOps with
      | none => none
      | some kty =>
        match convertAssumedCtors rt hashWordsFn blockAddr indIdx trieTmp rctx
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

def buildAssumedMutsIndCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) :=
  if !wMutConstsNoDefn ms then none else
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
      let nInds := mutsIndcCount ms
      let isModeledOpt : Option Bool :=
        match Nat.ble 2 nInds with
        | true => some true
        | false =>
          match Nat.beq nInds 1 with
          | false => some false
          | true => blockIsModeled hashWordsFn st blockAddr c ms
      match isModeledOpt with
      | none => none
      | some isModeledBlock =>
        let isNativeSingle := Nat.beq nInds 1 && !isModeledBlock
        let conv : ConvCtx :=
          { refsTree := buildIdxDigestTree c.refs
            refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
            recurKeysTree := buildIndcRecurKeysTree rt hashWordsFn blockAddr 0 .empty ms
            univsTree := buildIdxLevelTree (mapWUnivs c.univs)
            blobs := st.blobs }
        let rctx : RootConvCtx := match c.sharing with
          | [] => mkRootConvCtx conv [] false 0 []
          | _ :: _ =>
            let rawTree := buildRawWExprTree c.sharing
            let usedS := collectWIndMutsOnlyShareIdxs rawTree .empty ms
            mkRootConvCtxFiltered usedS conv [] false 0 c.sharing
        let rec prepInds (idx rootOff : Nat) (trieTmp : FinalTrie .anon) :
            List WMutConst → Option (FinalTrie .anon × List PreparedAssumedInd)
          | [] => some (trieTmp, [])
          | m :: rest =>
            let nextOff := Nat.add rootOff (mutConstRootCount m)
            match m with
            | .indc ind =>
              let iAddr := mutMemberProjAddr hashWordsFn blockAddr idx (.indc ind)
              let iKey := keyOfAddr rt iAddr
              let rTy := convertRootSlotCtx rctx rootOff ind.typ
              match finalizeAssumedExpr trie rTy natOps with
              | none => none
              | some kty =>
                let cvT0 : ConstantVal .anon := ⟨iKey, levelParamsRange ind.lvls, kty⟩
                let normOpt : Option (ConstantVal .anon × Ix.Kernel.Level) :=
                  match isNativeSingle with
                  | false => some (cvT0, .zero)
                  | true => normAssumedIndType trie cvT0 (Nat.add ind.params ind.indices) natOps
                match normOpt with
                | none => none
                | some (cvTa, resSort) =>
                  let trieTmp' := trieTmp.overlay (.indInfo cvTa {})
                  let item : PreparedAssumedInd :=
                    { idx, ind, iKey, cvT := cvTa, ctorsRootOff := Nat.succ rootOff, resSort }
                  match prepInds (Nat.succ idx) nextOff trieTmp' rest with
                  | some (tFinal, items) => some (tFinal, item :: items)
                  | none => none
            | .defn _ | .recr _ => prepInds (Nat.succ idx) nextOff trieTmp rest
        match prepInds 0 0 trie ms with
        | none => none
        | some (trieTmp, indPreps) =>
          let rec buildInds (tCur : FinalTrie .anon) (revAcc : List (ConstantInfo .anon)) :
              List PreparedAssumedInd → Option (FinalTrie .anon × List (ConstantInfo .anon))
            | [] => some (tCur, revAcc)
            | p :: rest =>
              match convertAssumedCtors rt hashWordsFn blockAddr p.idx trieTmp rctx
                      p.ctorsRootOff p.ind.ctors natOps with
              | none => none
              | some rawCtorList =>
                let ctorListOpt : Option (List (ConstantVal .anon × Nat × Nat)) :=
                  match isNativeSingle with
                  | false => some rawCtorList
                  | true => normAssumedCtorList trieTmp p.iKey natOps rawCtorList
                match ctorListOpt with
                | none => none
                | some ctorList =>
                  let resSort := p.resSort
                  let isProp := levelIsZeroFO resSort
                  let caps : IndCaps .anon :=
                    match ctorList with
                    | [] => {}
                    | (cvCa, _, nF) :: moreCs =>
                      match moreCs with
                      | _ :: _ => {}
                      | [] =>
                        match isNativeSingle with
                        | false => {}
                        | true =>
                          let isRec := ctorFieldMentionsConst p.iKey p.ind.params nF cvCa.type
                          { eta := Nat.beq p.ind.indices 0 && !isProp && !isRec
                            etaCtor := some cvCa.name
                            etaParams := p.ind.params
                            etaFields := nF
                            unitlike := Nat.beq p.ind.indices 0 && Nat.beq nF 0
                            unitParams := p.ind.params
                            ruleK := Nat.beq nF 0 && isProp
                            sortZ := Level.zeronessOf resSort }
                  let indCi : ConstantInfo .anon := .indInfo p.cvT caps
                  let t1 := tCur.overlay indCi
                  let r1 := indCi :: revAcc
                  let (t2, r2) := pushAssumedCtorsLocal t1 r1 ctorList
                  let nextOpt : Option (FinalTrie .anon × List (ConstantInfo .anon)) :=
                    match ctorList with
                    | [] => some (t2, r2)
                    | (cvCa, _, nF) :: moreCs =>
                      match moreCs with
                      | _ :: _ => some (t2, r2)
                      | [] =>
                        match isNativeSingle with
                        | false => some (t2, r2)
                        | true =>
                          match Nat.beq p.ind.indices 0 with
                          | false => some (t2, r2)
                          | true =>
                            match structProjBodiesFO p.iKey p.ind.params nF cvCa.type with
                            | none => some (t2, r2)
                            | some bodies =>
                              let guardsOpt : Option (List Ix.Kernel.Level) :=
                                match Nat.beq resSort.evalOne 0 with
                                | false => some (listReplicateLevel nF .zero)
                                | true =>
                                  match inferStructFieldSortsAssumed t2 cvCa.type p.ind.params nF natOps with
                                  | some sorts => some (structProjGuardsFO cvCa.type p.ind.params nF sorts)
                                  | none => none
                              match guardsOpt with
                              | none => none
                              | some guards =>
                                let tbl : ProjTable .anon :=
                                  ⟨p.iKey, p.cvT.levelParams, p.ind.params, cvCa.name, nF,
                                   resSort, bodies, guards, 1⟩
                                let pCi : ConstantInfo .anon := .projInfo tbl
                                some (t2.overlay pCi, pCi :: r2)
                  match nextOpt with
                  | none => none
                  | some (t3, r3) => buildInds t3 r3 rest
          match buildInds trie [] indPreps with
          | none => none
          | some (_, rev1) => some (listReverseConstInfo rev1)

def buildAssumedInlineRecCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (addr : DigestWords) (idx : Nat) (blockAddr : DigestWords)
    (trie : FinalTrie .anon) (_natOps : Bool := true) : Option (List (ConstantInfo .anon)) :=
  match constTrieLookup st.consts blockAddr with
  | none => none
  | some blkLC =>
    match wConstIsUnsafe blkLC.c with
    | true => none
    | false =>
      match blkLC.c.info with
      | .muts ms =>
        if !wMutConstsNoDefn ms then none else
        match mutsHasIndc ms with
        | false => some []
        | true =>
          let rKey := keyOfAddrWith rt st.modelKeys addr
          match indexedFind? trie 0 rKey with
          | some _ => some []
          | none =>
            if keyListContainsFO reservedBasisNames rKey then none else
            match nthMutConst? idx ms with
            | some (.recr r) =>
              match findFirstIndc 0 ms with
              | none => none
              | some (firstPos, firstInd) =>
                let nInds := mutsIndcCount ms
                match Nat.beq nInds 1 with
                | false => none
                | true =>
                  match blockIsModeled hashWordsFn st blockAddr blkLC.c ms with
                  | none => none
                  | some true => none
                  | some false =>
                    let tKey := keyOfAddr rt (mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd))
                    let cKeys := wCtorKeys rt hashWordsFn blockAddr firstPos firstInd.ctors
                    buildAssumedNativeRecCi trie tKey rKey firstInd.lvls firstInd.params firstInd.indices cKeys r
            | some (.indc _) | some (.defn _) | none => none
      | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. =>
        some []

def buildRecurKeysForIdxs (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (modelKeys : AddrModelTrie) (blockAddr : DigestWords) (selfIdx : Nat) (ms : List WMutConst)
    (acc : IdxKeyTree) : List Nat → Option IdxKeyTree
  | [] => some acc
  | j :: rest =>
    match Nat.beq j selfIdx with
    | true => buildRecurKeysForIdxs rt hashWordsFn modelKeys blockAddr selfIdx ms acc rest
    | false =>
      match nthMutConst? j ms with
      | none => none
      | some m =>
        let mKey := keyOfAddrWith rt modelKeys (mutMemberProjAddr hashWordsFn blockAddr j m)
        buildRecurKeysForIdxs rt hashWordsFn modelKeys blockAddr selfIdx ms (idxKeyInsert acc j mKey) rest

def buildAssumedOneMutsDefnCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (addr : DigestWords) (lc : LoadedConst) (idx : Nat) (blockAddr : DigestWords)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) :=
  let selfKey := keyOfAddrWith rt st.modelKeys addr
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
            match buildRecurKeysForIdxs rt hashWordsFn st.modelKeys blockAddr idx ms
                    (idxKeyInsert .empty idx selfKey) sr.recurIdxs with
            | none => none
            | some recurKeysTree =>
              let conv : ConvCtx :=
                { refsTree := buildIdxDigestTree blkLC.c.refs
                  refKeysTree := buildRefKeysTreeWith rt st.modelKeys blkLC.c.refs
                  recurKeysTree
                  univsTree := buildIdxLevelTree (mapWUnivs blkLC.c.univs)
                  blobs := st.blobs }
              let rctx := mkRootConvCtxFiltered sr.visitedShare conv blkLC.c.binders false 0 blkLC.c.sharing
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
                  let rwOpt : Option (Ix.Kernel.Expr .anon) :=
                    match rVal.toExpr? with
                    | some rawVal => tryProjRewriteDefn rt hashWordsFn st trie blkLC.c d cv rawVal natOps
                    | none => none
                  match rwOpt with
                  | some valR =>
                    let needPU := (indexedFind? trie 0 punitName).isNone
                    let t1 := match needPU with
                      | true => overlayCisList trie BasisKind.punitK.declsA
                      | false => trie
                    match finalizeAssumedExpr t1 (.okUnannot valR) natOps with
                    | none => none
                    | some valA =>
                      let ci : ConstantInfo .anon := .defnInfo cv valA (hintOfTag lc.hintTag)
                      match needPU with
                      | true => some (listAppendConstInfo BasisKind.punitK.declsA [ci])
                      | false => some [ci]
                  | none =>
                    let rValFinal := match (wProjDefnTarget? blkLC.c d).isSome with
                      | true => convertRootUnannotFallback conv blkLC.c.sharing d.value
                      | false => rVal
                    match finalizeAssumedExpr trie rValFinal natOps with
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
      refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
      recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn blockAddr 0 ms)
      univsTree := buildIdxLevelTree (mapWUnivs c.univs)
      blobs := st.blobs }
  let rctx := mkRootConvCtx conv c.binders false 0 c.sharing
  let rec go (idx rootOff : Nat) (tCur : FinalTrie .anon) (curNatOps : Bool)
      (revAcc : List (ConstantInfo .anon)) :
      List WMutConst → Option (List (ConstantInfo .anon))
    | [] => some (listReverseConstInfo revAcc)
    | .defn d :: rest =>
      let mAddr := mutMemberProjAddr hashWordsFn blockAddr idx (.defn d)
      let mKey := keyOfAddrWith rt st.modelKeys mAddr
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
            let rwOpt : Option (Ix.Kernel.Expr .anon) :=
              match rVal.toExpr? with
              | some rawVal => tryProjRewriteDefn rt hashWordsFn st tCur c d cv rawVal curNatOps
              | none => none
            match rwOpt with
            | some valR =>
              let needPU := (indexedFind? tCur 0 punitName).isNone
              let t1 := match needPU with
                | true => overlayCisList tCur BasisKind.punitK.declsA
                | false => tCur
              let rev1 := match needPU with
                | true => listReverseConstInfoAux BasisKind.punitK.declsA revAcc
                | false => revAcc
              match finalizeAssumedExpr t1 (.okUnannot valR) curNatOps with
              | none => none
              | some valA =>
                let ci : ConstantInfo .anon := .defnInfo cv valA hint
                let nextNatOps := match !natAssumed && listHasNatOpRoleFO [ci] with
                  | true => false
                  | false => curNatOps
                go (Nat.succ idx) nextOff (t1.overlay ci) nextNatOps (ci :: rev1) rest
            | none =>
              let rValFinal := match (wProjDefnTarget? c d).isSome with
                | true => convertRootUnannotFallback conv c.sharing d.value
                | false => rVal
              match finalizeAssumedExpr tCur rValFinal curNatOps with
              | none => none
              | some valA =>
                let ci : ConstantInfo .anon := .defnInfo cv valA hint
                let nextNatOps := match !natAssumed && listHasNatOpRoleFO [ci] with
                  | true => false
                  | false => curNatOps
                go (Nat.succ idx) nextOff (tCur.overlay ci) nextNatOps (ci :: revAcc) rest
    | _ :: _ => none
  go 0 0 trie natOps [] ms

def buildAssumedSingletonCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (addr : DigestWords) (lc : LoadedConst)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) :=
  let c := lc.c
  let selfKey := keyOfAddrWith rt st.modelKeys addr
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
            refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
            recurKeysTree := idxKeyInsert .empty 0 selfKey
            univsTree := buildIdxLevelTree (mapWUnivs c.univs)
            blobs := st.blobs }
        let rctx := mkRootConvCtx conv [] false 0 c.sharing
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
          refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
          recurKeysTree := idxKeyInsert .empty 0 selfKey
          univsTree := buildIdxLevelTree (mapWUnivs c.univs)
          blobs := st.blobs }
      match d.kind with
      | .thm | .opaq =>
        let rctx : RootConvCtx := match c.sharing with
          | [] => mkRootConvCtx conv c.binders false 0 []
          | _ :: _ =>
            match lc.usedShare with
            | some .empty => mkRootConvCtx conv c.binders false 0 []
            | some usedS => mkRootConvCtxFiltered usedS conv c.binders false 0 c.sharing
            | none =>
              let rawTree := buildRawWExprTree c.sharing
              let usedS := collectUsedShareIdxsFuel rawTree wExprDepthFuel .empty d.typ
              mkRootConvCtxFiltered usedS conv c.binders false 0 c.sharing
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
        let rctx := mkRootConvCtx conv c.binders false 0 c.sharing
        let rTyp := convertRootSlotCtx rctx 0 d.typ
        let rVal := convertRootSlotCtx rctx 1 d.value
        match finalizeAssumedExpr trie rTyp natOps with
        | none => none
        | some tyA =>
          let cv : ConstantVal .anon := ⟨selfKey, levelParamsRange d.lvls, tyA⟩
          let rwOpt : Option (Ix.Kernel.Expr .anon) :=
            match rVal.toExpr? with
            | some rawVal => tryProjRewriteDefn rt hashWordsFn st trie c d cv rawVal natOps
            | none => none
          match rwOpt with
          | some valR =>
            let needPU := (indexedFind? trie 0 punitName).isNone
            let t1 := match needPU with
              | true => overlayCisList trie BasisKind.punitK.declsA
              | false => trie
            match finalizeAssumedExpr t1 (.okUnannot valR) natOps with
            | none => none
            | some valA =>
              let ci : ConstantInfo .anon := .defnInfo cv valA (hintOfTag lc.hintTag)
              match needPU with
              | true => some (listAppendConstInfo BasisKind.punitK.declsA [ci])
              | false => some [ci]
          | none =>
            let rValFinal := match (wProjDefnTarget? c d).isSome with
              | true => convertRootUnannotFallback conv c.sharing d.value
              | false => rVal
            match finalizeAssumedExpr trie rValFinal natOps with
            | none => none
            | some valA =>
              some [.defnInfo cv valA (hintOfTag lc.hintTag)]
  | .recr _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts _ => some []

def hasOwnedStandaloneRec (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) : Bool :=
  match mutsHasIndc ms && Nat.beq (mutsIndcCount ms) 1 with
  | false => false
  | true =>
    match findFirstIndc 0 ms with
    | none => false
    | some (firstPos, firstInd) =>
      let firstIndAddr := mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd)
      match anyRecNotAssumed st.assumedSet (recsTrieLookup st.recsByMajor firstIndAddr) with
      | false => false
      | true =>
        match blockIsModeled hashWordsFn st blockAddr c ms with
        | some false => true
        | some true | none => false

def anyCtorOwned (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) (indPos : Nat) : List WCtor → Bool
  | [] => false
  | ct :: rest =>
    match isOwnedLoadedAddr st (mutCtorProjAddr hashWordsFn blockAddr indPos ct.cidx) with
    | true => true
    | false => anyCtorOwned hashWordsFn st blockAddr indPos rest

def hasOwnedIndProj (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) : Bool :=
  match mutsHasIndc ms && Nat.beq (mutsIndcCount ms) 1 && !mutsHasRecr ms with
  | false => false
  | true =>
    match findFirstIndc 0 ms with
    | none => false
    | some (firstPos, firstInd) =>
      let firstIndAddr := mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd)
      match isOwnedLoadedAddr st firstIndAddr ||
            anyCtorOwned hashWordsFn st blockAddr firstPos firstInd.ctors with
      | false => false
      | true =>
        match blockIsModeled hashWordsFn st blockAddr c ms with
        | some false => true
        | some true | none => false

def blockPromotedToOwned (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) : Bool :=
  match constTrieLookup st.consts blockAddr with
  | none => false
  | some lc =>
    match lc.c.info with
    | .muts ms =>
      hasOwnedStandaloneRec hashWordsFn st blockAddr lc.c ms ||
      hasOwnedIndProj hashWordsFn st blockAddr lc.c ms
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

def allMutsRecsMajorOkAux (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (recBlockAddr : DigestWords) (recC : WConstant)
    (checkAssumed foundOwner : Bool) : List WMutConst → Bool
  | [] => foundOwner
  | .recr r :: rest =>
    match majorIndInfo rt hashWordsFn st recC r with
    | none => false
    | some mInfo =>
      let isOwner :=
        match addrDigestLookup st.modelRecBlocks mInfo.blockAddr with
        | some rb =>
          digestWordsEq rb recBlockAddr &&
          (!checkAssumed || !addrSetContains st.assumedSet mInfo.blockAddr)
        | none => false
      allMutsRecsMajorOkAux rt hashWordsFn st recBlockAddr recC checkAssumed (foundOwner || isOwner) rest
  | _ :: _ => false

def allMutsRecsMajorOk (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (recBlockAddr : DigestWords) (recC : WConstant) (checkAssumed : Bool) :
    List WMutConst → Bool
  | [] => false
  | .recr r :: rest =>
    match majorIndInfo rt hashWordsFn st recC r with
    | none => false
    | some mInfo =>
      match rest with
      | [] =>
        !(checkAssumed && addrSetContains st.assumedSet mInfo.blockAddr &&
          !blockPromotedToOwned hashWordsFn st mInfo.blockAddr)
      | _ :: _ =>
        let isOwner :=
          match addrDigestLookup st.modelRecBlocks mInfo.blockAddr with
          | some rb =>
            digestWordsEq rb recBlockAddr &&
            (!checkAssumed || !addrSetContains st.assumedSet mInfo.blockAddr)
          | none => false
        allMutsRecsMajorOkAux rt hashWordsFn st recBlockAddr recC checkAssumed isOwner rest
  | _ :: _ => false

def buildOwnedDeclsAt (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (emitted : AddrNatTrie) (addr : DigestWords) (planTrie : FinalTrie .anon)
    (natOps : Bool := true) :
    Option (AddrNatTrie × List (Declaration .anon) × Bool) :=
  match constTrieLookup st.consts addr with
  | none => none
  | some lc =>
    match lc.c.info with
    | .defn wd =>
      match wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs with
      | none => none
      | some res =>
        let d := res.1
        let pre := res.2
        match d with
        | .defnDecl cv valE hint =>
          match tryProjRewriteDefn rt hashWordsFn st planTrie lc.c wd cv valE natOps with
          | some valR =>
            match (indexedFind? planTrie 0 punitName).isNone with
            | true => some (emitted, [.basisDecl .punitK, .defnDecl cv valR hint], false)
            | false => some (emitted, [.defnDecl cv valR hint], false)
          | none => some (emitted, [.defnDecl cv valE hint], pre)
        | .axiomDecl _ | .thmDecl .. | .opaqueDecl .. | .basisDecl _ | .indDecl .. | .quotDecl .. =>
          some (emitted, [d], pre)
    | .axio _ | .quot _ =>
      match wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs with
      | some res => some (emitted, [res.1], res.2)
      | none => none
    | .recr r =>
      match majorIndInfo rt hashWordsFn st lc.c r with
      | some mInfo =>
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
            let alreadyPUnit : Bool :=
              match findFirstIndc 0 ms with
              | some pFirst =>
                let firstKey := keyOfAddr rt (mutMemberProjAddr hashWordsFn addr pFirst.1 (.indc pFirst.2))
                keyEqFO firstKey punitName && (indexedFind? planTrie 0 punitName).isSome
              | none => false
            match alreadyPUnit with
            | true =>
              if isCanonicalPUnitMutsBlock rt hashWordsFn st (some planTrie) addr lc.c ms natOps then
                some (emitted', [], true)
              else none
            | false =>
              match convertMutsIndBlock rt hashWordsFn st (some planTrie) addr lc.c ms natOps with
              | some d =>
                match addrDigestLookup st.modelRecBlocks addr with
                | none => some (emitted', [d], false)
                | some _ =>
                  match indDeclHasPriorModelsInTrie planTrie d with
                  | true => some (emitted', [d], false)
                  | false => none
              | none => none
        | false =>
          match mutsAllRecr ms with
          | true =>
            if allMutsRecsMajorOk rt hashWordsFn st addr lc.c true ms then
              some (emitted', [], true)
            else none
          | false =>
            match convertMutsDefnBlock rt hashWordsFn st addr lc.c ms with
            | some res =>
              let rw := rewriteMutsDefnDecls rt hashWordsFn st planTrie lc.c ms res.1 res.2 false natOps
              match rw.2.2 with
              | true => some (emitted', .basisDecl .punitK :: rw.1, rw.2.1)
              | false => some (emitted', rw.1, rw.2.1)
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
            | false => checkOwnedPreSlotsAt rt hashWordsFn st acc.trie acc'.trie acc.natOps addr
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
  | checkModel (addr : DigestWords)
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

/-- True iff `info` is a projection wrapper whose owner block is in `adviceSet`
(ensures projections of channel-7 helper blocks stay owned rather than assumed). -/
def ownerInAdvice (adviceSet : AddrNatTrie) : WConstInfo → Bool
  | .cPrj _ _ b => addrSetContains adviceSet b
  | .rPrj _ b => addrSetContains adviceSet b
  | .iPrj _ b => addrSetContains adviceSet b
  | .dPrj _ b => addrSetContains adviceSet b
  | .defn _ | .recr _ | .axio _ | .quot _ | .muts _ => false

def addrNatTrieIsEmpty : AddrNatTrie → Bool
  | .empty => true
  | .leaf .. | .branch .. | .bucket .. => false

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

/-- Result of loading channel-7 modeled-inductive advice for a mutual/nested inductive block. -/
structure ModelAdviceStep where
  ok : Bool
  st : LoadedEnv
  nextWork : List WorkItem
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

/-- Extract the last binder domain of a `.all`-telescope (unsharing `.share` via `sharing`). -/
def wLastAllDomFuel (sharing : List WExpr) : Nat → WExpr → Option WExpr
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .share i =>
      match nthWExpr? sharing i with
      | some se => wLastAllDomFuel sharing fuel se
      | none => none
    | .all dom body =>
      match wUnshareFuel sharing (Nat.succ sharing.length) body with
      | .all _ _ => wLastAllDomFuel sharing fuel body
      | .sort _ | .var _ | .ref .. | .recur .. | .prj .. | .prjTail .. | .str _ | .nat _
      | .app .. | .lam .. | .letE .. | .letTail .. | .share _ => some dom
    | .sort _ | .var _ | .ref .. | .recur .. | .prj .. | .prjTail .. | .str _ | .nat _
    | .app .. | .lam .. | .letE .. | .letTail .. => none

/-- Extract the inductive `.iPrj` address from a recursor's first motive carrier
(mirrors `rec_family_block`, handling both primary and nested-auxiliary recursors). -/
def wRecFirstMotiveIndAddr? (c : WConstant) (r : WRec) : Option DigestWords :=
  let uf := Nat.succ c.sharing.length
  match wStripAllFuel c.sharing uf r.params r.typ with
  | none => none
  | some stripped =>
    match stripped with
    | .all mdom _ =>
      match wLastAllDomFuel c.sharing (Nat.add 64 uf) mdom with
      | none => none
      | some carrier =>
        match wAppHeadFuel c.sharing (Nat.add 64 uf) carrier with
        | .ref idx _ => nthDigestWords? c.refs idx
        | .sort _ | .var _ | .recur .. | .prj .. | .prjTail .. | .str _ | .nat _
        | .app .. | .lam .. | .all .. | .letE .. | .letTail .. | .share _ => none
    | .sort _ | .var _ | .ref .. | .recur .. | .prj .. | .prjTail .. | .str _ | .nat _
    | .app .. | .lam .. | .letE .. | .letTail .. | .share _ => none

/-- True iff no address in `addrs` appears in `s` (strict first-order F52-Ch7 disjointness guard). -/
def addrListDisjointFrom (s : AddrNatTrie) : List DigestWords → Bool
  | [] => true
  | a :: rest =>
    match addrSetContains s a with
    | true => false
    | false => addrListDisjointFrom s rest

/-- Monomorphic result of loading/expanding one DFS node in `collectStoreFuel`. -/
structure CollectNodeStep where
  ok : Bool
  st : LoadedEnv
  nextTodo : List WorkItem

/-- Worklist item for order-independent owned-set pre-closure (`collectOwnedSetEnvStoreFuel`). -/
inductive OwnedSetItem where
  | enter (addr : DigestWords) (checkStrict : Bool)
  | checkModel (addr : DigestWords)
  deriving BEq, DecidableEq

/-- Build `OwnedSetItem.enter` worklist items from a list of addresses. -/
def mkOwnedSetItems (checkStrict : Bool) : List DigestWords → List OwnedSetItem
  | [] => []
  | a :: rest => .enter a checkStrict :: mkOwnedSetItems checkStrict rest

/-- First-order list append for `OwnedSetItem`. -/
def listAppendOwnedSetItem : List OwnedSetItem → List OwnedSetItem → List OwnedSetItem
  | [], ys => ys
  | x :: xs, ys => x :: listAppendOwnedSetItem xs ys

/-- Extract target addresses from `.enter` worklist items returned by `loadModelAdvice*`. -/
def workItemEnterAddrs : List WorkItem → List DigestWords
  | [] => []
  | .enter a _ _ :: rest => a :: workItemEnterAddrs rest
  | .checkModel _ :: rest => workItemEnterAddrs rest
  | .exit _ _ :: rest => workItemEnterAddrs rest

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
      refKeysTree := buildRefKeysTreeWith rt .empty c.refs
      recurKeysTree := idxKeyInsert .empty 0 selfKey
      univsTree := buildIdxLevelTree (mapWUnivs c.univs)
      blobs := .empty }
  let rctx := mkRootConvCtx conv [] false 0 c.sharing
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
-- across Layers 1, 2, 3, 4 (B_EMPTY mixed .indc+.defn, B_PUNIT alreadyPUnit/skipPU bypass,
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
  -- Sanity: lookupRoleByAddr binds role 15 (.emptyRec) on evilDPrjAddr / homEvilAddr / mrEvilAddr
  lookupRoleByAddr rt evilDPrjAddr == some .emptyRec &&
  lookupRoleByAddr rtHom homEvilAddr == some .emptyRec &&
  lookupRoleByAddr rtMr mrEvilAddr == some .emptyRec &&
  -- Layer 2: convertMutsIndBlock rejects B_EMPTY (mixed .indc+.defn)
  (convertMutsIndBlock rt hFn st none bEmptyAddr bEmptyC bEmptyMs).isNone &&
  -- Layer 2: alreadyPUnit / isCanonicalPUnitMutsBlock* / buildOwnedDeclsAt* reject B_PUNIT even when PUnit is in planTrie
  !isCanonicalPUnitMutsBlock rt hFn st (some punitFalseTrie) bPunitAddr bPunitC bPunitMs &&
  (buildOwnedDeclsAt rt hFn st .empty bPunitAddr punitFalseTrie).isNone &&
  -- Layer 3: buildAssumedOneMutsDefnCis* rejects .dPrj into mixed B_EMPTY (both basis role & non-basis key)
  (buildAssumedOneMutsDefnCis rt hFn st evilDPrjAddr evilLC 1 bEmptyAddr falseTrie).isNone &&
  (buildAssumedOneMutsDefnCis default hFn st evilDPrjAddr evilLC 1 bEmptyAddr falseTrie).isNone &&
  -- Layer 3: buildAssumedOneMutsDefnCis* rejects .dPrj bound to basis role 15 even on homogeneous all-.defn block
  (buildAssumedOneMutsDefnCis rtHom hFn st homEvilAddr homEvilLC 0 bHomDefAddr falseTrie).isNone &&
  -- Finding 24 (Beta-13) Layer 2: collectStandaloneRecs* fails closed on 2-recursor MR block
  (collectStandaloneRecs rtMr hFn .empty 0 [punitUnitName] .empty [mrLC]).isNone &&
  -- Finding 24 (Beta-13) Layer 3: buildAssumedMutsRecsCis rejects forged emptyRec in MR
  (buildAssumedMutsRecsCis rtMr hFn st mrAddr mrC mrMs punitFalseTrie).isNone &&
  -- Layer 1/E: Binding role-kind check rejects role 15 bound to .dPrj (F23) and to 2-rec MR (F24)
  !roleBindingKindOk rt hFn st { roleIdx := 15, addr := evilDPrjAddr } &&
  !roleBindingKindOk rtMr hFn st { roleIdx := 15, addr := mrEvilAddr } &&
  -- Layer 4: IxCK advanceAssumedListFinal kernel guard rejects forged .thmInfo (F23) and forged .recInfo (F24)
  -- on emptyRecName, while accepting canonical BasisKind.{emptyK,punitK}.declsA!
  !assumedReservedBasisOkFO (md := .anon) (.thmInfo ⟨emptyRecName, [], .const falseName []⟩ (.sort .zero)) &&
  !assumedReservedBasisOkFO (md := .anon)
    (.recInfo ⟨emptyRecName, [], .forallE (.const punitName [.zero]) (.const falseName []) .leanNever⟩ 0 0 []) &&
  assumedReservedBasisListOkFO (BasisKind.emptyK.declsA (md := .anon)) &&
  assumedReservedBasisListOkFO (BasisKind.punitK.declsA (md := .anon))

-- Finding 39 (Alpha-20, P0) defense-in-depth exploit rejection controls:
-- B_FAKE (1-inductive, 1-ctor `let _ : Type 0 := List.{0} Fake in Fake`, 0-param, 0-index, 0-field)
-- MUST fail closed (`none`) across `addrIsInductive`, `blockIsModeled*`, `buildAssumedMutsIndCis*`,
-- `majorIndInfo`, and `buildAssumedInlineRecCis`
-- whenever `listAddr` is absent from `st.consts` (skipped via Channel-8 / `Store.absent`),
-- MUST classify as `some true` with `{}` caps (NO `unitlike`/`eta`/`ProjTable`) when `listAddr` is `.iPrj`,
-- and MUST classify as `some false` (native caps) when `listAddr` is a loaded non-inductive `.defn`!
#guard
  let rec hAcc (a b : Nat) : ByteList → Nat × Nat
    | .nil => (a, b)
    | .cons x xs => hAcc ((a * 131 + x + 1) % 4294967291) ((b * 257 + x + 7) % 4294967291) xs
  let hFn : ByteList → DigestWords := fun bs =>
    let p := hAcc 3 5 bs
    { w0 := p.1, w1 := p.2, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let listBlkAddr : DigestWords := { w0 := 301, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let listAddr : DigestWords := { w0 := 302, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let bFakeAddr : DigestWords := { w0 := 303, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let boolAddr : DigestWords := { w0 := 304, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  -- Fake.mk : let _ : Type 0 := List.{0} Fake in Fake
  let fakeCtorTyp : WExpr :=
    .letE 0 (.letTail (.sort 1) (.letTail (.app (.ref 0 (.cons 0 .nil)) (.recur 0 .nil)) (.recur 0 .nil)))
  let fakeCtor : WCtor :=
    { isUnsafe := false, lvls := 0, cidx := 0, params := 0, fields := 0,
      listedModes := false, fieldModes := .nil, typ := fakeCtorTyp }
  let fakeInd : WInd :=
    { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 1, ctors := [fakeCtor] }
  let fakeRec : WRec :=
    { k := false, isUnsafe := false, lvls := 0, params := 0, indices := 0, motives := 0, minors := 0,
      typ := .all (.recur 0 .nil) (.ref 1 .nil), rules := [{ fields := 0, rhs := .ref 1 .nil }] }
  let bFakeMs : List WMutConst := [.indc fakeInd, .recr fakeRec]
  let bFakeC : WConstant :=
    { info := .muts bFakeMs, sharing := [], refs := [listAddr, boolAddr], univs := [.zero, .succ .zero], binders := [] }
  let fakeIPrjAddr := mutMemberProjAddr hFn bFakeAddr 0 (.indc fakeInd)
  let fakeRecStandalone : WRec :=
    { k := false, isUnsafe := false, lvls := 0, params := 0, indices := 0, motives := 0, minors := 0,
      typ := .all (.ref 0 .nil) (.ref 1 .nil), rules := [{ fields := 0, rhs := .ref 1 .nil }] }
  let recStandaloneC : WConstant :=
    { info := .recr fakeRecStandalone, sharing := [], refs := [fakeIPrjAddr, boolAddr], univs := [.zero], binders := [] }
  let mkProjWC (info : WConstInfo) : WConstant :=
    { info, sharing := [], refs := [], univs := [], binders := [] }
  -- Shard 2 env with `listAddr` SKIPPED / ABSENT from `st.consts`
  let stMissing : LoadedEnv :=
    recordLoadedConst { addr := bFakeAddr, c := bFakeC, hintTag := 0 }
      (recordLoadedConst { addr := fakeIPrjAddr, c := mkProjWC (.iPrj 0 bFakeAddr), hintTag := 0 }
        default)
  -- Env with `listAddr` loaded as `.iPrj 0 listBlkAddr` (genuine List inductive!)
  let stWithList : LoadedEnv :=
    recordLoadedConst { addr := listAddr, c := mkProjWC (.iPrj 0 listBlkAddr), hintTag := 0 } stMissing
  -- Env with `listAddr` loaded as non-inductive `.defn`
  let stWithDefn : LoadedEnv :=
    recordLoadedConst { addr := listAddr, c := mkProjWC (.defn ⟨.defn, .safe, 0, 0, .sort 0, .sort 0⟩), hintTag := 0 } stMissing
  let fakeRecAddr := mutMemberProjAddr hFn bFakeAddr 1 (.recr fakeRec)
  let boolKey : Key .anon := keyOfAddr default boolAddr
  let fakeCtorKey : Key .anon := keyOfAddr default (mutCtorProjAddr hFn bFakeAddr 0 0)
  let baseTrie : FinalTrie .anon :=
    overlayCisList KeyTrie.empty [
      .indInfo ⟨boolKey, [], .sort (.succ .zero)⟩ {},
      .ctorInfo ⟨fakeCtorKey, [], .const boolKey []⟩ 0 0
    ]
  -- 1. Absent `listAddr` fails closed across ALL modeled/assumed entrypoints!
  addrIsInductive stMissing listAddr == none &&
  blockIsModeled hFn stMissing bFakeAddr bFakeC bFakeMs == none &&
  (buildAssumedMutsIndCis default hFn stMissing bFakeAddr bFakeC bFakeMs .empty).isNone &&
  (majorIndInfo default hFn stMissing recStandaloneC fakeRecStandalone).isNone &&
  (buildAssumedInlineRecCis default hFn stMissing fakeRecAddr 1 bFakeAddr baseTrie).isNone &&
  -- 2. Loaded `.iPrj` `listAddr` classifies `B_FAKE` as modeled (`some true`) with `{}` caps (NO unitlike/eta/ProjTable!)
  addrIsInductive stWithList listAddr == some true &&
  blockIsModeled hFn stWithList bFakeAddr bFakeC bFakeMs == some true &&
  (match buildAssumedMutsIndCis default hFn stWithList bFakeAddr bFakeC bFakeMs .empty with
   | some (.indInfo _ caps :: [.ctorInfo ..]) => Ix.Kernel.indCapsEqFO caps {} && !caps.unitlike && !caps.eta
   | _ => false) &&
  (match majorIndInfo default hFn stWithList recStandaloneC fakeRecStandalone with
   | some mi => !mi.singleFormer
   | none => false) &&
  -- 3. Loaded non-inductive `.defn` `listAddr` classifies `B_FAKE` as native (`some false`) with `unitlike := true`
  addrIsInductive stWithDefn listAddr == some false &&
  blockIsModeled hFn stWithDefn bFakeAddr bFakeC bFakeMs == some false &&
  (match buildAssumedMutsIndCis default hFn stWithDefn bFakeAddr bFakeC bFakeMs .empty with
   | some (.indInfo _ caps :: _) => caps.unitlike && caps.eta
   | _ => false) &&
  -- 4. `collectNestedContainerRefs*` extracts `[listAddr]` on `B_FAKE` and `[]` on non-nested 1-inductive blocks
  collectNestedContainerRefs hFn bFakeAddr bFakeC bFakeMs == some [listAddr]

-- Finding 41 (Beta-23, P0) defense-in-depth exploit rejection controls:
-- Poisoned `WBinderBlock`s (`.zero 0` → `BinderMeta.leanAlways`, or `.never 0` → `BinderMeta.leanNever`)
-- hashed into an assumed inductive block `B_EVIL` (`Evil.c0, Evil.c1 : Nat → Evil`) or assumed axiom
-- MUST NEVER be trusted verbatim by `buildAssumedMutsIndCis*`, `buildAssumedInlineRecCis*`,
-- `buildAssumedStandaloneRecCis*`, `buildAssumedMutsRecsCis*`, or `buildAssumedSingletonCis*` (`.axio` / proj fallback):
-- fresh `annotateFinal false 0` MUST stamp `BinderMeta.leanNever` on `Nat → Evil` (`Type 0`), NOT `leanAlways`!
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
  -- Poisoned WBinderBlocks claiming `Nat → Evil` is `Prop` (`BinderMeta.leanAlways = { pw := .ifAllZero [] }`)!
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
-- A multi-recursor block whose primary `.recr` targets owned modeled block `B_NESTED` and whose
-- auxiliary `.recr` targets an assumed container block `B_CONT` (`!= B_NESTED`) MUST be accepted
-- iff `st.modelRecBlocks[B_NESTED] == some recBlockAddr` and `B_NESTED ∉ st.assumedSet`, while
-- rogue/unbound 2-recr blocks (Finding 24) and orphan blocks (`B_NESTED ∈ st.assumedSet`) MUST
-- still be rejected.
#guard
  let rec hAcc (a b : Nat) : ByteList → Nat × Nat
    | .nil => (a, b)
    | .cons x xs => hAcc ((a * 131 + x + 1) % 4294967291) ((b * 257 + x + 7) % 4294967291) xs
  let hFn : ByteList → DigestWords := fun bs =>
    let p := hAcc 13 17 bs
    { w0 := p.1, w1 := p.2, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let bNestedAddr : DigestWords := { w0 := 501, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let nestedIPrj : DigestWords := { w0 := 502, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let bContAddr : DigestWords := { w0 := 503, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let contIPrj : DigestWords := { w0 := 504, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let recBlkAddr : DigestWords := { w0 := 505, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let rogueBlkAddr : DigestWords := { w0 := 506, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let mkIndBlk (typ : WExpr) : WConstant :=
    let ind : WInd := { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ, ctors := [] }
    { info := .muts [.indc ind], sharing := [], refs := [], univs := [.zero, .succ .zero], binders := [] }
  let mkProjWC (info : WConstInfo) : WConstant :=
    { info, sharing := [], refs := [], univs := [], binders := [] }
  let recPrimary : WRec :=
    { k := false, isUnsafe := false, lvls := 0, params := 0, indices := 0, motives := 0, minors := 0,
      typ := .all (.ref 0 .nil) (.sort 0), rules := [] }
  let recAux : WRec :=
    { k := false, isUnsafe := false, lvls := 0, params := 0, indices := 0, motives := 0, minors := 0,
      typ := .all (.ref 1 .nil) (.sort 0), rules := [] }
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
    { stBase with modelRecBlocks := addrDigestInsert .empty bNestedAddr recBlkAddr }
  let stOrphan : LoadedEnv :=
    { stBound with assumedSet := addrSetInsert stBound.assumedSet bNestedAddr }
  -- 1. Registered nested multi-recr block passes even though auxiliary major `bContAddr` is != `bNestedAddr` and assumed
  allMutsRecsMajorNoAsm default hFn stBound recBlkAddr recC recMs &&
  allMutsRecsMajorOk default hFn stBound recBlkAddr recC true recMs &&
  -- 2. Rogue / unbound multi-recr block (Finding 24) fails closed
  !allMutsRecsMajorNoAsm default hFn stBase recBlkAddr recC recMs &&
  !allMutsRecsMajorNoAsm default hFn stBound rogueBlkAddr recC recMs &&
  !allMutsRecsMajorOk default hFn stBase recBlkAddr recC true recMs &&
  !allMutsRecsMajorOk default hFn stBound rogueBlkAddr recC true recMs &&
  -- 3. Orphan multi-recr block whose owner `bNestedAddr` is assumed fails closed when `checkAssumed = true`
  !allMutsRecsMajorOk default hFn stOrphan recBlkAddr recC true recMs

-- IX-10 regression control: constructor `cidx` MUST equal its 0-based position in `ind.ctors`
-- (matching `IxCK/Kernel/Ixon/Reader.lean` `unless ctor.cidx.toNat == j`), across both walked
-- (`convertWCtors` / `convertMutsIndBlock`) and assumed (`convertAssumedCtors` /
-- `buildAssumedMutsIndCis`) paths.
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
      { k := false, isUnsafe := false, lvls := 0, params := 0, indices := 0, motives := 0, minors := ctors.length,
        typ := .all (.recur 0 .nil) (.sort 0), rules := recRules }
    let ms : List WMutConst := [.indc ind, .recr r]
    ({ info := .muts ms, sharing := [], refs := [], univs := [.zero, .succ .zero], binders := [] }, ms)
  let (goodC, goodMs) := mkBlk [c0, c1]
  let (badStartC, badStartMs) := mkBlk [c1]
  let (badGapC, badGapMs) := mkBlk [c0, c2]
  let (badDupC, badDupMs) := mkBlk [c0, c0]
  let st : LoadedEnv := default
  -- Valid sequential cidx [0, 1] accepted across walked & assumed paths
  (convertMutsIndBlock default hFn st none blkAddr goodC goodMs).isSome &&
  (buildAssumedMutsIndCis default hFn st blkAddr goodC goodMs .empty).isSome &&
  -- Mismatched cidx ([1], [0, 2], [0, 0]) rejected across both paths
  (convertMutsIndBlock default hFn st none blkAddr badStartC badStartMs).isNone &&
  (buildAssumedMutsIndCis default hFn st blkAddr badStartC badStartMs .empty).isNone &&
  (convertMutsIndBlock default hFn st none blkAddr badGapC badGapMs).isNone &&
  (buildAssumedMutsIndCis default hFn st blkAddr badGapC badGapMs .empty).isNone &&
  (convertMutsIndBlock default hFn st none blkAddr badDupC badDupMs).isNone &&
  (buildAssumedMutsIndCis default hFn st blkAddr badDupC badDupMs .empty).isNone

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
  match wSingletonToDeclPreWith rt .empty a c .opaque blobs with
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
          match convertWCtors rt hashWordsFn a idx shareTree ctx ind.ctors with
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
`keyOfAddr rt` and `buildRefKeysTree rt`, resolving each member's major from `consts`. -/
def plainRecFamily (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (consts : ConstTrie) (blobs : BlobTrie) (a : DigestWords) (c : WConstant)
    (ms : List WMutConst) : List (ConstantInfo .anon) :=
  let refsTree := buildIdxDigestTree c.refs
  let refKeysTree := buildRefKeysTree rt c.refs
  let recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn a 0 ms)
  let rec go (j : Nat) : List WMutConst → Option (List (ConstantInfo .anon))
    | [] => some []
    | .recr r :: rest =>
      let rAddr := mutMemberProjAddr hashWordsFn a j (.recr r)
      let rKey := keyOfAddr rt rAddr
      match plainIndLvlsOfRecMajor consts c r, plainCtorKeysOfRecMajor rt hashWordsFn consts c r with
      | some indLvls, some cKeys =>
        match convertWRec rKey indLvls cKeys r c.sharing refsTree refKeysTree recurKeysTree c.univs blobs,
              go (Nat.succ j) rest with
        | some rInfo, some restRs => some (rInfo :: restRs)
        | _, _ => none
      | _, _ => none
    | _ :: _ => none
  match go 0 ms with
  | none => []
  | some recs => recs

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
  let rctx := mkRootConvCtx conv c.binders false 0 c.sharing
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
