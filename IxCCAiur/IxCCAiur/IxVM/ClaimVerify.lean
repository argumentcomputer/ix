import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCK.Kernel.Checker
import IxCK.Kernel.Checker.Silent
import IxCK.Kernel.Checker.FinalCheck
import Blake3.Pure

/-! # Full Single-Source `IxVM::verify_claim` Verifier (`IxCCAiur.IxVM.ClaimVerify`)

Pure, total, Mathlib-free Lean 4 implementation of the complete `IxVM::verify_claim`
protocol over the 8-field Goldilocks public claim-digest ABI (`d0 .. d7 : Nat`),
invoking the **unmodified** certified kernel (`Ix.Kernel.checkDeclsPure`,
`Ix.Kernel.whnf`, `Ix.Kernel.isDefEqCore`, `Ix.Kernel.inferTypeCore`,
`Ix.Kernel.annotateCore`, `Ix.Kernel.ensureSortCore`) and C5 `@[circuit_intrinsic]`
witness-IO / BLAKE3 boundaries (`Wire.{ioReadClaim, ioReadChannel, ioReadTag,
blake3Hash, blake3HashWords}`).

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
  `Ix.Kernel.checkDeclsPure .verified` and role `.eqns` via `checkRoleEquationsPure`.

Zero `Std.HashMap`, zero `Std.HashSet`, zero `USize`, zero `EStateM`, zero `Cached`,
zero `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`/`partial`/`unsafe`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ClaimVerify

open Ix.Kernel
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire

/-- Pure kernel fuel (`2^40 ≥ 2^39`, `< 2^56`) used for `checkDeclsTrieFinalWithFinal` / `whnfFinal`
inside `ClaimVerify` (enables exact `FuelErase` `exact2Pow39 = true`). -/
def claimKernelFuel : Nat := 1099511627776

/-- DFS / transitive-collection step fuel (`2^40 ≥ 2^39`, `< 2^56`, enables exact `FuelErase`). -/
def claimWalkFuel : Nat := 1099511627776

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

/-- Hash a 33-byte Merkle leaf (`0x00 || addr32`) directly to `DigestWords`. -/
def hashLeaf33Circuit (a : DigestWords) : DigestWords :=
  blake3HashWords (.cons 0 (digestWordsToByteList a))

/-- Hash a 65-byte Merkle internal node (`0x01 || l32 || r32`) directly to `DigestWords`. -/
def hashNode65Circuit (l r : DigestWords) : DigestWords :=
  blake3HashWords (.cons 1 (prependDigestWords l (digestWordsToByteList r)))

/-- Concrete circuit `AssumptionTree` body parser using `Wire.parseAddrWords` and
fixed-width leaf/node BLAKE3 helpers (zero `ByteList` address allocations, zero `byteListAppend`). -/
def parseATreeBodyCircuit : Nat → ByteList → ParseATreeWords
  | 0, s => { ok := false, rootHash := zeroDigestWords, leaves := .nil, rest := s }
  | fuel + 1, s =>
    let fail : ParseATreeWords := { ok := false, rootHash := zeroDigestWords, leaves := .nil, rest := s }
    match s with
    | .nil => fail
    | .cons tag rest =>
      match Nat.beq tag 0 with
      | true =>
        let pA := parseAddrWords rest
        match pA.ok with
        | false => fail
        | true =>
          let h := hashLeaf33Circuit pA.addr
          { ok := true, rootHash := h, leaves := .cons pA.addr .nil, rest := pA.rest }
      | false =>
        match Nat.beq tag 1 with
        | true => { ok := true, rootHash := zeroDigestWords, leaves := .nil, rest := rest }
        | false =>
          match Nat.beq tag 2 with
          | false => fail
          | true =>
            let pL := parseATreeBodyCircuit fuel rest
            match pL.ok with
            | false => fail
            | true =>
              let pR := parseATreeBodyCircuit fuel pL.rest
              match pR.ok with
              | false => fail
              | true =>
                let h := hashNode65Circuit pL.rootHash pR.rootHash
                { ok := true, rootHash := h,
                  leaves := digestWordsListAppend pL.leaves pR.leaves, rest := pR.rest }

/-- Load and authenticate a channel-1 `AssumptionTree` in the circuit (1-row `digestWordsEq`). -/
def loadAssumptionTreeCircuit (rootAddr : DigestWords) : ParseATreeLoad :=
  let rawBytes := ioReadChannelWords 1 rootAddr
  match rawBytes with
  | .nil => { ok := false, leaves := .nil }
  | .cons tag rest =>
    match Nat.beq tag 226 with
    | false => { ok := false, leaves := .nil }
    | true =>
      let p := parseATreeBodyCircuit wireParseFuel rest
      match p.ok with
      | false => { ok := false, leaves := .nil }
      | true =>
        match p.rest with
        | .cons _ _ => { ok := false, leaves := .nil }
        | .nil =>
          match digestWordsEq p.rootHash rootAddr with
          | true => { ok := true, leaves := p.leaves }
          | false => { ok := false, leaves := .nil }

/-- Verify a `Contains` claim payload (`validator == 0`, `treeAddr`, `targetAddr`, EOF)
in the circuit (`KernelClaim.lean:1939-1944`). Strictly first-order, flat `DigestWords`. -/
def verifyContainsCircuit (validator : Nat) (payload : ByteList) : Nat :=
  match Nat.beq validator 0 with
  | false => 0
  | true =>
    let pTree := parseAddrWords payload
    match pTree.ok with
    | false => 0
    | true =>
      let pTarget := parseAddrWords pTree.rest
      match pTarget.ok with
      | false => 0
      | true =>
        match pTarget.rest with
        | .cons _ _ => 0
        | .nil =>
          let tRes := loadAssumptionTreeCircuit pTree.addr
          match tRes.ok with
          | false => 0
          | true =>
            match digestWordsInList pTarget.addr tRes.leaves with
            | true => 1
            | false => 0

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

def checkOptExprStreamCircuit (fuel : Nat) (optExpected : OptDigestWords) (s : ByteList) : SkipRes :=
  let sk := skipWExprFuel fuel s
  match sk.ok with
  | false => { ok := false, rest := s }
  | true =>
    match optExpected with
    | .none => { ok := true, rest := sk.rest }
    | .some expected =>
      let pSlice := parseBytesN sk.nBytes s
      match pSlice.ok && digestWordsEq (blake3HashWords pSlice.bytes) expected with
      | true => { ok := true, rest := sk.rest }
      | false => { ok := false, rest := s }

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

def checkRevealDefStreamCircuit (fuel : Nat)
    (optK : OptDefKind) (optS : OptDefSafety) (optL : OptNat)
    (optT optV : OptDigestWords) (optA : OptNat) (s : ByteList) : SkipRes :=
  let fail : SkipRes := { ok := false, rest := s }
  let pFlags := parseU8 s
  match pFlags.ok with
  | false => fail
  | true =>
    let sp4 := splitTag4 pFlags.val
    let spQ := splitQuad sp4.r
    let assertsCode := sp4.q
    let kindCode := spQ.q
    let safetyCode := quadVal spQ.r
    match Nat.ble kindCode 2 && Nat.ble safetyCode 2 && validDefAssertsCode assertsCode with
    | false => fail
    | true =>
      let kind : WDefKind := match kindCode with | 0 => .defn | 1 => .opaq | _ => .thm
      let safety : WDefSafety := match spQ.r with | .q0 => .unsaf | .q1 => .safe | _ => .part
      match checkOptDefKindEq kind optK && checkOptDefSafetyEq safety optS &&
            checkOptNatEq assertsCode optA with
      | false => fail
      | true =>
        let pLvls := parseTagN0Small pFlags.rest
        match pLvls.ok && checkOptNatEq pLvls.val optL with
        | false => fail
        | true =>
          let pT := checkOptExprStreamCircuit fuel optT pLvls.rest
          match pT.ok with
          | false => fail
          | true => checkOptExprStreamCircuit fuel optV pT.rest

def checkRevealRecRulesStreamCircuit (fuel pos : Nat) :
    Nat → List RevealRecRule → ByteList → SkipRes
  | 0, rs, s =>
    match rs with
    | [] => { ok := true, rest := s }
    | _ :: _ => { ok := false, rest := s }
  | n + 1, rs, s =>
    match rs with
    | [] => { ok := false, rest := s }
    | cr :: crs =>
      let fail : SkipRes := { ok := false, rest := s }
      let pFields := parseTagN0Small s
      match pFields.ok && Nat.beq cr.ruleIdx pos && Nat.beq pFields.val cr.fields with
      | false => fail
      | true =>
        let pRhs := checkOptExprStreamCircuit fuel (.some cr.rhsAddr) pFields.rest
        match pRhs.ok with
        | false => fail
        | true => checkRevealRecRulesStreamCircuit fuel (Nat.succ pos) n crs pRhs.rest

def checkRevealRecStreamCircuit (fuel : Nat)
    (optK optU : OptBool) (optL optP optI optM optMin : OptNat)
    (optT : OptDigestWords) (optRules : OptRevealRules) (s : ByteList) : SkipRes :=
  let fail : SkipRes := { ok := false, rest := s }
  let pFlags := parseU8 s
  match pFlags.ok && Nat.ble pFlags.val 3 with
  | false => fail
  | true =>
    let k := Nat.beq pFlags.val 1 || Nat.beq pFlags.val 3
    let isUnsafe := Nat.beq pFlags.val 2 || Nat.beq pFlags.val 3
    match checkOptBoolEq k optK && checkOptBoolEq isUnsafe optU with
    | false => fail
    | true =>
      let pLvls := parseTagN0Small pFlags.rest
      match pLvls.ok && checkOptNatEq pLvls.val optL with
      | false => fail
      | true =>
        let pParams := parseTagN0Small pLvls.rest
        match pParams.ok && checkOptNatEq pParams.val optP with
        | false => fail
        | true =>
          let pIndices := parseTagN0Small pParams.rest
          match pIndices.ok && checkOptNatEq pIndices.val optI with
          | false => fail
          | true =>
            let pMotives := parseTagN0Small pIndices.rest
            match pMotives.ok && checkOptNatEq pMotives.val optM with
            | false => fail
            | true =>
              let pMinors := parseTagN0Small pMotives.rest
              match pMinors.ok && checkOptNatEq pMinors.val optMin with
              | false => fail
              | true =>
                let pT := checkOptExprStreamCircuit fuel optT pMinors.rest
                match pT.ok with
                | false => fail
                | true =>
                  let pNum := parseTagN0Small pT.rest
                  match pNum.ok with
                  | false => fail
                  | true =>
                    match optRules with
                    | .none => skipWRecRulesStream fuel pNum.val pNum.rest
                    | .some rs => checkRevealRecRulesStreamCircuit fuel 0 pNum.val rs pNum.rest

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

def checkRevealCtorsStreamAux (fuel pos : Nat) (claimed : List (Nat × RevealCtorInfo)) :
    Nat → ByteList → SkipRes
  | 0, s => { ok := true, rest := s }
  | n + 1, s =>
    let fail : SkipRes := { ok := false, rest := s }
    let entries := ctorEntriesFor pos claimed
    let pFlags := parseU8 s
    match pFlags.ok && Nat.ble pFlags.val 3 with
    | false => fail
    | true =>
      let isUnsafe := Nat.beq pFlags.val 1 || Nat.beq pFlags.val 3
      let listedModes := Nat.beq pFlags.val 2 || Nat.beq pFlags.val 3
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
              match entries with
              | [] =>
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
                  | true => checkRevealCtorsStreamAux fuel (Nat.succ pos) claimed n skT.rest
              | _ :: _ =>
                let needModes := anyCtorNeedsModes entries
                let pModes : ParseFieldModes :=
                  match listedModes with
                  | false => { ok := true, anyShared := false, modes := .nil, rest := pFields.rest }
                  | true =>
                    match needModes with
                    | true => parseFieldModesAux .nil false pFields.val pFields.rest
                    | false =>
                      let skM := skipFieldModesAux false pFields.val pFields.rest
                      { ok := skM.ok, anyShared := skM.ok, modes := .nil, rest := skM.rest }
                match pModes.ok with
                | false => fail
                | true =>
                  let skT := skipWExprFuel fuel pModes.rest
                  match skT.ok with
                  | false => fail
                  | true =>
                    let typOkAndHash : Bool × DigestWords :=
                      match anyCtorNeedsTyp entries with
                      | false => (true, zeroDigestWords)
                      | true =>
                        let pSlice := parseBytesN skT.nBytes pModes.rest
                        match pSlice.ok with
                        | true => (true, blake3HashWords pSlice.bytes)
                        | false => (false, zeroDigestWords)
                    match typOkAndHash.1 &&
                          checkCtorEntriesMatch isUnsafe pLvls.val pCidx.val pParams.val pFields.val
                            pModes.modes typOkAndHash.2 entries with
                    | false => fail
                    | true => checkRevealCtorsStreamAux fuel (Nat.succ pos) claimed n skT.rest

def checkRevealIndStreamCircuit (fuel : Nat)
    (optU : OptBool) (optL optP optI : OptNat)
    (optT : OptDigestWords) (optCs : OptRevealCtors) (s : ByteList) : SkipRes :=
  let fail : SkipRes := { ok := false, rest := s }
  let pU := parseU8 s
  match pU.ok && Nat.ble pU.val 1 with
  | false => fail
  | true =>
    let isUnsafe := Nat.beq pU.val 1
    match checkOptBoolEq isUnsafe optU with
    | false => fail
    | true =>
      let pLvls := parseTagN0Small pU.rest
      match pLvls.ok && checkOptNatEq pLvls.val optL with
      | false => fail
      | true =>
        let pParams := parseTagN0Small pLvls.rest
        match pParams.ok && checkOptNatEq pParams.val optP with
        | false => fail
        | true =>
          let pIndices := parseTagN0Small pParams.rest
          match pIndices.ok && checkOptNatEq pIndices.val optI with
          | false => fail
          | true =>
            let pT := checkOptExprStreamCircuit fuel optT pIndices.rest
            match pT.ok with
            | false => fail
            | true =>
              let pNum := parseTagN0Small pT.rest
              match pNum.ok with
              | false => fail
              | true =>
                match optCs with
                | .none => skipWCtorsStream fuel pNum.val pNum.rest
                | .some cs =>
                  match allCtorIdxLt pNum.val cs with
                  | false => fail
                  | true => checkRevealCtorsStreamAux fuel 0 cs pNum.val pNum.rest

def allMutIdxLt (bound : Nat) : List (Nat × RevealMutInfo) → Bool
  | [] => true
  | (idx, _) :: rest => Nat.blt idx bound && allMutIdxLt bound rest

def mutEntriesFor (pos : Nat) : List (Nat × RevealMutInfo) → List RevealMutInfo
  | [] => []
  | (idx, mi) :: rest =>
    match Nat.beq idx pos with
    | true => mi :: mutEntriesFor pos rest
    | false => mutEntriesFor pos rest

def checkOneMutStreamCircuit (fuel tag : Nat) (mi : RevealMutInfo) (s : ByteList) : SkipRes :=
  let fail : SkipRes := { ok := false, rest := s }
  match tag with
  | 0 =>
    match mi with
    | .defn okK okS okL okT okV okA => checkRevealDefStreamCircuit fuel okK okS okL okT okV okA s
    | .indc .. => fail
    | .recr .. => fail
  | 1 =>
    match mi with
    | .indc okU okL okP okI okT okCs => checkRevealIndStreamCircuit fuel okU okL okP okI okT okCs s
    | .defn .. => fail
    | .recr .. => fail
  | 2 =>
    match mi with
    | .recr okK okU okL okP okI okM okMin okT okRs =>
      checkRevealRecStreamCircuit fuel okK okU okL okP okI okM okMin okT okRs s
    | .defn .. => fail
    | .indc .. => fail
  | _ => fail

def checkMoreMutEntriesStream (fuel tag : Nat) (s : ByteList) : List RevealMutInfo → Bool
  | [] => true
  | mi :: rest =>
    match (checkOneMutStreamCircuit fuel tag mi s).ok with
    | false => false
    | true => checkMoreMutEntriesStream fuel tag s rest

def checkRevealMutStreamAux (fuel pos : Nat) (claimed : List (Nat × RevealMutInfo)) :
    Nat → ByteList → SkipRes
  | 0, s => { ok := true, rest := s }
  | n + 1, s =>
    let fail : SkipRes := { ok := false, rest := s }
    let pTag := parseU8 s
    match pTag.ok with
    | false => fail
    | true =>
      match mutEntriesFor pos claimed with
      | [] =>
        let sk : SkipRes :=
          match pTag.val with
          | 0 => skipWDefStream fuel pTag.rest
          | 1 => skipWIndStream fuel pTag.rest
          | 2 => skipWRecStream fuel pTag.rest
          | _ => fail
        match sk.ok with
        | false => fail
        | true => checkRevealMutStreamAux fuel (Nat.succ pos) claimed n sk.rest
      | mi :: more =>
        let r1 := checkOneMutStreamCircuit fuel pTag.val mi pTag.rest
        match r1.ok && checkMoreMutEntriesStream fuel pTag.val pTag.rest more with
        | false => fail
        | true => checkRevealMutStreamAux fuel (Nat.succ pos) claimed n r1.rest

def checkRevealFlag13StreamCircuit (fuel tag : Nat) (info : RevealInfo) (s : ByteList) : SkipRes :=
  let fail : SkipRes := { ok := false, rest := s }
  match tag with
  | 0 =>
    match info with
    | .defn okK okS okL okT okV okA => checkRevealDefStreamCircuit fuel okK okS okL okT okV okA s
    | .recr .. | .axio .. | .quot .. | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts .. => fail
  | 1 =>
    match info with
    | .recr okK okU okL okP okI okM okMin okT okRs =>
      checkRevealRecStreamCircuit fuel okK okU okL okP okI okM okMin okT okRs s
    | .defn .. | .axio .. | .quot .. | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts .. => fail
  | 2 =>
    match info with
    | .axio okU okL okT =>
      let pU := parseU8 s
      match pU.ok && Nat.ble pU.val 1 && checkOptBoolEq (Nat.beq pU.val 1) okU with
      | false => fail
      | true =>
        let pLvls := parseTagN0Small pU.rest
        match pLvls.ok && checkOptNatEq pLvls.val okL with
        | false => fail
        | true => checkOptExprStreamCircuit fuel okT pLvls.rest
    | .defn .. | .recr .. | .quot .. | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts .. => fail
  | 3 =>
    match info with
    | .quot okK okL okT =>
      let pK := parseU8 s
      match pK.ok && Nat.ble pK.val 3 with
      | false => fail
      | true =>
        let kind : Ix.Kernel.QuotKind :=
          match pK.val with | 0 => .type | 1 => .ctor | 2 => .lift | _ => .ind
        match checkOptQuotKindEq kind okK with
        | false => fail
        | true =>
          let pLvls := parseTagN0Small pK.rest
          match pLvls.ok && checkOptNatEq pLvls.val okL with
          | false => fail
          | true => checkOptExprStreamCircuit fuel okT pLvls.rest
    | .defn .. | .recr .. | .axio .. | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts .. => fail
  | 4 =>
    match info with
    | .cPrj okI okCI okB =>
      let pIdx := parseTagN0Small s
      match pIdx.ok && checkOptNatEq pIdx.val okI with
      | false => fail
      | true =>
        let pCidx := parseTagN0Small pIdx.rest
        match pCidx.ok && checkOptNatEq pCidx.val okCI with
        | false => fail
        | true =>
          let pBlk := parseAddrWords pCidx.rest
          match pBlk.ok && checkOptAddrEq pBlk.addr okB with
          | true => { ok := true, rest := pBlk.rest }
          | false => fail
    | .defn .. | .recr .. | .axio .. | .quot .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts .. => fail
  | 5 =>
    match info with
    | .rPrj okI okB =>
      let pIdx := parseTagN0Small s
      match pIdx.ok && checkOptNatEq pIdx.val okI with
      | false => fail
      | true =>
        let pBlk := parseAddrWords pIdx.rest
        match pBlk.ok && checkOptAddrEq pBlk.addr okB with
        | true => { ok := true, rest := pBlk.rest }
        | false => fail
    | .defn .. | .recr .. | .axio .. | .quot .. | .cPrj .. | .iPrj .. | .dPrj .. | .muts .. => fail
  | 6 =>
    match info with
    | .iPrj okI okB =>
      let pIdx := parseTagN0Small s
      match pIdx.ok && checkOptNatEq pIdx.val okI with
      | false => fail
      | true =>
        let pBlk := parseAddrWords pIdx.rest
        match pBlk.ok && checkOptAddrEq pBlk.addr okB with
        | true => { ok := true, rest := pBlk.rest }
        | false => fail
    | .defn .. | .recr .. | .axio .. | .quot .. | .cPrj .. | .rPrj .. | .dPrj .. | .muts .. => fail
  | 7 =>
    match info with
    | .dPrj okI okB =>
      let pIdx := parseTagN0Small s
      match pIdx.ok && checkOptNatEq pIdx.val okI with
      | false => fail
      | true =>
        let pBlk := parseAddrWords pIdx.rest
        match pBlk.ok && checkOptAddrEq pBlk.addr okB with
        | true => { ok := true, rest := pBlk.rest }
        | false => fail
    | .defn .. | .recr .. | .axio .. | .quot .. | .cPrj .. | .rPrj .. | .iPrj .. | .muts .. => fail
  | _ => fail

/-- Zero-allocation streaming `Reveal` constant checker calling `Wire.blake3HashWords` directly
(zero `WExpr`/`WUniv`/`WBinderBlock` AST allocations, zero `serWExpr`/`serWBinderBlocks`). -/
def verifyRevealStreamCircuit (cBytes : ByteList)
    (info : RevealInfo) (hasBinders : Bool) (bindersAddr : DigestWords) : Bool :=
  let fuel := wireParseFuel
  let t := parseTagN4 cBytes
  match t.ok && Nat.beq t.hi32 0 with
  | false => false
  | true =>
    let pInfo : SkipRes :=
      match t.flag with
      | 12 =>
        match info with
        | .muts cs =>
          match allMutIdxLt t.lo32 cs with
          | false => { ok := false, rest := cBytes }
          | true => checkRevealMutStreamAux fuel 0 cs t.lo32 t.rest
        | .defn .. | .recr .. | .axio .. | .quot .. | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. =>
          { ok := false, rest := cBytes }
      | 13 => checkRevealFlag13StreamCircuit fuel t.lo32 info t.rest
      | _ => { ok := false, rest := cBytes }
    match pInfo.ok with
    | false => false
    | true =>
      match skipConstTailForReveal fuel pInfo.rest with
      | none => false
      | some bindersSlice =>
        match hasBinders with
        | false => true
        | true => digestWordsEq (blake3HashWords bindersSlice) bindersAddr

/-- Concrete circuit `Reveal` verifier calling `Wire.ioReadAuthChannel` (stream-hashed,
zero `_D_to_stream` copy) & `Wire.blake3HashWords` directly via zero-allocation streaming
byte-skip (`verifyRevealStreamCircuit`). -/
def verifyRevealCircuit (validator : Nat) (payload : ByteList) : Nat :=
  match Nat.beq validator 0 with
  | false => 0
  | true =>
    let pComm := parseAddrWords payload
    match pComm.ok with
    | false => 0
    | true =>
      let pInfo := parseRevealInfo pComm.rest
      match pInfo.ok with
      | false => 0
      | true =>
        let pBind := parseOptAddrWords pInfo.rest
        match pBind.ok with
        | false => 0
        | true =>
          match pBind.rest with
          | .cons _ _ => 0
          | .nil =>
            let cBytes := ioReadAuthChannel 2 pComm.addr
            match verifyRevealStreamCircuit cBytes pInfo.val pBind.hasAddr pBind.addr with
            | true => 1
            | false => 0

/-! ### Pure Host-Testable `Reveal` Twins (For `Fixtures.lean` Cross-Checks) -/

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

/-- Pure host-testable `Reveal` constant matcher parameterized by `hashWordsFn` (`Fixtures.lean`). -/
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

/-- Pure host-testable twin of `verifyRevealStreamCircuit` parameterized by `hashWordsFn`
for verifying 100% bit-exact parity against `parseWConstantExact + checkRevealConstant`. -/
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

def constTrieLookupAux (k : DigestWords) (r : SplitRadix6) (depth : Nat) : ConstTrie → Option LoadedConst
  | .empty => none
  | .leaf ek ev =>
    match digestWordsEq ek k with
    | true => some ev
    | false => none
  | .bucket es => constBucketLookup k es
  | .branch c0 c1 c2 c3 =>
    let nd := Nat.succ depth
    match quadAt r depth with
    | .q0 => constTrieLookupAux k r nd c0
    | .q1 => constTrieLookupAux k r nd c1
    | .q2 => constTrieLookupAux k r nd c2
    | .q3 => constTrieLookupAux k r nd c3

def constTrieLookup (t : ConstTrie) (k : DigestWords) : Option LoadedConst :=
  match t with
  | .empty => none
  | .leaf ek ev =>
    match digestWordsEq ek k with
    | true => some ev
    | false => none
  | .branch .. => constTrieLookupAux k (splitRadix6Fast k.w0) 0 t
  | .bucket es => constBucketLookup k es

def constTrieInsertAux (k : DigestWords) (v : LoadedConst) (r : SplitRadix6) :
    Nat → Nat → ConstTrie → ConstTrie
  | 0, _, t =>
    match t with
    | .empty => .leaf k v
    | .leaf ek ev =>
      match digestWordsEq ek k with
      | true => .leaf ek v
      | false => .bucket (.cons k v (.cons ek ev .nil))
    | .bucket es => .bucket (constBucketInsert k v es)
    | .branch .. => t
  | rem + 1, depth, t =>
    match t with
    | .empty => .leaf k v
    | .leaf ek ev =>
      match digestWordsEq ek k with
      | true => .leaf ek v
      | false =>
        let eq := quadAt (splitRadix6Fast ek.w0) depth
        let c0 := match eq with | .q0 => .leaf ek ev | .q1 | .q2 | .q3 => .empty
        let c1 := match eq with | .q1 => .leaf ek ev | .q0 | .q2 | .q3 => .empty
        let c2 := match eq with | .q2 => .leaf ek ev | .q0 | .q1 | .q3 => .empty
        let c3 := match eq with | .q3 => .leaf ek ev | .q0 | .q1 | .q2 => .empty
        let nd := Nat.succ depth
        match quadAt r depth with
        | .q0 => .branch (constTrieInsertAux k v r rem nd c0) c1 c2 c3
        | .q1 => .branch c0 (constTrieInsertAux k v r rem nd c1) c2 c3
        | .q2 => .branch c0 c1 (constTrieInsertAux k v r rem nd c2) c3
        | .q3 => .branch c0 c1 c2 (constTrieInsertAux k v r rem nd c3)
    | .bucket es => .bucket (constBucketInsert k v es)
    | .branch c0 c1 c2 c3 =>
      let nd := Nat.succ depth
      match quadAt r depth with
      | .q0 => .branch (constTrieInsertAux k v r rem nd c0) c1 c2 c3
      | .q1 => .branch c0 (constTrieInsertAux k v r rem nd c1) c2 c3
      | .q2 => .branch c0 c1 (constTrieInsertAux k v r rem nd c2) c3
      | .q3 => .branch c0 c1 c2 (constTrieInsertAux k v r rem nd c3)

def constTrieInsert (t : ConstTrie) (k : DigestWords) (v : LoadedConst) : ConstTrie :=
  match t with
  | .empty => .leaf k v
  | .leaf .. | .branch .. | .bucket .. => constTrieInsertAux k v (splitRadix6Fast k.w0) 6 0 t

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
    | .prj tyIdx _ val =>
      collectWExprRefsFuel fuel (recordConstRefIdx acc tyIdx) val
    | .nat idx => recordNatBlobRefIdx acc idx
    | .str idx => recordStrBlobRefIdx acc idx
    | .app f a =>
      collectWExprRefsFuel fuel (collectWExprRefsFuel fuel acc f) a
    | .lam f a =>
      collectWExprRefsFuel fuel (collectWExprRefsFuel fuel acc f) a
    | .all f a =>
      collectWExprRefsFuel fuel (collectWExprRefsFuel fuel acc f) a
    | .letE _ _ t v b =>
      let a1 := collectWExprRefsFuel fuel acc t
      let a2 := collectWExprRefsFuel fuel a1 v
      collectWExprRefsFuel fuel a2 b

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
  let init : WConstRefs :=
    { constRefs := [], constRefSet := .empty, blobRefs := [], blobRefSet := .empty,
      hasNatLit := false, hasStrLit := false }
  let a0 := collectWExprListRefs init c.sharing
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

/-- Build a raw `IdxWExprTree` over `c.sharing` in one pass (`0 .. S-1`). -/
def buildRawWExprTreeAux (idx : Nat) (acc : IdxWExprTree) : List WExpr → IdxWExprTree
  | [] => acc
  | se :: rest => buildRawWExprTreeAux (Nat.succ idx) (idxWExprInsert acc idx se) rest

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
    | .prj tyIdx _ val =>
      collectWExprRefsFollowShareFuel rawTree fuel
        { st with refs := recordConstRefIdx st.refs tyIdx } val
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
    | .letE _ _ t v b =>
      let s1 := collectWExprRefsFollowShareFuel rawTree fuel st t
      let s2 := collectWExprRefsFollowShareFuel rawTree fuel s1 v
      collectWExprRefsFollowShareFuel rawTree fuel s2 b

/-- Collect only `.share` indices reachable from `e` (for filtered `ShareTables` on assumed `.thm`/`.opaque` types). -/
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
    | .prj _ _ val => collectUsedShareIdxsFuel rawTree fuel vis val
    | .app f a =>
      collectUsedShareIdxsFuel rawTree fuel (collectUsedShareIdxsFuel rawTree fuel vis f) a
    | .lam f a =>
      collectUsedShareIdxsFuel rawTree fuel (collectUsedShareIdxsFuel rawTree fuel vis f) a
    | .all f a =>
      collectUsedShareIdxsFuel rawTree fuel (collectUsedShareIdxsFuel rawTree fuel vis f) a
    | .letE _ _ t v b =>
      let v1 := collectUsedShareIdxsFuel rawTree fuel vis t
      let v2 := collectUsedShareIdxsFuel rawTree fuel v1 v
      collectUsedShareIdxsFuel rawTree fuel v2 b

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
    | .prj tyIdx _ val =>
      collectWExprRefsAndRecurFollowShareFuel rawTree fuel
        { st with refs := recordConstRefIdx st.refs tyIdx } val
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
    | .letE _ _ t v b =>
      let s1 := collectWExprRefsAndRecurFollowShareFuel rawTree fuel st t
      let s2 := collectWExprRefsAndRecurFollowShareFuel rawTree fuel s1 v
      collectWExprRefsAndRecurFollowShareFuel rawTree fuel s2 b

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
    | .prj _ _ val => collectUsedShareAndRecurFuel rawTree fuel st val
    | .app f a =>
      collectUsedShareAndRecurFuel rawTree fuel
        (collectUsedShareAndRecurFuel rawTree fuel st f) a
    | .lam f a =>
      collectUsedShareAndRecurFuel rawTree fuel
        (collectUsedShareAndRecurFuel rawTree fuel st f) a
    | .all f a =>
      collectUsedShareAndRecurFuel rawTree fuel
        (collectUsedShareAndRecurFuel rawTree fuel st f) a
    | .letE _ _ t v b =>
      let s1 := collectUsedShareAndRecurFuel rawTree fuel st t
      let s2 := collectUsedShareAndRecurFuel rawTree fuel s1 v
      collectUsedShareAndRecurFuel rawTree fuel s2 b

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

def collectWRecRulesShareIdxs (rawTree : IdxWExprTree) (vis : IdxBoolTree) :
    List WRecRule → IdxBoolTree
  | [] => vis
  | rr :: rs =>
    collectWRecRulesShareIdxs rawTree
      (collectUsedShareIdxsFuel rawTree wExprDepthFuel vis rr.rhs) rs

/-- Collect ONLY `.share` indices reachable from one inline `.recr` (`r.typ` + `r.rules`). -/
def collectWRecShareIdxs (rawTree : IdxWExprTree) (vis : IdxBoolTree) (r : WRec) : IdxBoolTree :=
  let v1 := collectUsedShareIdxsFuel rawTree wExprDepthFuel vis r.typ
  collectWRecRulesShareIdxs rawTree v1 r.rules

def nthMutConst? : Nat → List WMutConst → Option WMutConst
  | _, [] => none
  | 0, m :: _ => some m
  | n + 1, _ :: rest => nthMutConst? n rest

/-- Build `ShareTables` converting ONLY sharing entries in `usedShare` (`O(|d.typ|)` instead of
`O(|d.value|)` for assumed theorems/opaques with large proof sharing tables). -/
def buildShareTablesFilteredAux
    (usedShare : IdxBoolTree)
    (ctx : ConvCtx)
    (idx : Nat) (acc : ShareTables) : List WExpr → ShareTables
  | [] => acc
  | se :: rest =>
    let nextAcc : ShareTables :=
      match idxBoolLookup usedShare idx with
      | false => acc
      | true =>
        let res := wExprToKernelExprConvFuel acc ctx wExprDepthFuel se
        match res.ok with
        | false => acc
        | true =>
          let exprT := idxExprInsert acc.exprTree idx res.expr
          match res.hasBinder with
          | false => { acc with exprTree := exprT }
          | true =>
            { exprTree := exprT,
              rawTree := idxWExprInsert acc.rawTree idx se,
              hasBinderTree := idxBoolInsert acc.hasBinderTree idx }
    buildShareTablesFilteredAux usedShare ctx (Nat.succ idx) nextAcc rest

def buildShareTablesFiltered
    (usedShare : IdxBoolTree)
    (refsTree : IdxDigestTree)
    (refKeysTree : IdxKeyTree)
    (recurKeysTree : IdxKeyTree)
    (univsTree : IdxLevelTree)
    (blobs : BlobTrie)
    (sharing : List WExpr) : ShareTables :=
  match sharing with
  | [] => { exprTree := .empty, rawTree := .empty, hasBinderTree := .empty }
  | _ :: _ =>
    buildShareTablesFilteredAux usedShare { refsTree, refKeysTree, recurKeysTree, univsTree, blobs } 0
      { exprTree := .empty, rawTree := .empty, hasBinderTree := .empty } sharing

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
  let emptyRefs : WConstRefs :=
    { constRefs := [], constRefSet := .empty, blobRefs := [], blobRefSet := .empty,
      hasNatLit := false, hasStrLit := false }
  match c.info with
  | .defn d =>
    match d.kind with
    | .thm | .opaq =>
      let rawTree := buildRawWExprTree c.sharing
      let fs : FollowShareRefs := { refs := emptyRefs, visitedShare := .empty }
      (collectWExprRefsFollowShareFuel rawTree wExprDepthFuel fs d.typ).refs
    | .defn => usedRefIdxsOfWConst c
  | .muts ms =>
    match mutsHasThmOrOpaq ms with
    | true =>
      let rawTree := buildRawWExprTree c.sharing
      let fs : FollowShareRefs := { refs := emptyRefs, visitedShare := .empty }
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

/-- True iff `addr` is bound to an inert role in `rt` (`O(1)` `AddrNatTrie` lookup). -/
def addrIsInertRole (rt : WRoleTable) (addr : DigestWords) : Bool :=
  match lookupRoleByAddr rt addr with
  | some r => r.inert
  | none => false

def anyAddrIsInertRole (rt : WRoleTable) : List DigestWords → Bool
  | [] => false
  | a :: rest =>
    match addrIsInertRole rt a with
    | true => true
    | false => anyAddrIsInertRole rt rest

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

/-- Implicit prerequisite constant addresses for an **assumed / behind-frontier** constant:
only literal support roles (`.nat` / `.string` / `.list` / `.char`) and `Quot`'s `.eq` dependency
(skips `Nat.div`/`Nat.mod` certification prerequisites since assumed constants are not re-checked). -/
def implicitDepsForAssumedConst (rt : WRoleTable) (addr : DigestWords)
    (hasNatLit hasStrLit : Bool) : List DigestWords :=
  let litAddrs := lookupRoleListAddrs rt (litImplicitRoles hasNatLit hasStrLit)
  let quotAddrs := match lookupRoleByAddr rt addr with
    | some r =>
      let idx := roleIdx r
      match Nat.ble 32 idx && Nat.ble idx 36 with
      | true => lookupRoleListAddrs rt [.eq]
      | false => []
    | none => []
  listAppendDigestWords litAddrs quotAddrs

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
      | .sort _ | .var _ | .recur _ _ | .prj .. | .str _ | .nat _ | .app .. | .lam .. | .all .. | .letE .. | .share _ => none
    | .sort _ | .var _ | .ref .. | .recur _ _ | .prj .. | .str _ | .nat _ | .app .. | .lam .. | .letE .. | .share _ => none

/-- Extract the `.recur mPos _` major-inductive member index of an inline `.recr` in a `.muts` block. -/
def wRecMajorRecurIdx? (c : WConstant) (r : WRec) : Option Nat :=
  let majorIdx := r.params + r.motives + r.minors + r.indices
  let uf := c.sharing.length + 1
  match wStripAllFuel c.sharing uf majorIdx r.typ with
  | none => none
  | some stripped =>
    match stripped with
    | .all dom _ =>
      match wAppHeadFuel c.sharing (64 + uf) dom with
      | .recur mPos _ => some mPos
      | .sort _ | .var _ | .ref .. | .prj .. | .str _ | .nat _ | .app .. | .lam .. | .all .. | .letE .. | .share _ => none
    | .sort _ | .var _ | .ref .. | .recur _ _ | .prj .. | .str _ | .nat _ | .app .. | .lam .. | .letE .. | .share _ => none

/-- Count `.indc` members in a `muts` block. -/
def mutsIndcCount : List WMutConst → Nat
  | [] => 0
  | .indc _ :: rest => Nat.succ (mutsIndcCount rest)
  | _ :: rest => mutsIndcCount rest

/-- Total constructors across all `.indc` members in a `muts` block. -/
def mutsTotalCtors : List WMutConst → Nat
  | [] => 0
  | .indc ind :: rest => Nat.add ind.ctors.length (mutsTotalCtors rest)
  | _ :: rest => mutsTotalCtors rest

/-- True iff `ms` is non-empty and every member is `.recr _`. -/
def mutsAllRecrAux : List WMutConst → Bool
  | [] => true
  | .recr _ :: rest => mutsAllRecrAux rest
  | .defn _ :: _ | .indc _ :: _ => false

def mutsAllRecr : List WMutConst → Bool
  | [] => false
  | .recr _ :: rest => mutsAllRecrAux rest
  | .defn _ :: _ | .indc _ :: _ => false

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

/-- Hash a small projection constant (`variant ∈ {4,5,6,7}`, `tagByte = 208 + variant`,
`idx < 128`, `hasCidx ∈ {0,1}`, `cidx < 128`) directly via fixed-width 1-block BLAKE3. -/
def hashProjSmallCircuit (tagByte idx hasCidx cidx : Nat) (blockAddr : DigestWords) : DigestWords :=
  let variant := Nat.sub tagByte 208
  match Nat.beq hasCidx 1 with
  | true => blake3HashWords (serWProjConstant variant idx (some cidx) blockAddr)
  | false => blake3HashWords (serWProjConstant variant idx none blockAddr)

/-- Concrete circuit projection address helpers using fixed-width 1-block BLAKE3 on the
common `idx < 128` / `cidx < 128` fast path and `Wire.blake3HashWords` fallback otherwise
(flat `DigestWords`, zero higher-order `hashFn` closure). -/
def mutMemberProjAddrCircuit (blockAddr : DigestWords) (idx : Nat) : WMutConst → DigestWords
  | .defn _ =>
    match Nat.blt idx 128 with
    | true => hashProjSmallCircuit 215 idx 0 0 blockAddr
    | false => blake3HashWords (serWProjConstant 7 idx none blockAddr)
  | .indc _ =>
    match Nat.blt idx 128 with
    | true => hashProjSmallCircuit 214 idx 0 0 blockAddr
    | false => blake3HashWords (serWProjConstant 6 idx none blockAddr)
  | .recr _ =>
    match Nat.blt idx 128 with
    | true => hashProjSmallCircuit 213 idx 0 0 blockAddr
    | false => blake3HashWords (serWProjConstant 5 idx none blockAddr)

def mutCtorProjAddrCircuit (blockAddr : DigestWords) (idx cidx : Nat) : DigestWords :=
  match Nat.blt idx 128 && Nat.blt cidx 128 with
  | true => hashProjSmallCircuit 212 idx 1 cidx blockAddr
  | false => blake3HashWords (serWProjConstant 4 idx (some cidx) blockAddr)

def mutRecurKeysCircuit (rt : WRoleTable) (blockAddr : DigestWords) (idx : Nat) :
    List WMutConst → List (Key .anon)
  | [] => []
  | m :: ms =>
    let a := mutMemberProjAddrCircuit blockAddr idx m
    keyOfAddr rt a :: mutRecurKeysCircuit rt blockAddr (Nat.succ idx) ms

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
(host-parameterized `hashWordsFn`, packed `ConvCtx` & bottom-up DAG `shareTree`). -/
def convertWCtors (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (blockAddr : DigestWords)
    (indIdx : Nat) (shareTree : IdxExprTree) (ctx : ConvCtx) :
    List WCtor → Option (List (ConstantInfo .anon))
  | [] => some []
  | ct :: rest =>
    let cAddr := mutCtorProjAddr hashWordsFn blockAddr indIdx ct.cidx
    let cKey := keyOfAddr rt cAddr
    match wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel ct.typ with
    | none => none
    | some kty =>
      match convertWCtors rt hashWordsFn blockAddr indIdx shareTree ctx rest with
      | some restInfos =>
        some (.ctorInfo ⟨cKey, levelParamsRange ct.lvls, kty⟩ ct.params ct.fields :: restInfos)
      | none => none

/-- Concrete circuit `convertWCtors` calling `Wire.blake3HashWords` directly (zero closures). -/
def convertWCtorsCircuit (rt : WRoleTable) (blockAddr : DigestWords)
    (indIdx : Nat) (shareTree : IdxExprTree) (ctx : ConvCtx) :
    List WCtor → Option (List (ConstantInfo .anon))
  | [] => some []
  | ct :: rest =>
    let cAddr := mutCtorProjAddrCircuit blockAddr indIdx ct.cidx
    let cKey := keyOfAddr rt cAddr
    match wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel ct.typ with
    | none => none
    | some kty =>
      match convertWCtorsCircuit rt blockAddr indIdx shareTree ctx rest with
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

def collectStandaloneRecs (rt : WRoleTable) (modelKeys : AddrModelTrie) (indLvls : Nat)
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
        match collectStandaloneRecs rt modelKeys indLvls ctorKeys blobs rest with
        | some restRs => some (rInfo :: restRs)
        | none => none
    | .muts [.recr r] =>
      let rAddr := mutMemberProjAddrCircuit lc.addr 0 (.recr r)
      let rKey := keyOfAddrWith rt modelKeys rAddr
      let refsTree := buildIdxDigestTree lc.c.refs
      let rRefKeysTree := buildRefKeysTreeWith rt modelKeys lc.c.refs
      let rRecurKeysTree := idxKeyInsert .empty 0 rKey
      match convertWRec rKey indLvls ctorKeys r lc.c.sharing refsTree rRefKeysTree rRecurKeysTree lc.c.univs blobs with
      | none => none
      | some rInfo =>
        match collectStandaloneRecs rt modelKeys indLvls ctorKeys blobs rest with
        | some restRs => some (rInfo :: restRs)
        | none => none
    | _ => collectStandaloneRecs rt modelKeys indLvls ctorKeys blobs rest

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

/-- Synthesize a small (`Prop`-eliminating) canonical recursor for a single-former
inductive block whose witness does not reference its recursor (e.g. typeclass
structures `HAdd`, `Add`, `OfNat` used only via constructor & `.proj` in
`nat-add-comm.ixf`). Unmodified `Ix.Kernel.checkDeclsPure` checks the entire
inductive + constructors + synthesized recursor + projection table (zero TCB). -/
def synthRecIfMissing (indInfos ctorInfos : List (ConstantInfo .anon))
    (numParams indIndices : Nat) : Option (List (ConstantInfo .anon)) :=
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
          match classifyCtors4 cvT.name cvT.levelParams numParams indIndices cs with
          | none => none
          | some ctors4 =>
            let recKey : Key .anon := .aux cvT.name .recursor
            let rlvls := levelParamsAsLevels cvT.levelParams
            match structRecTyRFast cvT.name cvT.levelParams 0 false numParams indIndices cvT.type ctors4 with
            | none => none
            | some recTy =>
              match buildSynthRecRules cvT.name cvT.levelParams numParams indIndices cvT.type ctors4
                      recKey rlvls 0 ctors4 with
              | none => none
              | some rules =>
                let rulePrefix := numParams + 1 + ctors4.length
                let majorIdx := rulePrefix + indIndices
                some [.recInfo ⟨recKey, cvT.levelParams, recTy⟩ majorIdx rulePrefix rules]
      | .axiomInfo _ | .defnInfo .. | .thmInfo .. | .ctorInfo .. | .recInfo .. | .projInfo _ => none

/-! ### Channel-7 Modeled-Inductive Advice (`Ix/IxVM/Model.lean` & `KernelModeled.lean`) -/

def listAppendWExpr : List WExpr → List WExpr → List WExpr
  | [], ys => ys
  | x :: xs, ys => x :: listAppendWExpr xs ys

/-- True iff `a` in `st.consts` is an inductive type projection (`.iPrj`). -/
def addrIsInductive (st : LoadedEnv) (a : DigestWords) : Bool :=
  match constTrieLookup st.consts a with
  | none => false
  | some lc =>
    match lc.c.info with
    | .iPrj _ _ => true
    | _ => false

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
    | .letE _ _ t v b => wExprMentionsSelfStackFuel mentionsTree refsTree selfPos selfAddr fuel (t :: v :: b :: rest)
    | .prj _ _ x => wExprMentionsSelfStackFuel mentionsTree refsTree selfPos selfAddr fuel (x :: rest)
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
true iff an application `I a⃗` of an external inductive `I` has an argument mentioning `(selfPos, selfAddr)`. -/
def wExprHasNestedStackFuel (rawTree : IdxWExprTree) (mentionsTree nestedTree : IdxBoolTree)
    (refsTree : IdxDigestTree) (st : LoadedEnv) (selfPos : Nat) (selfAddr : DigestWords) :
    Nat → List WExpr → Bool
  | 0, _ => false
  | _, [] => false
  | fuel + 1, e :: rest =>
    match e with
    | .share i =>
      match idxBoolLookup nestedTree i with
      | true => true
      | false => wExprHasNestedStackFuel rawTree mentionsTree nestedTree refsTree st selfPos selfAddr fuel rest
    | .app f a =>
      let (head, args) := collectWExprSpineFuel rawTree wExprDepthFuel (.app f a) []
      let here := match head with
        | .ref rIdx _ =>
          match idxDigestLookup refsTree rIdx with
          | none => false
          | some ha =>
            match digestWordsEq ha selfAddr with
            | true => false
            | false =>
              match wExprMentionsSelfStackFuel mentionsTree refsTree selfPos selfAddr wExprDepthFuel args with
              | false => false
              | true => addrIsInductive st ha
        | _ => false
      match here with
      | true => true
      | false =>
        let nextStack := match head with
          | .ref _ _ | .recur _ _ | .sort _ | .var _ | .nat _ | .str _ => listAppendWExpr args rest
          | _ => head :: listAppendWExpr args rest
        wExprHasNestedStackFuel rawTree mentionsTree nestedTree refsTree st selfPos selfAddr fuel nextStack
    | .lam t b => wExprHasNestedStackFuel rawTree mentionsTree nestedTree refsTree st selfPos selfAddr fuel (t :: b :: rest)
    | .all t b => wExprHasNestedStackFuel rawTree mentionsTree nestedTree refsTree st selfPos selfAddr fuel (t :: b :: rest)
    | .letE _ _ t v b => wExprHasNestedStackFuel rawTree mentionsTree nestedTree refsTree st selfPos selfAddr fuel (t :: v :: b :: rest)
    | .prj _ _ x => wExprHasNestedStackFuel rawTree mentionsTree nestedTree refsTree st selfPos selfAddr fuel (x :: rest)
    | .sort _ | .var _ | .ref _ _ | .recur _ _ | .nat _ | .str _ =>
      wExprHasNestedStackFuel rawTree mentionsTree nestedTree refsTree st selfPos selfAddr fuel rest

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
    | .letE _ _ _ _ b => peelForallsWExprFuel rawTree fuel n b
    | other => other

/-- Precomputed bottom-up DAG tables for O(|sharing|) nested-occurrence detection. -/
structure ModelScanTables where
  rawTree : IdxWExprTree
  mentionsTree : IdxBoolTree
  nestedTree : IdxBoolTree

def buildModelScanTablesAux (refsTree : IdxDigestTree) (st : LoadedEnv)
    (selfPos : Nat) (selfAddr : DigestWords) (idx : Nat) (acc : ModelScanTables) :
    List WExpr → ModelScanTables
  | [] => acc
  | se :: rest =>
    let raw' := idxWExprInsert acc.rawTree idx se
    let m := wExprMentionsSelfStackFuel acc.mentionsTree refsTree selfPos selfAddr wExprDepthFuel [se]
    let n := match m with
      | false => false
      | true => wExprHasNestedStackFuel raw' acc.mentionsTree acc.nestedTree refsTree st selfPos selfAddr wExprDepthFuel [se]
    let mTree' := match m with | true => idxBoolInsert acc.mentionsTree idx | false => acc.mentionsTree
    let nTree' := match n with | true => idxBoolInsert acc.nestedTree idx | false => acc.nestedTree
    buildModelScanTablesAux refsTree st selfPos selfAddr (Nat.succ idx)
      { rawTree := raw', mentionsTree := mTree', nestedTree := nTree' } rest

def ctorsHaveNested (scanT : ModelScanTables) (refsTree : IdxDigestTree) (st : LoadedEnv)
    (selfPos : Nat) (selfAddr : DigestWords) (nP : Nat) : List WCtor → Bool
  | [] => false
  | ct :: rest =>
    let body := peelForallsWExprFuel scanT.rawTree wExprDepthFuel nP ct.typ
    let hit :=
      match wExprMentionsSelfStackFuel scanT.mentionsTree refsTree selfPos selfAddr wExprDepthFuel [body] with
      | false => false
      | true => wExprHasNestedStackFuel scanT.rawTree scanT.mentionsTree scanT.nestedTree refsTree st selfPos selfAddr wExprDepthFuel [body]
    match hit with
    | true => true
    | false => ctorsHaveNested scanT refsTree st selfPos selfAddr nP rest

def findFirstIndc (idx : Nat) : List WMutConst → Option (Nat × WInd)
  | [] => none
  | .indc ind :: _ => some (idx, ind)
  | _ :: rest => findFirstIndc (Nat.succ idx) rest

/-- True iff inductive `muts` block `blockAddr` takes the modeled route (`KernelModeled::block_is_modeled`):
either `≥ 2` inductive formers (mutual) or a syntactic nested occurrence of the single former under
an external inductive in a constructor field (circuit version using `Wire.blake3HashWords`). -/
def blockIsModeledCircuit (st : LoadedEnv) (blockAddr : DigestWords)
    (c : WConstant) (ms : List WMutConst) : Bool :=
  let nInds := mutsIndcCount ms
  match Nat.ble 2 nInds with
  | true => true
  | false =>
    match Nat.beq nInds 1 with
    | false => false
    | true =>
      match findFirstIndc 0 ms with
      | none => false
      | some (pos, ind) =>
        let selfAddr := mutMemberProjAddrCircuit blockAddr pos (.indc ind)
        let refsTree := buildIdxDigestTree c.refs
        let scanT := buildModelScanTablesAux refsTree st pos selfAddr 0
          { rawTree := .empty, mentionsTree := .empty, nestedTree := .empty } c.sharing
        ctorsHaveNested scanT refsTree st pos selfAddr ind.params ind.ctors

/-- Host-parameterized twin of `blockIsModeledCircuit`. -/
def blockIsModeled (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) : Bool :=
  let nInds := mutsIndcCount ms
  match Nat.ble 2 nInds with
  | true => true
  | false =>
    match Nat.beq nInds 1 with
    | false => false
    | true =>
      match findFirstIndc 0 ms with
      | none => false
      | some (pos, ind) =>
        let selfAddr := mutMemberProjAddr hashWordsFn blockAddr pos (.indc ind)
        let refsTree := buildIdxDigestTree c.refs
        let scanT := buildModelScanTablesAux refsTree st pos selfAddr 0
          { rawTree := .empty, mentionsTree := .empty, nestedTree := .empty } c.sharing
        ctorsHaveNested scanT refsTree st pos selfAddr ind.params ind.ctors

/-- Skip `nW` channel-7 outside-reference witness entries (`Ix/IxVM/Model.lean:557-560`). -/
def skipModelWitnesses : Nat → ByteList → SkipRes
  | 0, s => { ok := true, rest := s }
  | n + 1, s =>
    let pAddr := skipAddrBytes s
    match pAddr.ok with
    | false => { ok := false, rest := s }
    | true =>
      let pKind := parseU8 pAddr.rest
      match pKind.ok with
      | false => { ok := false, rest := s }
      | true =>
        let k := pKind.val
        match Nat.beq k 0 with
        | true => skipModelWitnesses n pKind.rest
        | false =>
          match Nat.beq k 1 || Nat.beq k 2 with
          | true =>
            let pLen := parseTagN0Small pKind.rest
            match pLen.ok with
            | false => { ok := false, rest := s }
            | true =>
              let pSteps := skipTagN0ListCount pLen.val pLen.rest
              match pSteps.ok with
              | false => { ok := false, rest := s }
              | true => skipModelWitnesses n pSteps.rest
          | false =>
            match Nat.beq k 3 with
            | true =>
              let pLen := parseTagN0Small pKind.rest
              match pLen.ok with
              | false => { ok := false, rest := s }
              | true =>
                let pSteps := skipTagN0ListCount (Nat.add pLen.val 2) pLen.rest
                match pSteps.ok with
                | false => { ok := false, rest := s }
                | true => skipModelWitnesses n pSteps.rest
            | false => { ok := false, rest := s }

/-- Parsed header of a channel-7 modeled-inductive advice payload (`Ix/IxVM/Model.lean:552-563`). -/
structure ParseModelPayloadHead where
  ok : Bool
  recBlock : DigestWords
  advice : List DigestWords
  tail : ByteList
  deriving BEq, DecidableEq

def parseModelPayloadHead (bs : ByteList) : ParseModelPayloadHead :=
  let fail : ParseModelPayloadHead :=
    { ok := false, recBlock := zeroDigestWords, advice := [], tail := bs }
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
          let pWit := skipModelWitnesses pNW.val pNW.rest
          match pWit.ok with
          | false => fail
          | true =>
            { ok := true, recBlock := pRec.addr, advice := pAdv.vals, tail := pWit.rest }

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

def collectBlockTypeAndCtorKeysCircuit (rt : WRoleTable)
    (blockAddr : DigestWords) (idx : Nat) :
    List WMutConst → List (Key .anon) × List (Key .anon)
  | [] => ([], [])
  | .indc ind :: rest =>
    let iKey := keyOfAddr rt (mutMemberProjAddrCircuit blockAddr idx (.indc ind))
    let rec goCtors : List WCtor → List (Key .anon)
      | [] => []
      | ct :: cs => keyOfAddr rt (mutCtorProjAddrCircuit blockAddr idx ct.cidx) :: goCtors cs
    let (restT, restC) := collectBlockTypeAndCtorKeysCircuit rt blockAddr (Nat.succ idx) rest
    (iKey :: restT, listAppendKey (goCtors ind.ctors) restC)
  | _ :: rest => collectBlockTypeAndCtorKeysCircuit rt blockAddr (Nat.succ idx) rest
where
  listAppendKey : List (Key .anon) → List (Key .anon) → List (Key .anon)
    | [], ys => ys
    | x :: xs, ys => x :: listAppendKey xs ys

def collectRecBlockMetaCircuit (rt : WRoleTable) (recBlock : DigestWords)
    (indLvls : Nat) (recC : WConstant) : Option (List ModelRecMeta) :=
  match recC.info with
  | .recr r =>
    some [{ key := keyOfAddr rt recBlock, numRules := r.rules.length,
            isLarge := Nat.beq r.lvls (Nat.succ indLvls) }]
  | .muts rms =>
    let rec go (j : Nat) : List WMutConst → Option (List ModelRecMeta)
      | [] => some []
      | .recr r :: rest =>
        let rAddr := mutMemberProjAddrCircuit recBlock j (.recr r)
        let entry : ModelRecMeta :=
          { key := keyOfAddr rt rAddr, numRules := r.rules.length,
            isLarge := Nat.beq r.lvls (Nat.succ indLvls) }
        match go (Nat.succ j) rest with
        | some rs => some (entry :: rs)
        | none => none
      | _ :: _ => none
    go 0 rms
  | _ => none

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

def insertSimpleModels (acc : AddrModelTrie)
    (ks : List (Key .anon)) (as : List DigestWords) : Option AddrModelTrie :=
  match ks with
  | [] =>
    match as with
    | [] => some acc
    | _ :: _ => none
  | k :: ks' =>
    match as with
    | [] => none
    | a :: as' =>
      insertSimpleModels (addrModelInsert acc a { key := auxKey k .model, remapLarge := false, indLvls := 0 }) ks' as'

def insertOneRecIotas (acc : AddrModelTrie) (rKey : Key .anon)
    (isLarge : Bool) (indLvls : Nat) (j : Nat) :
    Nat → List DigestWords → Option (AddrModelTrie × List DigestWords)
  | 0, iotas => some (acc, iotas)
  | rem + 1, a :: rest =>
    let entry : ModelKeyEntry :=
      { key := auxKey (auxKey rKey .model) (.iota j), remapLarge := isLarge, indLvls := indLvls }
    insertOneRecIotas (addrModelInsert acc a entry) rKey isLarge indLvls (Nat.succ j) rem rest
  | _ + 1, [] => none

def insertRecAndIotaModels (acc : AddrModelTrie) (indLvls : Nat) :
    List ModelRecMeta → List DigestWords → List DigestWords → Option AddrModelTrie
  | [], [], [] => some acc
  | m :: ms, rm :: rms, iotas =>
    let acc1 := addrModelInsert acc rm
      { key := auxKey m.key .model, remapLarge := m.isLarge, indLvls := indLvls }
    match insertOneRecIotas acc1 m.key m.isLarge indLvls 0 m.numRules iotas with
    | none => none
    | some (acc2, restIotas) => insertRecAndIotaModels acc2 indLvls ms rms restIotas
  | _, _, _ => none

def insertProjModelPairsAux (acc : AddrModelTrie) (tKey : Key .anon) (i : Nat) :
    List DigestWords → Option AddrModelTrie
  | [] => some acc
  | pAddr :: ioAddr :: rest =>
    let pKey := projModelName tKey i
    let acc1 := addrModelInsert acc pAddr { key := pKey, remapLarge := false, indLvls := 0 }
    let acc2 := addrModelInsert acc1 ioAddr { key := auxKey pKey .projIota, remapLarge := false, indLvls := 0 }
    insertProjModelPairsAux acc2 tKey (Nat.succ i) rest
  | [_] => none

/-- If a single-former, single-constructor, 0-index modeled block's channel-7 payload carries
trailing projection model pairs `(proj_i, proj_i.iota)`, register their key overrides in `modelKeys`. -/
def insertProjModelsIfPresent (acc : AddrModelTrie) (typeKeys : List (Key .anon))
    (ms : List WMutConst) (tail : ByteList) : Option AddrModelTrie :=
  match tail with
  | .nil => some acc
  | .cons _ _ =>
    match typeKeys with
    | [] => some acc
    | tKey :: moreKeys =>
      match moreKeys with
      | _ :: _ => some acc
      | [] =>
        match findFirstIndc 0 ms with
        | none => some acc
        | some (_, ind) =>
          match ind.ctors with
          | [] => some acc
          | ct :: moreCtors =>
            match moreCtors with
            | _ :: _ => some acc
            | [] =>
              match Nat.beq ind.indices 0 with
              | false => some acc
              | true =>
                let pProjs := parseAddrWordsList (Nat.add ct.fields ct.fields) tail
                match pProjs.ok with
                | false => some acc
                | true => insertProjModelPairsAux acc tKey 0 pProjs.vals

def addrSetInsertList (acc : AddrNatTrie) : List DigestWords → AddrNatTrie
  | [] => acc
  | d :: rest => addrSetInsertList (addrSetInsert acc d) rest

def nthMutIndc? : Nat → List WMutConst → Option WInd
  | _, [] => none
  | 0, .indc ind :: _ => some ind
  | 0, _ :: _ => none
  | n + 1, _ :: rest => nthMutIndc? n rest

def wCtorKeysCircuit (rt : WRoleTable) (mBlock : DigestWords) (mPos : Nat) :
    List WCtor → List (Key .anon)
  | [] => []
  | ct :: rest => keyOfAddr rt (mutCtorProjAddrCircuit mBlock mPos ct.cidx) :: wCtorKeysCircuit rt mBlock mPos rest

def wCtorKeys (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (mBlock : DigestWords) (mPos : Nat) : List WCtor → List (Key .anon)
  | [] => []
  | ct :: rest => keyOfAddr rt (mutCtorProjAddr hashWordsFn mBlock mPos ct.cidx) :: wCtorKeys rt hashWordsFn mBlock mPos rest

/-- Resolve the constructor keys of recursor `r`'s major-premise carrier inductive
(handles single, mutual, and nested auxiliary container recursors uniformly). -/
def ctorKeysOfRecMajorCircuit (rt : WRoleTable) (st : LoadedEnv)
    (recC : WConstant) (r : WRec) (fallbackCtors : List (Key .anon)) :
    Option (List (Key .anon)) :=
  match wRecMajorIndAddr? recC r with
  | none => some fallbackCtors
  | some majorIPrjAddr =>
    match constTrieLookup st.consts majorIPrjAddr with
    | none => some fallbackCtors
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
            | some mInd => some (wCtorKeysCircuit rt mBlock mPos mInd.ctors)
          | _ => none
      | _ => some fallbackCtors

def ctorKeysOfRecMajor (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (recC : WConstant) (r : WRec) (fallbackCtors : List (Key .anon)) :
    Option (List (Key .anon)) :=
  match wRecMajorIndAddr? recC r with
  | none => some fallbackCtors
  | some majorIPrjAddr =>
    match constTrieLookup st.consts majorIPrjAddr with
    | none => some fallbackCtors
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
      | _ => some fallbackCtors

/-- Convert all recursors of a modeled inductive block's channel-7 `recBlock` record. -/
def convertModelRecBlockCircuit (rt : WRoleTable) (st : LoadedEnv)
    (recBlock : DigestWords) (indLvls : Nat) (fallbackCtors : List (Key .anon)) :
    Option (List (ConstantInfo .anon)) :=
  match constTrieLookup st.consts recBlock with
  | none => none
  | some recLC =>
    let rRefsTree := buildIdxDigestTree recLC.c.refs
    let rRefKeysTree := buildRefKeysTreeWith rt st.modelKeys recLC.c.refs
    match recLC.c.info with
    | .recr r =>
      let rKey := keyOfAddrWith rt st.modelKeys recBlock
      let rRecurKeysTree := idxKeyInsert .empty 0 rKey
      match ctorKeysOfRecMajorCircuit rt st recLC.c r fallbackCtors with
      | none => none
      | some cKeys =>
        match convertWRec rKey indLvls cKeys r recLC.c.sharing rRefsTree rRefKeysTree rRecurKeysTree recLC.c.univs st.blobs with
        | none => none
        | some rInfo => some [rInfo]
    | .muts rms =>
      let rRecurKeysTree := buildIdxKeyTree (mutRecurKeysCircuit rt recBlock 0 rms)
      let rec go (j : Nat) : List WMutConst → Option (List (ConstantInfo .anon))
        | [] => some []
        | .recr r :: rest =>
          let rAddr := mutMemberProjAddrCircuit recBlock j (.recr r)
          let rKey := keyOfAddrWith rt st.modelKeys rAddr
          match ctorKeysOfRecMajorCircuit rt st recLC.c r fallbackCtors with
          | none => none
          | some cKeys =>
            match convertWRec rKey indLvls cKeys r recLC.c.sharing rRefsTree rRefKeysTree rRecurKeysTree recLC.c.univs st.blobs,
                  go (Nat.succ j) rest with
            | some rInfo, some restRs => some (rInfo :: restRs)
            | _, _ => none
        | _ :: _ => none
      go 0 rms
    | _ => none

def convertModelRecBlock (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (recBlock : DigestWords) (indLvls : Nat) (fallbackCtors : List (Key .anon)) :
    Option (List (ConstantInfo .anon)) :=
  match constTrieLookup st.consts recBlock with
  | none => none
  | some recLC =>
    let rRefsTree := buildIdxDigestTree recLC.c.refs
    let rRefKeysTree := buildRefKeysTreeWith rt st.modelKeys recLC.c.refs
    match recLC.c.info with
    | .recr r =>
      let rKey := keyOfAddrWith rt st.modelKeys recBlock
      let rRecurKeysTree := idxKeyInsert .empty 0 rKey
      match ctorKeysOfRecMajor rt hashWordsFn st recLC.c r fallbackCtors with
      | none => none
      | some cKeys =>
        match convertWRec rKey indLvls cKeys r recLC.c.sharing rRefsTree rRefKeysTree rRecurKeysTree recLC.c.univs st.blobs with
        | none => none
        | some rInfo => some [rInfo]
    | .muts rms =>
      let rRecurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn recBlock 0 rms)
      let rec go (j : Nat) : List WMutConst → Option (List (ConstantInfo .anon))
        | [] => some []
        | .recr r :: rest =>
          let rAddr := mutMemberProjAddr hashWordsFn recBlock j (.recr r)
          let rKey := keyOfAddrWith rt st.modelKeys rAddr
          match ctorKeysOfRecMajor rt hashWordsFn st recLC.c r fallbackCtors with
          | none => none
          | some cKeys =>
            match convertWRec rKey indLvls cKeys r recLC.c.sharing rRefsTree rRefKeysTree rRecurKeysTree recLC.c.univs st.blobs,
                  go (Nat.succ j) rest with
            | some rInfo, some restRs => some (rInfo :: restRs)
            | _, _ => none
        | _ :: _ => none
      go 0 rms
    | _ => none

def listAppendConstInfo : List (ConstantInfo .anon) → List (ConstantInfo .anon) → List (ConstantInfo .anon)
  | [], ys => ys
  | x :: xs, ys => x :: listAppendConstInfo xs ys

def listAppendKey : List (Key .anon) → List (Key .anon) → List (Key .anon)
  | [], ys => ys
  | x :: xs, ys => x :: listAppendKey xs ys

def listAppendDecl : List (Declaration .anon) → List (Declaration .anon) → List (Declaration .anon)
  | [], ys => ys
  | x :: xs, ys => x :: listAppendDecl xs ys

/-- Concrete circuit `convertMutsIndBlock` using bottom-up DAG `buildSharingTree`,
radix table trees, `O(1)` `st.recsByMajor` lookup, and channel-7 `st.modelRecBlocks` for modeled blocks. -/
def convertMutsIndBlockCircuit (rt : WRoleTable)
    (st : LoadedEnv) (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) :
    Option (Declaration .anon) :=
  let refsTree := buildIdxDigestTree c.refs
  let refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
  let recurKeysTree := buildIdxKeyTree (mutRecurKeysCircuit rt blockAddr 0 ms)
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
      let iAddr := mutMemberProjAddrCircuit blockAddr idx (.indc ind)
      let iKey := keyOfAddr rt iAddr
      match wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel ind.typ with
      | none => none
      | some kty =>
        match convertWCtorsCircuit rt blockAddr idx shareTree ctx ind.ctors with
        | none => none
        | some ctorInfos =>
          match collectInds (Nat.succ idx) rest with
          | none => none
          | some (restInds, restCtors, restCKeys, _, _, _, _) =>
            let cKeys := constantInfoNames ctorInfos
            some (.indInfo ⟨iKey, levelParamsRange ind.lvls, kty⟩ {} :: restInds,
              listAppendConstInfo ctorInfos restCtors, listAppendKey cKeys restCKeys,
              ind.params, ind.indices, ind.lvls, iAddr)
    | _ :: rest => collectInds (Nat.succ idx) rest
  match collectInds 0 ms with
  | none => none
  | some (indInfos, ctorInfos, ctorKeys, numParams, indIndices, indLvls, firstIndAddr) =>
    match addrDigestLookup st.modelRecBlocks blockAddr with
    | some recBlock =>
      match convertModelRecBlockCircuit rt st recBlock indLvls ctorKeys with
      | none => none
      | some modelRecs =>
        some (.indDecl (listAppendConstInfo indInfos (listAppendConstInfo ctorInfos modelRecs)) numParams)
    | none =>
      let rec collectBlockRecs (idx : Nat) : List WMutConst → Option (List (ConstantInfo .anon))
        | [] => some []
        | .recr r :: rest =>
          let rAddr := mutMemberProjAddrCircuit blockAddr idx (.recr r)
          let rKey := keyOfAddr rt rAddr
          match convertWRec rKey indLvls ctorKeys r c.sharing refsTree refKeysTree recurKeysTree c.univs st.blobs with
          | none => none
          | some rInfo =>
            match collectBlockRecs (Nat.succ idx) rest with
            | none => none
            | some restRs => some (rInfo :: restRs)
        | _ :: rest => collectBlockRecs (Nat.succ idx) rest
      match collectBlockRecs 0 ms with
      | none => none
      | some blockRecs =>
        let standaloneLCs := recsTrieLookup st.recsByMajor firstIndAddr
        match collectStandaloneRecs rt st.modelKeys indLvls ctorKeys st.blobs standaloneLCs with
        | none => none
        | some extRecs =>
          let allRecs := listAppendConstInfo blockRecs extRecs
          let finalRecs := match allRecs with
            | [] =>
              match synthRecIfMissing indInfos ctorInfos numParams indIndices with
              | some sRecs => sRecs
              | none => []
            | _ => allRecs
          some (.indDecl (listAppendConstInfo indInfos (listAppendConstInfo ctorInfos finalRecs)) numParams)

/-- Concrete circuit `convertMutsDefnBlock` using bottom-up DAG `buildShareTables`
& `convertRootExpr` (with Ixon v5 `BinderBlock` pre-annotation, zero closures). -/
def convertMutsDefnBlockCircuit (rt : WRoleTable)
    (st : LoadedEnv) (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) :
    Option (List (Declaration .anon) × Bool) :=
  let conv : ConvCtx :=
    { refsTree := buildIdxDigestTree c.refs
      refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
      recurKeysTree := buildIdxKeyTree (mutRecurKeysCircuit rt blockAddr 0 ms)
      univsTree := buildIdxLevelTree (mapWUnivs c.univs)
      blobs := st.blobs }
  let shareT : ShareTables :=
    match c.sharing with
    | [] => { exprTree := .empty, rawTree := .empty, hasBinderTree := .empty }
    | _ :: _ =>
      buildShareTablesAux conv 0 { exprTree := .empty, rawTree := .empty, hasBinderTree := .empty } c.sharing
  let actx : AnnotCtx := { st := shareT, conv, binders := buildBinderTables c.binders, remapLarge := false, indLvls := 0 }
  let rec go (idx rootOff : Nat) : List WMutConst → Option (List (Declaration .anon) × Bool)
    | [] => some ([], true)
    | .defn d :: rest =>
      let mAddr := mutMemberProjAddrCircuit blockAddr idx (.defn d)
      let mKey := keyOfAddrWith rt st.modelKeys mAddr
      let hint := match constTrieLookup st.consts mAddr with
        | some lc => hintOfTag lc.hintTag
        | none => .regular 1
      let rTyp := convertRootExprCtx actx rootOff d.typ
      let rVal := convertRootExprCtx actx (Nat.succ rootOff) d.value
      let dOpt : Option (Declaration .anon × Bool) :=
        match rTyp.ok && rVal.ok with
        | false => none
        | true =>
          let preOk := rTyp.preAnnotated && rVal.preAnnotated
          match d.kind with
          | .defn =>
            match d.safety with
            | .safe => some (.defnDecl ⟨mKey, levelParamsRange d.lvls, rTyp.expr⟩ rVal.expr hint, preOk)
            | _ => none
          | .thm => some (.thmDecl ⟨mKey, levelParamsRange d.lvls, rTyp.expr⟩ rVal.expr, preOk)
          | .opaq =>
            match d.safety with
            | .unsaf => none
            | _ => some (.opaqueDecl ⟨mKey, levelParamsRange d.lvls, rTyp.expr⟩ rVal.expr, preOk)
      match dOpt with
      | none => none
      | some (decl, p1) =>
        match go (Nat.succ idx) (Nat.add rootOff 2) rest with
        | none => none
        | some (restDs, pRest) => some (decl :: restDs, p1 && pRest)
    | _ :: _ => none
  go 0 0 ms

/-- Convert a `muts` inductive block (host-parameterized `hashWordsFn`). -/
def convertMutsIndBlock (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) :
    Option (Declaration .anon) :=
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
    | _ :: rest => collectInds (Nat.succ idx) rest
  match collectInds 0 ms with
  | none => none
  | some (indInfos, ctorInfos, ctorKeys, numParams, indIndices, indLvls, firstIndAddr) =>
    match addrDigestLookup st.modelRecBlocks blockAddr with
    | some recBlock =>
      match convertModelRecBlock rt hashWordsFn st recBlock indLvls ctorKeys with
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
        | _ :: rest => collectBlockRecs (Nat.succ idx) rest
      match collectBlockRecs 0 ms with
      | none => none
      | some blockRecs =>
        let standaloneLCs := recsTrieLookup st.recsByMajor firstIndAddr
        match collectStandaloneRecs rt st.modelKeys indLvls ctorKeys st.blobs standaloneLCs with
        | none => none
        | some extRecs =>
          let allRecs := listAppendConstInfo blockRecs extRecs
          let finalRecs := match allRecs with
            | [] =>
              match synthRecIfMissing indInfos ctorInfos numParams indIndices with
              | some sRecs => sRecs
              | none => []
            | _ => allRecs
          some (.indDecl (listAppendConstInfo indInfos (listAppendConstInfo ctorInfos finalRecs)) numParams)

/-- Convert a `muts` definition block (host-parameterized `hashWordsFn`, with Ixon v5 `BinderBlock` pre-annotation). -/
def convertMutsDefnBlock (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) :
    Option (List (Declaration .anon) × Bool) :=
  let refsTree := buildIdxDigestTree c.refs
  let refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
  let recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn blockAddr 0 ms)
  let univsTree := buildIdxLevelTree (mapWUnivs c.univs)
  let shareT := buildShareTables refsTree refKeysTree recurKeysTree univsTree st.blobs c.sharing
  let rec go (idx rootOff : Nat) : List WMutConst → Option (List (Declaration .anon) × Bool)
    | [] => some ([], true)
    | .defn d :: rest =>
      let mAddr := mutMemberProjAddr hashWordsFn blockAddr idx (.defn d)
      let mKey := keyOfAddrWith rt st.modelKeys mAddr
      let hint := match constTrieLookup st.consts mAddr with
        | some lc => hintOfTag lc.hintTag
        | none => .regular 1
      let rTyp := convertRootExpr shareT refsTree refKeysTree recurKeysTree univsTree st.blobs c.binders rootOff d.typ
      let rVal := convertRootExpr shareT refsTree refKeysTree recurKeysTree univsTree st.blobs c.binders (Nat.succ rootOff) d.value
      let dOpt : Option (Declaration .anon × Bool) :=
        match rTyp.ok && rVal.ok with
        | false => none
        | true =>
          let preOk := rTyp.preAnnotated && rVal.preAnnotated
          match d.kind with
          | .defn =>
            match d.safety with
            | .safe => some (.defnDecl ⟨mKey, levelParamsRange d.lvls, rTyp.expr⟩ rVal.expr hint, preOk)
            | _ => none
          | .thm => some (.thmDecl ⟨mKey, levelParamsRange d.lvls, rTyp.expr⟩ rVal.expr, preOk)
          | .opaq =>
            match d.safety with
            | .unsaf => none
            | _ => some (.opaqueDecl ⟨mKey, levelParamsRange d.lvls, rTyp.expr⟩ rVal.expr, preOk)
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

/-- Resolve role evidence items preserving Ixon v5 `BinderBlock` `PropWhen` pre-annotations
on `.proof` terms (returns `(items, allPreAnnotated)` so `checkDivModCertsIndexed` can skip
redundant binder inference on pre-annotated proof terms). -/
def resolveEvItemsCircuit (rt : WRoleTable) (st : LoadedEnv) :
    List WRoleEvidence → List (Evidence (Key .anon × Ix.Kernel.Expr .anon)) × Bool
  | [] => ([], true)
  | .defeq :: rest =>
    let tail := resolveEvItemsCircuit rt st rest
    (.defeq :: tail.1, tail.2)
  | .proof pAddr :: rest =>
    let tail := resolveEvItemsCircuit rt st rest
    match constTrieLookup st.consts pAddr with
    | none => tail
    | some lc =>
      let pKey := keyOfAddr rt pAddr
      match lc.c.info with
      | .defn d =>
        let refsTree := buildIdxDigestTree lc.c.refs
        let refKeysTree := buildRefKeysTree rt lc.c.refs
        let recurKeysTree := idxKeyInsert .empty 0 pKey
        let univsTree := buildIdxLevelTree (mapWUnivs lc.c.univs)
        let shareT := buildShareTables refsTree refKeysTree recurKeysTree univsTree st.blobs lc.c.sharing
        let rVal := convertRootExpr shareT refsTree refKeysTree recurKeysTree univsTree st.blobs
          lc.c.binders 1 d.value
        match rVal.ok with
        | true => (.proof (pKey, rVal.expr) :: tail.1, rVal.preAnnotated && tail.2)
        | false => tail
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
                let refsTree := buildIdxDigestTree blc.c.refs
                let refKeysTree := buildRefKeysTree rt blc.c.refs
                let recurKeysTree := buildIdxKeyTree (mutRecurKeysCircuit rt blk 0 ms)
                let univsTree := buildIdxLevelTree (mapWUnivs blc.c.univs)
                let shareT := buildShareTables refsTree refKeysTree recurKeysTree univsTree st.blobs blc.c.sharing
                let rootOff := mutMemberRootOff idx ms
                let rVal := convertRootExpr shareT refsTree refKeysTree recurKeysTree univsTree st.blobs
                  blc.c.binders (Nat.succ rootOff) d.value
                match rVal.ok with
                | true => (.proof (pKey, rVal.expr) :: tail.1, rVal.preAnnotated && tail.2)
                | false => tail
              | .indc _ | .recr _ => tail
          | _ => tail
      | _ => tail

def resolveEvEntriesCircuit (rt : WRoleTable) (st : LoadedEnv) :
    List WRoleEvEntry → Evidences .anon × Bool
  | [] => ([], true)
  | entry :: rest =>
    let tail := resolveEvEntriesCircuit rt st rest
    match roleOfIdx? entry.roleIdx with
    | some r =>
      let items := resolveEvItemsCircuit rt st entry.items
      ((r, items.1) :: tail.1, items.2 && tail.2)
    | none => tail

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
        let refsTree := buildIdxDigestTree lc.c.refs
        let refKeysTree := buildRefKeysTree rt lc.c.refs
        let recurKeysTree := idxKeyInsert .empty 0 pKey
        let univsTree := buildIdxLevelTree (mapWUnivs lc.c.univs)
        let shareT := buildShareTables refsTree refKeysTree recurKeysTree univsTree st.blobs lc.c.sharing
        let rVal := convertRootExpr shareT refsTree refKeysTree recurKeysTree univsTree st.blobs
          lc.c.binders 1 d.value
        match rVal.ok with
        | true => (.proof (pKey, rVal.expr) :: tail.1, rVal.preAnnotated && tail.2)
        | false => tail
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
                let refsTree := buildIdxDigestTree blc.c.refs
                let refKeysTree := buildRefKeysTree rt blc.c.refs
                let recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn blk 0 ms)
                let univsTree := buildIdxLevelTree (mapWUnivs blc.c.univs)
                let shareT := buildShareTables refsTree refKeysTree recurKeysTree univsTree st.blobs blc.c.sharing
                let rootOff := mutMemberRootOff idx ms
                let rVal := convertRootExpr shareT refsTree refKeysTree recurKeysTree univsTree st.blobs
                  blc.c.binders (Nat.succ rootOff) d.value
                match rVal.ok with
                | true => (.proof (pKey, rVal.expr) :: tail.1, rVal.preAnnotated && tail.2)
                | false => tail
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

/-- Concrete circuit `buildDeclsFromLoaded` calling `Wire.blake3HashWords` directly
(`O(1)` `ConstTrie` & `AddrNatTrie` lookups, returning `(ds, ev, preAnnotated)`).
Used for self-contained claims (`optAsm = none`). -/
def buildDeclsFromLoadedCircuit (rt : WRoleTable) (st : LoadedEnv) :
    Option (List (Declaration .anon) × Evidences .anon × Bool) :=
  let rec buildList (emittedBlocks : AddrNatTrie) : List DigestWords → Option (List (Declaration .anon) × Bool)
    | [] => some ([], true)
    | addr :: rest =>
      match addrSetContains st.assumedSet addr with
      | true => buildList emittedBlocks rest
      | false =>
        match constTrieLookup st.consts addr with
        | none => none
        | some lc =>
          match lc.c.info with
          | .defn _ | .axio _ | .quot _ =>
            match wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs with
            | none => none
            | some (d, p1) =>
              match buildList emittedBlocks rest with
              | none => none
              | some (ds, pRest) => some (d :: ds, p1 && pRest)
          | .recr _ => buildList emittedBlocks rest
          | .cPrj _ _ _ | .rPrj _ _ | .iPrj _ _ | .dPrj _ _ => buildList emittedBlocks rest
          | .muts ms =>
            match addrSetContains emittedBlocks addr with
            | true => buildList emittedBlocks rest
            | false =>
              let emitted' := addrSetInsert emittedBlocks addr
              match mutsHasIndc ms with
              | true =>
                match convertMutsIndBlockCircuit rt st addr lc.c ms with
                | none => none
                | some d =>
                  match buildList emitted' rest with
                  | none => none
                  | some (ds, pRest) => some (d :: ds, pRest)
              | false =>
                match mutsAllRecr ms with
                | true => buildList emitted' rest
                | false =>
                  match convertMutsDefnBlockCircuit rt st addr lc.c ms with
                  | none => none
                  | some (ds1, p1) =>
                    match buildList emitted' rest with
                    | none => none
                    | some (ds2, pRest) => some (listAppendDecl ds1 ds2, p1 && pRest)
  match buildList .empty st.order with
  | none => none
  | some (ds, preOk) =>
    let evRes := resolveEvEntriesCircuit rt st rt.evidence
    some (ds, evRes.1, effPreForDecls preOk evRes.2 ds)

/-- Host-parameterized `buildDeclsFromLoaded` (`PureStore` twin for `Fixtures.lean`). -/
def buildDeclsFromLoaded (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) : Option (List (Declaration .anon) × Evidences .anon × Bool) :=
  let rec buildList (emittedBlocks : AddrNatTrie) : List DigestWords → Option (List (Declaration .anon) × Bool)
    | [] => some ([], true)
    | addr :: rest =>
      match addrSetContains st.assumedSet addr with
      | true => buildList emittedBlocks rest
      | false =>
        match constTrieLookup st.consts addr with
        | none => none
        | some lc =>
          match lc.c.info with
          | .defn _ | .axio _ | .quot _ =>
            match wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs,
                  buildList emittedBlocks rest with
            | some (d, p1), some (ds, pRest) => some (d :: ds, p1 && pRest)
            | _, _ => none
          | .recr _ => buildList emittedBlocks rest
          | .cPrj _ _ _ | .rPrj _ _ | .iPrj _ _ | .dPrj _ _ => buildList emittedBlocks rest
          | .muts ms =>
            match addrSetContains emittedBlocks addr with
            | true => buildList emittedBlocks rest
            | false =>
              let emitted' := addrSetInsert emittedBlocks addr
              match mutsHasIndc ms with
              | true =>
                match convertMutsIndBlock rt hashWordsFn st addr lc.c ms,
                      buildList emitted' rest with
                | some d, some (ds, pRest) => some (d :: ds, pRest)
                | _, _ => none
              | false =>
                match mutsAllRecr ms with
                | true => buildList emitted' rest
                | false =>
                  match convertMutsDefnBlock rt hashWordsFn st addr lc.c ms,
                        buildList emitted' rest with
                  | some (ds1, p1), some (ds2, pRest) => some (listAppendDecl ds1 ds2, p1 && pRest)
                  | _, _ => none
  match buildList .empty st.order with
  | none => none
  | some (ds, preOk) =>
    let evRes := resolveEvEntries rt hashWordsFn st rt.evidence
    some (ds, evRes.1, effPreForDecls preOk evRes.2 ds)

/-! ### Section 3b: Compositional Assumption-Frontier Environment Builder (`3.6`) -/

/-- Pure syntactic zeta-elimination for pre-annotated assumed expressions (preserves
every `BinderMeta.pw` from Ixon v5 `BinderBlock`s and removes `.letE` nodes required
by `CoreFinal.{whnfCoreFinal, inferFinal, inferIOFinal}`). -/
def zetaElimAssumedFuel : Nat → Ix.Kernel.Expr .anon → Ix.Kernel.Expr .anon
  | 0, e => e
  | fuel + 1, e =>
    match e with
    | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => e
    | .app f a => .app (zetaElimAssumedFuel fuel f) (zetaElimAssumedFuel fuel a)
    | .lam t b m => .lam (zetaElimAssumedFuel fuel t) (zetaElimAssumedFuel fuel b) m
    | .forallE t b m => .forallE (zetaElimAssumedFuel fuel t) (zetaElimAssumedFuel fuel b) m
    | .proj s i x => .proj s i (zetaElimAssumedFuel fuel x)
    | .letE _ v b _ =>
      let v' := zetaElimAssumedFuel fuel v
      zetaElimAssumedFuel fuel (instantiate1LiftFO b v')

/-- First-order check whether `e` contains any `.letE` node (explicit 10-ctor match). -/
def hasLetEFO : Ix.Kernel.Expr .anon → Bool
  | .letE _ _ _ _ => true
  | .app f a => hasLetEFO f || hasLetEFO a
  | .lam t b _ => hasLetEFO t || hasLetEFO b
  | .forallE t b _ => hasLetEFO t || hasLetEFO b
  | .proj _ _ x => hasLetEFO x
  | .fvar _ t => hasLetEFO t
  | .bvar _ => false
  | .sort _ => false
  | .const _ _ => false
  | .lit _ => false

/-- Finalize a converted assumed expression: if pre-annotated by v5 `BinderBlock`,
short-circuits in O(1) when `!hasLetProjFO` / `!hasLetEFO` and otherwise zeta-eliminates
syntactically with zero kernel calls; otherwise annotates against `mkFinalEnvAt0 trie₀`
via `annotateFinal` (`preAnnotated := false`). -/
def finalizeAssumedExpr (trie₀ : FinalTrie .anon) (r : RootConvRes) :
    Option (Ix.Kernel.Expr .anon) :=
  match r.ok with
  | false => none
  | true =>
    match r.preAnnotated with
    | true =>
      match hasLetProjFO r.expr with
      | false => some r.expr
      | true =>
        match hasLetEFO r.expr with
        | false => some r.expr
        | true => some (zetaElimAssumedFuel wExprDepthFuel r.expr)
    | false =>
      match annotateFinal claimKernelFuel (mkFinalEnvAt0 trie₀) false 0 r.expr with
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

/-- Extract the result sort of an assumed inductive type former after `nBinders` Pis
(O(1) syntactic fast path; `whnfFinal` fallback when an `abbrev` hides Pis or `Sort u`;
strictly 1-level `match` with zero `.match_1` continuation closures). -/
def piResultSortAssumedAux (ctx₀ : FinalEnv .anon) (depth : Nat) :
    Nat → Ix.Kernel.Expr .anon → Option Ix.Kernel.Level
  | 0, e =>
    match e with
    | .sort u => some u
    | .bvar _ | .fvar .. | .const .. | .app .. | .lam .. | .forallE .. | .letE .. | .lit _ | .proj .. =>
      match whnfFinal claimKernelFuel ctx₀ depth e with
      | .error _ => none
      | .ok w =>
        match w with
        | .sort u => some u
        | .bvar _ | .fvar .. | .const .. | .app .. | .lam .. | .forallE .. | .letE .. | .lit _ | .proj .. => none
  | rem + 1, e =>
    match e with
    | .forallE dom body _ =>
      piResultSortAssumedAux ctx₀ (Nat.succ depth) rem (instantiate1FO body (.fvar depth dom))
    | .bvar _ | .fvar .. | .sort _ | .const .. | .app .. | .lam .. | .letE .. | .lit _ | .proj .. =>
      match whnfFinal claimKernelFuel ctx₀ depth e with
      | .error _ => none
      | .ok w =>
        match w with
        | .forallE dom body _ =>
          piResultSortAssumedAux ctx₀ (Nat.succ depth) rem (instantiate1FO body (.fvar depth dom))
        | .bvar _ | .fvar .. | .sort _ | .const .. | .app .. | .lam .. | .letE .. | .lit _ | .proj .. => none

def piResultSortAssumed (trie₀ : FinalTrie .anon) (ty : Ix.Kernel.Expr .anon) (nBinders : Nat) :
    Option Ix.Kernel.Level :=
  piResultSortAssumedAux (mkFinalEnvAt0 trie₀) 0 nBinders ty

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
    (nP nF : Nat) : Option (List Ix.Kernel.Level) :=
  inferStructFieldSortsAssumedAux (mkFinalEnvAt0 trie₀) 0 nP nF cty

/-- Monomorphic indexed lookup on `List Level` (zero polymorphic `List.getD`). -/
def listGetDLevel : List Ix.Kernel.Level → Nat → Ix.Kernel.Level
  | [], _ => .zero
  | u :: _, 0 => u
  | _ :: rest, n + 1 => listGetDLevel rest n

/-- First-order structural `structProjGuards` (zero `List.range`/`map`/`foldl`/`getD`). -/
def structProjGuardJoin (cty : Ix.Kernel.Expr .anon) (nP : Nat)
    (sorts : List Ix.Kernel.Level) (j : Nat) (acc : Ix.Kernel.Level) :
    Nat → Ix.Kernel.Level
  | 0 => acc
  | rem + 1 =>
    let acc' :=
      match structUsedLater cty nP j with
      | true => .max acc (listGetDLevel sorts j)
      | false => acc
    structProjGuardJoin cty nP sorts (Nat.succ j) acc' rem

def structProjGuardsPureAux (cty : Ix.Kernel.Expr .anon) (nP : Nat)
    (sorts : List Ix.Kernel.Level) (i : Nat) : Nat → List Ix.Kernel.Level
  | 0 => []
  | rem + 1 =>
    let g := structProjGuardJoin cty nP sorts 0 (listGetDLevel sorts i) i
    g :: structProjGuardsPureAux cty nP sorts (Nat.succ i) rem

def structProjGuardsPure (cty : Ix.Kernel.Expr .anon) (nP nF : Nat)
    (sorts : List Ix.Kernel.Level) : List Ix.Kernel.Level :=
  structProjGuardsPureAux cty nP sorts 0 nF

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
  indLvls : Nat
  ctorKeys : List (Key .anon)
  singleFormer : Bool

def majorIndInfoCircuit (rt : WRoleTable) (st : LoadedEnv) (recC : WConstant) (r : WRec) :
    Option MajorIndInfo :=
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
              some {
                blockAddr := mBlock
                indLvls := mInd.lvls
                ctorKeys := wCtorKeysCircuit rt mBlock mPos mInd.ctors
                singleFormer := Nat.beq (mutsIndcCount mMs) 1
              }
          | _ => none
      | _ => none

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
              some {
                blockAddr := mBlock
                indLvls := mInd.lvls
                ctorKeys := wCtorKeys rt hashWordsFn mBlock mPos mInd.ctors
                singleFormer := Nat.beq (mutsIndcCount mMs) 1
              }
          | _ => none
      | _ => none

/-- Convert & stamp `RecRule` list for an assumed recursor (`ctorParams`, `fire`, `paramsBlind`, `recRuleBits`). -/
def buildAssumedRecRules
    (trie₀ trieRule : FinalTrie .anon)
    (shareT : ShareTables) (refsTree : IdxDigestTree)
    (refKeysTree recurKeysTree : IdxKeyTree) (univsTree : IdxLevelTree)
    (blobs : BlobTrie) (blocks : List WBinderBlock)
    (rKey : Key .anon) (kty : Ix.Kernel.Expr .anon)
    (majorIdx rulePrefix : Nat) (large : Bool) (indLvls : Nat) (singleFormer : Bool)
    (rootIdx : Nat) (cKeys : List (Key .anon)) (rules : List WRecRule) :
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
      let rRhs := convertRootExprWith shareT refsTree refKeysTree recurKeysTree univsTree blobs
        blocks large indLvls rootIdx rr.rhs
      match finalizeAssumedExpr trieRule rRhs with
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
            match buildAssumedRecRules trie₀ trieRule shareT refsTree refKeysTree recurKeysTree
                    univsTree blobs blocks rKey kty majorIdx rulePrefix large indLvls singleFormer
                    (Nat.succ rootIdx) cks rrs with
            | some rest => some (rl :: rest)
            | none => none
          | .axiomInfo _ | .defnInfo .. | .thmInfo .. | .indInfo .. | .recInfo .. | .projInfo _ => none

/-- Build `[.recInfo ...]` (or `[]` if already in `trie`) for an assumed standalone `.recr`. -/
def buildAssumedStandaloneRecCisCircuit (rt : WRoleTable) (st : LoadedEnv)
    (addr : DigestWords) (recC : WConstant) (r : WRec)
    (trie : FinalTrie .anon) : Option (List (ConstantInfo .anon)) :=
  let rKey := keyOfAddrWith rt st.modelKeys addr
  match indexedFind? trie 0 rKey with
  | some _ => some []
  | none =>
    match majorIndInfoCircuit rt st recC r with
    | none => none
    | some mInfo =>
      let indLvls := mInfo.indLvls
      let large := Nat.beq r.lvls (Nat.succ indLvls)
      let refsTree := buildIdxDigestTree recC.refs
      let refKeysTree := buildRefKeysTreeWith rt st.modelKeys recC.refs
      let recurKeysTree := idxKeyInsert .empty 0 rKey
      let univsTree := buildIdxLevelTree (mapWUnivsRec large indLvls recC.univs)
      let shareT := buildShareTables refsTree refKeysTree recurKeysTree univsTree st.blobs recC.sharing
      let rTyp := convertRootExprWith shareT refsTree refKeysTree recurKeysTree univsTree st.blobs
        recC.binders large indLvls 0 r.typ
      match finalizeAssumedExpr trie rTyp with
      | none => none
      | some kty =>
        let majorIdx := r.params + r.motives + r.minors + r.indices
        let rulePrefix := r.params + r.motives + r.minors
        let cvR : ConstantVal .anon := ⟨rKey, recLevelParams indLvls r.lvls, kty⟩
        let trieRule := trie.overlay (.recInfo cvR majorIdx rulePrefix [])
        match buildAssumedRecRules trie trieRule shareT refsTree refKeysTree recurKeysTree
                univsTree st.blobs recC.binders rKey kty majorIdx rulePrefix large indLvls
                mInfo.singleFormer 1 mInfo.ctorKeys r.rules with
        | none => none
        | some kRules => some [.recInfo cvR majorIdx rulePrefix kRules]

/-- Prepared header of one recursor inside an assumed `.muts [.recr, ...]` family. -/
structure PreparedAssumedRec where
  rKey : Key .anon
  cvR : ConstantVal .anon
  r : WRec
  majorIdx : Nat
  rulePrefix : Nat
  large : Bool
  rootOff : Nat
  ctorKeys : List (Key .anon)
  singleFormer : Bool

def findFirstMutsRecInfoCircuit (rt : WRoleTable) (st : LoadedEnv) (recC : WConstant) :
    List WMutConst → Option MajorIndInfo
  | [] => none
  | .recr r :: rest =>
    match majorIndInfoCircuit rt st recC r with
    | some m => some m
    | none => findFirstMutsRecInfoCircuit rt st recC rest
  | _ :: rest => findFirstMutsRecInfoCircuit rt st recC rest

/-- Build `[.recInfo ...]` for all recursors of an assumed pure-recursor `.muts [.recr, ...]` block. -/
def buildAssumedMutsRecsCisCircuit (rt : WRoleTable) (st : LoadedEnv)
    (blockAddr : DigestWords) (recC : WConstant) (rms : List WMutConst)
    (trie : FinalTrie .anon) : Option (List (ConstantInfo .anon)) :=
  match findFirstMutsRecInfoCircuit rt st recC rms with
  | none => none
  | some firstInfo =>
    let indLvls := firstInfo.indLvls
    let refsTree := buildIdxDigestTree recC.refs
    let refKeysTree := buildRefKeysTreeWith rt st.modelKeys recC.refs
    let recurKeysTree := buildIdxKeyTree (mutRecurKeysCircuit rt blockAddr 0 rms)
    let rec prepAll (j rootOff : Nat) (trieRule : FinalTrie .anon) :
        List WMutConst → Option (FinalTrie .anon × List PreparedAssumedRec)
      | [] => some (trieRule, [])
      | .recr r :: rest =>
        let rAddr := mutMemberProjAddrCircuit blockAddr j (.recr r)
        let rKey := keyOfAddrWith rt st.modelKeys rAddr
        let nextOff := Nat.add rootOff (Nat.succ r.rules.length)
        match indexedFind? trie 0 rKey with
        | some _ => prepAll (Nat.succ j) nextOff trieRule rest
        | none =>
          match majorIndInfoCircuit rt st recC r with
          | none => none
          | some mInfo =>
            let large := Nat.beq r.lvls (Nat.succ indLvls)
            let univsTree := buildIdxLevelTree (mapWUnivsRec large indLvls recC.univs)
            let shareT := buildShareTables refsTree refKeysTree recurKeysTree univsTree st.blobs recC.sharing
            let rTyp := convertRootExprWith shareT refsTree refKeysTree recurKeysTree univsTree st.blobs
              recC.binders large indLvls rootOff r.typ
            match finalizeAssumedExpr trie rTyp with
            | none => none
            | some kty =>
              let majorIdx := r.params + r.motives + r.minors + r.indices
              let rulePrefix := r.params + r.motives + r.minors
              let cvR : ConstantVal .anon := ⟨rKey, recLevelParams indLvls r.lvls, kty⟩
              let trieRule' := trieRule.overlay (.recInfo cvR majorIdx rulePrefix [])
              let item : PreparedAssumedRec :=
                { rKey, cvR, r, majorIdx, rulePrefix, large, rootOff,
                  ctorKeys := mInfo.ctorKeys, singleFormer := false }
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
          let univsTree := buildIdxLevelTree (mapWUnivsRec p.large indLvls recC.univs)
          let shareT := buildShareTables refsTree refKeysTree recurKeysTree univsTree st.blobs recC.sharing
          match buildAssumedRecRules tCur trieRule shareT refsTree refKeysTree recurKeysTree
                  univsTree st.blobs recC.binders p.rKey p.cvR.type p.majorIdx p.rulePrefix
                  p.large indLvls p.singleFormer (Nat.succ p.rootOff) p.ctorKeys p.r.rules with
          | none => none
          | some kRules =>
            let ci : ConstantInfo .anon := .recInfo p.cvR p.majorIdx p.rulePrefix kRules
            finishAll (tCur.overlay ci) (ci :: revAcc) rest
      finishAll trie [] preps

/-- Prepared inductive former inside an assumed `.muts` block. -/
structure PreparedAssumedInd where
  idx : Nat
  ind : WInd
  iKey : Key .anon
  cvT : ConstantVal .anon
  ctorsRootOff : Nat

/-- Convert constructors of one assumed inductive former with exact `c.binders` root offsets. -/
def convertAssumedCtorsCircuit (rt : WRoleTable) (blockAddr : DigestWords) (indIdx : Nat)
    (trieTmp : FinalTrie .anon)
    (shareT : ShareTables) (refsTree : IdxDigestTree)
    (refKeysTree recurKeysTree : IdxKeyTree) (univsTree : IdxLevelTree)
    (blobs : BlobTrie) (blocks : List WBinderBlock) (rootOff : Nat) :
    List WCtor → Option (List (ConstantVal .anon × Nat × Nat))
  | [] => some []
  | ct :: rest =>
    let cAddr := mutCtorProjAddrCircuit blockAddr indIdx ct.cidx
    let cKey := keyOfAddr rt cAddr
    let rTy := convertRootExprWith shareT refsTree refKeysTree recurKeysTree univsTree blobs
      blocks false 0 rootOff ct.typ
    match finalizeAssumedExpr trieTmp rTy with
    | none => none
    | some kty =>
      match convertAssumedCtorsCircuit rt blockAddr indIdx trieTmp shareT refsTree refKeysTree
              recurKeysTree univsTree blobs blocks (Nat.succ rootOff) rest with
      | some restCs => some ((⟨cKey, levelParamsRange ct.lvls, kty⟩, ct.params, ct.fields) :: restCs)
      | none => none

def pushAssumedCtorsLocal (tCur : FinalTrie .anon) (revAcc : List (ConstantInfo .anon)) :
    List (ConstantVal .anon × Nat × Nat) → FinalTrie .anon × List (ConstantInfo .anon)
  | [] => (tCur, revAcc)
  | (cvC, nP, nF) :: rest =>
    let ci : ConstantInfo .anon := .ctorInfo cvC nP nF
    pushAssumedCtorsLocal (tCur.overlay ci) (ci :: revAcc) rest

/-- Build `recurKeysTree` for ONLY `.indc` members of an assumed `.muts` inductive block
(skips `blake3HashWords` projection hashing on unreferenced inline `.recr` members). -/
def buildIndcRecurKeysTreeCircuit (rt : WRoleTable) (blockAddr : DigestWords)
    (idx : Nat) (acc : IdxKeyTree) : List WMutConst → IdxKeyTree
  | [] => acc
  | m :: rest =>
    let acc' := match m with
      | .indc ind =>
        idxKeyInsert acc idx (keyOfAddr rt (mutMemberProjAddrCircuit blockAddr idx (.indc ind)))
      | .defn _ | .recr _ => acc
    buildIndcRecurKeysTreeCircuit rt blockAddr (Nat.succ idx) acc' rest

/-- Build the chronological `List (ConstantInfo .anon)` for an assumed `.muts` inductive block:
pinned basis blocks return `BasisKind.*.declsA` in O(1); general blocks return `.indInfo`
(with exact `IndCaps`), `.ctorInfo`s, and `.projInfo` (for 1-ctor 0-index structures), converting
ONLY `.indc`/`.ctor` sharing entries and deferring inline `.recr`s until `.rPrj` is referenced. -/
def buildAssumedMutsIndCisCircuit (rt : WRoleTable) (st : LoadedEnv)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst)
    (trie : FinalTrie .anon) : Option (List (ConstantInfo .anon)) :=
  match findFirstIndc 0 ms with
  | none => none
  | some (firstPos, firstInd) =>
    let firstKey := keyOfAddr rt (mutMemberProjAddrCircuit blockAddr firstPos (.indc firstInd))
    match basisKindOfKey? firstKey with
    | some bKind => some bKind.declsA
    | none =>
      let nInds := mutsIndcCount ms
      let refsTree := buildIdxDigestTree c.refs
      let refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
      let recurKeysTree := buildIndcRecurKeysTreeCircuit rt blockAddr 0 .empty ms
      let univsTree := buildIdxLevelTree (mapWUnivs c.univs)
      let shareT : ShareTables := match c.sharing with
        | [] => { exprTree := .empty, rawTree := .empty, hasBinderTree := .empty }
        | _ :: _ =>
          let rawTree := buildRawWExprTree c.sharing
          let usedS := collectWIndMutsOnlyShareIdxs rawTree .empty ms
          buildShareTablesFiltered usedS refsTree refKeysTree recurKeysTree univsTree st.blobs c.sharing
      let rec prepInds (idx rootOff : Nat) (trieTmp : FinalTrie .anon) :
          List WMutConst → Option (FinalTrie .anon × List PreparedAssumedInd)
        | [] => some (trieTmp, [])
        | m :: rest =>
          let nextOff := Nat.add rootOff (mutConstRootCount m)
          match m with
          | .indc ind =>
            let iAddr := mutMemberProjAddrCircuit blockAddr idx (.indc ind)
            let iKey := keyOfAddr rt iAddr
            let rTy := convertRootExprWith shareT refsTree refKeysTree recurKeysTree univsTree
              st.blobs c.binders false 0 rootOff ind.typ
            match finalizeAssumedExpr trie rTy with
            | none => none
            | some kty =>
              let cvT : ConstantVal .anon := ⟨iKey, levelParamsRange ind.lvls, kty⟩
              let trieTmp' := trieTmp.overlay (.indInfo cvT {})
              let item : PreparedAssumedInd :=
                { idx, ind, iKey, cvT, ctorsRootOff := Nat.succ rootOff }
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
            match convertAssumedCtorsCircuit rt blockAddr p.idx trieTmp shareT refsTree
                    refKeysTree recurKeysTree univsTree st.blobs c.binders p.ctorsRootOff p.ind.ctors with
            | none => none
            | some ctorList =>
              let resSort := match piResultSortAssumed tCur p.cvT.type (Nat.add p.ind.params p.ind.indices) with
                | some u => u
                | none => .zero
              let isProp := levelIsZeroFO resSort
              let caps : IndCaps .anon :=
                match ctorList with
                | [] => { sortZ := Level.zeronessOf resSort }
                | (cvC, _, nF) :: moreCs =>
                  match moreCs with
                  | _ :: _ => { sortZ := Level.zeronessOf resSort }
                  | [] =>
                    let isRec := ctorFieldMentionsConst p.iKey p.ind.params nF cvC.type
                    { eta := Nat.beq nInds 1 && Nat.beq p.ind.indices 0 && !isProp && !isRec
                      etaCtor := some cvC.name
                      etaParams := p.ind.params
                      etaFields := nF
                      unitlike := Nat.beq nInds 1 && Nat.beq p.ind.indices 0 && Nat.beq nF 0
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
                | (cvC, _, nF) :: moreCs =>
                  match moreCs with
                  | _ :: _ => some (t2, r2)
                  | [] =>
                    match Nat.beq p.ind.indices 0 with
                    | false => some (t2, r2)
                    | true =>
                      match structProjBodiesFO p.iKey p.ind.params nF cvC.type with
                      | none => some (t2, r2)
                      | some bodies =>
                        let guardsOpt : Option (List Ix.Kernel.Level) :=
                          match Nat.beq resSort.evalOne 0 with
                          | false => some (listReplicateLevel nF .zero)
                          | true =>
                            match inferStructFieldSortsAssumed t2 cvC.type p.ind.params nF with
                            | some sorts => some (structProjGuardsFO cvC.type p.ind.params nF sorts)
                            | none => none
                        match guardsOpt with
                        | none => none
                        | some guards =>
                          let tbl : ProjTable .anon :=
                            ⟨p.iKey, p.cvT.levelParams, p.ind.params, cvC.name, nF,
                             resSort, bodies, guards, 1⟩
                          let pCi : ConstantInfo .anon := .projInfo tbl
                          some (t2.overlay pCi, pCi :: r2)
              match nextOpt with
              | none => none
              | some (t3, r3) => buildInds t3 r3 rest
        match buildInds trie [] indPreps with
        | none => none
        | some (_, rev1) => some (listReverseConstInfo rev1)

/-- Build `[.recInfo ...]` (or `[]` if already in `trie` or if `blockAddr` is not an
inductive `.muts` block) for one referenced assumed inline `.rPrj idx blockAddr`, converting
ONLY `.share` entries reachable from that recursor. -/
def buildAssumedInlineRecCisCircuit (rt : WRoleTable) (st : LoadedEnv)
    (addr : DigestWords) (idx : Nat) (blockAddr : DigestWords)
    (trie : FinalTrie .anon) : Option (List (ConstantInfo .anon)) :=
  match constTrieLookup st.consts blockAddr with
  | none => none
  | some blkLC =>
    match blkLC.c.info with
    | .muts ms =>
      match mutsHasIndc ms with
      | false => some []
      | true =>
        let rKey := keyOfAddrWith rt st.modelKeys addr
        match indexedFind? trie 0 rKey with
        | some _ => some []
        | none =>
          match nthMutConst? idx ms with
          | some (.recr r) =>
            match findFirstIndc 0 ms with
            | none => none
            | some (firstPos, firstInd) =>
              let nInds := mutsIndcCount ms
              let majorPair : Option (Nat × WInd) :=
                match Nat.beq nInds 1 with
                | true => some (firstPos, firstInd)
                | false =>
                  match wRecMajorRecurIdx? blkLC.c r with
                  | none => some (firstPos, firstInd)
                  | some mPos =>
                    match nthMutIndc? mPos ms with
                    | some mInd => some (mPos, mInd)
                    | none => none
              match majorPair with
              | none => none
              | some (mPos, mInd) =>
                let indLvls := mInd.lvls
                let large := Nat.beq r.lvls (Nat.succ indLvls)
                let refsTree := buildIdxDigestTree blkLC.c.refs
                let refKeysTree := buildRefKeysTreeWith rt st.modelKeys blkLC.c.refs
                let recurKeysTree := buildIdxKeyTree (mutRecurKeysCircuit rt blockAddr 0 ms)
                let rUnivsTree := buildIdxLevelTree (mapWUnivsRec large indLvls blkLC.c.univs)
                let rShareT : ShareTables := match blkLC.c.sharing with
                  | [] => { exprTree := .empty, rawTree := .empty, hasBinderTree := .empty }
                  | _ :: _ =>
                    let rawTree := buildRawWExprTree blkLC.c.sharing
                    let usedS := collectWRecShareIdxs rawTree .empty r
                    buildShareTablesFiltered usedS refsTree refKeysTree recurKeysTree rUnivsTree
                      st.blobs blkLC.c.sharing
                let rootOff := mutMemberRootOff idx ms
                let rTyp := convertRootExprWith rShareT refsTree refKeysTree recurKeysTree rUnivsTree
                  st.blobs blkLC.c.binders large indLvls rootOff r.typ
                match finalizeAssumedExpr trie rTyp with
                | none => none
                | some kty =>
                  let majorIdx := r.params + r.motives + r.minors + r.indices
                  let rulePrefix := r.params + r.motives + r.minors
                  let cvR : ConstantVal .anon := ⟨rKey, recLevelParams indLvls r.lvls, kty⟩
                  let trieRule := trie.overlay (.recInfo cvR majorIdx rulePrefix [])
                  let cKeys := wCtorKeysCircuit rt blockAddr mPos mInd.ctors
                  match buildAssumedRecRules trie trieRule rShareT refsTree refKeysTree recurKeysTree
                          rUnivsTree st.blobs blkLC.c.binders rKey kty majorIdx rulePrefix large indLvls
                          (Nat.beq nInds 1) (Nat.succ rootOff) cKeys r.rules with
                  | none => none
                  | some kRules => some [.recInfo cvR majorIdx rulePrefix kRules]
          | some (.indc _) | some (.defn _) | none => none
    | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. =>
      some []

/-- Build `recurKeysTree` inserting ONLY sibling `.recur j` indices (`j ≠ selfIdx`) actually
referenced by `d` (zero `blake3HashWords` calls when `d` has no external `.recur`). -/
def buildRecurKeysForIdxsCircuit (rt : WRoleTable) (modelKeys : AddrModelTrie)
    (blockAddr : DigestWords) (selfIdx : Nat) (ms : List WMutConst)
    (acc : IdxKeyTree) : List Nat → Option IdxKeyTree
  | [] => some acc
  | j :: rest =>
    match Nat.beq j selfIdx with
    | true => buildRecurKeysForIdxsCircuit rt modelKeys blockAddr selfIdx ms acc rest
    | false =>
      match nthMutConst? j ms with
      | none => none
      | some m =>
        let mKey := keyOfAddrWith rt modelKeys (mutMemberProjAddrCircuit blockAddr j m)
        buildRecurKeysForIdxsCircuit rt modelKeys blockAddr selfIdx ms (idxKeyInsert acc j mKey) rest

/-- Build `[ci]` (or `[]` if already in `trie`) for ONE referenced assumed `.dPrj idx blockAddr`
member of a `.muts` definition block (skipping all unreferenced siblings and `.thm`/`.opaq` values). -/
def buildAssumedOneMutsDefnCisCircuit (rt : WRoleTable) (st : LoadedEnv)
    (addr : DigestWords) (lc : LoadedConst) (idx : Nat) (blockAddr : DigestWords)
    (trie : FinalTrie .anon) : Option (List (ConstantInfo .anon)) :=
  let selfKey := keyOfAddrWith rt st.modelKeys addr
  match indexedFind? trie 0 selfKey with
  | some _ => some []
  | none =>
    match constTrieLookup st.consts blockAddr with
    | none => none
    | some blkLC =>
      match blkLC.c.info with
      | .muts ms =>
        match nthMutConst? idx ms with
        | some (.defn d) =>
          let rawTree := buildRawWExprTree blkLC.c.sharing
          let sr0 : ShareAndRecur := { visitedShare := .empty, recurIdxs := [], recurSet := .empty }
          let sr1 := collectUsedShareAndRecurFuel rawTree wExprDepthFuel sr0 d.typ
          let sr := match d.kind with
            | .defn => collectUsedShareAndRecurFuel rawTree wExprDepthFuel sr1 d.value
            | .thm | .opaq => sr1
          match buildRecurKeysForIdxsCircuit rt st.modelKeys blockAddr idx ms
                  (idxKeyInsert .empty idx selfKey) sr.recurIdxs with
          | none => none
          | some recurKeysTree =>
            let refsTree := buildIdxDigestTree blkLC.c.refs
            let refKeysTree := buildRefKeysTreeWith rt st.modelKeys blkLC.c.refs
            let univsTree := buildIdxLevelTree (mapWUnivs blkLC.c.univs)
            let shareT : ShareTables := match blkLC.c.sharing with
              | [] => { exprTree := .empty, rawTree := .empty, hasBinderTree := .empty }
              | _ :: _ =>
                buildShareTablesFiltered sr.visitedShare refsTree refKeysTree recurKeysTree
                  univsTree st.blobs blkLC.c.sharing
            let rootOff := mutMemberRootOff idx ms
            let rTyp := convertRootExpr shareT refsTree refKeysTree recurKeysTree univsTree
              st.blobs blkLC.c.binders rootOff d.typ
            match finalizeAssumedExpr trie rTyp with
            | none => none
            | some tyA =>
              let cv : ConstantVal .anon := ⟨selfKey, levelParamsRange d.lvls, tyA⟩
              match d.kind with
              | .thm => some [.thmInfo cv (.sort .zero)]
              | .opaq => some [.axiomInfo cv]
              | .defn =>
                let rVal := convertRootExpr shareT refsTree refKeysTree recurKeysTree univsTree
                  st.blobs blkLC.c.binders (Nat.succ rootOff) d.value
                match finalizeAssumedExpr trie rVal with
                | none => none
                | some valA => some [.defnInfo cv valA (hintOfTag lc.hintTag)]
        | some (.indc _) | some (.recr _) | none => none
      | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => none

/-- Build the chronological `List (ConstantInfo .anon)` for an assumed `.muts` definition block
(skipping `.thm`/`.opaq` values completely). -/
def buildAssumedMutsDefnCisCircuit (rt : WRoleTable) (st : LoadedEnv)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst)
    (trie : FinalTrie .anon) : Option (List (ConstantInfo .anon)) :=
  let refsTree := buildIdxDigestTree c.refs
  let refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
  let recurKeysTree := buildIdxKeyTree (mutRecurKeysCircuit rt blockAddr 0 ms)
  let univsTree := buildIdxLevelTree (mapWUnivs c.univs)
  let shareT := buildShareTables refsTree refKeysTree recurKeysTree univsTree st.blobs c.sharing
  let rec go (idx rootOff : Nat) (tCur : FinalTrie .anon) (revAcc : List (ConstantInfo .anon)) :
      List WMutConst → Option (List (ConstantInfo .anon))
    | [] => some (listReverseConstInfo revAcc)
    | .defn d :: rest =>
      let mAddr := mutMemberProjAddrCircuit blockAddr idx (.defn d)
      let mKey := keyOfAddrWith rt st.modelKeys mAddr
      let nextOff := Nat.add rootOff 2
      match indexedFind? tCur 0 mKey with
      | some _ => go (Nat.succ idx) nextOff tCur revAcc rest
      | none =>
        let rTyp := convertRootExpr shareT refsTree refKeysTree recurKeysTree univsTree st.blobs
          c.binders rootOff d.typ
        match finalizeAssumedExpr tCur rTyp with
        | none => none
        | some tyA =>
          let cv : ConstantVal .anon := ⟨mKey, levelParamsRange d.lvls, tyA⟩
          match d.kind with
          | .thm =>
            let ci : ConstantInfo .anon := .thmInfo cv (.sort .zero)
            go (Nat.succ idx) nextOff (tCur.overlay ci) (ci :: revAcc) rest
          | .opaq =>
            let ci : ConstantInfo .anon := .axiomInfo cv
            go (Nat.succ idx) nextOff (tCur.overlay ci) (ci :: revAcc) rest
          | .defn =>
            let hint := match constTrieLookup st.consts mAddr with
              | some lc => hintOfTag lc.hintTag
              | none => .regular 1
            let rVal := convertRootExpr shareT refsTree refKeysTree recurKeysTree univsTree st.blobs
              c.binders (Nat.succ rootOff) d.value
            match finalizeAssumedExpr tCur rVal with
            | none => none
            | some valA =>
              let ci : ConstantInfo .anon := .defnInfo cv valA hint
              go (Nat.succ idx) nextOff (tCur.overlay ci) (ci :: revAcc) rest
    | _ :: _ => none
  go 0 0 trie [] ms

/-- Direct O(1) check for `quotSoundName` (role 36) without `Key.beq` / `DecidableEq`. -/
def isQuotSoundKey : Key .anon → Bool
  | .role r => Nat.beq (roleIdx r) 36
  | .id _ | .aux _ _ => false

/-- Build the `List (ConstantInfo .anon)` for an assumed singleton (`.defn`, `.axio`, `.quot`):
for `.thm`/`.opaq`, converts ONLY `d.typ` using filtered `ShareTables` and skips `d.value`! -/
def buildAssumedSingletonCisCircuit (rt : WRoleTable) (st : LoadedEnv)
    (addr : DigestWords) (lc : LoadedConst)
    (trie : FinalTrie .anon) : Option (List (ConstantInfo .anon)) :=
  let c := lc.c
  let selfKey := keyOfAddrWith rt st.modelKeys addr
  match c.info with
  | .quot _ => some BasisKind.quotK.declsA
  | .axio a =>
    match isQuotSoundKey selfKey with
    | true => some BasisKind.quotK.declsA
    | false =>
      match indexedFind? trie 0 selfKey with
      | some _ => some []
      | none =>
        let refsTree := buildIdxDigestTree c.refs
        let refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
        let recurKeysTree := idxKeyInsert .empty 0 selfKey
        let univsTree := buildIdxLevelTree (mapWUnivs c.univs)
        let shareT := buildShareTables refsTree refKeysTree recurKeysTree univsTree st.blobs c.sharing
        let rTyp := convertRootExpr shareT refsTree refKeysTree recurKeysTree univsTree st.blobs
          c.binders 0 a.typ
        match finalizeAssumedExpr trie rTyp with
        | none => none
        | some tyA => some [.axiomInfo ⟨selfKey, levelParamsRange a.lvls, tyA⟩]
  | .defn d =>
    match indexedFind? trie 0 selfKey with
    | some _ => some []
    | none =>
      let refsTree := buildIdxDigestTree c.refs
      let refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
      let recurKeysTree := idxKeyInsert .empty 0 selfKey
      let univsTree := buildIdxLevelTree (mapWUnivs c.univs)
      match d.kind with
      | .thm | .opaq =>
        let shareT := match c.sharing with
          | [] => { exprTree := .empty, rawTree := .empty, hasBinderTree := .empty }
          | _ :: _ =>
            let rawTree := buildRawWExprTree c.sharing
            let usedS := collectUsedShareIdxsFuel rawTree wExprDepthFuel .empty d.typ
            buildShareTablesFiltered usedS refsTree refKeysTree recurKeysTree univsTree st.blobs c.sharing
        let rTyp := convertRootExpr shareT refsTree refKeysTree recurKeysTree univsTree st.blobs
          c.binders 0 d.typ
        match finalizeAssumedExpr trie rTyp with
        | none => none
        | some tyA =>
          let cv : ConstantVal .anon := ⟨selfKey, levelParamsRange d.lvls, tyA⟩
          match d.kind with
          | .thm => some [.thmInfo cv (.sort .zero)]
          | .opaq => some [.axiomInfo cv]
          | .defn => none
      | .defn =>
        let shareT := buildShareTables refsTree refKeysTree recurKeysTree univsTree st.blobs c.sharing
        let rTyp := convertRootExpr shareT refsTree refKeysTree recurKeysTree univsTree st.blobs
          c.binders 0 d.typ
        let rVal := convertRootExpr shareT refsTree refKeysTree recurKeysTree univsTree st.blobs
          c.binders 1 d.value
        match finalizeAssumedExpr trie rTyp with
        | none => none
        | some tyA =>
          match finalizeAssumedExpr trie rVal with
          | none => none
          | some valA =>
            let cv : ConstantVal .anon := ⟨selfKey, levelParamsRange d.lvls, tyA⟩
            some [.defnInfo cv valA (hintOfTag lc.hintTag)]
  | .recr _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts _ => some []

/-- True iff `addr` takes the assumed-installation branch in `planInterleavedLoopCircuit`:
either `addr ∈ st.assumedSet`, or `addr` is an owned standalone/muts/inline recursor whose
major inductive block lives in `st.assumedSet`. -/
def isAssumedOrOrphanRecCircuit (rt : WRoleTable) (st : LoadedEnv) (addr : DigestWords) : Bool :=
  match addrSetContains st.assumedSet addr with
  | true => true
  | false =>
    match constTrieLookup st.consts addr with
    | none => false
    | some lc =>
      match lc.c.info with
      | .recr r =>
        match majorIndInfoCircuit rt st lc.c r with
        | some mInfo => addrSetContains st.assumedSet mInfo.blockAddr
        | none => false
      | .rPrj _ b => addrSetContains st.assumedSet b
      | .muts rms =>
        match mutsAllRecr rms with
        | false => false
        | true =>
          match findFirstMutsRecInfoCircuit rt st lc.c rms with
          | some mInfo => addrSetContains st.assumedSet mInfo.blockAddr
          | none => false
      | .defn _ | .axio _ | .quot _ | .cPrj .. | .iPrj .. | .dPrj .. => false

/-- Build `(emitted', cis)` for one assumed (or orphan-recursor-of-assumed-block) step
at `addr` against current `trie`. -/
def stepAssumedAtCircuit (rt : WRoleTable) (st : LoadedEnv) (emitted : AddrNatTrie)
    (addr : DigestWords) (trie : FinalTrie .anon) :
    Option (AddrNatTrie × List (ConstantInfo .anon)) :=
  match constTrieLookup st.consts addr with
  | none => none
  | some lc =>
    match lc.c.info with
    | .defn _ | .axio _ | .quot _ =>
      match buildAssumedSingletonCisCircuit rt st addr lc trie with
      | none => none
      | some cis => some (emitted, cis)
    | .recr r =>
      match buildAssumedStandaloneRecCisCircuit rt st addr lc.c r trie with
      | none => none
      | some cis => some (emitted, cis)
    | .rPrj idx blockAddr =>
      match buildAssumedInlineRecCisCircuit rt st addr idx blockAddr trie with
      | none => none
      | some cis => some (emitted, cis)
    | .dPrj idx blockAddr =>
      match buildAssumedOneMutsDefnCisCircuit rt st addr lc idx blockAddr trie with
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
          match buildAssumedMutsIndCisCircuit rt st addr lc.c ms trie with
          | none => none
          | some cis => some (emitted', cis)
        | false =>
          match mutsAllRecr ms with
          | true =>
            match buildAssumedMutsRecsCisCircuit rt st addr lc.c ms trie with
            | none => none
            | some cis => some (emitted', cis)
          | false =>
            match buildAssumedMutsDefnCisCircuit rt st addr lc.c ms trie with
            | none => none
            | some cis => some (emitted', cis)

/-- Build `(emitted', ds, preOk)` for one owned step at `addr` in `planInterleavedLoopCircuit`. -/
def buildOwnedDeclsAtCircuit (rt : WRoleTable) (st : LoadedEnv) (emitted : AddrNatTrie)
    (addr : DigestWords) : Option (AddrNatTrie × List (Declaration .anon) × Bool) :=
  match constTrieLookup st.consts addr with
  | none => none
  | some lc =>
    match lc.c.info with
    | .defn _ | .axio _ | .quot _ =>
      match wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs with
      | some (d, pre) => some (emitted, [d], pre)
      | none => none
    | .recr _ | .cPrj _ _ _ | .rPrj _ _ | .iPrj _ _ | .dPrj _ _ => some (emitted, [], true)
    | .muts ms =>
      match addrSetContains emitted addr with
      | true => some (emitted, [], true)
      | false =>
        let emitted' := addrSetInsert emitted addr
        match mutsHasIndc ms with
        | true =>
          match convertMutsIndBlockCircuit rt st addr lc.c ms with
          | some d => some (emitted', [d], false)
          | none => none
        | false =>
          match mutsAllRecr ms with
          | true => some (emitted', [], true)
          | false =>
            match convertMutsDefnBlockCircuit rt st addr lc.c ms with
            | some (ds, pre) => some (emitted', ds, pre)
            | none => none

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

/-- Predict the annotated expression that `checkDeclTrieFinal` will store in `FinalTrie`:
- When `preAnnotated = true`: O(1) zero-allocation return `some e` if `!hasLetProjFO e` or
  `!hasLetEFO e`, otherwise syntactic `zetaElimAssumedFuel` (zero kernel calls).
- When `preAnnotated = false`: calls `annotateFinal` against `mkFinalEnvAt0 planTrie`. -/
def planAnnotExpr (planTrie : FinalTrie .anon) (preAnnotated : Bool)
    (e : Ix.Kernel.Expr .anon) : Option (Ix.Kernel.Expr .anon) :=
  match preAnnotated with
  | true =>
    match hasLetProjFO e with
    | false => some e
    | true =>
      match hasLetEFO e with
      | false => some e
      | true => some (zetaElimAssumedFuel wExprDepthFuel e)
  | false =>
    match annotateFinal claimKernelFuel (mkFinalEnvAt0 planTrie) false 0 e with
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
        { trie := acc.trie.overlay ci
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
        { trie := acc.trie.overlay ci
          env := ⟨ci :: acc.env.consts⟩
          revPlanned := ci :: acc.revPlanned } rest

/-- Plan the exact chronological constants that `checkDeclTrieFinal` will install for `d`,
advancing `acc : PlanAcc`. For non-basis `.indDecl`, invokes `checkNativeFast`/`checkModeledFO`
on `acc.env` so Phase 2 hits the exact same `(env, p)` / `(env, block)` call via Aiur memoization
while keeping the entire shard on ONE immutable `FinalEnv`. -/
def planDeclCisFinal (preAnnotated : Bool) (acc : PlanAcc) (d : Declaration .anon) :
    Option PlanAcc :=
  match d with
  | .defnDecl cv value hint =>
    match keyIsCompilerTrustFO cv.name with
    | true => none
    | false =>
      match planAnnotExpr acc.trie preAnnotated cv.type with
      | none => none
      | some type' =>
        match planAnnotExpr acc.trie preAnnotated value with
        | none => none
        | some jv =>
          planPushCisStrict acc [.defnInfo { cv with type := type' } jv hint]
  | .thmDecl cv value =>
    match keyIsCompilerTrustFO cv.name with
    | true => none
    | false =>
      match planAnnotExpr acc.trie preAnnotated cv.type with
      | none => none
      | some type' =>
        match planAnnotExpr acc.trie preAnnotated value with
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
        match planAnnotExpr acc.trie preAnnotated cv.type with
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
          match planAnnotExpr acc.trie preAnnotated cv.type with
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
              | true => checkModeledFO acc.env block
              | false => checkNativeFast acc.env p
            | none => checkModeledFO acc.env block
          match res with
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

/-- **Phase 1 of unified interleaved checking (circuit version)**:
walks `addrs` in single topological post-order to collect both the exact chronological list of
all constants (`planned`) for ONE shard-wide immutable `FinalTrie` and the corresponding
sequence of `.assumed` / `.owned` execution steps (`steps`). -/
def planInterleavedLoopCircuit (rt : WRoleTable) (st : LoadedEnv) (evPreOk : Bool) :
    AddrNatTrie → PlanAcc → List InterleavedStep → List DigestWords →
    Option (List (ConstantInfo .anon) × List InterleavedStep)
  | _, acc, revSteps, [] =>
    some (listReverseConstInfo acc.revPlanned, listReverseInterleavedStep revSteps)
  | emitted, acc, revSteps, addr :: rest =>
    match isAssumedOrOrphanRecCircuit rt st addr with
    | true =>
      match stepAssumedAtCircuit rt st emitted addr acc.trie with
      | none => none
      | some (emitted', cis) =>
        let acc' := planPushCisIdemp acc cis
        let revSteps' := match cis with
          | [] => revSteps
          | _ :: _ => .assumed cis :: revSteps
        planInterleavedLoopCircuit rt st evPreOk emitted' acc' revSteps' rest
    | false =>
      match buildOwnedDeclsAtCircuit rt st emitted addr with
      | none => none
      | some (emitted', ds, preOk) =>
        let effPre := effPreForDecls preOk evPreOk ds
        match planDeclsFinalLoop effPre acc ds with
        | none => none
        | some acc' =>
          let revSteps' := match ds with
            | [] => revSteps
            | _ :: _ => .owned ds effPre :: revSteps
          planInterleavedLoopCircuit rt st evPreOk emitted' acc' revSteps' rest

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
shard: enable each non-`Nat` primitive family present in `final` unless an owned declaration
in `steps` defines an equation-specified operation of that family (`strOfList` needs no
equation contract and is enabled whenever `String.ofList` is present in `final`). -/
def primEnableForPlan (final : FinalTrie .anon) (steps : List InterleavedStep) : PrimEnable :=
  let init : PrimEnable :=
    { int := finalHasIntPrimOps final
      bitVec := finalHasBitVecPrimOps final
      str := finalHasStrPrimOps final
      strOfList := (final.find? stringOfListName).isSome }
  if init.int || init.bitVec || init.str then primDisableBySteps init steps else init

/-- Unified interleaved compositional kernel runner (circuit version) over ONE shard-wide
immutable `FinalEnv` (`mkFinalTrie planned` + `execInterleavedFinalLoop` + exact final ceiling
check `Nat.beq limit' planned.length` discharging `NoLateAux`). -/
def runInterleavedCircuit (rt : WRoleTable) (st : LoadedEnv) :
    Option (FinalEnv .anon × Env .anon) :=
  let evRes := resolveEvEntriesCircuit rt st rt.evidence
  match planInterleavedLoopCircuit rt st evRes.2 .empty
          { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] st.order with
  | none => none
  | some (planned, steps) =>
    let final := mkFinalTrie planned
    let ctx0 := mkFinalEnvWithPrim (primEnableForPlan final steps) final 0
    match execInterleavedFinalLoop evRes.1 (ctx0, 0, Env.empty) steps with
    | none => none
    | some (ctx', limit', env') =>
      match Nat.beq limit' planned.length with
      | true => some (ctx', env')
      | false => none

/-- Host-parameterized twin of `buildAssumedStandaloneRecCisCircuit`. -/
def buildAssumedStandaloneRecCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (addr : DigestWords) (recC : WConstant) (r : WRec)
    (trie : FinalTrie .anon) : Option (List (ConstantInfo .anon)) :=
  let rKey := keyOfAddrWith rt st.modelKeys addr
  match indexedFind? trie 0 rKey with
  | some _ => some []
  | none =>
    match majorIndInfo rt hashWordsFn st recC r with
    | none => none
    | some mInfo =>
      let indLvls := mInfo.indLvls
      let large := Nat.beq r.lvls (Nat.succ indLvls)
      let refsTree := buildIdxDigestTree recC.refs
      let refKeysTree := buildRefKeysTreeWith rt st.modelKeys recC.refs
      let recurKeysTree := idxKeyInsert .empty 0 rKey
      let univsTree := buildIdxLevelTree (mapWUnivsRec large indLvls recC.univs)
      let shareT := buildShareTables refsTree refKeysTree recurKeysTree univsTree st.blobs recC.sharing
      let rTyp := convertRootExprWith shareT refsTree refKeysTree recurKeysTree univsTree st.blobs
        recC.binders large indLvls 0 r.typ
      match finalizeAssumedExpr trie rTyp with
      | none => none
      | some kty =>
        let majorIdx := r.params + r.motives + r.minors + r.indices
        let rulePrefix := r.params + r.motives + r.minors
        let cvR : ConstantVal .anon := ⟨rKey, recLevelParams indLvls r.lvls, kty⟩
        let trieRule := trie.overlay (.recInfo cvR majorIdx rulePrefix [])
        match buildAssumedRecRules trie trieRule shareT refsTree refKeysTree recurKeysTree
                univsTree st.blobs recC.binders rKey kty majorIdx rulePrefix large indLvls
                mInfo.singleFormer 1 mInfo.ctorKeys r.rules with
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
    (trie : FinalTrie .anon) : Option (List (ConstantInfo .anon)) :=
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
        | some _ => prepAll (Nat.succ j) nextOff trieRule rest
        | none =>
          match majorIndInfo rt hashWordsFn st recC r with
          | none => none
          | some mInfo =>
            let large := Nat.beq r.lvls (Nat.succ indLvls)
            let univsTree := buildIdxLevelTree (mapWUnivsRec large indLvls recC.univs)
            let shareT := buildShareTables refsTree refKeysTree recurKeysTree univsTree st.blobs recC.sharing
            let rTyp := convertRootExprWith shareT refsTree refKeysTree recurKeysTree univsTree st.blobs
              recC.binders large indLvls rootOff r.typ
            match finalizeAssumedExpr trie rTyp with
            | none => none
            | some kty =>
              let majorIdx := r.params + r.motives + r.minors + r.indices
              let rulePrefix := r.params + r.motives + r.minors
              let cvR : ConstantVal .anon := ⟨rKey, recLevelParams indLvls r.lvls, kty⟩
              let trieRule' := trieRule.overlay (.recInfo cvR majorIdx rulePrefix [])
              let item : PreparedAssumedRec :=
                { rKey, cvR, r, majorIdx, rulePrefix, large, rootOff,
                  ctorKeys := mInfo.ctorKeys, singleFormer := false }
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
          let univsTree := buildIdxLevelTree (mapWUnivsRec p.large indLvls recC.univs)
          let shareT := buildShareTables refsTree refKeysTree recurKeysTree univsTree st.blobs recC.sharing
          match buildAssumedRecRules tCur trieRule shareT refsTree refKeysTree recurKeysTree
                  univsTree st.blobs recC.binders p.rKey p.cvR.type p.majorIdx p.rulePrefix
                  p.large indLvls p.singleFormer (Nat.succ p.rootOff) p.ctorKeys p.r.rules with
          | none => none
          | some kRules =>
            let ci : ConstantInfo .anon := .recInfo p.cvR p.majorIdx p.rulePrefix kRules
            finishAll (tCur.overlay ci) (ci :: revAcc) rest
      finishAll trie [] preps

def convertAssumedCtors (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (indIdx : Nat) (trieTmp : FinalTrie .anon)
    (shareT : ShareTables) (refsTree : IdxDigestTree)
    (refKeysTree recurKeysTree : IdxKeyTree) (univsTree : IdxLevelTree)
    (blobs : BlobTrie) (blocks : List WBinderBlock) (rootOff : Nat) :
    List WCtor → Option (List (ConstantVal .anon × Nat × Nat))
  | [] => some []
  | ct :: rest =>
    let cAddr := mutCtorProjAddr hashWordsFn blockAddr indIdx ct.cidx
    let cKey := keyOfAddr rt cAddr
    let rTy := convertRootExprWith shareT refsTree refKeysTree recurKeysTree univsTree blobs
      blocks false 0 rootOff ct.typ
    match finalizeAssumedExpr trieTmp rTy with
    | none => none
    | some kty =>
      match convertAssumedCtors rt hashWordsFn blockAddr indIdx trieTmp shareT refsTree refKeysTree
              recurKeysTree univsTree blobs blocks (Nat.succ rootOff) rest with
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
    (trie : FinalTrie .anon) : Option (List (ConstantInfo .anon)) :=
  match findFirstIndc 0 ms with
  | none => none
  | some (firstPos, firstInd) =>
    let firstKey := keyOfAddr rt (mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd))
    match basisKindOfKey? firstKey with
    | some bKind => some bKind.declsA
    | none =>
      let nInds := mutsIndcCount ms
      let refsTree := buildIdxDigestTree c.refs
      let refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
      let recurKeysTree := buildIndcRecurKeysTree rt hashWordsFn blockAddr 0 .empty ms
      let univsTree := buildIdxLevelTree (mapWUnivs c.univs)
      let shareT : ShareTables := match c.sharing with
        | [] => { exprTree := .empty, rawTree := .empty, hasBinderTree := .empty }
        | _ :: _ =>
          let rawTree := buildRawWExprTree c.sharing
          let usedS := collectWIndMutsOnlyShareIdxs rawTree .empty ms
          buildShareTablesFiltered usedS refsTree refKeysTree recurKeysTree univsTree st.blobs c.sharing
      let rec prepInds (idx rootOff : Nat) (trieTmp : FinalTrie .anon) :
          List WMutConst → Option (FinalTrie .anon × List PreparedAssumedInd)
        | [] => some (trieTmp, [])
        | m :: rest =>
          let nextOff := Nat.add rootOff (mutConstRootCount m)
          match m with
          | .indc ind =>
            let iAddr := mutMemberProjAddr hashWordsFn blockAddr idx (.indc ind)
            let iKey := keyOfAddr rt iAddr
            let rTy := convertRootExprWith shareT refsTree refKeysTree recurKeysTree univsTree
              st.blobs c.binders false 0 rootOff ind.typ
            match finalizeAssumedExpr trie rTy with
            | none => none
            | some kty =>
              let cvT : ConstantVal .anon := ⟨iKey, levelParamsRange ind.lvls, kty⟩
              let trieTmp' := trieTmp.overlay (.indInfo cvT {})
              let item : PreparedAssumedInd :=
                { idx, ind, iKey, cvT, ctorsRootOff := Nat.succ rootOff }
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
            match convertAssumedCtors rt hashWordsFn blockAddr p.idx trieTmp shareT refsTree
                    refKeysTree recurKeysTree univsTree st.blobs c.binders p.ctorsRootOff p.ind.ctors with
            | none => none
            | some ctorList =>
              let resSort := match piResultSortAssumed tCur p.cvT.type (Nat.add p.ind.params p.ind.indices) with
                | some u => u
                | none => .zero
              let isProp := levelIsZeroFO resSort
              let caps : IndCaps .anon :=
                match ctorList with
                | [] => { sortZ := Level.zeronessOf resSort }
                | (cvC, _, nF) :: moreCs =>
                  match moreCs with
                  | _ :: _ => { sortZ := Level.zeronessOf resSort }
                  | [] =>
                    let isRec := ctorFieldMentionsConst p.iKey p.ind.params nF cvC.type
                    { eta := Nat.beq nInds 1 && Nat.beq p.ind.indices 0 && !isProp && !isRec
                      etaCtor := some cvC.name
                      etaParams := p.ind.params
                      etaFields := nF
                      unitlike := Nat.beq nInds 1 && Nat.beq p.ind.indices 0 && Nat.beq nF 0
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
                | (cvC, _, nF) :: moreCs =>
                  match moreCs with
                  | _ :: _ => some (t2, r2)
                  | [] =>
                    match Nat.beq p.ind.indices 0 with
                    | false => some (t2, r2)
                    | true =>
                      match structProjBodiesFO p.iKey p.ind.params nF cvC.type with
                      | none => some (t2, r2)
                      | some bodies =>
                        let guardsOpt : Option (List Ix.Kernel.Level) :=
                          match Nat.beq resSort.evalOne 0 with
                          | false => some (listReplicateLevel nF .zero)
                          | true =>
                            match inferStructFieldSortsAssumed t2 cvC.type p.ind.params nF with
                            | some sorts => some (structProjGuardsFO cvC.type p.ind.params nF sorts)
                            | none => none
                        match guardsOpt with
                        | none => none
                        | some guards =>
                          let tbl : ProjTable .anon :=
                            ⟨p.iKey, p.cvT.levelParams, p.ind.params, cvC.name, nF,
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
    (trie : FinalTrie .anon) : Option (List (ConstantInfo .anon)) :=
  match constTrieLookup st.consts blockAddr with
  | none => none
  | some blkLC =>
    match blkLC.c.info with
    | .muts ms =>
      match mutsHasIndc ms with
      | false => some []
      | true =>
        let rKey := keyOfAddrWith rt st.modelKeys addr
        match indexedFind? trie 0 rKey with
        | some _ => some []
        | none =>
          match nthMutConst? idx ms with
          | some (.recr r) =>
            match findFirstIndc 0 ms with
            | none => none
            | some (firstPos, firstInd) =>
              let nInds := mutsIndcCount ms
              let majorPair : Option (Nat × WInd) :=
                match Nat.beq nInds 1 with
                | true => some (firstPos, firstInd)
                | false =>
                  match wRecMajorRecurIdx? blkLC.c r with
                  | none => some (firstPos, firstInd)
                  | some mPos =>
                    match nthMutIndc? mPos ms with
                    | some mInd => some (mPos, mInd)
                    | none => none
              match majorPair with
              | none => none
              | some (mPos, mInd) =>
                let indLvls := mInd.lvls
                let large := Nat.beq r.lvls (Nat.succ indLvls)
                let refsTree := buildIdxDigestTree blkLC.c.refs
                let refKeysTree := buildRefKeysTreeWith rt st.modelKeys blkLC.c.refs
                let recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn blockAddr 0 ms)
                let rUnivsTree := buildIdxLevelTree (mapWUnivsRec large indLvls blkLC.c.univs)
                let rShareT : ShareTables := match blkLC.c.sharing with
                  | [] => { exprTree := .empty, rawTree := .empty, hasBinderTree := .empty }
                  | _ :: _ =>
                    let rawTree := buildRawWExprTree blkLC.c.sharing
                    let usedS := collectWRecShareIdxs rawTree .empty r
                    buildShareTablesFiltered usedS refsTree refKeysTree recurKeysTree rUnivsTree
                      st.blobs blkLC.c.sharing
                let rootOff := mutMemberRootOff idx ms
                let rTyp := convertRootExprWith rShareT refsTree refKeysTree recurKeysTree rUnivsTree
                  st.blobs blkLC.c.binders large indLvls rootOff r.typ
                match finalizeAssumedExpr trie rTyp with
                | none => none
                | some kty =>
                  let majorIdx := r.params + r.motives + r.minors + r.indices
                  let rulePrefix := r.params + r.motives + r.minors
                  let cvR : ConstantVal .anon := ⟨rKey, recLevelParams indLvls r.lvls, kty⟩
                  let trieRule := trie.overlay (.recInfo cvR majorIdx rulePrefix [])
                  let cKeys := wCtorKeys rt hashWordsFn blockAddr mPos mInd.ctors
                  match buildAssumedRecRules trie trieRule rShareT refsTree refKeysTree recurKeysTree
                          rUnivsTree st.blobs blkLC.c.binders rKey kty majorIdx rulePrefix large indLvls
                          (Nat.beq nInds 1) (Nat.succ rootOff) cKeys r.rules with
                  | none => none
                  | some kRules => some [.recInfo cvR majorIdx rulePrefix kRules]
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
    (trie : FinalTrie .anon) : Option (List (ConstantInfo .anon)) :=
  let selfKey := keyOfAddrWith rt st.modelKeys addr
  match indexedFind? trie 0 selfKey with
  | some _ => some []
  | none =>
    match constTrieLookup st.consts blockAddr with
    | none => none
    | some blkLC =>
      match blkLC.c.info with
      | .muts ms =>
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
            let refsTree := buildIdxDigestTree blkLC.c.refs
            let refKeysTree := buildRefKeysTreeWith rt st.modelKeys blkLC.c.refs
            let univsTree := buildIdxLevelTree (mapWUnivs blkLC.c.univs)
            let shareT : ShareTables := match blkLC.c.sharing with
              | [] => { exprTree := .empty, rawTree := .empty, hasBinderTree := .empty }
              | _ :: _ =>
                buildShareTablesFiltered sr.visitedShare refsTree refKeysTree recurKeysTree
                  univsTree st.blobs blkLC.c.sharing
            let rootOff := mutMemberRootOff idx ms
            let rTyp := convertRootExpr shareT refsTree refKeysTree recurKeysTree univsTree
              st.blobs blkLC.c.binders rootOff d.typ
            match finalizeAssumedExpr trie rTyp with
            | none => none
            | some tyA =>
              let cv : ConstantVal .anon := ⟨selfKey, levelParamsRange d.lvls, tyA⟩
              match d.kind with
              | .thm => some [.thmInfo cv (.sort .zero)]
              | .opaq => some [.axiomInfo cv]
              | .defn =>
                let rVal := convertRootExpr shareT refsTree refKeysTree recurKeysTree univsTree
                  st.blobs blkLC.c.binders (Nat.succ rootOff) d.value
                match finalizeAssumedExpr trie rVal with
                | none => none
                | some valA => some [.defnInfo cv valA (hintOfTag lc.hintTag)]
        | some (.indc _) | some (.recr _) | none => none
      | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => none

def buildAssumedMutsDefnCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst)
    (trie : FinalTrie .anon) : Option (List (ConstantInfo .anon)) :=
  let refsTree := buildIdxDigestTree c.refs
  let refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
  let recurKeysTree := buildIdxKeyTree (mutRecurKeys rt hashWordsFn blockAddr 0 ms)
  let univsTree := buildIdxLevelTree (mapWUnivs c.univs)
  let shareT := buildShareTables refsTree refKeysTree recurKeysTree univsTree st.blobs c.sharing
  let rec go (idx rootOff : Nat) (tCur : FinalTrie .anon) (revAcc : List (ConstantInfo .anon)) :
      List WMutConst → Option (List (ConstantInfo .anon))
    | [] => some (listReverseConstInfo revAcc)
    | .defn d :: rest =>
      let mAddr := mutMemberProjAddr hashWordsFn blockAddr idx (.defn d)
      let mKey := keyOfAddrWith rt st.modelKeys mAddr
      let nextOff := Nat.add rootOff 2
      match indexedFind? tCur 0 mKey with
      | some _ => go (Nat.succ idx) nextOff tCur revAcc rest
      | none =>
        let rTyp := convertRootExpr shareT refsTree refKeysTree recurKeysTree univsTree st.blobs
          c.binders rootOff d.typ
        match finalizeAssumedExpr tCur rTyp with
        | none => none
        | some tyA =>
          let cv : ConstantVal .anon := ⟨mKey, levelParamsRange d.lvls, tyA⟩
          match d.kind with
          | .thm =>
            let ci : ConstantInfo .anon := .thmInfo cv (.sort .zero)
            go (Nat.succ idx) nextOff (tCur.overlay ci) (ci :: revAcc) rest
          | .opaq =>
            let ci : ConstantInfo .anon := .axiomInfo cv
            go (Nat.succ idx) nextOff (tCur.overlay ci) (ci :: revAcc) rest
          | .defn =>
            let hint := match constTrieLookup st.consts mAddr with
              | some lc => hintOfTag lc.hintTag
              | none => .regular 1
            let rVal := convertRootExpr shareT refsTree refKeysTree recurKeysTree univsTree st.blobs
              c.binders (Nat.succ rootOff) d.value
            match finalizeAssumedExpr tCur rVal with
            | none => none
            | some valA =>
              let ci : ConstantInfo .anon := .defnInfo cv valA hint
              go (Nat.succ idx) nextOff (tCur.overlay ci) (ci :: revAcc) rest
    | _ :: _ => none
  go 0 0 trie [] ms

def isAssumedOrOrphanRec (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (addr : DigestWords) : Bool :=
  match addrSetContains st.assumedSet addr with
  | true => true
  | false =>
    match constTrieLookup st.consts addr with
    | none => false
    | some lc =>
      match lc.c.info with
      | .recr r =>
        match majorIndInfo rt hashWordsFn st lc.c r with
        | some mInfo => addrSetContains st.assumedSet mInfo.blockAddr
        | none => false
      | .rPrj _ b => addrSetContains st.assumedSet b
      | .muts rms =>
        match mutsAllRecr rms with
        | false => false
        | true =>
          match findFirstMutsRecInfo rt hashWordsFn st lc.c rms with
          | some mInfo => addrSetContains st.assumedSet mInfo.blockAddr
          | none => false
      | .defn _ | .axio _ | .quot _ | .cPrj .. | .iPrj .. | .dPrj .. => false

def stepAssumedAt (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (emitted : AddrNatTrie) (addr : DigestWords) (trie : FinalTrie .anon) :
    Option (AddrNatTrie × List (ConstantInfo .anon)) :=
  match constTrieLookup st.consts addr with
  | none => none
  | some lc =>
    match lc.c.info with
    | .defn _ | .axio _ | .quot _ =>
      match buildAssumedSingletonCisCircuit rt st addr lc trie with
      | none => none
      | some cis => some (emitted, cis)
    | .recr r =>
      match buildAssumedStandaloneRecCis rt hashWordsFn st addr lc.c r trie with
      | none => none
      | some cis => some (emitted, cis)
    | .rPrj idx blockAddr =>
      match buildAssumedInlineRecCis rt hashWordsFn st addr idx blockAddr trie with
      | none => none
      | some cis => some (emitted, cis)
    | .dPrj idx blockAddr =>
      match buildAssumedOneMutsDefnCis rt hashWordsFn st addr lc idx blockAddr trie with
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
          match buildAssumedMutsIndCis rt hashWordsFn st addr lc.c ms trie with
          | none => none
          | some cis => some (emitted', cis)
        | false =>
          match mutsAllRecr ms with
          | true =>
            match buildAssumedMutsRecsCis rt hashWordsFn st addr lc.c ms trie with
            | none => none
            | some cis => some (emitted', cis)
          | false =>
            match buildAssumedMutsDefnCis rt hashWordsFn st addr lc.c ms trie with
            | none => none
            | some cis => some (emitted', cis)

def buildOwnedDeclsAt (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (emitted : AddrNatTrie) (addr : DigestWords) :
    Option (AddrNatTrie × List (Declaration .anon) × Bool) :=
  match constTrieLookup st.consts addr with
  | none => none
  | some lc =>
    match lc.c.info with
    | .defn _ | .axio _ | .quot _ =>
      match wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs with
      | some (d, pre) => some (emitted, [d], pre)
      | none => none
    | .recr _ | .cPrj _ _ _ | .rPrj _ _ | .iPrj _ _ | .dPrj _ _ => some (emitted, [], true)
    | .muts ms =>
      match addrSetContains emitted addr with
      | true => some (emitted, [], true)
      | false =>
        let emitted' := addrSetInsert emitted addr
        match mutsHasIndc ms with
        | true =>
          match convertMutsIndBlock rt hashWordsFn st addr lc.c ms with
          | some d => some (emitted', [d], false)
          | none => none
        | false =>
          match mutsAllRecr ms with
          | true => some (emitted', [], true)
          | false =>
            match convertMutsDefnBlock rt hashWordsFn st addr lc.c ms with
            | some (ds, pre) => some (emitted', ds, pre)
            | none => none

def planInterleavedLoop (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (evPreOk : Bool) :
    AddrNatTrie → PlanAcc → List InterleavedStep → List DigestWords →
    Option (List (ConstantInfo .anon) × List InterleavedStep)
  | _, acc, revSteps, [] =>
    some (listReverseConstInfo acc.revPlanned, listReverseInterleavedStep revSteps)
  | emitted, acc, revSteps, addr :: rest =>
    match isAssumedOrOrphanRec rt hashWordsFn st addr with
    | true =>
      match stepAssumedAt rt hashWordsFn st emitted addr acc.trie with
      | none => none
      | some (emitted', cis) =>
        let acc' := planPushCisIdemp acc cis
        let revSteps' := match cis with
          | [] => revSteps
          | _ :: _ => .assumed cis :: revSteps
        planInterleavedLoop rt hashWordsFn st evPreOk emitted' acc' revSteps' rest
    | false =>
      match buildOwnedDeclsAt rt hashWordsFn st emitted addr with
      | none => none
      | some (emitted', ds, preOk) =>
        let effPre := effPreForDecls preOk evPreOk ds
        match planDeclsFinalLoop effPre acc ds with
        | none => none
        | some acc' =>
          let revSteps' := match ds with
            | [] => revSteps
            | _ :: _ => .owned ds effPre :: revSteps
          planInterleavedLoop rt hashWordsFn st evPreOk emitted' acc' revSteps' rest

/-- Host-parameterized twin of `runInterleavedCircuit` (for `PureStore` / `Fixtures.lean`). -/
def runInterleaved (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) : Option (FinalEnv .anon × Env .anon) :=
  let evRes := resolveEvEntries rt hashWordsFn st rt.evidence
  match planInterleavedLoop rt hashWordsFn st evRes.2 .empty
          { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] st.order with
  | none => none
  | some (planned, steps) =>
    let final := mkFinalTrie planned
    let ctx0 := mkFinalEnvWithPrim (primEnableForPlan final steps) final 0
    match execInterleavedFinalLoop evRes.1 (ctx0, 0, Env.empty) steps with
    | none => none
    | some (ctx', limit', env') =>
      match Nat.beq limit' planned.length with
      | true => some (ctx', env')
      | false => none

/-! ## Section 4: Pure Radix-Indexed Transitive Collector (Circuit & PureStore Twin) -/

/-- Load literal blobs referenced by `blobAddrs` in the circuit via fused
`Wire.ioReadAuthChannel` (stream-hashed, zero `_D_to_stream` copy, `O(1)` `BlobTrie`). -/
def loadBlobsCircuit : List DigestWords → BlobTrie → Option BlobTrie
  | [], acc => some acc
  | a :: rest, acc =>
    match blobTrieLookup acc a with
    | some _ => loadBlobsCircuit rest acc
    | none =>
      let bs := ioReadAuthChannel 4 a
      loadBlobsCircuit rest (blobTrieInsert acc a bs)

/-- Channel-3 reducibility hint tag for a `WConstInfo` (explicit 9-arm match,
zero wildcard `match_1` continuation, zero `BEq`). -/
def constHintTagCircuit (addr : DigestWords) : WConstInfo → Nat
  | .defn d =>
    match d.kind with
    | .defn => ioReadTagWords 3 addr
    | .opaq => 0
    | .thm => 0
  | .recr _ => 0
  | .axio _ => 0
  | .quot _ => 0
  | .cPrj _ _ _ => 0
  | .rPrj _ _ => 0
  | .iPrj _ _ => 0
  | .dPrj _ _ => 0
  | .muts _ => 0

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

/-- Explicit iterative post-order DFS worklist item (flat 8-word `DigestWords`). -/
inductive WorkItem where
  | enter (addr : DigestWords) (enforceOwned : Bool)
  | checkModel (addr : DigestWords)
  | exit (addr : DigestWords) (isAssumed : Bool)
  deriving BEq, DecidableEq

def mkWorkItems (enforceOwned : Bool) : List DigestWords → List WorkItem
  | [] => []
  | a :: rest => .enter a enforceOwned :: mkWorkItems enforceOwned rest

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

/-- True iff `addr` is a role-table `.proof` evidence constant (whose proof body must be kept). -/
def isEvProofAddr (rt : WRoleTable) (addr : DigestWords) : Bool :=
  evEntriesContainAddr addr rt.evidence

/-- Untrusted Channel 8 lazy-assumed skip query: returns `true` iff `isAssumed0` and the prover
activated Channel 8 (`useAsmSkipHint = true`) and marked `addr` skippable (`tag == 1`).
Zero TCB: skipping any constant needed by `FinalCheck` fails closed (`none` → `0`). -/
def shouldSkipAssumedCircuit (useAsmSkipHint isAssumed0 : Bool) (addr : DigestWords) : Bool :=
  match isAssumed0 with
  | false => false
  | true =>
    match useAsmSkipHint with
    | false => false
    | true => Nat.beq (ioReadTagWords 8 addr) 1

/-- Authenticate and load one constant record into `st.consts`/`st.blobs` via fused
`Wire.ioReadAuthChannel` without emitting it into `st.order`, returning its constant + literal deps. -/
def loadOneEvConstCircuit (rt : WRoleTable) (addr : DigestWords) (st : LoadedEnv) : EvProofLoad :=
  let loadedOpt : Option (ParsedWConst × Bool) :=
    match constTrieLookup st.consts addr with
    | some existing =>
      some ({ c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact }, true)
    | none =>
      let cBytes := ioReadAuthChannel 2 addr
      match parseWConstantWithRefs cBytes with
      | none => none
      | some pc => some (pc, false)
  match loadedOpt with
  | none => { ok := false, st := st, childDeps := [] }
  | some (pc, alreadyCached) =>
    let c := pc.c
    match wConstIsUnsafe c with
    | true => { ok := false, st := st, childDeps := [] }
    | false =>
      let refInfo := match pc.refsExact with
        | true => pc.usedRefs
        | false => usedRefIdxsOfWConst c
      let refsTree := buildIdxDigestTree c.refs
      match resolveRefAddrsTree refsTree refInfo.constRefs with
      | none => { ok := false, st := st, childDeps := [] }
      | some cDeps =>
        match resolveRefAddrsTree refsTree refInfo.blobRefs with
        | none => { ok := false, st := st, childDeps := [] }
        | some bDeps =>
          match loadBlobsCircuit bDeps st.blobs with
          | none => { ok := false, st := st, childDeps := [] }
          | some blobs' =>
            let st1 : LoadedEnv :=
              match alreadyCached with
              | true => { st with blobs := blobs' }
              | false =>
                let hintTag := constHintTagCircuit addr c.info
                recordLoadedConst
                  { addr, c, hintTag, usedRefs := refInfo, refsExact := true }
                  { st with blobs := blobs' }
            let litDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
            let baseDeps := listAppendDigestWords cDeps litDeps
            match c.info with
            | .dPrj _ blk =>
              let blkOpt : Option (ParsedWConst × Bool) :=
                match constTrieLookup st1.consts blk with
                | some existing =>
                  some ({ c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact }, true)
                | none =>
                  let blkBytes := ioReadAuthChannel 2 blk
                  match parseWConstantWithRefs blkBytes with
                  | none => none
                  | some bpc => some (bpc, false)
              match blkOpt with
              | none => { ok := false, st := st1, childDeps := [] }
              | some (bpc, blkCached) =>
                let bc := bpc.c
                match wConstIsUnsafe bc with
                | true => { ok := false, st := st1, childDeps := [] }
                | false =>
                  let bRefInfo := match bpc.refsExact with
                    | true => bpc.usedRefs
                    | false => usedRefIdxsOfWConst bc
                  let bRefsTree := buildIdxDigestTree bc.refs
                  match resolveRefAddrsTree bRefsTree bRefInfo.constRefs with
                  | none => { ok := false, st := st1, childDeps := [] }
                  | some bcDeps =>
                    match resolveRefAddrsTree bRefsTree bRefInfo.blobRefs with
                    | none => { ok := false, st := st1, childDeps := [] }
                    | some bbDeps =>
                      match loadBlobsCircuit bbDeps st1.blobs with
                      | none => { ok := false, st := st1, childDeps := [] }
                      | some blobs2 =>
                        let st2 : LoadedEnv :=
                          match blkCached with
                          | true => { st1 with blobs := blobs2 }
                          | false =>
                            recordLoadedConst
                              { addr := blk, c := bc, hintTag := 0, usedRefs := bRefInfo, refsExact := true }
                              { st1 with blobs := blobs2 }
                        let bLitDeps := implicitDepsForConst rt blk bRefInfo.hasNatLit bRefInfo.hasStrLit
                        { ok := true, st := st2,
                          childDeps := listAppendDigestWords baseDeps (listAppendDigestWords bcDeps bLitDeps) }
            | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .muts _ =>
              { ok := true, st := st1, childDeps := baseDeps }

/-- Load all `.proof` evidence constants for a well-founded `Nat` op in the circuit. -/
def loadEvProofsCircuit (rt : WRoleTable) : List DigestWords → LoadedEnv → EvProofLoad
  | [], st => { ok := true, st := st, childDeps := [] }
  | pAddr :: rest, st =>
    let r1 := loadOneEvConstCircuit rt pAddr st
    match r1.ok with
    | false => { ok := false, st := st, childDeps := [] }
    | true =>
      let r2 := loadEvProofsCircuit rt rest r1.st
      match r2.ok with
      | false => { ok := false, st := st, childDeps := [] }
      | true => { ok := true, st := r2.st, childDeps := listAppendDigestWords r1.childDeps r2.childDeps }

/-- Check whether inductive `muts` block `blockAddr` takes the modeled route; if so,
read untrusted channel-7 advice, authenticate its `recBlock`, install `auxKey ... .model`/`.iota`
key overrides into `st.modelKeys`, record `blockAddr ↦ recBlock` in `st.modelRecBlocks`, and
return worklist items to collect `recBlock`'s deps and all advice records before `.exit blockAddr`. -/
def loadModelAdviceCircuit (rt : WRoleTable) (blockAddr : DigestWords) (st : LoadedEnv) :
    ModelAdviceStep :=
  let fail : ModelAdviceStep := { ok := false, st := st, nextWork := [] }
  match constTrieLookup st.consts blockAddr with
  | none => fail
  | some lc =>
    match lc.c.info with
    | .muts ms =>
      match blockIsModeledCircuit st blockAddr lc.c ms with
      | false => { ok := true, st := st, nextWork := [] }
      | true =>
        let payloadBytes := ioReadChannelWords 7 blockAddr
        match payloadBytes with
        | .nil => fail
        | .cons _ _ =>
          let pHead := parseModelPayloadHead payloadBytes
          match pHead.ok with
          | false => fail
          | true =>
            let recBlock := pHead.recBlock
            let recLoad : Option (WConstant × LoadedEnv × List DigestWords) :=
              match constTrieLookup st.consts recBlock with
              | some existing =>
                let rRefInfo := match existing.refsExact with
                  | true => existing.usedRefs
                  | false => usedRefIdxsOfWConst existing.c
                let rRefsTree := buildIdxDigestTree existing.c.refs
                match resolveRefAddrsTree rRefsTree rRefInfo.constRefs with
                | none => none
                | some rcDeps =>
                  let rImpl := implicitDepsForConst rt recBlock rRefInfo.hasNatLit rRefInfo.hasStrLit
                  some (existing.c, st, listAppendDigestWords rcDeps rImpl)
              | none =>
                let recBytes := ioReadAuthChannel 2 recBlock
                match parseWConstantWithRefs recBytes with
                | none => none
                | some recPC =>
                  let recC := recPC.c
                  match wConstIsUnsafe recC with
                  | true => none
                  | false =>
                    let rRefInfo := recPC.usedRefs
                    let rRefsTree := buildIdxDigestTree recC.refs
                    match resolveRefAddrsTree rRefsTree rRefInfo.constRefs with
                    | none => none
                    | some rcDeps =>
                      match resolveRefAddrsTree rRefsTree rRefInfo.blobRefs with
                      | none => none
                      | some rbDeps =>
                        match loadBlobsCircuit rbDeps st.blobs with
                        | none => none
                        | some blobs' =>
                          let recLC : LoadedConst :=
                            { addr := recBlock, c := recC, hintTag := 0,
                              usedRefs := rRefInfo, refsExact := true }
                          let st1 := recordLoadedConst recLC { st with blobs := blobs' }
                          let rImpl := implicitDepsForConst rt recBlock rRefInfo.hasNatLit rRefInfo.hasStrLit
                          some (recC, st1, listAppendDigestWords rcDeps rImpl)
            match recLoad with
            | none => fail
            | some (recC, st1, recDeps) =>
              match findFirstIndc 0 ms with
              | none => fail
              | some (_, firstInd) =>
                let indLvls := firstInd.lvls
                match collectRecBlockMetaCircuit rt recBlock indLvls recC with
                | none => fail
                | some recMetas =>
                  let (typeKeys, ctorKeys) := collectBlockTypeAndCtorKeysCircuit rt blockAddr 0 ms
                  let pTail := parseModelPayloadTail typeKeys.length ctorKeys.length
                    recMetas.length (sumModelRecRules recMetas) pHead.tail
                  match pTail.ok with
                  | false => fail
                  | true =>
                    match insertSimpleModels st1.modelKeys typeKeys pTail.typeModels with
                    | none => fail
                    | some mk1 =>
                      match insertSimpleModels mk1 ctorKeys pTail.ctorModels with
                      | none => fail
                      | some mk2 =>
                        match insertRecAndIotaModels mk2 indLvls recMetas pTail.recModels pTail.iotas with
                        | none => fail
                        | some mk3 =>
                          match insertProjModelsIfPresent mk3 typeKeys ms pTail.tail with
                          | none => fail
                          | some mk4 =>
                            let st2 : LoadedEnv :=
                              { st1 with
                                adviceSet := addrSetInsertList st1.adviceSet pHead.advice
                                modelKeys := mk4
                                modelRecBlocks := addrDigestInsert st1.modelRecBlocks blockAddr recBlock }
                            let nextW := listAppendWorkItem (mkWorkItems false recDeps)
                              (mkWorkItems false pHead.advice)
                            { ok := true, st := st2, nextWork := nextW }
    | _ => { ok := true, st := st, nextWork := [] }

/-- Monomorphic result of loading/expanding one DFS node in `collectCircuitFuel`. -/
structure CollectNodeStep where
  ok : Bool
  st : LoadedEnv
  nextTodo : List WorkItem

/-- Cold helper for `Check` / `Eval` with `optAsm = some`: marks every constant reachable
from the claim seed(s) without crossing `asmSet` into `ownedSet`, caching loaded constants
in `st.consts` so the subsequent unified `collectCircuitFuel` reuses them with zero extra
IO, BLAKE3, or parsing. Guarantees order-independent owned classification even when a
seed and an assumed constant share a non-assumed dependency. -/
def collectOwnedSetCircuitFuel (rt : WRoleTable) (asmSet : AddrNatTrie) :
    Nat → List DigestWords → AddrNatTrie → LoadedEnv → Option (AddrNatTrie × LoadedEnv)
  | 0, _, _, _ => none
  | _, [], ownedSet, st => some (ownedSet, st)
  | fuel + 1, addr :: todo, ownedSet, st =>
    match addrSetContains asmSet addr || addrSetContains ownedSet addr with
    | true => collectOwnedSetCircuitFuel rt asmSet fuel todo ownedSet st
    | false =>
      let loadedOpt : Option (ParsedWConst × Bool) :=
        match constTrieLookup st.consts addr with
        | some existing =>
          some ({ c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact }, true)
        | none =>
          let cBytes := ioReadAuthChannel 2 addr
          match parseWConstantWithRefs cBytes with
          | none => none
          | some pc => some (pc, false)
      match loadedOpt with
      | none => none
      | some (pc, alreadyCached) =>
        let c := pc.c
        match wConstIsUnsafe c with
        | true => none
        | false =>
          let refInfo := match pc.refsExact with
            | true => pc.usedRefs
            | false => usedRefIdxsOfWConst c
          let refsTree := buildIdxDigestTree c.refs
          match resolveRefAddrsTree refsTree refInfo.constRefs with
          | none => none
          | some cDeps =>
            let st1 : LoadedEnv :=
              match alreadyCached with
              | true => st
              | false =>
                let hintTag := constHintTagCircuit addr c.info
                recordLoadedConst { addr, c, hintTag, usedRefs := refInfo, refsExact := true } st
            let ownerDeps := constOwnerDeps c.info
            let implDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
            let nextTodo := listAppendDigestWords ownerDeps
              (listAppendDigestWords cDeps (listAppendDigestWords implDeps todo))
            collectOwnedSetCircuitFuel rt asmSet fuel nextTodo (addrSetInsert ownedSet addr) st1

/-- Load `blockAddr` from channel 2 into `st.consts` cache if not already present (zero
duplicate IO when cached; does NOT push `blockAddr` to `st.order`). -/
def loadBlockCachedCircuit (st : LoadedEnv) (blockAddr : DigestWords) :
    Option (WConstant × LoadedEnv) :=
  match constTrieLookup st.consts blockAddr with
  | some existing => some (existing.c, st)
  | none =>
    let blkBytes := ioReadAuthChannel 2 blockAddr
    match parseWConstantWithRefs blkBytes with
    | none => none
    | some pc =>
      some (pc.c,
        recordLoadedConst
          { addr := blockAddr, c := pc.c, hintTag := 0, usedRefs := pc.usedRefs, refsExact := pc.refsExact } st)

/-- Resolve `.recur j` (`j ≠ selfIdx`) indices inside a `.muts` block to sibling projection
addresses (for lazy single-member assumed `.dPrj` collection). -/
def resolveRecurSiblingAddrsCircuit (blockAddr : DigestWords) (selfIdx : Nat)
    (ms : List WMutConst) : List Nat → Option (List DigestWords)
  | [] => some []
  | j :: rest =>
    match Nat.beq j selfIdx with
    | true => resolveRecurSiblingAddrsCircuit blockAddr selfIdx ms rest
    | false =>
      match nthMutConst? j ms with
      | none => none
      | some m =>
        match resolveRecurSiblingAddrsCircuit blockAddr selfIdx ms rest with
        | none => none
        | some tail => some (mutMemberProjAddrCircuit blockAddr j m :: tail)

/-- Finish expanding an assumed node given resolved `refInfo`, target `refs` table,
and optional extra prefix deps (`ownerDeps`). -/
def finishAssumedRefsCircuit (rt : WRoleTable) (addr : DigestWords) (c : WConstant)
    (alreadyCached : Bool) (refInfo : WConstRefs) (refs : List DigestWords)
    (ownerDeps : List DigestWords) (st : LoadedEnv) (todo : List WorkItem) : CollectNodeStep :=
  let fail : CollectNodeStep := { ok := false, st := st, nextTodo := todo }
  let refsTree := buildIdxDigestTree refs
  match resolveRefAddrsTree refsTree refInfo.constRefs with
  | none => fail
  | some cDeps =>
    match resolveRefAddrsTree refsTree refInfo.blobRefs with
    | none => fail
    | some bDeps =>
      match loadBlobsCircuit bDeps st.blobs with
      | none => fail
      | some blobs' =>
        let st1 : LoadedEnv :=
          match alreadyCached with
          | true => { st with blobs := blobs' }
          | false =>
            let hintTag := constHintTagCircuit addr c.info
            recordLoadedConst { addr, c, hintTag } { st with blobs := blobs' }
        let implDeps := implicitDepsForAssumedConst rt addr refInfo.hasNatLit refInfo.hasStrLit
        let nextTodo :=
          listAppendWorkItem (mkWorkItems false ownerDeps)
            (listAppendWorkItem (mkWorkItems false cDeps)
              (listAppendWorkItem (mkWorkItems false implDeps)
                (.exit addr true :: todo)))
        { ok := true, st := st1, nextTodo := nextTodo }

def cacheAssumedSelf (alreadyCached : Bool) (addr : DigestWords) (c : WConstant)
    (s : LoadedEnv) : LoadedEnv :=
  match alreadyCached with
  | true => s
  | false => recordLoadedConst { addr, c, hintTag := 0 } s

/-- Expand one **assumed / behind-frontier** DFS node in the circuit:
- skips pinned basis block `cDeps`/`bDeps` (`Nat`/`Eq`/`PUnit`/`Empty`/`False`/`Quot`),
- skips inline `.recr` members on assumed inductive `.muts` blocks until `.rPrj` is referenced,
- loads single-member assumed `.dPrj idx blockAddr` lazily without pulling unreferenced siblings,
- skips channel-7 `checkModel`, `loadEvProofsCircuit`, and `.thm`/`.opaq` values. -/
def collectAssumedNodeCircuit (rt : WRoleTable) (ownedSet : AddrNatTrie)
    (addr : DigestWords) (pc : ParsedWConst) (alreadyCached : Bool)
    (st : LoadedEnv) (todo : List WorkItem) : CollectNodeStep :=
  let c := pc.c
  let fail : CollectNodeStep := { ok := false, st := st, nextTodo := todo }
  match c.info with
  | .quot _ =>
    let eqDeps := lookupRoleListAddrs rt [.eq]
    { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
      nextTodo := listAppendWorkItem (mkWorkItems false eqDeps) (.exit addr true :: todo) }
  | .axio _ =>
    match isQuotSoundKey (keyOfAddr rt addr) with
    | true =>
      let eqDeps := lookupRoleListAddrs rt [.eq]
      { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
        nextTodo := listAppendWorkItem (mkWorkItems false eqDeps) (.exit addr true :: todo) }
    | false =>
      let refInfo := match pc.refsExact with
        | true => pc.usedRefs
        | false => usedRefIdxsOfAssumedWConst c
      finishAssumedRefsCircuit rt addr c alreadyCached refInfo c.refs [] st todo
  | .iPrj _ blockAddr =>
    { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
      nextTodo := .enter blockAddr false :: .exit addr true :: todo }
  | .cPrj _ _ blockAddr =>
    { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
      nextTodo := .enter blockAddr false :: .exit addr true :: todo }
  | .rPrj idx blockAddr =>
    match basisKindOfRoleAddr? rt addr with
    | some _ =>
      { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
        nextTodo := .enter blockAddr false :: .exit addr true :: todo }
    | none =>
      match loadBlockCachedCircuit st blockAddr with
      | none => fail
      | some (blkC, st0) =>
        match blkC.info with
        | .muts ms =>
          match mutsHasIndc ms with
          | false =>
            { ok := true, st := cacheAssumedSelf alreadyCached addr c st0,
              nextTodo := .enter blockAddr false :: .exit addr true :: todo }
          | true =>
            match nthMutConst? idx ms with
            | some (.recr r) =>
              let rawTree := buildRawWExprTree blkC.sharing
              let fs0 : FollowShareRefs := { refs := emptyWConstRefs, visitedShare := .empty }
              let refInfo := (collectWRecFollowShare rawTree fs0 r).refs
              finishAssumedRefsCircuit rt addr c alreadyCached refInfo blkC.refs [blockAddr] st0 todo
            | some (.indc _) | some (.defn _) | none => fail
        | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. =>
          { ok := true, st := cacheAssumedSelf alreadyCached addr c st0,
            nextTodo := .enter blockAddr false :: .exit addr true :: todo }
  | .dPrj idx blockAddr =>
    match addrSetContains ownedSet blockAddr || addrSetContains st.adviceSet blockAddr with
    | true =>
      { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
        nextTodo := .enter blockAddr false :: .exit addr true :: todo }
    | false =>
      match loadBlockCachedCircuit st blockAddr with
      | none => fail
      | some (blkC, st0) =>
        match blkC.info with
        | .muts ms =>
          match nthMutConst? idx ms with
          | some (.defn d) =>
            let rawTree := buildRawWExprTree blkC.sharing
            let fs0 : FollowShareRefsRecur :=
              { refs := emptyWConstRefs, recurIdxs := [], recurSet := .empty, visitedShare := .empty }
            let fs1 := collectWExprRefsAndRecurFollowShareFuel rawTree wExprDepthFuel fs0 d.typ
            let fs := match d.kind with
              | .defn => collectWExprRefsAndRecurFollowShareFuel rawTree wExprDepthFuel fs1 d.value
              | .thm | .opaq => fs1
            let refsTree := buildIdxDigestTree blkC.refs
            match resolveRefAddrsTree refsTree fs.refs.constRefs with
            | none => fail
            | some cDeps =>
              match resolveRefAddrsTree refsTree fs.refs.blobRefs with
              | none => fail
              | some bDeps =>
                match loadBlobsCircuit bDeps st0.blobs with
                | none => fail
                | some blobs' =>
                  match resolveRecurSiblingAddrsCircuit blockAddr idx ms fs.recurIdxs with
                  | none => fail
                  | some recurDeps =>
                    let st1 : LoadedEnv :=
                      match d.kind with
                      | .defn =>
                        let hintTag := ioReadTagWords 3 addr
                        recordLoadedConst { addr, c, hintTag } { st0 with blobs := blobs' }
                      | .thm | .opaq =>
                        match alreadyCached with
                        | true => { st0 with blobs := blobs' }
                        | false => recordLoadedConst { addr, c, hintTag := 0 } { st0 with blobs := blobs' }
                    let implDeps := implicitDepsForAssumedConst rt addr fs.refs.hasNatLit fs.refs.hasStrLit
                    let nextTodo :=
                      listAppendWorkItem (mkWorkItems false cDeps)
                        (listAppendWorkItem (mkWorkItems false recurDeps)
                          (listAppendWorkItem (mkWorkItems false implDeps)
                            (.exit addr true :: todo)))
                    { ok := true, st := st1, nextTodo := nextTodo }
          | some (.indc _) | some (.recr _) | none => fail
        | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => fail
  | .muts ms =>
    match mutsHasIndc ms with
    | false =>
      let refInfo := match mutsHasThmOrOpaq ms with
        | true => usedRefIdxsOfAssumedWConst c
        | false =>
          match pc.refsExact with
          | true => pc.usedRefs
          | false => usedRefIdxsOfWConst c
      finishAssumedRefsCircuit rt addr c alreadyCached refInfo c.refs [] st todo
    | true =>
      match findFirstIndc 0 ms with
      | none => fail
      | some (firstPos, firstInd) =>
        let firstKey := keyOfAddr rt (mutMemberProjAddrCircuit addr firstPos (.indc firstInd))
        match basisKindOfKey? firstKey with
        | some _ =>
          { ok := true, st := cacheAssumedSelf alreadyCached addr c st, nextTodo := .exit addr true :: todo }
        | none =>
          let rawTree := buildRawWExprTree c.sharing
          let fs0 : FollowShareRefs := { refs := emptyWConstRefs, visitedShare := .empty }
          let refInfo := (collectWIndMutsOnlyRefs rawTree fs0 ms).refs
          finishAssumedRefsCircuit rt addr c alreadyCached refInfo c.refs [] st todo
  | .defn _ | .recr _ =>
    let refInfo := match pc.refsExact with
      | true => pc.usedRefs
      | false => usedRefIdxsOfAssumedWConst c
    finishAssumedRefsCircuit rt addr c alreadyCached refInfo c.refs [] st todo

/-- Expand one **owned** DFS node in the circuit:
enforces `!wConstIsUnsafe`, reuses 1-pass `pc.usedRefs` (zero post-parse `collectWExprRefsFuel`),
loads full `cDeps`/`bDeps`/`evProofs`, and schedules `.checkModel` for inductive `muts` blocks
followed by `.exit addr false`. For non-convex shards where an owned `.rPrj idx blockAddr`
projects from an assumed inductive block, also collects that recursor's assumed deps. -/
def collectOwnedNodeCircuit (rt : WRoleTable) (useAssumed : Bool) (ownedSet : AddrNatTrie)
    (addr : DigestWords) (pc : ParsedWConst) (alreadyCached childEnforce : Bool)
    (st : LoadedEnv) (todo : List WorkItem) : CollectNodeStep :=
  let c := pc.c
  let fail : CollectNodeStep := { ok := false, st := st, nextTodo := todo }
  match wConstIsUnsafe c with
  | true => fail
  | false =>
    let refInfo := match pc.refsExact with
      | true => pc.usedRefs
      | false => usedRefIdxsOfWConst c
    let refsTree := buildIdxDigestTree c.refs
    match resolveRefAddrsTree refsTree refInfo.constRefs with
    | none => fail
    | some cDeps =>
      match resolveRefAddrsTree refsTree refInfo.blobRefs with
      | none => fail
      | some bDeps =>
        match loadBlobsCircuit bDeps st.blobs with
        | none => fail
        | some blobs' =>
          let st1 : LoadedEnv :=
            match alreadyCached with
            | true => { st with blobs := blobs' }
            | false =>
              let hintTag := constHintTagCircuit addr c.info
              recordLoadedConst
                { addr, c, hintTag, usedRefs := refInfo, refsExact := true }
                { st with blobs := blobs' }
          let evLoad := loadEvProofsCircuit rt (evProofAddrsForDivMod rt addr) st1
          match evLoad.ok with
          | false => fail
          | true =>
            let ownerDeps := constOwnerDeps c.info
            let implDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
            let isIndMuts := match c.info with
              | .muts ms => mutsHasIndc ms
              | _ => false
            let tailTodo := match isIndMuts with
              | true => .checkModel addr :: .exit addr false :: todo
              | false => .exit addr false :: todo
            let extraRecOpt : Option (LoadedEnv × List DigestWords) :=
              match c.info with
              | .rPrj idx blockAddr =>
                match useAssumed && !addrSetContains ownedSet blockAddr &&
                      !addrSetContains evLoad.st.adviceSet blockAddr with
                | false => some (evLoad.st, [])
                | true =>
                  match basisKindOfRoleAddr? rt addr with
                  | some _ => some (evLoad.st, [])
                  | none =>
                    match loadBlockCachedCircuit evLoad.st blockAddr with
                    | none => none
                    | some (blkC, stB) =>
                      match blkC.info with
                      | .muts ms =>
                        match mutsHasIndc ms with
                        | false => some (stB, [])
                        | true =>
                          match nthMutConst? idx ms with
                          | some (.recr r) =>
                            let rawTree := buildRawWExprTree blkC.sharing
                            let rInfo := (collectWRecFollowShare rawTree
                              { refs := emptyWConstRefs, visitedShare := .empty } r).refs
                            let bRefsTree := buildIdxDigestTree blkC.refs
                            match resolveRefAddrsTree bRefsTree rInfo.constRefs with
                            | none => none
                            | some rcDeps =>
                              match resolveRefAddrsTree bRefsTree rInfo.blobRefs with
                              | none => none
                              | some rbDeps =>
                                match loadBlobsCircuit rbDeps stB.blobs with
                                | none => none
                                | some blobsR =>
                                  let rImpl := implicitDepsForAssumedConst rt addr rInfo.hasNatLit rInfo.hasStrLit
                                  some ({ stB with blobs := blobsR }, listAppendDigestWords rcDeps rImpl)
                          | some (.indc _) | some (.defn _) | none => none
                      | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. =>
                        some (stB, [])
              | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .iPrj .. | .dPrj .. | .muts _ =>
                some (evLoad.st, [])
            match extraRecOpt with
            | none => fail
            | some (stFin, extraDeps) =>
              let nextTodo :=
                listAppendWorkItem (mkWorkItems childEnforce ownerDeps)
                  (listAppendWorkItem (mkWorkItems childEnforce cDeps)
                    (listAppendWorkItem (mkWorkItems false implDeps)
                      (listAppendWorkItem (mkWorkItems false evLoad.childDeps)
                        (listAppendWorkItem (mkWorkItems false extraDeps) tailTodo))))
              { ok := true, st := stFin, nextTodo := nextTodo }

/-- Unified post-order transitive DFS collector in the circuit (`Wire.ioReadChannelWords`,
`Wire.ioReadTagWords`, `Wire.blake3HashWords`, flat `DigestWords`, `O(1)` `AddrNatTrie`
membership, optional zero-TCB Channel 8 lazy-assumed skip hint when `useAsmSkipHint = true`,
and 1-pass `parseWConstantWithRefs` / `parseWConstantAssumedWithRefs`). Produces ONE single
interleaved topological post-order `st.order` with `st.assumedSet` marking assumed nodes —
whenever `useAssumed = true`, `ownedSet ∪ adviceSet` ALWAYS determines owned vs. assumed
order-independently, supporting arbitrary non-convex shards (`C (owned) → B (asm) → A (owned)`). -/
def collectCircuitFuel (rt : WRoleTable) (useAssumed strictOwned useAsmSkipHint : Bool)
    (asmSet ownedSet : AddrNatTrie) :
    Nat → List WorkItem → AddrNatTrie → LoadedEnv → Option LoadedEnv
  | 0, _, _, _ => none
  | _, [], _, st => some { st with order := listReverseDigestWords st.order }
  | fuel + 1, item :: todo, visiting, st =>
    match item with
    | .exit addr isAssumed =>
      match addrSetContains st.orderSet addr with
      | true => collectCircuitFuel rt useAssumed strictOwned useAsmSkipHint asmSet ownedSet fuel todo visiting st
      | false =>
        let assumed' := match isAssumed with
          | true => addrSetInsert st.assumedSet addr
          | false => st.assumedSet
        collectCircuitFuel rt useAssumed strictOwned useAsmSkipHint asmSet ownedSet fuel todo visiting
          { st with orderSet := addrSetInsert st.orderSet addr,
                    order := addr :: st.order,
                    assumedSet := assumed' }
    | .checkModel addr =>
      let mStep := loadModelAdviceCircuit rt addr st
      match mStep.ok with
      | false => none
      | true =>
        collectCircuitFuel rt useAssumed strictOwned useAsmSkipHint asmSet ownedSet fuel
          (listAppendWorkItem mStep.nextWork todo) visiting mStep.st
    | .enter addr enforceOwned =>
      let inAsm := addrSetContains asmSet addr
      let inOwned := addrSetContains ownedSet addr
      let inOwnedOrAdv := inOwned || addrSetContains st.adviceSet addr
      let ownedOk :=
        match enforceOwned with
        | false => true
        | true =>
          match inAsm with
          | true => true
          | false => inOwnedOrAdv
      match ownedOk with
      | false => none
      | true =>
        match addrSetContains st.orderSet addr || addrSetContains visiting addr with
        | true =>
          collectCircuitFuel rt useAssumed strictOwned useAsmSkipHint asmSet ownedSet fuel todo visiting st
        | false =>
          let isAssumed0 :=
            match useAssumed with
            | false => false
            | true => !inOwnedOrAdv
          match shouldSkipAssumedCircuit useAsmSkipHint isAssumed0 addr with
          | true =>
            collectCircuitFuel rt useAssumed strictOwned useAsmSkipHint asmSet ownedSet fuel
              todo (addrSetInsert visiting addr) st
          | false =>
            let loadedOpt : Option (ParsedWConst × Bool) :=
              match constTrieLookup st.consts addr with
              | some existing =>
                some ({ c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact }, true)
              | none =>
                let cBytes := ioReadAuthChannel 2 addr
                let parsed := match isAssumed0 with
                  | true =>
                    match isEvProofAddr rt addr with
                    | true => parseWConstantWithRefs cBytes
                    | false => parseWConstantAssumedWithRefs cBytes
                  | false => parseWConstantWithRefs cBytes
                match parsed with
                | none => none
                | some pc => some (pc, false)
            match loadedOpt with
            | none => none
            | some (pc, alreadyCached) =>
              let isAssumed :=
                match isAssumed0 with
                | false => false
                | true =>
                  match ownerInAdvice st.adviceSet pc.c.info with
                  | true => false
                  | false => true
              let visiting' := addrSetInsert visiting addr
              match isAssumed with
              | true =>
                let step := collectAssumedNodeCircuit rt ownedSet addr pc alreadyCached st todo
                match step.ok with
                | false => none
                | true =>
                  collectCircuitFuel rt useAssumed strictOwned useAsmSkipHint asmSet ownedSet fuel
                    step.nextTodo visiting' step.st
              | false =>
                let childEnforce := strictOwned && inOwned
                let step := collectOwnedNodeCircuit rt useAssumed ownedSet addr pc alreadyCached childEnforce st todo
                match step.ok with
                | false => none
                | true =>
                  collectCircuitFuel rt useAssumed strictOwned useAsmSkipHint asmSet ownedSet fuel
                    step.nextTodo visiting' step.st

/-- Load & authenticate a channel-6 `RoleTable` in the circuit via fused `Wire.ioReadAuthChannel`. -/
def loadRoleTableCircuit (bindingAddr : DigestWords) : Option WRoleTable :=
  let bs := ioReadAuthChannel 6 bindingAddr
  match parseWRoleTableExact bs with
  | none => none
  | some rt =>
    match checkWRoleTable rt with
    | true => some rt
    | false => none

/-- Convert a `ByteListList` into a `List DigestWords` (host helper). -/
def byteListListToDigestList : ByteListList → List DigestWords
  | .nil => []
  | .cons h t => digestWordsOfByteList h :: byteListListToDigestList t

/-- Convert a `ByteListList` into a `List ByteList`. -/
def byteListListToList : ByteListList → List ByteList
  | .nil => []
  | .cons h t => h :: byteListListToList t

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

/-- Compositional assumption-frontier twin (`3.6`): checks `ds` from an authenticated
frontier environment `env₀` over ONE immutable `FinalEnv` without re-checking assumed bodies. -/
def runCertifiedKernelTrieFrom (preAnnotated : Bool) (ev : Evidences .anon)
    (env₀ : Env .anon) (ds : List (Declaration .anon)) :
    Option (FinalEnv .anon × Env .anon) :=
  match planDeclsFinalFrom preAnnotated (mkTrieOfEnv env₀) env₀ ds with
  | none => none
  | some plannedNew =>
    match checkDeclsTrieFinalFromWithFinal claimKernelFuel preAnnotated ev env₀ plannedNew ds with
    | .ok res => some res
    | .error _ => none

/-- Convenience wrapper returning `Option (Env .anon)` over `runCertifiedKernelTrie`. -/
def runCertifiedKernel (ev : Evidences .anon) (ds : List (Declaration .anon)) :
    Option (Env .anon) :=
  match runCertifiedKernelTrie false ev ds with
  | some p => some p.2
  | none => none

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

/-- Check a `.defeq` role equation using `CoreFinal` over shard-immutable `FinalEnv`. -/
def checkOneRoleEqDefeq (ctx : FinalEnv .anon) (params : List LevelParam)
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
                    | .ok eqVal => eqVal

/-- Check a `.proof` role equation using `CoreFinal` over shard-immutable `FinalEnv`. -/
def checkOneRoleEqProof (ctx : FinalEnv .anon) (levels : Nat) (params : List LevelParam)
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
      match annotateFinal claimKernelFuel ctx false 0 thmTy with
      | .error _ => false
      | .ok tyA =>
        match annotateFinal claimKernelFuel ctx false 0 valI with
        | .error _ => false
        | .ok valA =>
          match inferFinal claimKernelFuel ctx 0 valA with
          | .error _ => false
          | .ok vTy =>
            match isDefEqFinal claimKernelFuel ctx 0 tyA stmtA with
            | .error _ => false
            | .ok eqTy =>
              match eqTy with
              | false => false
              | true =>
                match isDefEqFinal claimKernelFuel ctx 0 vTy stmtA with
                | .error _ => false
                | .ok eqVal => eqVal

/-- Check one `.eqns` role equation against its evidence using `CoreFinal`
`Ix.Kernel.{annotateFinal, inferFinal, ensureSortFinal, isDefEqFinal}` over `FinalEnv`. -/
def checkOneRoleEqPure (ctx : FinalEnv .anon) (levels : Nat)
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
          | .defeq => checkOneRoleEqDefeq ctx params eq
          | .proof p => checkOneRoleEqProof ctx levels params stmtA p.1 p.2

def checkEqEvPairs (ctx : FinalEnv .anon) (levels : Nat)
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
      match checkOneRoleEqPure ctx levels eq e with
      | false => false
      | true => checkEqEvPairs ctx levels eqs' es'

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

def checkRoleEquationsAux (ctx : FinalEnv .anon) (evs : Evidences .anon) : List WRoleBinding → Bool
  | [] => true
  | b :: rest =>
    match roleOfIdx? b.roleIdx with
    | none => false
    | some r =>
      let ok := match roleEqnsSpec? b.roleIdx with
        | none => true
        | some p => checkEqEvPairs ctx p.1 p.2 (evidencesOfFO r evs)
      match ok with
      | false => false
      | true => checkRoleEquationsAux ctx evs rest

/-- Check all `.eqns` role specifications present in `rt` after `checkDeclsTrieFinalWithFinal` accepts `ctx`
(O(log N) `FinalTrie` lookups, FuelErase-ready `CoreFinal`, zero `.all`/`.zip` closures). -/
def checkRoleEquationsPure (ctx : FinalEnv .anon) (rt : WRoleTable) (evs : Evidences .anon) : Bool :=
  checkRoleEquationsAux ctx evs rt.bound

/-! ## Section 6: Circuit Verifiers for `Check`, `CheckEnv`, `Eval`, `Binding` & Unified `verifyClaimCircuit` -/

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

/-- Authenticate optional user-axioms tree on channel 1 (fail-closed if present and malformed). -/
def axiomsTreeOkCircuit (hasAxioms : Bool) (axiomsAddr : DigestWords) : Bool :=
  match hasAxioms with
  | false => true
  | true => (loadAssumptionTreeCircuit axiomsAddr).ok

/-- Prepared payload of a kernel-checked claim (`Check`, `CheckEnv`, `Eval`),
factoring out the common collection/decoding stage shared by the circuit verifiers
and their deterministic frontier extractors (`Soundness.lean`).
- `.selfContained ds ev preOk`: no assumption tree (`optAsm = none`), verified from
  `Env.empty` by `runCertifiedKernelTrie`.
- `.compositional rt st`: non-empty assumption tree (`optAsm = some _`), verified in
  one unified interleaved topological post-order by `runInterleavedCircuit` over a
  single persistent `(trie, env)` (supports arbitrary non-convex shards `C → B → A`). -/
inductive PreparedKernelClaim where
  | selfContained (ds : List (Declaration .anon)) (ev : Evidences .anon) (preOk : Bool)
  | compositional (rt : WRoleTable) (st : LoadedEnv)

/-- Prepare a Variant 4 (`Check`) claim: authenticate context/role table/optional
assumption tree, collect owned vs. assumed constants, and return `PreparedKernelClaim`. -/
def prepareCheckCircuit (validator : Nat) (payload : ByteList) : Option PreparedKernelClaim :=
  match isCheckValidator validator with
  | false => none
  | true =>
    let pCtx := parseClaimContext payload
    match pCtx.ok with
    | false => none
    | true =>
      let pTarget := parseAddrWords pCtx.rest
      match pTarget.ok with
      | false => none
      | true =>
        let pAsm := parseOptAddrWords pTarget.rest
        match pAsm.ok with
        | false => none
        | true =>
          match checkTrailingRest validator pAsm.rest with
          | false => none
          | true =>
            match axiomsTreeOkCircuit pCtx.hasAxioms pCtx.axiomsAddr with
            | false => none
            | true =>
              match loadRoleTableCircuit pCtx.bindingAddr with
              | none => none
              | some rt =>
                match addrIsInertRole rt pTarget.addr with
                | true => none
                | false =>
                  let asmRes : ParseATreeLoad :=
                    match pAsm.hasAddr with
                    | true => loadAssumptionTreeCircuit pAsm.addr
                    | false => { ok := true, leaves := .nil }
                  match asmRes.ok with
                  | false => none
                  | true =>
                    let asmSet := addrSetOfDigestWordsList .empty asmRes.leaves
                    match addrSetContains asmSet pTarget.addr with
                    | true => none
                    | false =>
                      let prepOwned : Option (AddrNatTrie × LoadedEnv) :=
                        match pAsm.hasAddr with
                        | false => some (.empty, default)
                        | true =>
                          collectOwnedSetCircuitFuel rt asmSet claimWalkFuel [pTarget.addr] .empty default
                      match prepOwned with
                      | none => none
                      | some (ownedSet, st0) =>
                        let useAsmSkipHint : Bool :=
                          match pAsm.hasAddr with
                          | false => false
                          | true => Nat.beq (ioReadTagWords 8 zeroDigestWords) 1
                        match collectCircuitFuel rt pAsm.hasAddr false useAsmSkipHint asmSet ownedSet claimWalkFuel
                                [.enter pTarget.addr false] .empty st0 with
                        | none => none
                        | some st =>
                          match addrSetContains st.assumedSet pTarget.addr with
                          | true => none
                          | false =>
                            match pAsm.hasAddr with
                            | false =>
                              match buildDeclsFromLoadedCircuit rt st with
                              | none => none
                              | some (ds, ev, preOk) => some (.selfContained ds ev preOk)
                            | true => some (.compositional rt st)

/-- Deterministic assumption-frontier extractor for Variant 4 (`Check`):
returns `some (rt, st)` iff `optAsm = some _` and preparation succeeds, else `none`. -/
def checkFrontier (validator : Nat) (payload : ByteList) : Option (WRoleTable × LoadedEnv) :=
  match prepareCheckCircuit validator payload with
  | some (.compositional rt st) => some (rt, st)
  | some (.selfContained _ _ _) | none => none

/-- Variant 4 (`Check`) circuit verifier (strictly first-order, flat `DigestWords` + radix tries;
unified interleaved compositional checking via `runInterleavedCircuit` when `optAsm = some _`). -/
def verifyCheckCircuit (validator : Nat) (payload : ByteList) : Nat :=
  match prepareCheckCircuit validator payload with
  | none => 0
  | some (.selfContained ds ev preOk) =>
    match runCertifiedKernelTrie preOk ev ds with
    | some _ => 1
    | none => 0
  | some (.compositional rt st) =>
    match runInterleavedCircuit rt st with
    | some _ => 1
    | none => 0

/-- Prepare a Variant 5 (`CheckEnv`) claim: authenticate context/role table/owned tree/optional
assumption tree, enforce strict owned ∪ assumed containment, and return `PreparedKernelClaim`. -/
def prepareCheckEnvCircuit (validator : Nat) (payload : ByteList) : Option PreparedKernelClaim :=
  match isCheckValidator validator with
  | false => none
  | true =>
    let pCtx := parseClaimContext payload
    match pCtx.ok with
    | false => none
    | true =>
      let pRoot := parseAddrWords pCtx.rest
      match pRoot.ok with
      | false => none
      | true =>
        let pAsm := parseOptAddrWords pRoot.rest
        match pAsm.ok with
        | false => none
        | true =>
          match checkTrailingRest validator pAsm.rest with
          | false => none
          | true =>
            match axiomsTreeOkCircuit pCtx.hasAxioms pCtx.axiomsAddr with
            | false => none
            | true =>
              match loadRoleTableCircuit pCtx.bindingAddr with
              | none => none
              | some rt =>
                let rootRes := loadAssumptionTreeCircuit pRoot.addr
                match rootRes.ok with
                | false => none
                | true =>
                  match rootRes.leaves with
                  | .nil => none
                  | ownedLeaves =>
                    let ownedList := digestWordsListToList ownedLeaves
                    match anyAddrIsInertRole rt ownedList with
                    | true => none
                    | false =>
                      let asmRes : ParseATreeLoad :=
                        match pAsm.hasAddr with
                        | true => loadAssumptionTreeCircuit pAsm.addr
                        | false => { ok := true, leaves := .nil }
                      match asmRes.ok with
                      | false => none
                      | true =>
                        let asmSet := addrSetOfDigestWordsList .empty asmRes.leaves
                        match anyDigestInSet asmSet ownedList with
                        | true => none
                        | false =>
                          let ownedSet := addrSetOfDigestWordsList .empty ownedLeaves
                          let useAsmSkipHint : Bool :=
                            match pAsm.hasAddr with
                            | false => false
                            | true => Nat.beq (ioReadTagWords 8 zeroDigestWords) 1
                          match collectCircuitFuel rt pAsm.hasAddr pAsm.hasAddr useAsmSkipHint asmSet ownedSet claimWalkFuel
                                  (mkWorkItems pAsm.hasAddr ownedList) .empty default with
                          | none => none
                          | some st =>
                            match anyDigestInSet st.assumedSet ownedList with
                            | true => none
                            | false =>
                              match pAsm.hasAddr with
                              | false =>
                                match buildDeclsFromLoadedCircuit rt st with
                                | none => none
                                | some (ds, ev, preOk) => some (.selfContained ds ev preOk)
                              | true => some (.compositional rt st)

/-- Deterministic assumption-frontier extractor for Variant 5 (`CheckEnv`):
returns `some (rt, st)` iff `optAsm = some _` and preparation succeeds, else `none`. -/
def checkEnvFrontier (validator : Nat) (payload : ByteList) : Option (WRoleTable × LoadedEnv) :=
  match prepareCheckEnvCircuit validator payload with
  | some (.compositional rt st) => some (rt, st)
  | some (.selfContained _ _ _) | none => none

/-- Variant 5 (`CheckEnv`) circuit verifier (strictly first-order, flat `DigestWords` + radix tries;
unified interleaved compositional checking via `runInterleavedCircuit` when `optAsm = some _`). -/
def verifyCheckEnvCircuit (validator : Nat) (payload : ByteList) : Nat :=
  match prepareCheckEnvCircuit validator payload with
  | none => 0
  | some (.selfContained ds ev preOk) =>
    match runCertifiedKernelTrie preOk ev ds with
    | some _ => 1
    | none => 0
  | some (.compositional rt st) =>
    match runInterleavedCircuit rt st with
    | some _ => 1
    | none => 0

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
(O(log N) `finalFind?` lookup, FuelErase-ready `whnfFinal`) modulo binder metadata (`exprErasePwEqFO`). -/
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
        match exprErasePwEqFO pIn.1.type pOut.1.type with
        | false => 0
        | true =>
          match evalNfFuel ctx claimKernelFuel 0 pIn.2 with
          | none => 0
          | some nf =>
            match exprErasePwEqFO nf pOut.2 with
            | true => 1
            | false => 0

/-- Prepared payload of a Variant 3 (`Eval`) claim. -/
structure PreparedEvalClaim where
  kernel : PreparedKernelClaim
  inKey : Key .anon
  outKey : Key .anon

def prepareEvalCircuit (validator : Nat) (payload : ByteList) : Option PreparedEvalClaim :=
  match Nat.beq validator 3 with
  | false => none
  | true =>
    let pCtx := parseClaimContext payload
    match pCtx.ok with
    | false => none
    | true =>
      let pIn := parseAddrWords pCtx.rest
      match pIn.ok with
      | false => none
      | true =>
        let pOut := parseAddrWords pIn.rest
        match pOut.ok with
        | false => none
        | true =>
          let pAsm := parseOptAddrWords pOut.rest
          match pAsm.ok with
          | false => none
          | true =>
            match pAsm.rest with
            | .cons _ _ => none
            | .nil =>
              match axiomsTreeOkCircuit pCtx.hasAxioms pCtx.axiomsAddr with
              | false => none
              | true =>
                match loadRoleTableCircuit pCtx.bindingAddr with
                | none => none
                | some rt =>
                  let asmRes : ParseATreeLoad :=
                    match pAsm.hasAddr with
                    | true => loadAssumptionTreeCircuit pAsm.addr
                    | false => { ok := true, leaves := .nil }
                  match asmRes.ok with
                  | false => none
                  | true =>
                    let asmSet := addrSetOfDigestWordsList .empty asmRes.leaves
                    match addrSetContains asmSet pIn.addr || addrSetContains asmSet pOut.addr with
                    | true => none
                    | false =>
                      let prepOwned : Option (AddrNatTrie × LoadedEnv) :=
                        match pAsm.hasAddr with
                        | false => some (.empty, default)
                        | true =>
                          collectOwnedSetCircuitFuel rt asmSet claimWalkFuel
                            [pIn.addr, pOut.addr] .empty default
                      match prepOwned with
                      | none => none
                      | some (ownedSet, st0) =>
                        let useAsmSkipHint : Bool :=
                          match pAsm.hasAddr with
                          | false => false
                          | true => Nat.beq (ioReadTagWords 8 zeroDigestWords) 1
                        match collectCircuitFuel rt pAsm.hasAddr false useAsmSkipHint asmSet ownedSet claimWalkFuel
                                [.enter pIn.addr false, .enter pOut.addr false] .empty st0 with
                        | none => none
                        | some st =>
                          match addrSetContains st.assumedSet pIn.addr ||
                                addrSetContains st.assumedSet pOut.addr with
                          | true => none
                          | false =>
                            let inKey := keyOfAddr rt pIn.addr
                            let outKey := keyOfAddr rt pOut.addr
                            match pAsm.hasAddr with
                            | false =>
                              match buildDeclsFromLoadedCircuit rt st with
                              | none => none
                              | some (ds, ev, preOk) =>
                                some { kernel := .selfContained ds ev preOk, inKey, outKey }
                            | true =>
                              some { kernel := .compositional rt st, inKey, outKey }

/-- Deterministic assumption-frontier extractor for Variant 3 (`Eval`). -/
def evalFrontier (validator : Nat) (payload : ByteList) : Option (WRoleTable × LoadedEnv) :=
  match prepareEvalCircuit validator payload with
  | some p =>
    match p.kernel with
    | .compositional rt st => some (rt, st)
    | .selfContained _ _ _ => none
  | none => none

/-- Variant 3 (`Eval`, `validator == 3`) circuit verifier (strictly first-order, flat `DigestWords`;
unified interleaved compositional checking via `runInterleavedCircuit` when `optAsm = some _`). -/
def verifyEvalCircuit (validator : Nat) (payload : ByteList) : Nat :=
  match prepareEvalCircuit validator payload with
  | none => 0
  | some p =>
    match p.kernel with
    | .selfContained ds ev preOk =>
      match runCertifiedKernelTrie preOk ev ds with
      | none => 0
      | some res => checkEvalEnvPair res.1 p.inKey p.outKey
    | .compositional rt st =>
      match runInterleavedCircuit rt st with
      | none => 0
      | some res => checkEvalEnvPair res.1 p.inKey p.outKey

/-- Variant 10 (`Binding`, `validator == 3`) circuit verifier (strictly first-order, flat `DigestWords`). -/
def verifyBindingCircuit (validator : Nat) (payload : ByteList) : Nat :=
  match Nat.beq validator 3 with
  | false => 0
  | true =>
    let pSpec := parseAddrWords payload
    match pSpec.ok && digestWordsEq pSpec.addr specDigestWords with
    | false => 0
    | true =>
      let pBind := parseAddrWords pSpec.rest
      match pBind.ok with
      | false => 0
      | true =>
        match pBind.rest with
        | .cons _ _ => 0
        | .nil =>
          match loadRoleTableCircuit pBind.addr with
          | none => 0
          | some rt =>
            let roleAddrs := bindingAddrs rt.bound
            let evAddrs := collectEvProofAddrs rt.evidence
            match collectCircuitFuel rt false false false .empty .empty claimWalkFuel
                    (listAppendWorkItem (mkWorkItems false roleAddrs) (mkWorkItems false evAddrs))
                    .empty default with
            | none => 0
            | some st =>
              match buildDeclsFromLoadedCircuit rt st with
              | none => 0
              | some (ds, ev, preOk) =>
                match runCertifiedKernelTrie preOk ev ds with
                | none => 0
                | some res =>
                  match checkRoleEquationsPure res.1 rt ev with
                  | true => 1
                  | false => 0

/-- Deterministic assumption-frontier extractor for `verifyClaimCircuit`:
returns `some (rt, st)` iff the claim carries an `optAsm = some _` frontier and preparation
succeeds, and `none` for all self-contained claims (`optAsm = none`, `Binding`, `Reveal`,
`Contains`). -/
def claimFrontier (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Option (WRoleTable × LoadedEnv) :=
  let claimBytes := ioReadAuthClaim d0 d1 d2 d3 d4 d5 d6 d7
  let hdr := parseClaimHeader claimBytes
  match hdr.ok with
  | false => none
  | true =>
    match hdr.kind with
    | .eval => evalFrontier hdr.validator hdr.rest
    | .check => checkFrontier hdr.validator hdr.rest
    | .checkEnv => checkEnvFrontier hdr.validator hdr.rest
    | .reveal | .contains | .binding | .retired | .unknown => none

/-- **Unified `IxVM::verify_claim` circuit entrypoint (8-field public ABI)**:
reads & authenticates the claim stream against `[d0..d7]` via fused `Wire.ioReadAuthClaim`
(zero `_D_to_stream` copy), parses the exact TagN(4) header, dispatches all 6 valid claim
variants (`3=Eval`, `4=Check`, `5=CheckEnv`, `6=Reveal`, `7=Contains`, `10=Binding`), and
rejects variant `9` and any malformed/unauthenticated claim with `0`. -/
def verifyClaimCircuit (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let claimBytes := ioReadAuthClaim d0 d1 d2 d3 d4 d5 d6 d7
  let hdr := parseClaimHeader claimBytes
  match hdr.ok with
  | false => 0
  | true =>
    match hdr.kind with
    | .eval => verifyEvalCircuit hdr.validator hdr.rest
    | .check => verifyCheckCircuit hdr.validator hdr.rest
    | .checkEnv => verifyCheckEnvCircuit hdr.validator hdr.rest
    | .reveal => verifyRevealCircuit hdr.validator hdr.rest
    | .contains => verifyContainsCircuit hdr.validator hdr.rest
    | .binding => verifyBindingCircuit hdr.validator hdr.rest
    | .retired | .unknown => 0

/-- **Standalone `Contains`-only `IxVM::verify_claim` ABI entrypoint** (strictly first-order,
fused `ioReadAuthClaim`, flat `DigestWords`, zero `byteListLen` pre-walk). -/
def verifyContainsEntry (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let claimBytes := ioReadAuthClaim d0 d1 d2 d3 d4 d5 d6 d7
  let hdr := parseClaimHeader claimBytes
  match hdr.ok with
  | false => 0
  | true =>
    match hdr.kind with
    | .contains => verifyContainsCircuit hdr.validator hdr.rest
    | _ => 0

/-- **Standalone `Reveal`-only `IxVM::verify_claim` ABI entrypoint** (fused `ioReadAuthClaim` +
`ioReadAuthChannel`, zero-allocation streaming byte-skip, flat `DigestWords`, Tier-2 `unpackBits9`). -/
def verifyRevealEntry (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let claimBytes := ioReadAuthClaim d0 d1 d2 d3 d4 d5 d6 d7
  let hdr := parseClaimHeader claimBytes
  match hdr.ok with
  | false => 0
  | true =>
    match hdr.kind with
    | .reveal => verifyRevealCircuit hdr.validator hdr.rest
    | _ => 0

/-! ## Section 7: Pure Host-Testable Witness Store Twin (For Real Fixture `#guard` Tests) -/

/-- Pure in-memory witness store mirroring `crates/ixvm`'s channels `0, 1, 2, 3, 4, 6, 7`. -/
structure PureStore where
  claimBytes : ByteList := .nil
  trees : List (ByteList × ByteList) := []
  consts : List (ByteList × ByteList) := []
  blobs : List (ByteList × ByteList) := []
  roles : List (ByteList × ByteList) := []
  tags : List (ByteList × Nat) := []
  models : List (ByteList × ByteList) := []
  deriving BEq, DecidableEq, Repr, Inhabited

def storeLookupBytes (k : ByteList) : List (ByteList × ByteList) → Option ByteList
  | [] => none
  | (a, v) :: rest => if byteListEq a k then some v else storeLookupBytes k rest

def storeLookupTag (k : ByteList) : List (ByteList × Nat) → Nat
  | [] => 0
  | (a, v) :: rest => if byteListEq a k then v else storeLookupTag k rest

def storeLookupBytesWords (k : DigestWords) (xs : List (ByteList × ByteList)) : Option ByteList :=
  storeLookupBytes (digestWordsToByteList k) xs

def storeLookupTagWords (k : DigestWords) (xs : List (ByteList × Nat)) : Nat :=
  storeLookupTag (digestWordsToByteList k) xs

def hashWordsOfFn (hashFn : ByteList → ByteList) (bs : ByteList) : DigestWords :=
  digestWordsOfByteList (hashFn bs)

def loadBlobsPure (store : PureStore) (hashWordsFn : ByteList → DigestWords) :
    List DigestWords → BlobTrie → Option BlobTrie
  | [], acc => some acc
  | a :: rest, acc =>
    match blobTrieLookup acc a with
    | some _ => loadBlobsPure store hashWordsFn rest acc
    | none =>
      match storeLookupBytesWords a store.blobs with
      | none => none
      | some bs =>
        match digestWordsEq (hashWordsFn bs) a with
        | false => none
        | true => loadBlobsPure store hashWordsFn rest (blobTrieInsert acc a bs)

def loadOneEvConstPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (rt : WRoleTable) (addr : DigestWords) (st : LoadedEnv) : EvProofLoad :=
  match storeLookupBytesWords addr store.consts with
  | none => { ok := false, st := st, childDeps := [] }
  | some cBytes =>
    match digestWordsEq (hashWordsFn cBytes) addr with
    | false => { ok := false, st := st, childDeps := [] }
    | true =>
      match parseWConstantExact cBytes with
      | none => { ok := false, st := st, childDeps := [] }
      | some c =>
        match wConstIsUnsafe c with
        | true => { ok := false, st := st, childDeps := [] }
        | false =>
          let refInfo := usedRefIdxsOfWConst c
          let refsTree := buildIdxDigestTree c.refs
          match resolveRefAddrsTree refsTree refInfo.constRefs, resolveRefAddrsTree refsTree refInfo.blobRefs with
          | some cDeps, some bDeps =>
            match loadBlobsPure store hashWordsFn bDeps st.blobs with
            | none => { ok := false, st := st, childDeps := [] }
            | some blobs' =>
              let hintTag := match c.info with
                | .defn d => if wDefKindEq d.kind .defn then storeLookupTagWords addr store.tags else 0
                | _ => 0
              let lc : LoadedConst := { addr, c, hintTag }
              let st1 : LoadedEnv := recordLoadedConst lc { st with blobs := blobs' }
              let litDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
              let baseDeps := listAppendDigestWords cDeps litDeps
              match c.info with
              | .dPrj _ blk =>
                match storeLookupBytesWords blk store.consts with
                | none => { ok := false, st := st1, childDeps := [] }
                | some blkBytes =>
                  if !digestWordsEq (hashWordsFn blkBytes) blk then { ok := false, st := st1, childDeps := [] }
                  else match parseWConstantExact blkBytes with
                  | none => { ok := false, st := st1, childDeps := [] }
                  | some bc =>
                    if wConstIsUnsafe bc then { ok := false, st := st1, childDeps := [] }
                    else
                      let bRefInfo := usedRefIdxsOfWConst bc
                      let bRefsTree := buildIdxDigestTree bc.refs
                      match resolveRefAddrsTree bRefsTree bRefInfo.constRefs,
                            resolveRefAddrsTree bRefsTree bRefInfo.blobRefs with
                      | some bcDeps, some bbDeps =>
                        match loadBlobsPure store hashWordsFn bbDeps st1.blobs with
                        | none => { ok := false, st := st1, childDeps := [] }
                        | some blobs2 =>
                          let blc : LoadedConst := { addr := blk, c := bc, hintTag := 0 }
                          let st2 : LoadedEnv := recordLoadedConst blc { st1 with blobs := blobs2 }
                          let bLitDeps := implicitDepsForConst rt blk bRefInfo.hasNatLit bRefInfo.hasStrLit
                          { ok := true, st := st2,
                            childDeps := listAppendDigestWords baseDeps (listAppendDigestWords bcDeps bLitDeps) }
                      | _, _ => { ok := false, st := st1, childDeps := [] }
              | _ => { ok := true, st := st1, childDeps := baseDeps }
          | _, _ => { ok := false, st := st, childDeps := [] }

def loadEvProofsPure (store : PureStore) (hashWordsFn : ByteList → DigestWords) (rt : WRoleTable) :
    List DigestWords → LoadedEnv → EvProofLoad
  | [], st => { ok := true, st := st, childDeps := [] }
  | pAddr :: rest, st =>
    let r1 := loadOneEvConstPure store hashWordsFn rt pAddr st
    if !r1.ok then { ok := false, st := st, childDeps := [] }
    else
      let r2 := loadEvProofsPure store hashWordsFn rt rest r1.st
      if !r2.ok then { ok := false, st := st, childDeps := [] }
      else { ok := true, st := r2.st, childDeps := listAppendDigestWords r1.childDeps r2.childDeps }

def addrSetOfDigestList (acc : AddrNatTrie) : List DigestWords → AddrNatTrie
  | [] => acc
  | d :: rest => addrSetOfDigestList (addrSetInsert acc d) rest

def loadModelAdvicePure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (rt : WRoleTable) (blockAddr : DigestWords) (st : LoadedEnv) : ModelAdviceStep :=
  let fail : ModelAdviceStep := { ok := false, st := st, nextWork := [] }
  match constTrieLookup st.consts blockAddr with
  | none => fail
  | some lc =>
    match lc.c.info with
    | .muts ms =>
      match blockIsModeled hashWordsFn st blockAddr lc.c ms with
      | false => { ok := true, st := st, nextWork := [] }
      | true =>
        match storeLookupBytesWords blockAddr store.models with
        | none => fail
        | some .nil => fail
        | some payloadBytes =>
          let pHead := parseModelPayloadHead payloadBytes
          match pHead.ok with
          | false => fail
          | true =>
            let recBlock := pHead.recBlock
            let recLoad : Option (WConstant × LoadedEnv × List DigestWords) :=
              match constTrieLookup st.consts recBlock with
              | some existing =>
                let rRefInfo := usedRefIdxsOfWConst existing.c
                let rRefsTree := buildIdxDigestTree existing.c.refs
                match resolveRefAddrsTree rRefsTree rRefInfo.constRefs with
                | none => none
                | some rcDeps =>
                  let rImpl := implicitDepsForConst rt recBlock rRefInfo.hasNatLit rRefInfo.hasStrLit
                  some (existing.c, st, listAppendDigestWords rcDeps rImpl)
              | none =>
                match storeLookupBytesWords recBlock store.consts with
                | none => none
                | some recBytes =>
                  if !digestWordsEq (hashWordsFn recBytes) recBlock then none
                  else match parseWConstantExact recBytes with
                  | none => none
                  | some recC =>
                    if wConstIsUnsafe recC then none
                    else
                      let rRefInfo := usedRefIdxsOfWConst recC
                      let rRefsTree := buildIdxDigestTree recC.refs
                      match resolveRefAddrsTree rRefsTree rRefInfo.constRefs,
                            resolveRefAddrsTree rRefsTree rRefInfo.blobRefs with
                      | some rcDeps, some rbDeps =>
                        match loadBlobsPure store hashWordsFn rbDeps st.blobs with
                        | none => none
                        | some blobs' =>
                          let recLC : LoadedConst := { addr := recBlock, c := recC, hintTag := 0 }
                          let st1 := recordLoadedConst recLC { st with blobs := blobs' }
                          let rImpl := implicitDepsForConst rt recBlock rRefInfo.hasNatLit rRefInfo.hasStrLit
                          some (recC, st1, listAppendDigestWords rcDeps rImpl)
                      | _, _ => none
            match recLoad with
            | none => fail
            | some (recC, st1, recDeps) =>
              match findFirstIndc 0 ms with
              | none => fail
              | some (_, firstInd) =>
                let indLvls := firstInd.lvls
                match collectRecBlockMeta rt hashWordsFn recBlock indLvls recC with
                | none => fail
                | some recMetas =>
                  let (typeKeys, ctorKeys) := collectBlockTypeAndCtorKeysAux rt hashWordsFn blockAddr 0 ms
                  let pTail := parseModelPayloadTail typeKeys.length ctorKeys.length
                    recMetas.length (sumModelRecRules recMetas) pHead.tail
                  match pTail.ok with
                  | false => fail
                  | true =>
                    match insertSimpleModels st1.modelKeys typeKeys pTail.typeModels with
                    | none => fail
                    | some mk1 =>
                      match insertSimpleModels mk1 ctorKeys pTail.ctorModels with
                      | none => fail
                      | some mk2 =>
                        match insertRecAndIotaModels mk2 indLvls recMetas pTail.recModels pTail.iotas with
                        | none => fail
                        | some mk3 =>
                          match insertProjModelsIfPresent mk3 typeKeys ms pTail.tail with
                          | none => fail
                          | some mk4 =>
                            let st2 : LoadedEnv :=
                              { st1 with
                                adviceSet := addrSetInsertList st1.adviceSet pHead.advice
                                modelKeys := mk4
                                modelRecBlocks := addrDigestInsert st1.modelRecBlocks blockAddr recBlock }
                            let nextW := listAppendWorkItem (mkWorkItems false recDeps)
                              (mkWorkItems false pHead.advice)
                            { ok := true, st := st2, nextWork := nextW }
    | _ => { ok := true, st := st, nextWork := [] }

def loadBlockCachedPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (blockAddr : DigestWords) : Option (WConstant × LoadedEnv) :=
  match constTrieLookup st.consts blockAddr with
  | some existing => some (existing.c, st)
  | none =>
    match storeLookupBytesWords blockAddr store.consts with
    | none => none
    | some blkBytes =>
      if !digestWordsEq (hashWordsFn blkBytes) blockAddr then none
      else match parseWConstantExact blkBytes with
      | none => none
      | some blkC =>
        some (blkC, recordLoadedConst { addr := blockAddr, c := blkC, hintTag := 0 } st)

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

def finishAssumedRefsPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (rt : WRoleTable) (addr : DigestWords) (c : WConstant) (alreadyCached : Bool)
    (refInfo : WConstRefs) (refs : List DigestWords) (ownerDeps : List DigestWords)
    (st : LoadedEnv) (todo : List WorkItem) : CollectNodeStep :=
  let fail : CollectNodeStep := { ok := false, st := st, nextTodo := todo }
  let refsTree := buildIdxDigestTree refs
  match resolveRefAddrsTree refsTree refInfo.constRefs,
        resolveRefAddrsTree refsTree refInfo.blobRefs with
  | some cDeps, some bDeps =>
    match loadBlobsPure store hashWordsFn bDeps st.blobs with
    | none => fail
    | some blobs' =>
      let st1 : LoadedEnv :=
        if alreadyCached then { st with blobs := blobs' }
        else
          let hintTag := match c.info with
            | .defn d => if wDefKindEq d.kind .defn then storeLookupTagWords addr store.tags else 0
            | _ => 0
          recordLoadedConst { addr, c, hintTag } { st with blobs := blobs' }
      let implDeps := implicitDepsForAssumedConst rt addr refInfo.hasNatLit refInfo.hasStrLit
      let nextTodo :=
        listAppendWorkItem (mkWorkItems false ownerDeps)
          (listAppendWorkItem (mkWorkItems false cDeps)
            (listAppendWorkItem (mkWorkItems false implDeps)
              (.exit addr true :: todo)))
      { ok := true, st := st1, nextTodo := nextTodo }
  | _, _ => fail

def collectAssumedNodePure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (rt : WRoleTable) (ownedSet : AddrNatTrie) (addr : DigestWords) (c : WConstant)
    (alreadyCached : Bool) (st : LoadedEnv) (todo : List WorkItem) : CollectNodeStep :=
  let fail : CollectNodeStep := { ok := false, st := st, nextTodo := todo }
  let emptyRefs : WConstRefs :=
    { constRefs := [], constRefSet := .empty, blobRefs := [], blobRefSet := .empty,
      hasNatLit := false, hasStrLit := false }
  match c.info with
  | .quot _ =>
    let eqDeps := lookupRoleListAddrs rt [.eq]
    { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
      nextTodo := listAppendWorkItem (mkWorkItems false eqDeps) (.exit addr true :: todo) }
  | .axio _ =>
    if isQuotSoundKey (keyOfAddr rt addr) then
      let eqDeps := lookupRoleListAddrs rt [.eq]
      { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
        nextTodo := listAppendWorkItem (mkWorkItems false eqDeps) (.exit addr true :: todo) }
    else
      finishAssumedRefsPure store hashWordsFn rt addr c alreadyCached (usedRefIdxsOfAssumedWConst c) c.refs [] st todo
  | .iPrj _ blockAddr | .cPrj _ _ blockAddr =>
    { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
      nextTodo := .enter blockAddr false :: .exit addr true :: todo }
  | .rPrj idx blockAddr =>
    match basisKindOfRoleAddr? rt addr with
    | some _ =>
      { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
        nextTodo := .enter blockAddr false :: .exit addr true :: todo }
    | none =>
      match loadBlockCachedPure store hashWordsFn st blockAddr with
      | none => fail
      | some (blkC, st0) =>
        match blkC.info with
        | .muts ms =>
          if !mutsHasIndc ms then
            { ok := true, st := cacheAssumedSelf alreadyCached addr c st0,
              nextTodo := .enter blockAddr false :: .exit addr true :: todo }
          else match nthMutConst? idx ms with
          | some (.recr r) =>
            let rawTree := buildRawWExprTree blkC.sharing
            let refInfo := (collectWRecFollowShare rawTree { refs := emptyRefs, visitedShare := .empty } r).refs
            finishAssumedRefsPure store hashWordsFn rt addr c alreadyCached refInfo blkC.refs [blockAddr] st0 todo
          | _ => fail
        | _ =>
          { ok := true, st := cacheAssumedSelf alreadyCached addr c st0,
            nextTodo := .enter blockAddr false :: .exit addr true :: todo }
  | .dPrj idx blockAddr =>
    if addrSetContains ownedSet blockAddr || addrSetContains st.adviceSet blockAddr then
      { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
        nextTodo := .enter blockAddr false :: .exit addr true :: todo }
    else match loadBlockCachedPure store hashWordsFn st blockAddr with
    | none => fail
    | some (blkC, st0) =>
      match blkC.info with
      | .muts ms =>
        match nthMutConst? idx ms with
        | some (.defn d) =>
          let rawTree := buildRawWExprTree blkC.sharing
          let fs0 : FollowShareRefsRecur :=
            { refs := emptyRefs, recurIdxs := [], recurSet := .empty, visitedShare := .empty }
          let fs1 := collectWExprRefsAndRecurFollowShareFuel rawTree wExprDepthFuel fs0 d.typ
          let fs := match d.kind with
            | .defn => collectWExprRefsAndRecurFollowShareFuel rawTree wExprDepthFuel fs1 d.value
            | .thm | .opaq => fs1
          let refsTree := buildIdxDigestTree blkC.refs
          match resolveRefAddrsTree refsTree fs.refs.constRefs,
                resolveRefAddrsTree refsTree fs.refs.blobRefs with
          | some cDeps, some bDeps =>
            match loadBlobsPure store hashWordsFn bDeps st0.blobs with
            | none => fail
            | some blobs' =>
              match resolveRecurSiblingAddrs hashWordsFn blockAddr idx ms fs.recurIdxs with
              | none => fail
              | some recurDeps =>
                let st1 : LoadedEnv :=
                  match d.kind with
                  | .defn =>
                    let hintTag := storeLookupTagWords addr store.tags
                    recordLoadedConst { addr, c, hintTag } { st0 with blobs := blobs' }
                  | .thm | .opaq =>
                    if alreadyCached then { st0 with blobs := blobs' }
                    else recordLoadedConst { addr, c, hintTag := 0 } { st0 with blobs := blobs' }
                let implDeps := implicitDepsForAssumedConst rt addr fs.refs.hasNatLit fs.refs.hasStrLit
                let nextTodo :=
                  listAppendWorkItem (mkWorkItems false cDeps)
                    (listAppendWorkItem (mkWorkItems false recurDeps)
                      (listAppendWorkItem (mkWorkItems false implDeps)
                        (.exit addr true :: todo)))
                { ok := true, st := st1, nextTodo := nextTodo }
          | _, _ => fail
        | _ => fail
      | _ => fail
  | .muts ms =>
    if !mutsHasIndc ms then
      finishAssumedRefsPure store hashWordsFn rt addr c alreadyCached (usedRefIdxsOfAssumedWConst c) c.refs [] st todo
    else match findFirstIndc 0 ms with
    | none => fail
    | some (firstPos, firstInd) =>
      let firstKey := keyOfAddr rt (mutMemberProjAddr hashWordsFn addr firstPos (.indc firstInd))
      match basisKindOfKey? firstKey with
      | some _ =>
        { ok := true, st := cacheAssumedSelf alreadyCached addr c st, nextTodo := .exit addr true :: todo }
      | none =>
        let rawTree := buildRawWExprTree c.sharing
        let refInfo := (collectWIndMutsOnlyRefs rawTree { refs := emptyRefs, visitedShare := .empty } ms).refs
        finishAssumedRefsPure store hashWordsFn rt addr c alreadyCached refInfo c.refs [] st todo
  | .defn _ | .recr _ =>
    finishAssumedRefsPure store hashWordsFn rt addr c alreadyCached (usedRefIdxsOfAssumedWConst c) c.refs [] st todo

def collectPureFuel (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (rt : WRoleTable) (useAssumed strictOwned : Bool) (asmSet ownedSet : AddrNatTrie) :
    Nat → List WorkItem → AddrNatTrie → LoadedEnv → Option LoadedEnv
  | 0, _, _, _ => none
  | _, [], _, st => some { st with order := listReverseDigestWords st.order }
  | fuel + 1, item :: todo, visiting, st =>
    match item with
    | .exit addr isAssumed =>
      if addrSetContains st.orderSet addr then
        collectPureFuel store hashWordsFn rt useAssumed strictOwned asmSet ownedSet fuel todo visiting st
      else
        let assumed' := if isAssumed then addrSetInsert st.assumedSet addr else st.assumedSet
        collectPureFuel store hashWordsFn rt useAssumed strictOwned asmSet ownedSet fuel todo visiting
          { st with orderSet := addrSetInsert st.orderSet addr,
                    order := addr :: st.order,
                    assumedSet := assumed' }
    | .checkModel addr =>
      let mStep := loadModelAdvicePure store hashWordsFn rt addr st
      if !mStep.ok then none
      else
        collectPureFuel store hashWordsFn rt useAssumed strictOwned asmSet ownedSet fuel
          (listAppendWorkItem mStep.nextWork todo) visiting mStep.st
    | .enter addr enforceOwned =>
      let inAsm := addrSetContains asmSet addr
      let inOwned := addrSetContains ownedSet addr
      let inOwnedOrAdv := inOwned || addrSetContains st.adviceSet addr
      if enforceOwned && !inAsm && !inOwnedOrAdv then
        none
      else if addrSetContains st.orderSet addr || addrSetContains visiting addr then
        collectPureFuel store hashWordsFn rt useAssumed strictOwned asmSet ownedSet fuel todo visiting st
      else
        let isAssumed0 := useAssumed && !inOwnedOrAdv
        let loadedOpt : Option (WConstant × Bool) :=
          match constTrieLookup st.consts addr with
          | some existing => some (existing.c, true)
          | none =>
            match storeLookupBytesWords addr store.consts with
            | none => none
            | some cBytes =>
              if !digestWordsEq (hashWordsFn cBytes) addr then none
              else match parseWConstantExact cBytes with
              | none => none
              | some c => some (c, false)
        match loadedOpt with
        | none => none
        | some (c, alreadyCached) =>
          let isAssumed := isAssumed0 && !ownerInAdvice st.adviceSet c.info
          let visiting' := addrSetInsert visiting addr
          if isAssumed then
            let step := collectAssumedNodePure store hashWordsFn rt ownedSet addr c alreadyCached st todo
            if !step.ok then none
            else collectPureFuel store hashWordsFn rt useAssumed strictOwned asmSet ownedSet fuel
              step.nextTodo visiting' step.st
          else if wConstIsUnsafe c then none
          else
            let childEnforce := strictOwned && inOwned
            let refInfo := usedRefIdxsOfWConst c
            let refsTree := buildIdxDigestTree c.refs
            match resolveRefAddrsTree refsTree refInfo.constRefs,
                  resolveRefAddrsTree refsTree refInfo.blobRefs with
            | some cDeps, some bDeps =>
              match loadBlobsPure store hashWordsFn bDeps st.blobs with
              | none => none
              | some blobs' =>
                let st1 : LoadedEnv :=
                  if alreadyCached then { st with blobs := blobs' }
                  else
                    let hintTag := match c.info with
                      | .defn d => if wDefKindEq d.kind .defn then storeLookupTagWords addr store.tags else 0
                      | _ => 0
                    recordLoadedConst { addr, c, hintTag } { st with blobs := blobs' }
                let evLoad := loadEvProofsPure store hashWordsFn rt (evProofAddrsForDivMod rt addr) st1
                if !evLoad.ok then none
                else
                  let ownerDeps := constOwnerDeps c.info
                  let implDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
                  let isIndMuts := match c.info with
                    | .muts ms => mutsHasIndc ms
                    | _ => false
                  let tailTodo := if isIndMuts then .checkModel addr :: .exit addr false :: todo else .exit addr false :: todo
                  let extraRecOpt : Option (LoadedEnv × List DigestWords) :=
                    match c.info with
                    | .rPrj idx blockAddr =>
                      if !(useAssumed && !addrSetContains ownedSet blockAddr &&
                           !addrSetContains evLoad.st.adviceSet blockAddr) then some (evLoad.st, [])
                      else match basisKindOfRoleAddr? rt addr with
                      | some _ => some (evLoad.st, [])
                      | none =>
                        match loadBlockCachedPure store hashWordsFn evLoad.st blockAddr with
                        | none => none
                        | some (blkC, stB) =>
                          match blkC.info with
                          | .muts ms =>
                            if !mutsHasIndc ms then some (stB, [])
                            else match nthMutConst? idx ms with
                            | some (.recr r) =>
                              let emptyRefs : WConstRefs :=
                                { constRefs := [], constRefSet := .empty, blobRefs := [],
                                  blobRefSet := .empty, hasNatLit := false, hasStrLit := false }
                              let rawTree := buildRawWExprTree blkC.sharing
                              let rInfo := (collectWRecFollowShare rawTree { refs := emptyRefs, visitedShare := .empty } r).refs
                              let bRefsTree := buildIdxDigestTree blkC.refs
                              match resolveRefAddrsTree bRefsTree rInfo.constRefs,
                                    resolveRefAddrsTree bRefsTree rInfo.blobRefs with
                              | some rcDeps, some rbDeps =>
                                match loadBlobsPure store hashWordsFn rbDeps stB.blobs with
                                | none => none
                                | some blobsR =>
                                  let rImpl := implicitDepsForAssumedConst rt addr rInfo.hasNatLit rInfo.hasStrLit
                                  some ({ stB with blobs := blobsR }, listAppendDigestWords rcDeps rImpl)
                              | _, _ => none
                            | _ => none
                          | _ => some (stB, [])
                    | _ => some (evLoad.st, [])
                  match extraRecOpt with
                  | none => none
                  | some (stFin, extraDeps) =>
                    let nextTodo :=
                      listAppendWorkItem (mkWorkItems childEnforce ownerDeps)
                        (listAppendWorkItem (mkWorkItems childEnforce cDeps)
                          (listAppendWorkItem (mkWorkItems false implDeps)
                            (listAppendWorkItem (mkWorkItems false evLoad.childDeps)
                              (listAppendWorkItem (mkWorkItems false extraDeps) tailTodo))))
                    collectPureFuel store hashWordsFn rt useAssumed strictOwned asmSet ownedSet fuel
                      nextTodo visiting' stFin
            | _, _ => none

/-- Pure host-testable `Check` verification sharing 100% of `IxonWire`,
`buildDeclsFromLoaded`, and unmodified `Ix.Kernel.checkDeclsPure .verified`. -/
def verifyCheckPure (store : PureStore) (hashFn : ByteList → ByteList)
    (bindingAddr targetAddr : ByteList) : Option (Env .anon) :=
  let hashWordsFn := hashWordsOfFn hashFn
  let targetW := digestWordsOfByteList targetAddr
  match storeLookupBytes bindingAddr store.roles with
  | none => none
  | some rtBytes =>
    match byteListEq (hashFn rtBytes) bindingAddr with
    | false => none
    | true =>
      match parseWRoleTableExact rtBytes with
      | none => none
      | some rt =>
        match checkWRoleTable rt with
        | false => none
        | true =>
          match addrIsInertRole rt targetW with
          | true => none
          | false =>
            match collectPureFuel store hashWordsFn rt false false .empty .empty claimWalkFuel
                    [.enter targetW false] .empty default with
            | none => none
            | some st =>
              match buildDeclsFromLoaded rt hashWordsFn st with
              | none => none
              | some (ds, ev, preOk) =>
                match runCertifiedKernelTrie preOk ev ds with
                | none => none
                | some res => some res.2

/-- Pure host-testable `CheckEnv` verification sharing 100% of `IxonWire`,
`verifyAssumptionTreeWith`, `buildDeclsFromLoaded`, and unmodified `Ix.Kernel.checkDeclsPure .verified`. -/
def verifyCheckEnvPure (store : PureStore) (hashFn : ByteList → ByteList)
    (bindingAddr ownedRootAddr : ByteList) : Option (Env .anon) :=
  let hashWordsFn := hashWordsOfFn hashFn
  match storeLookupBytes bindingAddr store.roles with
  | none => none
  | some rtBytes =>
    match byteListEq (hashFn rtBytes) bindingAddr with
    | false => none
    | true =>
      match parseWRoleTableExact rtBytes with
      | none => none
      | some rt =>
        match checkWRoleTable rt with
        | false => none
        | true =>
          match storeLookupBytes ownedRootAddr store.trees with
          | none => none
          | some treeBytes =>
            match verifyAssumptionTreeWith hashFn ownedRootAddr treeBytes with
            | none => none
            | some .nil => none
            | some ownedLeaves =>
              let ownedList := byteListListToDigestList ownedLeaves
              match anyAddrIsInertRole rt ownedList with
              | true => none
              | false =>
                let ownedSet := addrSetOfDigestList .empty ownedList
                match collectPureFuel store hashWordsFn rt false true .empty ownedSet claimWalkFuel
                        (mkWorkItems true ownedList) .empty default with
                | none => none
                | some st =>
                  match buildDeclsFromLoaded rt hashWordsFn st with
                  | none => none
                  | some (ds, ev, preOk) =>
                    match runCertifiedKernelTrie preOk ev ds with
                    | none => none
                    | some res => some res.2

/-- Pure host-testable `CheckEnv` with optional assumption-frontier tree (exact compositional
twin of `verifyCheckEnvCircuit` using unified interleaved `runInterleaved`). -/
def verifyCheckEnvWithAsmPure (store : PureStore) (hashFn : ByteList → ByteList)
    (bindingAddr ownedRootAddr : ByteList) (asmRoot? : Option ByteList) : Option (Env .anon) :=
  let hashWordsFn := hashWordsOfFn hashFn
  match storeLookupBytes bindingAddr store.roles with
  | none => none
  | some rtBytes =>
    match byteListEq (hashFn rtBytes) bindingAddr with
    | false => none
    | true =>
      match parseWRoleTableExact rtBytes with
      | none => none
      | some rt =>
        match checkWRoleTable rt with
        | false => none
        | true =>
          match storeLookupBytes ownedRootAddr store.trees with
          | none => none
          | some treeBytes =>
            match verifyAssumptionTreeWith hashFn ownedRootAddr treeBytes with
            | none => none
            | some .nil => none
            | some ownedLeaves =>
              let ownedList := byteListListToDigestList ownedLeaves
              match anyAddrIsInertRole rt ownedList with
              | true => none
              | false =>
                let asmLeaves? : Option ByteListList :=
                  match asmRoot? with
                  | none => some .nil
                  | some asmRoot =>
                    match storeLookupBytes asmRoot store.trees with
                    | none => none
                    | some asmBytes => verifyAssumptionTreeWith hashFn asmRoot asmBytes
                match asmLeaves? with
                | none => none
                | some asmLeaves =>
                  let asmSet := addrSetOfDigestList .empty (byteListListToDigestList asmLeaves)
                  match anyDigestInSet asmSet ownedList with
                  | true => none
                  | false =>
                    let ownedSet := addrSetOfDigestList .empty ownedList
                    let hasAsm := asmRoot?.isSome
                    match collectPureFuel store hashWordsFn rt hasAsm hasAsm asmSet ownedSet claimWalkFuel
                            (mkWorkItems hasAsm ownedList) .empty default with
                    | none => none
                    | some st =>
                      match anyDigestInSet st.assumedSet ownedList with
                      | true => none
                      | false =>
                        match hasAsm with
                        | false =>
                          match buildDeclsFromLoaded rt hashWordsFn st with
                          | none => none
                          | some (ds, ev, preOk) =>
                            match runCertifiedKernelTrie preOk ev ds with
                            | none => none
                            | some res => some res.2
                        | true =>
                          match runInterleaved rt hashWordsFn st with
                          | none => none
                          | some res => some res.2

/-- Pure host-testable `Eval` verification sharing 100% of `IxonWire`,
`buildDeclsFromLoaded`, unmodified `Ix.Kernel.checkDeclsPure .verified`, and `evalNfFuel`. -/
def verifyEvalPure (store : PureStore) (hashFn : ByteList → ByteList)
    (bindingAddr inAddr outAddr : ByteList) : Option (Env .anon) :=
  let hashWordsFn := hashWordsOfFn hashFn
  let inW := digestWordsOfByteList inAddr
  let outW := digestWordsOfByteList outAddr
  match storeLookupBytes bindingAddr store.roles with
  | none => none
  | some rtBytes =>
    match byteListEq (hashFn rtBytes) bindingAddr with
    | false => none
    | true =>
      match parseWRoleTableExact rtBytes with
      | none => none
      | some rt =>
        match checkWRoleTable rt with
        | false => none
        | true =>
          match collectPureFuel store hashWordsFn rt false false .empty .empty claimWalkFuel
                  [.enter inW false, .enter outW false] .empty default with
          | none => none
          | some st =>
            match buildDeclsFromLoaded rt hashWordsFn st with
            | none => none
            | some (ds, ev, preOk) =>
              match runCertifiedKernelTrie preOk ev ds with
              | none => none
              | some (ctx, env) =>
                let inKey := keyOfAddr rt inW
                let outKey := keyOfAddr rt outW
                match finalFind? ctx.trie inKey, finalFind? ctx.trie outKey with
                | some (.defnInfo cvIn vIn _), some (.defnInfo cvOut vOut _) =>
                  match Nat.beq cvIn.levelParams.length cvOut.levelParams.length &&
                        exprErasePwEqFO cvIn.type cvOut.type with
                  | false => none
                  | true =>
                    match evalNfFuel ctx claimKernelFuel 0 vIn with
                    | some nf =>
                      match exprErasePwEqFO nf vOut with
                      | true => some env
                      | false => none
                    | none => none
                | some (.thmInfo cvIn vIn), some (.defnInfo cvOut vOut _) =>
                  match Nat.beq cvIn.levelParams.length cvOut.levelParams.length &&
                        exprErasePwEqFO cvIn.type cvOut.type with
                  | false => none
                  | true =>
                    match evalNfFuel ctx claimKernelFuel 0 vIn with
                    | some nf =>
                      match exprErasePwEqFO nf vOut with
                      | true => some env
                      | false => none
                    | none => none
                | _, _ => none

/-- Pure host-testable `Binding` verification sharing 100% of `IxonWire`,
`buildDeclsFromLoaded`, unmodified `Ix.Kernel.checkDeclsPure .verified`, and `checkRoleEquationsPure`. -/
def verifyBindingPure (store : PureStore) (hashFn : ByteList → ByteList)
    (bindingAddr : ByteList) : Option (Env .anon) :=
  let hashWordsFn := hashWordsOfFn hashFn
  match storeLookupBytes bindingAddr store.roles with
  | none => none
  | some rtBytes =>
    match byteListEq (hashFn rtBytes) bindingAddr with
    | false => none
    | true =>
      match parseWRoleTableExact rtBytes with
      | none => none
      | some rt =>
        match checkWRoleTable rt with
        | false => none
        | true =>
          let roleAddrs := bindingAddrs rt.bound
          let evAddrs := collectEvProofAddrs rt.evidence
          match collectPureFuel store hashWordsFn rt false false .empty .empty claimWalkFuel
                  (listAppendWorkItem (mkWorkItems false roleAddrs) (mkWorkItems false evAddrs))
                  .empty default with
          | none => none
          | some st =>
            match buildDeclsFromLoaded rt hashWordsFn st with
            | none => none
            | some (ds, ev, preOk) =>
              match runCertifiedKernelTrie preOk ev ds with
              | none => none
              | some (ctx, env) =>
                match checkRoleEquationsPure ctx rt ev with
                | true => some env
                | false => none

-- effPreForDecls: missing evidence BinderBlock (evPreOk = false) only taints natDivModNames decls
#guard
  let dOther : Declaration .anon :=
    .defnDecl { name := natAddName, levelParams := [], type := .sort .zero } (.sort .zero) (.regular 1)
  let dDiv : Declaration .anon :=
    .defnDecl { name := natDivName, levelParams := [], type := .sort .zero } (.sort .zero) (.regular 1)
  effPreForDecls true false [dOther] == true &&
  effPreForDecls true false [dDiv] == false &&
  effPreForDecls true true [dDiv] == true &&
  effPreForDecls false true [dOther] == false


/-! ## Section 8: Authenticated Witness Store (`AuthStore`) & Oracle-Indexed `verifyClaimWith`

Provides the **non-vacuous**, cryptographically authenticated semantic counterpart of
`verifyClaimCircuit` using real pure-Lean `Blake3.Pure.digest` (`blake3PureWords`) and
an explicit authenticated witness store `AuthStore` across all 7 host I/O channels
(`0`=claim, `1`=trees, `2`=consts, `3`=tags, `4`=blobs, `6`=roles, `7`=models).

Unlike the dummy Fir elaboration anchors in `Wire.lean:1230-1305` (which are rewritten
away by `CompressionIntrinsics.lowerCompressionProgram`), `verifyClaimWith S d0..d7`:
* looks up the claim bytes at `S.claim ⟨d0..d7⟩` and checks `blake3PureWords claimBytes = ⟨d0..d7⟩`;
* authenticates every role table (`S.roles`), constant (`S.consts`), literal blob (`S.blobs`),
  and Merkle assumption tree (`S.trees`) under real `Blake3.Pure.digest`;
* dispatches all 6 valid claim variants (`Eval`, `Check`, `CheckEnv`, `Reveal`, `Contains`,
  `Binding`) with 100% algorithmic parity with `verifyClaimCircuit`;
* is constructively satisfiable (`verifyClaimWith S d0..d7 = 1` inhabited in `Soundness.lean`
  and tested on real `IxonFixtures` in `Fixtures.lean`). -/

/-- Real pure-Lean 32-byte BLAKE3 digest of a `ByteList` via `Blake3.Pure.digest`. -/
def blake3PureBytes (bs : ByteList) : ByteList :=
  byteListOfUInt8List (Blake3.Pure.digest (byteListToUInt8List bs)).toList

/-- Real pure-Lean 8-word little-endian BLAKE3 digest of a `ByteList`. -/
def blake3PureWords (bs : ByteList) : DigestWords :=
  digestWordsOfByteList (blake3PureBytes bs)

theorem blake3PureWords_allLt32 (bs : ByteList) : (blake3PureWords bs).allLt32 :=
  parseAddrWords_ofUInt8List_allLt32 (Blake3.Pure.digest (byteListToUInt8List bs)).toList

/-- **Authenticated witness store (`AuthStore`)** for `IxVM::verify_claim`:
maps each 8-word `DigestWords` key to witness bytes/tags across all 7 host channels,
carrying real `Blake3.Pure.digest` authenticity invariants (`claimAuth`, `constAuth`,
`blobAuth`, `roleAuth`) and `< 2^56` range bounds on channel-3 reducibility tags. -/
structure AuthStore where
  claim  : DigestWords → Option ByteList
  trees  : DigestWords → Option ByteList
  consts : DigestWords → Option ByteList
  tags   : DigestWords → Nat
  blobs  : DigestWords → Option ByteList
  roles  : DigestWords → Option ByteList
  models : DigestWords → Option ByteList
  claimAuth : ∀ k bs, claim k = some bs → blake3PureWords bs = k
  constAuth : ∀ k bs, consts k = some bs → blake3PureWords bs = k
  blobAuth  : ∀ k bs, blobs k = some bs → blake3PureWords bs = k
  roleAuth  : ∀ k bs, roles k = some bs → blake3PureWords bs = k
  tagBound  : ∀ k, tags k < 2 ^ 56

/-- The empty `AuthStore`. -/
def AuthStore.empty : AuthStore where
  claim := fun _ => none
  trees := fun _ => none
  consts := fun _ => none
  tags := fun _ => 0
  blobs := fun _ => none
  roles := fun _ => none
  models := fun _ => none
  claimAuth := fun _ _ h => nomatch h
  constAuth := fun _ _ h => nomatch h
  blobAuth := fun _ _ h => nomatch h
  roleAuth := fun _ _ h => nomatch h
  tagBound := fun _ => by decide

/-- Lookup in a finite `DigestWords × ByteList` association list. -/
def assocLookupBytes (k : DigestWords) : List (DigestWords × ByteList) → Option ByteList
  | [] => none
  | (a, v) :: rest => if digestWordsEq a k then some v else assocLookupBytes k rest

/-- Authenticated lookup in a finite `DigestWords × ByteList` list: returns `some bs`
only when `blake3PureWords bs = k`. -/
def assocLookupAuth (k : DigestWords) (xs : List (DigestWords × ByteList)) : Option ByteList :=
  match assocLookupBytes k xs with
  | none => none
  | some bs => if digestWordsEq (blake3PureWords bs) k then some bs else none

theorem assocLookupAuth_sound {k : DigestWords} {xs : List (DigestWords × ByteList)}
    {bs : ByteList} (h : assocLookupAuth k xs = some bs) :
    blake3PureWords bs = k := by
  unfold assocLookupAuth at h
  cases hl : assocLookupBytes k xs with
  | none => rw [hl] at h; cases h
  | some v =>
    rw [hl] at h
    dsimp only at h
    cases heq : digestWordsEq (blake3PureWords v) k with
    | false => rw [heq] at h; cases h
    | true =>
      rw [heq] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact (digestWordsEq_iff (blake3PureWords v) k).mp heq

/-- Bounded `< 2^56` lookup in a finite `DigestWords × Nat` tag list. -/
def assocLookupTagBounded (k : DigestWords) : List (DigestWords × Nat) → Nat
  | [] => 0
  | (a, v) :: rest =>
    if digestWordsEq a k then
      if v < 2 ^ 56 then v else 0
    else assocLookupTagBounded k rest

theorem assocLookupTagBounded_lt (k : DigestWords) :
    ∀ xs : List (DigestWords × Nat), assocLookupTagBounded k xs < 2 ^ 56
  | [] => by simp [assocLookupTagBounded]
  | (a, v) :: rest => by
    unfold assocLookupTagBounded
    split
    · split
      · assumption
      · decide
    · exact assocLookupTagBounded_lt k rest

/-- Build an authenticated `AuthStore` from finite association lists (filtering every
hash-addressed channel through `blake3PureWords` and clamping tags `< 2^56`). -/
def AuthStore.ofFinite
    (claims trees consts blobs roles models : List (DigestWords × ByteList) := [])
    (tags : List (DigestWords × Nat) := []) : AuthStore where
  claim := fun k => assocLookupAuth k claims
  trees := fun k => assocLookupBytes k trees
  consts := fun k => assocLookupAuth k consts
  tags := fun k => assocLookupTagBounded k tags
  blobs := fun k => assocLookupAuth k blobs
  roles := fun k => assocLookupAuth k roles
  models := fun k => assocLookupBytes k models
  claimAuth := fun _ _ h => assocLookupAuth_sound h
  constAuth := fun _ _ h => assocLookupAuth_sound h
  blobAuth := fun _ _ h => assocLookupAuth_sound h
  roleAuth := fun _ _ h => assocLookupAuth_sound h
  tagBound := fun k => assocLookupTagBounded_lt k tags

/-- Convert a `PureStore` (together with an optional claim key/bytes pair) into an
authenticated `AuthStore` verified under real `Blake3.Pure.digest`. -/
def AuthStore.ofPureStore (ps : PureStore) (claimEntry? : Option (DigestWords × ByteList) := none) :
    AuthStore :=
  let liftBytes (xs : List (ByteList × ByteList)) : List (DigestWords × ByteList) :=
    xs.map fun (k, v) => (digestWordsOfByteList k, v)
  let liftTags (xs : List (ByteList × Nat)) : List (DigestWords × Nat) :=
    xs.map fun (k, v) => (digestWordsOfByteList k, v)
  let claims := match claimEntry? with
    | some e => [e]
    | none => [(blake3PureWords ps.claimBytes, ps.claimBytes)]
  AuthStore.ofFinite
    (claims := claims)
    (trees := liftBytes ps.trees)
    (consts := liftBytes ps.consts)
    (blobs := liftBytes ps.blobs)
    (roles := liftBytes ps.roles)
    (models := liftBytes ps.models)
    (tags := liftTags ps.tags)

/-! ### 8.1 Authenticated Merkle `AssumptionTree` & `Contains` (Variant 7) -/

/-- Structural binary Merkle tree for Ixon `AssumptionTree` blobs (`0`=leaf, `1`=pad, `2`=node). -/
inductive AssumptionMerkleTree where
  | leaf (addr : DigestWords)
  | pad
  | node (left right : AssumptionMerkleTree)
  deriving BEq, DecidableEq, Repr

/-- Pure BLAKE3 Merkle root of an `AssumptionMerkleTree` (`0x00 || leaf32`,
`0^32` for pad, `0x01 || left32 || right32` for internal nodes). -/
def merkleRootBlake3Pure : AssumptionMerkleTree → DigestWords
  | .leaf a => blake3PureWords (.cons 0 (digestWordsToByteList a))
  | .pad => zeroDigestWords
  | .node l r =>
    blake3PureWords (.cons 1 (prependDigestWords (merkleRootBlake3Pure l)
      (digestWordsToByteList (merkleRootBlake3Pure r))))

/-- Ordered list of leaf addresses stored in an `AssumptionMerkleTree`. -/
def AssumptionMerkleTree.leaves : AssumptionMerkleTree → List DigestWords
  | .leaf a => [a]
  | .pad => []
  | .node l r => l.leaves ++ r.leaves

/-- Real pure-Lean BLAKE3 leaf hash (`0x00 || addr32`). -/
def hashLeaf33Pure (a : DigestWords) : DigestWords :=
  blake3PureWords (.cons 0 (digestWordsToByteList a))

/-- Real pure-Lean BLAKE3 internal node hash (`0x01 || l32 || r32`). -/
def hashNode65Pure (l r : DigestWords) : DigestWords :=
  blake3PureWords (.cons 1 (prependDigestWords l (digestWordsToByteList r)))

/-- Oracle-indexed `AssumptionTree` body parser using real `Blake3.Pure.digest`
(100% algorithmic mirror of `parseATreeBodyCircuit`). -/
def parseATreeBodyPure : Nat → ByteList → ParseATreeWords
  | 0, s => { ok := false, rootHash := zeroDigestWords, leaves := .nil, rest := s }
  | fuel + 1, s =>
    let fail : ParseATreeWords := { ok := false, rootHash := zeroDigestWords, leaves := .nil, rest := s }
    match s with
    | .nil => fail
    | .cons tag rest =>
      match Nat.beq tag 0 with
      | true =>
        let pA := parseAddrWords rest
        match pA.ok with
        | false => fail
        | true =>
          let h := hashLeaf33Pure pA.addr
          { ok := true, rootHash := h, leaves := .cons pA.addr .nil, rest := pA.rest }
      | false =>
        match Nat.beq tag 1 with
        | true => { ok := true, rootHash := zeroDigestWords, leaves := .nil, rest := rest }
        | false =>
          match Nat.beq tag 2 with
          | false => fail
          | true =>
            let pL := parseATreeBodyPure fuel rest
            match pL.ok with
            | false => fail
            | true =>
              let pR := parseATreeBodyPure fuel pL.rest
              match pR.ok with
              | false => fail
              | true =>
                let h := hashNode65Pure pL.rootHash pR.rootHash
                { ok := true, rootHash := h,
                  leaves := digestWordsListAppend pL.leaves pR.leaves, rest := pR.rest }

/-- Every successful `parseATreeBodyPure` parse witnesses a concrete `AssumptionMerkleTree`
whose pure BLAKE3 Merkle root equals `rootHash` and whose leaves match `leaves`. -/
theorem parseATreeBodyPure_merkle :
    ∀ (fuel : Nat) (s : ByteList),
      (parseATreeBodyPure fuel s).ok = true →
      ∃ t : AssumptionMerkleTree,
        merkleRootBlake3Pure t = (parseATreeBodyPure fuel s).rootHash ∧
        t.leaves = digestWordsListToList (parseATreeBodyPure fuel s).leaves
  | 0, s, h => by simp [parseATreeBodyPure] at h
  | fuel + 1, s, h => by
    unfold parseATreeBodyPure at h ⊢
    cases s with
    | nil => simp at h
    | cons tag rest =>
      dsimp only at h ⊢
      cases ht0 : Nat.beq tag 0 with
      | true =>
        simp only [ht0] at h ⊢
        cases ha : (parseAddrWords rest).ok with
        | false => simp [ha] at h
        | true =>
          simp only [ha] at h ⊢
          exact ⟨.leaf (parseAddrWords rest).addr, rfl, rfl⟩
      | false =>
        simp only [ht0] at h ⊢
        cases ht1 : Nat.beq tag 1 with
        | true =>
          simp only [ht1] at h ⊢
          exact ⟨.pad, rfl, rfl⟩
        | false =>
          simp only [ht1] at h ⊢
          cases ht2 : Nat.beq tag 2 with
          | false => simp [ht2] at h
          | true =>
            simp only [ht2] at h ⊢
            cases hl : (parseATreeBodyPure fuel rest).ok with
            | false => simp [hl] at h
            | true =>
              simp only [hl] at h ⊢
              cases hr : (parseATreeBodyPure fuel (parseATreeBodyPure fuel rest).rest).ok with
              | false => simp [hr] at h
              | true =>
                simp only [hr] at h ⊢
                obtain ⟨tL, hrL, hlL⟩ := parseATreeBodyPure_merkle fuel rest hl
                obtain ⟨tR, hrR, hlR⟩ := parseATreeBodyPure_merkle fuel (parseATreeBodyPure fuel rest).rest hr
                refine ⟨.node tL tR, ?_, ?_⟩
                · simp only [merkleRootBlake3Pure, hashNode65Pure, hrL, hrR]
                · simp only [AssumptionMerkleTree.leaves, hlL, hlR, digestWordsListToList_append]

/-- Load and authenticate a channel-1 `AssumptionTree` from `S : AuthStore`
(exact mirror of `loadAssumptionTreeCircuit`). -/
def loadAssumptionTreeWith (S : AuthStore) (rootAddr : DigestWords) : ParseATreeLoad :=
  match S.trees rootAddr with
  | none => { ok := false, leaves := .nil }
  | some rawBytes =>
    match rawBytes with
    | .nil => { ok := false, leaves := .nil }
    | .cons tag rest =>
      match Nat.beq tag 226 with
      | false => { ok := false, leaves := .nil }
      | true =>
        let p := parseATreeBodyPure wireParseFuel rest
        match p.ok with
        | false => { ok := false, leaves := .nil }
        | true =>
          match p.rest with
          | .cons _ _ => { ok := false, leaves := .nil }
          | .nil =>
            match digestWordsEq p.rootHash rootAddr with
            | true => { ok := true, leaves := p.leaves }
            | false => { ok := false, leaves := .nil }

/-- Oracle-indexed Variant 7 (`Contains`) verifier over `S : AuthStore`. -/
def verifyContainsWith (S : AuthStore) (validator : Nat) (payload : ByteList) : Nat :=
  match Nat.beq validator 0 with
  | false => 0
  | true =>
    let pTree := parseAddrWords payload
    match pTree.ok with
    | false => 0
    | true =>
      let pTarget := parseAddrWords pTree.rest
      match pTarget.ok with
      | false => 0
      | true =>
        match pTarget.rest with
        | .cons _ _ => 0
        | .nil =>
          let tRes := loadAssumptionTreeWith S pTree.addr
          match tRes.ok with
          | false => 0
          | true =>
            match digestWordsInList pTarget.addr tRes.leaves with
            | true => 1
            | false => 0

/-! ### 8.2 Authenticated `Reveal` (Variant 6) -/

/-- Oracle-indexed Variant 6 (`Reveal`) verifier over `S : AuthStore` using real
`blake3PureWords` (exact mirror of `verifyRevealCircuit`). -/
def verifyRevealWith (S : AuthStore) (validator : Nat) (payload : ByteList) : Nat :=
  match Nat.beq validator 0 with
  | false => 0
  | true =>
    let pComm := parseAddrWords payload
    match pComm.ok with
    | false => 0
    | true =>
      let pInfo := parseRevealInfo pComm.rest
      match pInfo.ok with
      | false => 0
      | true =>
        let pBind := parseOptAddrWords pInfo.rest
        match pBind.ok with
        | false => 0
        | true =>
          match pBind.rest with
          | .cons _ _ => 0
          | .nil =>
            match S.consts pComm.addr with
            | none => 0
            | some cBytes =>
              match digestWordsEq (blake3PureWords cBytes) pComm.addr with
              | false => 0
              | true =>
                match verifyRevealStreamWith blake3PureWords cBytes pInfo.val pBind.hasAddr pBind.addr with
                | true => 1
                | false => 0

/-! ### 8.3 Authenticated Collector & Kernel-Checked Variants (`Check`, `CheckEnv`, `Eval`, `Binding`) -/

/-- Load and authenticate a channel-6 `RoleTable` from `S : AuthStore`. -/
def loadRoleTableWith (S : AuthStore) (bindingAddr : DigestWords) : Option WRoleTable :=
  match S.roles bindingAddr with
  | none => none
  | some bs =>
    match digestWordsEq (blake3PureWords bs) bindingAddr with
    | false => none
    | true =>
      match parseWRoleTableExact bs with
      | none => none
      | some rt =>
        match checkWRoleTable rt with
        | true => some rt
        | false => none

/-- Authenticate optional user-axioms tree on channel 1 via `S : AuthStore`. -/
def axiomsTreeOkWith (S : AuthStore) (hasAxioms : Bool) (axiomsAddr : DigestWords) : Bool :=
  match hasAxioms with
  | false => true
  | true => (loadAssumptionTreeWith S axiomsAddr).ok

def constHintTagWith (S : AuthStore) (addr : DigestWords) : WConstInfo → Nat
  | .defn d =>
    match d.kind with
    | .defn => S.tags addr
    | .opaq => 0
    | .thm => 0
  | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts _ => 0

def loadBlobsWith (S : AuthStore) : List DigestWords → BlobTrie → Option BlobTrie
  | [], acc => some acc
  | a :: rest, acc =>
    match blobTrieLookup acc a with
    | some _ => loadBlobsWith S rest acc
    | none =>
      match S.blobs a with
      | none => none
      | some bs =>
        match digestWordsEq (blake3PureWords bs) a with
        | false => none
        | true => loadBlobsWith S rest (blobTrieInsert acc a bs)

def loadOneEvConstWith (S : AuthStore) (rt : WRoleTable) (addr : DigestWords)
    (st : LoadedEnv) : EvProofLoad :=
  let loadedOpt : Option (WConstant × Bool) :=
    match constTrieLookup st.consts addr with
    | some existing => some (existing.c, true)
    | none =>
      match S.consts addr with
      | none => none
      | some cBytes =>
        match digestWordsEq (blake3PureWords cBytes) addr with
        | false => none
        | true =>
          match parseWConstantExact cBytes with
          | none => none
          | some c => some (c, false)
  match loadedOpt with
  | none => { ok := false, st := st, childDeps := [] }
  | some (c, alreadyCached) =>
    match wConstIsUnsafe c with
    | true => { ok := false, st := st, childDeps := [] }
    | false =>
      let refInfo := usedRefIdxsOfWConst c
      let refsTree := buildIdxDigestTree c.refs
      match resolveRefAddrsTree refsTree refInfo.constRefs with
      | none => { ok := false, st := st, childDeps := [] }
      | some cDeps =>
        match resolveRefAddrsTree refsTree refInfo.blobRefs with
        | none => { ok := false, st := st, childDeps := [] }
        | some bDeps =>
          match loadBlobsWith S bDeps st.blobs with
          | none => { ok := false, st := st, childDeps := [] }
          | some blobs' =>
            let st1 : LoadedEnv :=
              match alreadyCached with
              | true => { st with blobs := blobs' }
              | false =>
                let hintTag := constHintTagWith S addr c.info
                recordLoadedConst { addr, c, hintTag } { st with blobs := blobs' }
            let litDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
            let baseDeps := listAppendDigestWords cDeps litDeps
            match c.info with
            | .dPrj _ blk =>
              let blkOpt : Option (WConstant × Bool) :=
                match constTrieLookup st1.consts blk with
                | some existing => some (existing.c, true)
                | none =>
                  match S.consts blk with
                  | none => none
                  | some blkBytes =>
                    match digestWordsEq (blake3PureWords blkBytes) blk with
                    | false => none
                    | true =>
                      match parseWConstantExact blkBytes with
                      | none => none
                      | some bc => some (bc, false)
              match blkOpt with
              | none => { ok := false, st := st1, childDeps := [] }
              | some (bc, blkCached) =>
                match wConstIsUnsafe bc with
                | true => { ok := false, st := st1, childDeps := [] }
                | false =>
                  let bRefInfo := usedRefIdxsOfWConst bc
                  let bRefsTree := buildIdxDigestTree bc.refs
                  match resolveRefAddrsTree bRefsTree bRefInfo.constRefs with
                  | none => { ok := false, st := st1, childDeps := [] }
                  | some bcDeps =>
                    match resolveRefAddrsTree bRefsTree bRefInfo.blobRefs with
                    | none => { ok := false, st := st1, childDeps := [] }
                    | some bbDeps =>
                      match loadBlobsWith S bbDeps st1.blobs with
                      | none => { ok := false, st := st1, childDeps := [] }
                      | some blobs2 =>
                        let st2 : LoadedEnv :=
                          match blkCached with
                          | true => { st1 with blobs := blobs2 }
                          | false =>
                            recordLoadedConst { addr := blk, c := bc, hintTag := 0 }
                              { st1 with blobs := blobs2 }
                        let bLitDeps := implicitDepsForConst rt blk bRefInfo.hasNatLit bRefInfo.hasStrLit
                        { ok := true, st := st2,
                          childDeps := listAppendDigestWords baseDeps (listAppendDigestWords bcDeps bLitDeps) }
            | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .muts _ =>
              { ok := true, st := st1, childDeps := baseDeps }

def loadEvProofsWith (S : AuthStore) (rt : WRoleTable) : List DigestWords → LoadedEnv → EvProofLoad
  | [], st => { ok := true, st := st, childDeps := [] }
  | pAddr :: rest, st =>
    let r1 := loadOneEvConstWith S rt pAddr st
    match r1.ok with
    | false => { ok := false, st := st, childDeps := [] }
    | true =>
      let r2 := loadEvProofsWith S rt rest r1.st
      match r2.ok with
      | false => { ok := false, st := st, childDeps := [] }
      | true => { ok := true, st := r2.st, childDeps := listAppendDigestWords r1.childDeps r2.childDeps }

def loadModelAdviceWith (S : AuthStore) (rt : WRoleTable) (blockAddr : DigestWords)
    (st : LoadedEnv) : ModelAdviceStep :=
  let fail : ModelAdviceStep := { ok := false, st := st, nextWork := [] }
  match constTrieLookup st.consts blockAddr with
  | none => fail
  | some lc =>
    match lc.c.info with
    | .muts ms =>
      match blockIsModeled blake3PureWords st blockAddr lc.c ms with
      | false => { ok := true, st := st, nextWork := [] }
      | true =>
        match S.models blockAddr with
        | none => fail
        | some .nil => fail
        | some payloadBytes =>
          let pHead := parseModelPayloadHead payloadBytes
          match pHead.ok with
          | false => fail
          | true =>
            let recBlock := pHead.recBlock
            let recLoad : Option (WConstant × LoadedEnv × List DigestWords) :=
              match constTrieLookup st.consts recBlock with
              | some existing =>
                let rRefInfo := usedRefIdxsOfWConst existing.c
                let rRefsTree := buildIdxDigestTree existing.c.refs
                match resolveRefAddrsTree rRefsTree rRefInfo.constRefs with
                | none => none
                | some rcDeps =>
                  let rImpl := implicitDepsForConst rt recBlock rRefInfo.hasNatLit rRefInfo.hasStrLit
                  some (existing.c, st, listAppendDigestWords rcDeps rImpl)
              | none =>
                match S.consts recBlock with
                | none => none
                | some recBytes =>
                  match digestWordsEq (blake3PureWords recBytes) recBlock with
                  | false => none
                  | true =>
                    match parseWConstantExact recBytes with
                    | none => none
                    | some recC =>
                      match wConstIsUnsafe recC with
                      | true => none
                      | false =>
                        let rRefInfo := usedRefIdxsOfWConst recC
                        let rRefsTree := buildIdxDigestTree recC.refs
                        match resolveRefAddrsTree rRefsTree rRefInfo.constRefs with
                        | none => none
                        | some rcDeps =>
                          match resolveRefAddrsTree rRefsTree rRefInfo.blobRefs with
                          | none => none
                          | some rbDeps =>
                            match loadBlobsWith S rbDeps st.blobs with
                            | none => none
                            | some blobs' =>
                              let recLC : LoadedConst := { addr := recBlock, c := recC, hintTag := 0 }
                              let st1 := recordLoadedConst recLC { st with blobs := blobs' }
                              let rImpl := implicitDepsForConst rt recBlock rRefInfo.hasNatLit rRefInfo.hasStrLit
                              some (recC, st1, listAppendDigestWords rcDeps rImpl)
            match recLoad with
            | none => fail
            | some (recC, st1, recDeps) =>
              match findFirstIndc 0 ms with
              | none => fail
              | some (_, firstInd) =>
                let indLvls := firstInd.lvls
                match collectRecBlockMeta rt blake3PureWords recBlock indLvls recC with
                | none => fail
                | some recMetas =>
                  let (typeKeys, ctorKeys) := collectBlockTypeAndCtorKeysAux rt blake3PureWords blockAddr 0 ms
                  let pTail := parseModelPayloadTail typeKeys.length ctorKeys.length
                    recMetas.length (sumModelRecRules recMetas) pHead.tail
                  match pTail.ok with
                  | false => fail
                  | true =>
                    match insertSimpleModels st1.modelKeys typeKeys pTail.typeModels with
                    | none => fail
                    | some mk1 =>
                      match insertSimpleModels mk1 ctorKeys pTail.ctorModels with
                      | none => fail
                      | some mk2 =>
                        match insertRecAndIotaModels mk2 indLvls recMetas pTail.recModels pTail.iotas with
                        | none => fail
                        | some mk3 =>
                          match insertProjModelsIfPresent mk3 typeKeys ms pTail.tail with
                          | none => fail
                          | some mk4 =>
                            let st2 : LoadedEnv :=
                              { st1 with
                                adviceSet := addrSetInsertList st1.adviceSet pHead.advice
                                modelKeys := mk4
                                modelRecBlocks := addrDigestInsert st1.modelRecBlocks blockAddr recBlock }
                            let nextW := listAppendWorkItem (mkWorkItems false recDeps)
                              (mkWorkItems false pHead.advice)
                            { ok := true, st := st2, nextWork := nextW }
    | _ => { ok := true, st := st, nextWork := [] }

def collectOwnedSetWithFuel (S : AuthStore) (rt : WRoleTable) (asmSet : AddrNatTrie) :
    Nat → List DigestWords → AddrNatTrie → LoadedEnv → Option (AddrNatTrie × LoadedEnv)
  | 0, _, _, _ => none
  | _, [], ownedSet, st => some (ownedSet, st)
  | fuel + 1, addr :: todo, ownedSet, st =>
    match addrSetContains asmSet addr || addrSetContains ownedSet addr with
    | true => collectOwnedSetWithFuel S rt asmSet fuel todo ownedSet st
    | false =>
      let loadedOpt : Option (WConstant × Bool) :=
        match constTrieLookup st.consts addr with
        | some existing => some (existing.c, true)
        | none =>
          match S.consts addr with
          | none => none
          | some cBytes =>
            match digestWordsEq (blake3PureWords cBytes) addr with
            | false => none
            | true =>
              match parseWConstantExact cBytes with
              | none => none
              | some c => some (c, false)
      match loadedOpt with
      | none => none
      | some (c, alreadyCached) =>
        match wConstIsUnsafe c with
        | true => none
        | false =>
          let refInfo := usedRefIdxsOfWConst c
          let refsTree := buildIdxDigestTree c.refs
          match resolveRefAddrsTree refsTree refInfo.constRefs with
          | none => none
          | some cDeps =>
            let st1 : LoadedEnv :=
              match alreadyCached with
              | true => st
              | false =>
                let hintTag := constHintTagWith S addr c.info
                recordLoadedConst { addr, c, hintTag } st
            let ownerDeps := constOwnerDeps c.info
            let implDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
            let nextTodo := listAppendDigestWords ownerDeps
              (listAppendDigestWords cDeps (listAppendDigestWords implDeps todo))
            collectOwnedSetWithFuel S rt asmSet fuel nextTodo (addrSetInsert ownedSet addr) st1

def loadBlockCachedWith (S : AuthStore) (st : LoadedEnv) (blockAddr : DigestWords) :
    Option (WConstant × LoadedEnv) :=
  match constTrieLookup st.consts blockAddr with
  | some existing => some (existing.c, st)
  | none =>
    match S.consts blockAddr with
    | none => none
    | some blkBytes =>
      match digestWordsEq (blake3PureWords blkBytes) blockAddr with
      | false => none
      | true =>
        match parseWConstantExact blkBytes with
        | none => none
        | some blkC =>
          some (blkC, recordLoadedConst { addr := blockAddr, c := blkC, hintTag := 0 } st)

def finishAssumedRefsWith (S : AuthStore) (rt : WRoleTable) (addr : DigestWords) (c : WConstant)
    (alreadyCached : Bool) (refInfo : WConstRefs) (refs : List DigestWords)
    (ownerDeps : List DigestWords) (st : LoadedEnv) (todo : List WorkItem) : CollectNodeStep :=
  let fail : CollectNodeStep := { ok := false, st := st, nextTodo := todo }
  let refsTree := buildIdxDigestTree refs
  match resolveRefAddrsTree refsTree refInfo.constRefs with
  | none => fail
  | some cDeps =>
    match resolveRefAddrsTree refsTree refInfo.blobRefs with
    | none => fail
    | some bDeps =>
      match loadBlobsWith S bDeps st.blobs with
      | none => fail
      | some blobs' =>
        let st1 : LoadedEnv :=
          match alreadyCached with
          | true => { st with blobs := blobs' }
          | false =>
            let hintTag := constHintTagWith S addr c.info
            recordLoadedConst { addr, c, hintTag } { st with blobs := blobs' }
        let implDeps := implicitDepsForAssumedConst rt addr refInfo.hasNatLit refInfo.hasStrLit
        let nextTodo :=
          listAppendWorkItem (mkWorkItems false ownerDeps)
            (listAppendWorkItem (mkWorkItems false cDeps)
              (listAppendWorkItem (mkWorkItems false implDeps)
                (.exit addr true :: todo)))
        { ok := true, st := st1, nextTodo := nextTodo }

def collectAssumedNodeWith (S : AuthStore) (rt : WRoleTable) (ownedSet : AddrNatTrie)
    (addr : DigestWords) (c : WConstant) (alreadyCached : Bool)
    (st : LoadedEnv) (todo : List WorkItem) : CollectNodeStep :=
  let fail : CollectNodeStep := { ok := false, st := st, nextTodo := todo }
  let emptyRefs : WConstRefs :=
    { constRefs := [], constRefSet := .empty, blobRefs := [], blobRefSet := .empty,
      hasNatLit := false, hasStrLit := false }
  match c.info with
  | .quot _ =>
    let eqDeps := lookupRoleListAddrs rt [.eq]
    { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
      nextTodo := listAppendWorkItem (mkWorkItems false eqDeps) (.exit addr true :: todo) }
  | .axio _ =>
    match isQuotSoundKey (keyOfAddr rt addr) with
    | true =>
      let eqDeps := lookupRoleListAddrs rt [.eq]
      { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
        nextTodo := listAppendWorkItem (mkWorkItems false eqDeps) (.exit addr true :: todo) }
    | false =>
      finishAssumedRefsWith S rt addr c alreadyCached (usedRefIdxsOfAssumedWConst c) c.refs [] st todo
  | .iPrj _ blockAddr =>
    { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
      nextTodo := .enter blockAddr false :: .exit addr true :: todo }
  | .cPrj _ _ blockAddr =>
    { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
      nextTodo := .enter blockAddr false :: .exit addr true :: todo }
  | .rPrj idx blockAddr =>
    match basisKindOfRoleAddr? rt addr with
    | some _ =>
      { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
        nextTodo := .enter blockAddr false :: .exit addr true :: todo }
    | none =>
      match loadBlockCachedWith S st blockAddr with
      | none => fail
      | some (blkC, st0) =>
        match blkC.info with
        | .muts ms =>
          match mutsHasIndc ms with
          | false =>
            { ok := true, st := cacheAssumedSelf alreadyCached addr c st0,
              nextTodo := .enter blockAddr false :: .exit addr true :: todo }
          | true =>
            match nthMutConst? idx ms with
            | some (.recr r) =>
              let rawTree := buildRawWExprTree blkC.sharing
              let fs0 : FollowShareRefs := { refs := emptyRefs, visitedShare := .empty }
              let refInfo := (collectWRecFollowShare rawTree fs0 r).refs
              finishAssumedRefsWith S rt addr c alreadyCached refInfo blkC.refs [blockAddr] st0 todo
            | some (.indc _) | some (.defn _) | none => fail
        | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. =>
          { ok := true, st := cacheAssumedSelf alreadyCached addr c st0,
            nextTodo := .enter blockAddr false :: .exit addr true :: todo }
  | .dPrj idx blockAddr =>
    match addrSetContains ownedSet blockAddr || addrSetContains st.adviceSet blockAddr with
    | true =>
      { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
        nextTodo := .enter blockAddr false :: .exit addr true :: todo }
    | false =>
      match loadBlockCachedWith S st blockAddr with
      | none => fail
      | some (blkC, st0) =>
        match blkC.info with
        | .muts ms =>
          match nthMutConst? idx ms with
          | some (.defn d) =>
            let rawTree := buildRawWExprTree blkC.sharing
            let fs0 : FollowShareRefsRecur :=
              { refs := emptyRefs, recurIdxs := [], recurSet := .empty, visitedShare := .empty }
            let fs1 := collectWExprRefsAndRecurFollowShareFuel rawTree wExprDepthFuel fs0 d.typ
            let fs := match d.kind with
              | .defn => collectWExprRefsAndRecurFollowShareFuel rawTree wExprDepthFuel fs1 d.value
              | .thm | .opaq => fs1
            let refsTree := buildIdxDigestTree blkC.refs
            match resolveRefAddrsTree refsTree fs.refs.constRefs with
            | none => fail
            | some cDeps =>
              match resolveRefAddrsTree refsTree fs.refs.blobRefs with
              | none => fail
              | some bDeps =>
                match loadBlobsWith S bDeps st0.blobs with
                | none => fail
                | some blobs' =>
                  match resolveRecurSiblingAddrs blake3PureWords blockAddr idx ms fs.recurIdxs with
                  | none => fail
                  | some recurDeps =>
                    let st1 : LoadedEnv :=
                      match d.kind with
                      | .defn =>
                        let hintTag := S.tags addr
                        recordLoadedConst { addr, c, hintTag } { st0 with blobs := blobs' }
                      | .thm | .opaq =>
                        match alreadyCached with
                        | true => { st0 with blobs := blobs' }
                        | false => recordLoadedConst { addr, c, hintTag := 0 } { st0 with blobs := blobs' }
                    let implDeps := implicitDepsForAssumedConst rt addr fs.refs.hasNatLit fs.refs.hasStrLit
                    let nextTodo :=
                      listAppendWorkItem (mkWorkItems false cDeps)
                        (listAppendWorkItem (mkWorkItems false recurDeps)
                          (listAppendWorkItem (mkWorkItems false implDeps)
                            (.exit addr true :: todo)))
                    { ok := true, st := st1, nextTodo := nextTodo }
          | some (.indc _) | some (.recr _) | none => fail
        | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => fail
  | .muts ms =>
    match mutsHasIndc ms with
    | false =>
      finishAssumedRefsWith S rt addr c alreadyCached (usedRefIdxsOfAssumedWConst c) c.refs [] st todo
    | true =>
      match findFirstIndc 0 ms with
      | none => fail
      | some (firstPos, firstInd) =>
        let firstKey := keyOfAddr rt (mutMemberProjAddr blake3PureWords addr firstPos (.indc firstInd))
        match basisKindOfKey? firstKey with
        | some _ =>
          { ok := true, st := cacheAssumedSelf alreadyCached addr c st, nextTodo := .exit addr true :: todo }
        | none =>
          let rawTree := buildRawWExprTree c.sharing
          let fs0 : FollowShareRefs := { refs := emptyRefs, visitedShare := .empty }
          let refInfo := (collectWIndMutsOnlyRefs rawTree fs0 ms).refs
          finishAssumedRefsWith S rt addr c alreadyCached refInfo c.refs [] st todo
  | .defn _ | .recr _ =>
    finishAssumedRefsWith S rt addr c alreadyCached (usedRefIdxsOfAssumedWConst c) c.refs [] st todo

def collectOwnedNodeWith (S : AuthStore) (rt : WRoleTable) (useAssumed : Bool)
    (ownedSet : AddrNatTrie) (addr : DigestWords) (c : WConstant)
    (alreadyCached childEnforce : Bool) (st : LoadedEnv) (todo : List WorkItem) : CollectNodeStep :=
  let fail : CollectNodeStep := { ok := false, st := st, nextTodo := todo }
  match wConstIsUnsafe c with
  | true => fail
  | false =>
    let refInfo := usedRefIdxsOfWConst c
    let refsTree := buildIdxDigestTree c.refs
    match resolveRefAddrsTree refsTree refInfo.constRefs with
    | none => fail
    | some cDeps =>
      match resolveRefAddrsTree refsTree refInfo.blobRefs with
      | none => fail
      | some bDeps =>
        match loadBlobsWith S bDeps st.blobs with
        | none => fail
        | some blobs' =>
          let st1 : LoadedEnv :=
            match alreadyCached with
            | true => { st with blobs := blobs' }
            | false =>
              let hintTag := constHintTagWith S addr c.info
              recordLoadedConst { addr, c, hintTag } { st with blobs := blobs' }
          let evLoad := loadEvProofsWith S rt (evProofAddrsForDivMod rt addr) st1
          match evLoad.ok with
          | false => fail
          | true =>
            let ownerDeps := constOwnerDeps c.info
            let implDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
            let isIndMuts := match c.info with
              | .muts ms => mutsHasIndc ms
              | _ => false
            let tailTodo := match isIndMuts with
              | true => .checkModel addr :: .exit addr false :: todo
              | false => .exit addr false :: todo
            let extraRecOpt : Option (LoadedEnv × List DigestWords) :=
              match c.info with
              | .rPrj idx blockAddr =>
                match useAssumed && !addrSetContains ownedSet blockAddr &&
                      !addrSetContains evLoad.st.adviceSet blockAddr with
                | false => some (evLoad.st, [])
                | true =>
                  match basisKindOfRoleAddr? rt addr with
                  | some _ => some (evLoad.st, [])
                  | none =>
                    match loadBlockCachedWith S evLoad.st blockAddr with
                    | none => none
                    | some (blkC, stB) =>
                      match blkC.info with
                      | .muts ms =>
                        match mutsHasIndc ms with
                        | false => some (stB, [])
                        | true =>
                          match nthMutConst? idx ms with
                          | some (.recr r) =>
                            let emptyRefs : WConstRefs :=
                              { constRefs := [], constRefSet := .empty, blobRefs := [],
                                blobRefSet := .empty, hasNatLit := false, hasStrLit := false }
                            let rawTree := buildRawWExprTree blkC.sharing
                            let rInfo := (collectWRecFollowShare rawTree { refs := emptyRefs, visitedShare := .empty } r).refs
                            let bRefsTree := buildIdxDigestTree blkC.refs
                            match resolveRefAddrsTree bRefsTree rInfo.constRefs with
                            | none => none
                            | some rcDeps =>
                              match resolveRefAddrsTree bRefsTree rInfo.blobRefs with
                              | none => none
                              | some rbDeps =>
                                match loadBlobsWith S rbDeps stB.blobs with
                                | none => none
                                | some blobsR =>
                                  let rImpl := implicitDepsForAssumedConst rt addr rInfo.hasNatLit rInfo.hasStrLit
                                  some ({ stB with blobs := blobsR }, listAppendDigestWords rcDeps rImpl)
                          | some (.indc _) | some (.defn _) | none => none
                      | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. =>
                        some (stB, [])
              | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .iPrj .. | .dPrj .. | .muts _ =>
                some (evLoad.st, [])
            match extraRecOpt with
            | none => fail
            | some (stFin, extraDeps) =>
              let nextTodo :=
                listAppendWorkItem (mkWorkItems childEnforce ownerDeps)
                  (listAppendWorkItem (mkWorkItems childEnforce cDeps)
                    (listAppendWorkItem (mkWorkItems false implDeps)
                      (listAppendWorkItem (mkWorkItems false evLoad.childDeps)
                        (listAppendWorkItem (mkWorkItems false extraDeps) tailTodo))))
              { ok := true, st := stFin, nextTodo := nextTodo }

def collectWithFuel (S : AuthStore) (rt : WRoleTable) (useAssumed strictOwned : Bool)
    (asmSet ownedSet : AddrNatTrie) :
    Nat → List WorkItem → AddrNatTrie → LoadedEnv → Option LoadedEnv
  | 0, _, _, _ => none
  | _, [], _, st => some { st with order := listReverseDigestWords st.order }
  | fuel + 1, item :: todo, visiting, st =>
    match item with
    | .exit addr isAssumed =>
      match addrSetContains st.orderSet addr with
      | true => collectWithFuel S rt useAssumed strictOwned asmSet ownedSet fuel todo visiting st
      | false =>
        let assumed' := match isAssumed with
          | true => addrSetInsert st.assumedSet addr
          | false => st.assumedSet
        collectWithFuel S rt useAssumed strictOwned asmSet ownedSet fuel todo visiting
          { st with orderSet := addrSetInsert st.orderSet addr,
                    order := addr :: st.order,
                    assumedSet := assumed' }
    | .checkModel addr =>
      let mStep := loadModelAdviceWith S rt addr st
      match mStep.ok with
      | false => none
      | true =>
        collectWithFuel S rt useAssumed strictOwned asmSet ownedSet fuel
          (listAppendWorkItem mStep.nextWork todo) visiting mStep.st
    | .enter addr enforceOwned =>
      let inAsm := addrSetContains asmSet addr
      let inOwned := addrSetContains ownedSet addr
      let inOwnedOrAdv := inOwned || addrSetContains st.adviceSet addr
      let ownedOk :=
        match enforceOwned with
        | false => true
        | true =>
          match inAsm with
          | true => true
          | false => inOwnedOrAdv
      match ownedOk with
      | false => none
      | true =>
        match addrSetContains st.orderSet addr || addrSetContains visiting addr with
        | true =>
          collectWithFuel S rt useAssumed strictOwned asmSet ownedSet fuel todo visiting st
        | false =>
          let isAssumed0 :=
            match useAssumed with
            | false => false
            | true => !inOwnedOrAdv
          let loadedOpt : Option (WConstant × Bool) :=
            match constTrieLookup st.consts addr with
            | some existing => some (existing.c, true)
            | none =>
              match S.consts addr with
              | none => none
              | some cBytes =>
                match digestWordsEq (blake3PureWords cBytes) addr with
                | false => none
                | true =>
                  match parseWConstantExact cBytes with
                  | none => none
                  | some c => some (c, false)
          match loadedOpt with
          | none => none
          | some (c, alreadyCached) =>
            let isAssumed :=
              match isAssumed0 with
              | false => false
              | true =>
                match ownerInAdvice st.adviceSet c.info with
                | true => false
                | false => true
            let visiting' := addrSetInsert visiting addr
            match isAssumed with
            | true =>
              let step := collectAssumedNodeWith S rt ownedSet addr c alreadyCached st todo
              match step.ok with
              | false => none
              | true =>
                collectWithFuel S rt useAssumed strictOwned asmSet ownedSet fuel
                  step.nextTodo visiting' step.st
            | false =>
              let childEnforce := strictOwned && inOwned
              let step := collectOwnedNodeWith S rt useAssumed ownedSet addr c alreadyCached childEnforce st todo
              match step.ok with
              | false => none
              | true =>
                collectWithFuel S rt useAssumed strictOwned asmSet ownedSet fuel
                  step.nextTodo visiting' step.st

/-- Prepare a Variant 4 (`Check`) claim against `S : AuthStore`. -/
def prepareCheckWith (S : AuthStore) (validator : Nat) (payload : ByteList) :
    Option PreparedKernelClaim :=
  match isCheckValidator validator with
  | false => none
  | true =>
    let pCtx := parseClaimContext payload
    match pCtx.ok with
    | false => none
    | true =>
      let pTarget := parseAddrWords pCtx.rest
      match pTarget.ok with
      | false => none
      | true =>
        let pAsm := parseOptAddrWords pTarget.rest
        match pAsm.ok with
        | false => none
        | true =>
          match checkTrailingRest validator pAsm.rest with
          | false => none
          | true =>
            match axiomsTreeOkWith S pCtx.hasAxioms pCtx.axiomsAddr with
            | false => none
            | true =>
              match loadRoleTableWith S pCtx.bindingAddr with
              | none => none
              | some rt =>
                match addrIsInertRole rt pTarget.addr with
                | true => none
                | false =>
                  let asmRes : ParseATreeLoad :=
                    match pAsm.hasAddr with
                    | true => loadAssumptionTreeWith S pAsm.addr
                    | false => { ok := true, leaves := .nil }
                  match asmRes.ok with
                  | false => none
                  | true =>
                    let asmSet := addrSetOfDigestWordsList .empty asmRes.leaves
                    match addrSetContains asmSet pTarget.addr with
                    | true => none
                    | false =>
                      let prepOwned : Option (AddrNatTrie × LoadedEnv) :=
                        match pAsm.hasAddr with
                        | false => some (.empty, default)
                        | true =>
                          collectOwnedSetWithFuel S rt asmSet claimWalkFuel [pTarget.addr] .empty default
                      match prepOwned with
                      | none => none
                      | some (ownedSet, st0) =>
                        match collectWithFuel S rt pAsm.hasAddr false asmSet ownedSet claimWalkFuel
                                [.enter pTarget.addr false] .empty st0 with
                        | none => none
                        | some st =>
                          match addrSetContains st.assumedSet pTarget.addr with
                          | true => none
                          | false =>
                            match pAsm.hasAddr with
                            | false =>
                              match buildDeclsFromLoaded rt blake3PureWords st with
                              | none => none
                              | some (ds, ev, preOk) => some (.selfContained ds ev preOk)
                            | true => some (.compositional rt st)

/-- Assumption-frontier extractor for `verifyCheckWith`. -/
def checkFrontierWith (S : AuthStore) (validator : Nat) (payload : ByteList) :
    Option (WRoleTable × LoadedEnv) :=
  match prepareCheckWith S validator payload with
  | some (.compositional rt st) => some (rt, st)
  | some (.selfContained _ _ _) | none => none

/-- Oracle-indexed Variant 4 (`Check`) verifier over `S : AuthStore`. -/
def verifyCheckWith (S : AuthStore) (validator : Nat) (payload : ByteList) : Nat :=
  match prepareCheckWith S validator payload with
  | none => 0
  | some (.selfContained ds ev preOk) =>
    match runCertifiedKernelTrie preOk ev ds with
    | some _ => 1
    | none => 0
  | some (.compositional rt st) =>
    match runInterleaved rt blake3PureWords st with
    | some _ => 1
    | none => 0

/-- Prepare a Variant 5 (`CheckEnv`) claim against `S : AuthStore`. -/
def prepareCheckEnvWith (S : AuthStore) (validator : Nat) (payload : ByteList) :
    Option PreparedKernelClaim :=
  match isCheckValidator validator with
  | false => none
  | true =>
    let pCtx := parseClaimContext payload
    match pCtx.ok with
    | false => none
    | true =>
      let pRoot := parseAddrWords pCtx.rest
      match pRoot.ok with
      | false => none
      | true =>
        let pAsm := parseOptAddrWords pRoot.rest
        match pAsm.ok with
        | false => none
        | true =>
          match checkTrailingRest validator pAsm.rest with
          | false => none
          | true =>
            match axiomsTreeOkWith S pCtx.hasAxioms pCtx.axiomsAddr with
            | false => none
            | true =>
              match loadRoleTableWith S pCtx.bindingAddr with
              | none => none
              | some rt =>
                let rootRes := loadAssumptionTreeWith S pRoot.addr
                match rootRes.ok with
                | false => none
                | true =>
                  match rootRes.leaves with
                  | .nil => none
                  | ownedLeaves =>
                    let ownedList := digestWordsListToList ownedLeaves
                    match anyAddrIsInertRole rt ownedList with
                    | true => none
                    | false =>
                      let asmRes : ParseATreeLoad :=
                        match pAsm.hasAddr with
                        | true => loadAssumptionTreeWith S pAsm.addr
                        | false => { ok := true, leaves := .nil }
                      match asmRes.ok with
                      | false => none
                      | true =>
                        let asmSet := addrSetOfDigestWordsList .empty asmRes.leaves
                        match anyDigestInSet asmSet ownedList with
                        | true => none
                        | false =>
                          let ownedSet := addrSetOfDigestWordsList .empty ownedLeaves
                          match collectWithFuel S rt pAsm.hasAddr pAsm.hasAddr asmSet ownedSet claimWalkFuel
                                  (mkWorkItems pAsm.hasAddr ownedList) .empty default with
                          | none => none
                          | some st =>
                            match anyDigestInSet st.assumedSet ownedList with
                            | true => none
                            | false =>
                              match pAsm.hasAddr with
                              | false =>
                                match buildDeclsFromLoaded rt blake3PureWords st with
                                | none => none
                                | some (ds, ev, preOk) => some (.selfContained ds ev preOk)
                              | true => some (.compositional rt st)

/-- Assumption-frontier extractor for `verifyCheckEnvWith`. -/
def checkEnvFrontierWith (S : AuthStore) (validator : Nat) (payload : ByteList) :
    Option (WRoleTable × LoadedEnv) :=
  match prepareCheckEnvWith S validator payload with
  | some (.compositional rt st) => some (rt, st)
  | some (.selfContained _ _ _) | none => none

/-- Oracle-indexed Variant 5 (`CheckEnv`) verifier over `S : AuthStore`. -/
def verifyCheckEnvWith (S : AuthStore) (validator : Nat) (payload : ByteList) : Nat :=
  match prepareCheckEnvWith S validator payload with
  | none => 0
  | some (.selfContained ds ev preOk) =>
    match runCertifiedKernelTrie preOk ev ds with
    | some _ => 1
    | none => 0
  | some (.compositional rt st) =>
    match runInterleaved rt blake3PureWords st with
    | some _ => 1
    | none => 0

/-- Prepare a Variant 3 (`Eval`) claim against `S : AuthStore`. -/
def prepareEvalWith (S : AuthStore) (validator : Nat) (payload : ByteList) :
    Option PreparedEvalClaim :=
  match Nat.beq validator 3 with
  | false => none
  | true =>
    let pCtx := parseClaimContext payload
    match pCtx.ok with
    | false => none
    | true =>
      let pIn := parseAddrWords pCtx.rest
      match pIn.ok with
      | false => none
      | true =>
        let pOut := parseAddrWords pIn.rest
        match pOut.ok with
        | false => none
        | true =>
          let pAsm := parseOptAddrWords pOut.rest
          match pAsm.ok with
          | false => none
          | true =>
            match pAsm.rest with
            | .cons _ _ => none
            | .nil =>
              match axiomsTreeOkWith S pCtx.hasAxioms pCtx.axiomsAddr with
              | false => none
              | true =>
                match loadRoleTableWith S pCtx.bindingAddr with
                | none => none
                | some rt =>
                  let asmRes : ParseATreeLoad :=
                    match pAsm.hasAddr with
                    | true => loadAssumptionTreeWith S pAsm.addr
                    | false => { ok := true, leaves := .nil }
                  match asmRes.ok with
                  | false => none
                  | true =>
                    let asmSet := addrSetOfDigestWordsList .empty asmRes.leaves
                    match addrSetContains asmSet pIn.addr || addrSetContains asmSet pOut.addr with
                    | true => none
                    | false =>
                      let prepOwned : Option (AddrNatTrie × LoadedEnv) :=
                        match pAsm.hasAddr with
                        | false => some (.empty, default)
                        | true =>
                          collectOwnedSetWithFuel S rt asmSet claimWalkFuel
                            [pIn.addr, pOut.addr] .empty default
                      match prepOwned with
                      | none => none
                      | some (ownedSet, st0) =>
                        match collectWithFuel S rt pAsm.hasAddr false asmSet ownedSet claimWalkFuel
                                [.enter pIn.addr false, .enter pOut.addr false] .empty st0 with
                        | none => none
                        | some st =>
                          match addrSetContains st.assumedSet pIn.addr ||
                                addrSetContains st.assumedSet pOut.addr with
                          | true => none
                          | false =>
                            let inKey := keyOfAddr rt pIn.addr
                            let outKey := keyOfAddr rt pOut.addr
                            match pAsm.hasAddr with
                            | false =>
                              match buildDeclsFromLoaded rt blake3PureWords st with
                              | none => none
                              | some (ds, ev, preOk) =>
                                some { kernel := .selfContained ds ev preOk, inKey, outKey }
                            | true =>
                              some { kernel := .compositional rt st, inKey, outKey }

/-- Assumption-frontier extractor for `verifyEvalWith`. -/
def evalFrontierWith (S : AuthStore) (validator : Nat) (payload : ByteList) :
    Option (WRoleTable × LoadedEnv) :=
  match prepareEvalWith S validator payload with
  | some p =>
    match p.kernel with
    | .compositional rt st => some (rt, st)
    | .selfContained _ _ _ => none
  | none => none

/-- Oracle-indexed Variant 3 (`Eval`) verifier over `S : AuthStore`. -/
def verifyEvalWith (S : AuthStore) (validator : Nat) (payload : ByteList) : Nat :=
  match prepareEvalWith S validator payload with
  | none => 0
  | some p =>
    match p.kernel with
    | .selfContained ds ev preOk =>
      match runCertifiedKernelTrie preOk ev ds with
      | none => 0
      | some res => checkEvalEnvPair res.1 p.inKey p.outKey
    | .compositional rt st =>
      match runInterleaved rt blake3PureWords st with
      | none => 0
      | some res => checkEvalEnvPair res.1 p.inKey p.outKey

/-- Oracle-indexed Variant 10 (`Binding`) verifier over `S : AuthStore`. -/
def verifyBindingWith (S : AuthStore) (validator : Nat) (payload : ByteList) : Nat :=
  match Nat.beq validator 3 with
  | false => 0
  | true =>
    let pSpec := parseAddrWords payload
    match pSpec.ok && digestWordsEq pSpec.addr specDigestWords with
    | false => 0
    | true =>
      let pBind := parseAddrWords pSpec.rest
      match pBind.ok with
      | false => 0
      | true =>
        match pBind.rest with
        | .cons _ _ => 0
        | .nil =>
          match loadRoleTableWith S pBind.addr with
          | none => 0
          | some rt =>
            let roleAddrs := bindingAddrs rt.bound
            let evAddrs := collectEvProofAddrs rt.evidence
            match collectWithFuel S rt false false .empty .empty claimWalkFuel
                    (listAppendWorkItem (mkWorkItems false roleAddrs) (mkWorkItems false evAddrs))
                    .empty default with
            | none => 0
            | some st =>
              match buildDeclsFromLoaded rt blake3PureWords st with
              | none => 0
              | some (ds, ev, preOk) =>
                match runCertifiedKernelTrie preOk ev ds with
                | none => 0
                | some res =>
                  match checkRoleEquationsPure res.1 rt ev with
                  | true => 1
                  | false => 0

/-- Assumption-frontier extractor for `verifyClaimWith`. -/
def claimFrontierWith (S : AuthStore) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) :
    Option (WRoleTable × LoadedEnv) :=
  let claimKey : DigestWords :=
    { w0 := d0, w1 := d1, w2 := d2, w3 := d3, w4 := d4, w5 := d5, w6 := d6, w7 := d7 }
  match S.claim claimKey with
  | none => none
  | some claimBytes =>
    match digestWordsEq (blake3PureWords claimBytes) claimKey with
    | false => none
    | true =>
      let hdr := parseClaimHeader claimBytes
      match hdr.ok with
      | false => none
      | true =>
        match hdr.kind with
        | .eval => evalFrontierWith S hdr.validator hdr.rest
        | .check => checkFrontierWith S hdr.validator hdr.rest
        | .checkEnv => checkEnvFrontierWith S hdr.validator hdr.rest
        | .reveal | .contains | .binding | .retired | .unknown => none

/-- **Non-vacuous oracle-indexed `IxVM::verify_claim` (`verifyClaimWith`)**:
authenticates the claim stream at `S.claim ⟨d0..d7⟩` under real `Blake3.Pure.digest`
(`blake3PureWords`), parses the exact TagN(4) header, and dispatches all 6 valid claim
variants (`Eval`, `Check`, `CheckEnv`, `Reveal`, `Contains`, `Binding`) against `S`,
rejecting Variant 9 (`retired`) and all malformed/unauthenticated claims with `0`. -/
def verifyClaimWith (S : AuthStore) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let claimKey : DigestWords :=
    { w0 := d0, w1 := d1, w2 := d2, w3 := d3, w4 := d4, w5 := d5, w6 := d6, w7 := d7 }
  match S.claim claimKey with
  | none => 0
  | some claimBytes =>
    match digestWordsEq (blake3PureWords claimBytes) claimKey with
    | false => 0
    | true =>
      let hdr := parseClaimHeader claimBytes
      match hdr.ok with
      | false => 0
      | true =>
        match hdr.kind with
        | .eval => verifyEvalWith S hdr.validator hdr.rest
        | .check => verifyCheckWith S hdr.validator hdr.rest
        | .checkEnv => verifyCheckEnvWith S hdr.validator hdr.rest
        | .reveal => verifyRevealWith S hdr.validator hdr.rest
        | .contains => verifyContainsWith S hdr.validator hdr.rest
        | .binding => verifyBindingWith S hdr.validator hdr.rest
        | .retired | .unknown => 0

end IxCCAiur.IxVM.ClaimVerify
