import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCK.Kernel.Checker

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

/-- Pure kernel fuel used for `checkDeclsPure` / `whnf` inside `ClaimVerify`. -/
def claimKernelFuel : Nat := 16384

/-- DFS / transitive-collection step fuel. -/
def claimWalkFuel : Nat := 65536

/-! ## Section 1: Claim Context & `Contains` (Variant 7) -/

/-- Parsed common claim context (`spec`, `binding`, optional `axioms`). -/
structure ParseClaimContext where
  ok : Bool
  bindingAddr : ByteList
  hasAxioms : Bool
  axiomsAddr : ByteList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Parse `(spec, binding, optAxioms)` and assert `spec == specDigestBytes`
(`KernelClaim.lean:963-972`). -/
def parseClaimContext (s : ByteList) : ParseClaimContext :=
  let pSpec := parseAddrBytes s
  if !pSpec.ok || !byteListEq pSpec.addrBytes specDigestBytes then
    { ok := false, bindingAddr := .nil, hasAxioms := false, axiomsAddr := .nil, rest := s }
  else
    let pBind := parseAddrBytes pSpec.rest
    if !pBind.ok then
      { ok := false, bindingAddr := .nil, hasAxioms := false, axiomsAddr := .nil, rest := s }
    else
      let pAx := parseOptAddr pBind.rest
      if !pAx.ok then
        { ok := false, bindingAddr := .nil, hasAxioms := false, axiomsAddr := .nil, rest := s }
      else
        { ok := true
          bindingAddr := pBind.addrBytes
          hasAxioms := pAx.hasAddr
          axiomsAddr := pAx.addrBytes
          rest := pAx.rest }

/-- Monomorphic result of loading and authenticating a channel-1 `AssumptionTree`
(zero polymorphic `Option`). -/
structure ParseATreeLoad where
  ok : Bool
  leaves : ByteListList
  deriving BEq, DecidableEq, Repr

/-- Concrete circuit `AssumptionTree` body parser using `Wire.blake3Hash` directly
(zero higher-order function parameters, zero `BEq`/`Decidable` closures). -/
def parseATreeBodyCircuit : Nat → ByteList → ParseATree
  | 0, s => { ok := false, rootHash := .nil, leaves := .nil, rest := s }
  | fuel + 1, s =>
    match s with
    | .nil => { ok := false, rootHash := .nil, leaves := .nil, rest := .nil }
    | .cons tag rest =>
      match Nat.beq tag 0 with
      | true =>
        let pA := parseAddrBytes rest
        match pA.ok with
        | false => { ok := false, rootHash := .nil, leaves := .nil, rest := s }
        | true =>
          let h := blake3Hash (.cons 0 pA.addrBytes)
          { ok := true, rootHash := h, leaves := .cons pA.addrBytes .nil, rest := pA.rest }
      | false =>
        match Nat.beq tag 1 with
        | true => { ok := true, rootHash := zeroAddr32, leaves := .nil, rest := rest }
        | false =>
          match Nat.beq tag 2 with
          | false => { ok := false, rootHash := .nil, leaves := .nil, rest := s }
          | true =>
            let pL := parseATreeBodyCircuit fuel rest
            match pL.ok with
            | false => { ok := false, rootHash := .nil, leaves := .nil, rest := s }
            | true =>
              let pR := parseATreeBodyCircuit fuel pL.rest
              match pR.ok with
              | false => { ok := false, rootHash := .nil, leaves := .nil, rest := s }
              | true =>
                let h := blake3Hash (.cons 1 (byteListAppend pL.rootHash pR.rootHash))
                { ok := true, rootHash := h, leaves := byteListListAppend pL.leaves pR.leaves, rest := pR.rest }

/-- Load and authenticate a channel-1 `AssumptionTree` in the circuit. -/
def loadAssumptionTreeCircuit (rootAddr : ByteList) : ParseATreeLoad :=
  let rawBytes := ioReadChannel 1 rootAddr
  match rawBytes with
  | .nil => { ok := false, leaves := .nil }
  | .cons tag rest =>
    match Nat.beq tag 226 with
    | false => { ok := false, leaves := .nil }
    | true =>
      let fuel := Nat.succ (byteListLen rest)
      let p := parseATreeBodyCircuit fuel rest
      match p.ok with
      | false => { ok := false, leaves := .nil }
      | true =>
        match p.rest with
        | .cons _ _ => { ok := false, leaves := .nil }
        | .nil =>
          match byteListEq p.rootHash rootAddr with
          | true => { ok := true, leaves := p.leaves }
          | false => { ok := false, leaves := .nil }

/-- Verify a `Contains` claim payload (`validator == 0`, `treeAddr`, `targetAddr`, EOF)
in the circuit (`KernelClaim.lean:1939-1944`). Strictly first-order, zero closures. -/
def verifyContainsCircuit (validator : Nat) (payload : ByteList) : Nat :=
  match Nat.beq validator 0 with
  | false => 0
  | true =>
    let pTree := parseAddrBytes payload
    match pTree.ok with
    | false => 0
    | true =>
      let pTarget := parseAddrBytes pTree.rest
      match pTarget.ok with
      | false => 0
      | true =>
        match pTarget.rest with
        | .cons _ _ => 0
        | .nil =>
          let tRes := loadAssumptionTreeCircuit pTree.addrBytes
          match tRes.ok with
          | false => 0
          | true =>
            match byteListInList pTarget.addrBytes tRes.leaves with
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

inductive OptByteList where
  | none
  | some (val : ByteList)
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
  rhsAddr : ByteList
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
  optTyp : OptByteList
  optFieldModes : OptNatList
  deriving BEq, DecidableEq, Repr

inductive OptRevealCtors where
  | none
  | some (val : List (Nat × RevealCtorInfo))
  deriving BEq, DecidableEq, Repr

inductive RevealMutInfo where
  | defn (optKind : OptDefKind) (optSafety : OptDefSafety)
      (optLvls : OptNat) (optTyp optVal : OptByteList) (optAsserts : OptNat)
  | indc (optUnsafe : OptBool) (optLvls optParams optIndices : OptNat)
      (optTyp : OptByteList) (optCtors : OptRevealCtors)
  | recr (optK optUnsafe : OptBool) (optLvls optParams optIndices optMotives optMinors : OptNat)
      (optTyp : OptByteList) (optRules : OptRevealRules)
  deriving BEq, DecidableEq, Repr

inductive RevealInfo where
  | defn (optKind : OptDefKind) (optSafety : OptDefSafety)
      (optLvls : OptNat) (optTyp optVal : OptByteList) (optAsserts : OptNat)
  | recr (optK optUnsafe : OptBool) (optLvls optParams optIndices optMotives optMinors : OptNat)
      (optTyp : OptByteList) (optRules : OptRevealRules)
  | axio (optUnsafe : OptBool) (optLvls : OptNat) (optTyp : OptByteList)
  | quot (optKind : OptQuotKind) (optLvls : OptNat) (optTyp : OptByteList)
  | cPrj (optIdx optCidx : OptNat) (optBlock : OptByteList)
  | rPrj (optIdx : OptNat) (optBlock : OptByteList)
  | iPrj (optIdx : OptNat) (optBlock : OptByteList)
  | dPrj (optIdx : OptNat) (optBlock : OptByteList)
  | muts (components : List (Nat × RevealMutInfo))
  deriving BEq, DecidableEq, Repr

/-- Extract bit `k` (`k < 9`) of a natural number `m` (`0` or `1`, zero `HPow`). -/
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

def parseOptNatMasked (bit : Nat) (s : ByteList) : ParseOptNat :=
  match Nat.beq bit 0 with
  | true => { ok := true, val := .none, rest := s }
  | false =>
    let p := parseTagN0Small s
    match p.ok with
    | true => { ok := true, val := .some p.val, rest := p.rest }
    | false => { ok := false, val := .none, rest := s }

structure ParseOptBool where
  ok : Bool
  val : OptBool
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptBoolMasked (bit : Nat) (s : ByteList) : ParseOptBool :=
  match Nat.beq bit 0 with
  | true => { ok := true, val := .none, rest := s }
  | false =>
    let p := parseU8 s
    match p.ok && Nat.ble p.val 1 with
    | true => { ok := true, val := .some (Nat.beq p.val 1), rest := p.rest }
    | false => { ok := false, val := .none, rest := s }

structure ParseOptAddrM where
  ok : Bool
  val : OptByteList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptAddrMasked (bit : Nat) (s : ByteList) : ParseOptAddrM :=
  match Nat.beq bit 0 with
  | true => { ok := true, val := .none, rest := s }
  | false =>
    let p := parseAddrBytes s
    match p.ok with
    | true => { ok := true, val := .some p.addrBytes, rest := p.rest }
    | false => { ok := false, val := .none, rest := s }

structure ParseOptDefKind where
  ok : Bool
  val : OptDefKind
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptDefKindMasked (bit : Nat) (s : ByteList) : ParseOptDefKind :=
  match Nat.beq bit 0 with
  | true => { ok := true, val := .none, rest := s }
  | false =>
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

def parseOptDefSafetyMasked (bit : Nat) (s : ByteList) : ParseOptDefSafety :=
  match Nat.beq bit 0 with
  | true => { ok := true, val := .none, rest := s }
  | false =>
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

def parseOptQuotKindMasked (bit : Nat) (s : ByteList) : ParseOptQuotKind :=
  match Nat.beq bit 0 with
  | true => { ok := true, val := .none, rest := s }
  | false =>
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

def parseOptAssertsMasked (bit : Nat) (s : ByteList) : ParseOptNat :=
  match Nat.beq bit 0 with
  | true => { ok := true, val := .none, rest := s }
  | false =>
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

def parseOptFieldModesMasked (bit : Nat) (s : ByteList) : ParseOptNatList :=
  match Nat.beq bit 0 with
  | true => { ok := true, val := .none, rest := s }
  | false =>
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
        let pR := parseAddrBytes pF.rest
        match pR.ok with
        | false => { ok := false, vals := [], rest := s }
        | true =>
          let pRest := parseRevealRecRules n pR.rest
          match pRest.ok with
          | true =>
            let item : RevealRecRule := { ruleIdx := pIdx.val, fields := pF.val, rhsAddr := pR.addrBytes }
            { ok := true, vals := item :: pRest.vals, rest := pRest.rest }
          | false => { ok := false, vals := [], rest := s }

structure ParseOptRevealRules where
  ok : Bool
  val : OptRevealRules
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptRevealRulesMasked (bit : Nat) (s : ByteList) : ParseOptRevealRules :=
  match Nat.beq bit 0 with
  | true => { ok := true, val := .none, rest := s }
  | false =>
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
    let p0 := parseOptBoolMasked (natBit m 0) s
    match p0.ok with
    | false => fail
    | true =>
      let p1 := parseOptNatMasked (natBit m 1) p0.rest
      match p1.ok with
      | false => fail
      | true =>
        let p2 := parseOptNatMasked (natBit m 2) p1.rest
        match p2.ok with
        | false => fail
        | true =>
          let p3 := parseOptNatMasked (natBit m 3) p2.rest
          match p3.ok with
          | false => fail
          | true =>
            let p4 := parseOptNatMasked (natBit m 4) p3.rest
            match p4.ok with
            | false => fail
            | true =>
              let p5 := parseOptAddrMasked (natBit m 5) p4.rest
              match p5.ok with
              | false => fail
              | true =>
                let p6 := parseOptFieldModesMasked (natBit m 6) p5.rest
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

def parseOptRevealCtorsMasked (bit : Nat) (s : ByteList) : ParseOptRevealCtors :=
  match Nat.beq bit 0 with
  | true => { ok := true, val := .none, rest := s }
  | false =>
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
    let p0 := parseOptDefKindMasked (natBit m 0) s
    match p0.ok with
    | false => fail
    | true =>
      let p1 := parseOptDefSafetyMasked (natBit m 1) p0.rest
      match p1.ok with
      | false => fail
      | true =>
        let p2 := parseOptNatMasked (natBit m 2) p1.rest
        match p2.ok with
        | false => fail
        | true =>
          let p3 := parseOptAddrMasked (natBit m 3) p2.rest
          match p3.ok with
          | false => fail
          | true =>
            let p4 := parseOptAddrMasked (natBit m 4) p3.rest
            match p4.ok with
            | false => fail
            | true =>
              let p5 := parseOptAssertsMasked (natBit m 5) p4.rest
              match p5.ok with
              | false => fail
              | true =>
                { ok := true, val := .defn p0.val p1.val p2.val p3.val p4.val p5.val, rest := p5.rest }

def parseRevealMutIndc (m : Nat) (s : ByteList) : ParseRevealMutOne :=
  let fail : ParseRevealMutOne := { ok := false, val := dummyRevealMut, rest := s }
  match Nat.blt m 64 with
  | false => fail
  | true =>
    let p0 := parseOptBoolMasked (natBit m 0) s
    match p0.ok with
    | false => fail
    | true =>
      let p1 := parseOptNatMasked (natBit m 1) p0.rest
      match p1.ok with
      | false => fail
      | true =>
        let p2 := parseOptNatMasked (natBit m 2) p1.rest
        match p2.ok with
        | false => fail
        | true =>
          let p3 := parseOptNatMasked (natBit m 3) p2.rest
          match p3.ok with
          | false => fail
          | true =>
            let p4 := parseOptAddrMasked (natBit m 4) p3.rest
            match p4.ok with
            | false => fail
            | true =>
              let p5 := parseOptRevealCtorsMasked (natBit m 5) p4.rest
              match p5.ok with
              | false => fail
              | true =>
                { ok := true, val := .indc p0.val p1.val p2.val p3.val p4.val p5.val, rest := p5.rest }

def parseRevealMutRecr (m : Nat) (s : ByteList) : ParseRevealMutOne :=
  let fail : ParseRevealMutOne := { ok := false, val := dummyRevealMut, rest := s }
  match Nat.blt m 512 with
  | false => fail
  | true =>
    let p0 := parseOptBoolMasked (natBit m 0) s
    match p0.ok with
    | false => fail
    | true =>
      let p1 := parseOptBoolMasked (natBit m 1) p0.rest
      match p1.ok with
      | false => fail
      | true =>
        let p2 := parseOptNatMasked (natBit m 2) p1.rest
        match p2.ok with
        | false => fail
        | true =>
          let p3 := parseOptNatMasked (natBit m 3) p2.rest
          match p3.ok with
          | false => fail
          | true =>
            let p4 := parseOptNatMasked (natBit m 4) p3.rest
            match p4.ok with
            | false => fail
            | true =>
              let p5 := parseOptNatMasked (natBit m 5) p4.rest
              match p5.ok with
              | false => fail
              | true =>
                let p6 := parseOptNatMasked (natBit m 6) p5.rest
                match p6.ok with
                | false => fail
                | true =>
                  let p7 := parseOptAddrMasked (natBit m 7) p6.rest
                  match p7.ok with
                  | false => fail
                  | true =>
                    let p8 := parseOptRevealRulesMasked (natBit m 8) p7.rest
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
    let p0 := parseOptBoolMasked (natBit m 0) s
    match p0.ok with
    | false => fail
    | true =>
      let p1 := parseOptNatMasked (natBit m 1) p0.rest
      match p1.ok with
      | false => fail
      | true =>
        let p2 := parseOptAddrMasked (natBit m 2) p1.rest
        match p2.ok with
        | false => fail
        | true => { ok := true, val := .axio p0.val p1.val p2.val, rest := p2.rest }

def parseRevealInfoQuot (m : Nat) (s : ByteList) : ParseRevealInfo :=
  let fail : ParseRevealInfo := { ok := false, val := .muts [], rest := s }
  match Nat.blt m 8 with
  | false => fail
  | true =>
    let p0 := parseOptQuotKindMasked (natBit m 0) s
    match p0.ok with
    | false => fail
    | true =>
      let p1 := parseOptNatMasked (natBit m 1) p0.rest
      match p1.ok with
      | false => fail
      | true =>
        let p2 := parseOptAddrMasked (natBit m 2) p1.rest
        match p2.ok with
        | false => fail
        | true => { ok := true, val := .quot p0.val p1.val p2.val, rest := p2.rest }

def parseRevealInfoCPrj (m : Nat) (s : ByteList) : ParseRevealInfo :=
  let fail : ParseRevealInfo := { ok := false, val := .muts [], rest := s }
  match Nat.blt m 8 with
  | false => fail
  | true =>
    let p0 := parseOptNatMasked (natBit m 0) s
    match p0.ok with
    | false => fail
    | true =>
      let p1 := parseOptNatMasked (natBit m 1) p0.rest
      match p1.ok with
      | false => fail
      | true =>
        let p2 := parseOptAddrMasked (natBit m 2) p1.rest
        match p2.ok with
        | false => fail
        | true => { ok := true, val := .cPrj p0.val p1.val p2.val, rest := p2.rest }

def parseRevealInfoPrj (kindTag m : Nat) (s : ByteList) : ParseRevealInfo :=
  let fail : ParseRevealInfo := { ok := false, val := .muts [], rest := s }
  match Nat.blt m 4 with
  | false => fail
  | true =>
    let p0 := parseOptNatMasked (natBit m 0) s
    match p0.ok with
    | false => fail
    | true =>
      let p1 := parseOptAddrMasked (natBit m 1) p0.rest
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

def checkOptAddrEq (real : ByteList) : OptByteList → Bool
  | .none => true
  | .some c => byteListEq real c

def checkOptExprHashCircuit (real : WExpr) : OptByteList → Bool
  | .none => true
  | .some c => byteListEq (blake3Hash (serWExpr real)) c

def checkRevealRecRulesCircuit (pos : Nat) (realRs : List WRecRule) (claimedRs : List RevealRecRule) : Bool :=
  match realRs with
  | [] =>
    match claimedRs with
    | [] => true
    | _ :: _ => false
  | rr :: rrs =>
    match claimedRs with
    | [] => false
    | cr :: crs =>
      Nat.beq cr.ruleIdx pos && Nat.beq rr.fields cr.fields &&
      byteListEq (blake3Hash (serWExpr rr.rhs)) cr.rhsAddr &&
      checkRevealRecRulesCircuit (Nat.succ pos) rrs crs

def checkRevealDefCircuit (d : WDef)
    (optK : OptDefKind) (optS : OptDefSafety) (optL : OptNat)
    (optT optV : OptByteList) (optA : OptNat) : Bool :=
  checkOptDefKindEq d.kind optK && checkOptDefSafetyEq d.safety optS && checkOptNatEq d.lvls optL &&
  checkOptExprHashCircuit d.typ optT && checkOptExprHashCircuit d.value optV &&
  checkOptNatEq d.assertsCode optA

def checkRevealRecCircuit (r : WRec)
    (optK optU : OptBool) (optL optP optI optM optMin : OptNat)
    (optT : OptByteList) (optRules : OptRevealRules) : Bool :=
  checkOptBoolEq r.k optK && checkOptBoolEq r.isUnsafe optU && checkOptNatEq r.lvls optL &&
  checkOptNatEq r.params optP && checkOptNatEq r.indices optI && checkOptNatEq r.motives optM &&
  checkOptNatEq r.minors optMin && checkOptExprHashCircuit r.typ optT &&
  match optRules with
  | .none => true
  | .some rs => checkRevealRecRulesCircuit 0 r.rules rs

def checkRevealCtorsCircuit (ctors : List WCtor) : List (Nat × RevealCtorInfo) → Bool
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
      checkOptNatEq rc.fields ci.optFields && checkOptExprHashCircuit rc.typ ci.optTyp &&
      modesOk && checkRevealCtorsCircuit ctors rest

def checkRevealMutEntriesCircuit (ms : List WMutConst) : List (Nat × RevealMutInfo) → Bool
  | [] => true
  | (idx, mi) :: rest =>
    match nthWMutConst? ms idx with
    | none => false
    | some rm =>
      let ok :=
        match rm with
        | .defn d =>
          match mi with
          | .defn okK okS okL okT okV okA => checkRevealDefCircuit d okK okS okL okT okV okA
          | .indc .. => false
          | .recr .. => false
        | .indc i =>
          match mi with
          | .indc okU okL okP okI okT okCs =>
            checkOptBoolEq i.isUnsafe okU && checkOptNatEq i.lvls okL && checkOptNatEq i.params okP &&
            checkOptNatEq i.indices okI && checkOptExprHashCircuit i.typ okT &&
            match okCs with
            | .none => true
            | .some cs => checkRevealCtorsCircuit i.ctors cs
          | .defn .. => false
          | .recr .. => false
        | .recr r =>
          match mi with
          | .recr okK okU okL okP okI okM okMin okT okRs =>
            checkRevealRecCircuit r okK okU okL okP okI okM okMin okT okRs
          | .defn .. => false
          | .indc .. => false
      ok && checkRevealMutEntriesCircuit ms rest

/-- Strictly first-order circuit `Reveal` constant matcher calling `Wire.blake3Hash`
directly (nested 1-arg `match`, zero `match_1` wildcard continuations, zero closures). -/
def checkRevealConstantCircuit (c : WConstant)
    (info : RevealInfo) (hasBinders : Bool) (bindersAddr : ByteList) : Bool :=
  let bindersOk :=
    match hasBinders with
    | false => true
    | true => byteListEq (blake3Hash (serWBinderBlocks c.binders)) bindersAddr
  bindersOk &&
  match c.info with
  | .defn d =>
    match info with
    | .defn okK okS okL okT okV okA => checkRevealDefCircuit d okK okS okL okT okV okA
    | .recr .. | .axio .. | .quot .. | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts .. => false
  | .recr r =>
    match info with
    | .recr okK okU okL okP okI okM okMin okT okRs =>
      checkRevealRecCircuit r okK okU okL okP okI okM okMin okT okRs
    | .defn .. | .axio .. | .quot .. | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts .. => false
  | .axio a =>
    match info with
    | .axio okU okL okT =>
      checkOptBoolEq a.isUnsafe okU && checkOptNatEq a.lvls okL && checkOptExprHashCircuit a.typ okT
    | .defn .. | .recr .. | .quot .. | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts .. => false
  | .quot q =>
    match info with
    | .quot okK okL okT =>
      checkOptQuotKindEq q.kind okK && checkOptNatEq q.lvls okL && checkOptExprHashCircuit q.typ okT
    | .defn .. | .recr .. | .axio .. | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts .. => false
  | .cPrj i ci b =>
    match info with
    | .cPrj okI okCI okB => checkOptNatEq i okI && checkOptNatEq ci okCI && checkOptAddrEq b okB
    | .defn .. | .recr .. | .axio .. | .quot .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts .. => false
  | .rPrj i b =>
    match info with
    | .rPrj okI okB => checkOptNatEq i okI && checkOptAddrEq b okB
    | .defn .. | .recr .. | .axio .. | .quot .. | .cPrj .. | .iPrj .. | .dPrj .. | .muts .. => false
  | .iPrj i b =>
    match info with
    | .iPrj okI okB => checkOptNatEq i okI && checkOptAddrEq b okB
    | .defn .. | .recr .. | .axio .. | .quot .. | .cPrj .. | .rPrj .. | .dPrj .. | .muts .. => false
  | .dPrj i b =>
    match info with
    | .dPrj okI okB => checkOptNatEq i okI && checkOptAddrEq b okB
    | .defn .. | .recr .. | .axio .. | .quot .. | .cPrj .. | .rPrj .. | .iPrj .. | .muts .. => false
  | .muts ms =>
    match info with
    | .muts cs => checkRevealMutEntriesCircuit ms cs
    | .defn .. | .recr .. | .axio .. | .quot .. | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => false

def checkOptExprHash (hashFn : ByteList → ByteList) (real : WExpr) : OptByteList → Bool
  | .none => true
  | .some c => byteListEq (hashFn (serWExpr real)) c

def checkRevealRecRules (hashFn : ByteList → ByteList) (pos : Nat) :
    List WRecRule → List RevealRecRule → Bool
  | [], [] => true
  | rr :: rrs, cr :: crs =>
    Nat.beq cr.ruleIdx pos && Nat.beq rr.fields cr.fields &&
    byteListEq (hashFn (serWExpr rr.rhs)) cr.rhsAddr &&
    checkRevealRecRules hashFn (Nat.succ pos) rrs crs
  | _, _ => false

def checkRevealDef (hashFn : ByteList → ByteList) (d : WDef)
    (optK : OptDefKind) (optS : OptDefSafety) (optL : OptNat)
    (optT optV : OptByteList) (optA : OptNat) : Bool :=
  checkOptDefKindEq d.kind optK && checkOptDefSafetyEq d.safety optS && checkOptNatEq d.lvls optL &&
  checkOptExprHash hashFn d.typ optT && checkOptExprHash hashFn d.value optV &&
  checkOptNatEq d.assertsCode optA

def checkRevealRec (hashFn : ByteList → ByteList) (r : WRec)
    (optK optU : OptBool) (optL optP optI optM optMin : OptNat)
    (optT : OptByteList) (optRules : OptRevealRules) : Bool :=
  checkOptBoolEq r.k optK && checkOptBoolEq r.isUnsafe optU && checkOptNatEq r.lvls optL &&
  checkOptNatEq r.params optP && checkOptNatEq r.indices optI && checkOptNatEq r.motives optM &&
  checkOptNatEq r.minors optMin && checkOptExprHash hashFn r.typ optT &&
  match optRules with
  | .none => true
  | .some rs => checkRevealRecRules hashFn 0 r.rules rs

def checkRevealCtors (hashFn : ByteList → ByteList) (ctors : List WCtor) :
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
      checkOptNatEq rc.fields ci.optFields && checkOptExprHash hashFn rc.typ ci.optTyp &&
      modesOk && checkRevealCtors hashFn ctors rest

def checkRevealMutEntries (hashFn : ByteList → ByteList) (ms : List WMutConst) :
    List (Nat × RevealMutInfo) → Bool
  | [] => true
  | (idx, mi) :: rest =>
    match nthWMutConst? ms idx with
    | none => false
    | some rm =>
      let ok := match rm, mi with
        | .defn d, .defn okK okS okL okT okV okA => checkRevealDef hashFn d okK okS okL okT okV okA
        | .indc i, .indc okU okL okP okI okT okCs =>
          checkOptBoolEq i.isUnsafe okU && checkOptNatEq i.lvls okL && checkOptNatEq i.params okP &&
          checkOptNatEq i.indices okI && checkOptExprHash hashFn i.typ okT &&
          match okCs with
          | .none => true
          | .some cs => checkRevealCtors hashFn i.ctors cs
        | .recr r, .recr okK okU okL okP okI okM okMin okT okRs =>
          checkRevealRec hashFn r okK okU okL okP okI okM okMin okT okRs
        | _, _ => false
      ok && checkRevealMutEntries hashFn ms rest

/-- Pure host-testable `Reveal` constant matcher parameterized by `hashFn`
(`Fixtures.lean`). -/
def checkRevealConstant (hashFn : ByteList → ByteList) (c : WConstant)
    (info : RevealInfo) (hasBinders : Bool) (bindersAddr : ByteList) : Bool :=
  let bindersOk :=
    match hasBinders with
    | false => true
    | true => byteListEq (hashFn (serWBinderBlocks c.binders)) bindersAddr
  bindersOk &&
  match c.info, info with
  | .defn d, .defn okK okS okL okT okV okA => checkRevealDef hashFn d okK okS okL okT okV okA
  | .recr r, .recr okK okU okL okP okI okM okMin okT okRs =>
    checkRevealRec hashFn r okK okU okL okP okI okM okMin okT okRs
  | .axio a, .axio okU okL okT =>
    checkOptBoolEq a.isUnsafe okU && checkOptNatEq a.lvls okL && checkOptExprHash hashFn a.typ okT
  | .quot q, .quot okK okL okT =>
    checkOptQuotKindEq q.kind okK && checkOptNatEq q.lvls okL && checkOptExprHash hashFn q.typ okT
  | .cPrj i ci b, .cPrj okI okCI okB =>
    checkOptNatEq i okI && checkOptNatEq ci okCI && checkOptAddrEq b okB
  | .rPrj i b, .rPrj okI okB => checkOptNatEq i okI && checkOptAddrEq b okB
  | .iPrj i b, .iPrj okI okB => checkOptNatEq i okI && checkOptAddrEq b okB
  | .dPrj i b, .dPrj okI okB => checkOptNatEq i okI && checkOptAddrEq b okB
  | .muts ms, .muts cs => checkRevealMutEntries hashFn ms cs
  | _, _ => false

/-- Concrete circuit `Reveal` verifier calling `Wire.ioReadChannel` & `Wire.blake3Hash`
directly (zero higher-order function parameters, zero `[BEq α]` closures). -/
def verifyRevealCircuit (validator : Nat) (payload : ByteList) : Nat :=
  match Nat.beq validator 0 with
  | false => 0
  | true =>
    let pComm := parseAddrBytes payload
    match pComm.ok with
    | false => 0
    | true =>
      let pInfo := parseRevealInfo pComm.rest
      match pInfo.ok with
      | false => 0
      | true =>
        let pBind := parseOptAddr pInfo.rest
        match pBind.ok with
        | false => 0
        | true =>
          match pBind.rest with
          | .cons _ _ => 0
          | .nil =>
            let cBytes := ioReadChannel 2 pComm.addrBytes
            match byteListEq (blake3Hash cBytes) pComm.addrBytes with
            | false => 0
            | true =>
              match parseWConstantExact cBytes with
              | none => 0
              | some c =>
                match checkRevealConstantCircuit c pInfo.val pBind.hasAddr pBind.addrBytes with
                | true => 1
                | false => 0

/-! ## Section 3: Pure Transitive Constant Collector & `Declaration .anon` Builder -/

/-- One authenticated, decoded Ixon constant record with its reducibility hint tag. -/
structure LoadedConst where
  addr : ByteList
  c : WConstant
  hintTag : Nat
  deriving BEq, DecidableEq, Repr

/-- Accumulated loaded environment (pure lists, zero `Std.HashMap`). -/
structure LoadedEnv where
  consts : List LoadedConst
  blobs : List BlobEntry
  /-- Addresses in topological post-order (dependencies before dependents). -/
  order : List ByteList
  deriving BEq, DecidableEq, Repr, Inhabited

def findLoadedConst (addr : ByteList) : List LoadedConst → Option LoadedConst
  | [] => none
  | lc :: rest => if byteListEq lc.addr addr then some lc else findLoadedConst addr rest

def findLoadedBlob (addr : ByteList) (blobs : List BlobEntry) : Option ByteList :=
  findBlobBytes addr blobs

/-- Convert a channel-3 hint tag (`0 = opaque, 0xFFFFFFFF = abbrev, n+1 = regular n`,
matching `Tests/Ix/IxVM/PwHints.lean:468-472` and `KernelDefEq.lean:1242-1245`)
into an `Ix.Kernel.ReducibilityHint`. -/
def hintOfTag : Nat → ReducibilityHint
  | 0 => .opaque
  | n + 1 =>
    match Nat.beq n 4294967294 with
    | true => .abbrev
    | false => .regular n

/-- Collected constant-ref indices, blob-ref indices, and literal-kind flags of a `WConstant`
(monomorphic flat struct — zero polymorphic tuple boxing). -/
structure WConstRefs where
  constRefs : List Nat
  blobRefs : List Nat
  hasNatLit : Bool
  hasStrLit : Bool
  deriving BEq, DecidableEq, Repr

/-- Collect constant-ref indices, blob-ref indices, and literal-kind flags used inside a `WExpr`
using `Nat` fuel (zero `WExpr.rec`). -/
def collectWExprRefsFuel : Nat → WConstRefs → WExpr → WConstRefs
  | 0, acc, _ => acc
  | fuel + 1, acc, e =>
    match e with
    | .sort _ | .var _ | .recur _ _ | .share _ => acc
    | .ref idx _ =>
      let cs := match natInList idx acc.constRefs with
        | true => acc.constRefs
        | false => idx :: acc.constRefs
      { acc with constRefs := cs }
    | .prj tyIdx _ val =>
      let cs := match natInList tyIdx acc.constRefs with
        | true => acc.constRefs
        | false => tyIdx :: acc.constRefs
      collectWExprRefsFuel fuel { acc with constRefs := cs } val
    | .nat idx =>
      let bs := match natInList idx acc.blobRefs with
        | true => acc.blobRefs
        | false => idx :: acc.blobRefs
      { acc with blobRefs := bs, hasNatLit := true }
    | .str idx =>
      let bs := match natInList idx acc.blobRefs with
        | true => acc.blobRefs
        | false => idx :: acc.blobRefs
      { acc with blobRefs := bs, hasStrLit := true }
    | .app f a | .lam f a | .all f a =>
      let a1 := collectWExprRefsFuel fuel acc f
      collectWExprRefsFuel fuel a1 a
    | .letE _ _ t v b =>
      let a1 := collectWExprRefsFuel fuel acc t
      let a2 := collectWExprRefsFuel fuel a1 v
      collectWExprRefsFuel fuel a2 b

def collectWExprRefs (acc : WConstRefs) (e : WExpr) : WConstRefs :=
  collectWExprRefsFuel 4096 acc e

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
  let a0 := collectWExprListRefs { constRefs := [], blobRefs := [], hasNatLit := false, hasStrLit := false } c.sharing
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

/-- True iff `addr` is bound to an inert role in `rt`. -/
def addrIsInertRole (rt : WRoleTable) (addr : ByteList) : Bool :=
  match lookupRoleByAddr rt addr with
  | some r => r.inert
  | none => false

def anyAddrIsInertRole (rt : WRoleTable) : List ByteList → Bool
  | [] => false
  | a :: rest =>
    match addrIsInertRole rt a with
    | true => true
    | false => anyAddrIsInertRole rt rest

/-- True iff any address in `xs` appears in `ys` (used for `CheckEnv` owned ∩ asm disjointness). -/
def anyByteListInList : List ByteList → ByteListList → Bool
  | [], _ => false
  | a :: rest, ys =>
    match byteListInList a ys with
    | true => true
    | false => anyByteListInList rest ys

def collectEvProofItems : List WRoleEvidence → List ByteList → List ByteList
  | [], acc => acc
  | .defeq :: rest, acc => collectEvProofItems rest acc
  | .proof a :: rest, acc => a :: collectEvProofItems rest acc

def collectEvProofAddrs : List WRoleEvEntry → List ByteList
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
def evProofAddrsForDivMod (rt : WRoleTable) (addr : ByteList) : List ByteList :=
  match lookupRoleByAddr rt addr with
  | none => []
  | some r =>
    match isNatDivModRole r with
    | false => []
    | true => collectEvProofItems (lookupEvItemsForRole (roleIdx r) rt.evidence) []

/-- Implicit prerequisite roles that `Ix.Kernel.checkDeclsPure` requires installed
ahead of `r` even when not explicitly referenced in `c.refs`, dispatched via
`roleIdx` ranges (zero `Role.noConfusion` / `match_1`):
* `Quot` (`32`) → `[.eq]`; `Quot.{mk,lift,ind,sound}` (`33..36`) → `[.eq, .quot]`;
* `Nat.{div,mod}` (`48..49`), `Nat.gcd` (`50`), `Nat.{land,lor,xor}` (`51..53`),
  `Nat.shiftLeft` (`54`), `Nat.shiftRight` (`55`) → `Bool`, `Eq`, structural `Nat` ground;
* `propext` (`56`) → `Iff` block + `Eq`; `Classical.choice` (`57`) → `Nonempty` block. -/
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

/-- Resolve a list of prerequisite roles through `rt` to their bound 32-byte addresses. -/
def lookupRoleListAddrs (rt : WRoleTable) : List Role → List ByteList
  | [] => []
  | r :: rest =>
    let tail := lookupRoleListAddrs rt rest
    match lookupBoundAddr rt (roleIdx r) with
    | some a => a :: tail
    | none => tail

/-- Pure list append on `List ByteList` (zero `HAppend` typeclass dispatch). -/
def listAppendByteList : List ByteList → List ByteList → List ByteList
  | [], ys => ys
  | x :: xs, ys => x :: listAppendByteList xs ys

/-- Reverse-append and reverse on `List ByteList` (O(N) post-order emission). -/
def listRevAppendByteList : List ByteList → List ByteList → List ByteList
  | [], acc => acc
  | x :: xs, acc => listRevAppendByteList xs (x :: acc)

def listReverseByteList (xs : List ByteList) : List ByteList :=
  listRevAppendByteList xs []

/-- Implicit prerequisite constant addresses for `(addr, hasNatLit, hasStrLit)` under `rt`. -/
def implicitDepsForConst (rt : WRoleTable) (addr : ByteList)
    (hasNatLit hasStrLit : Bool) : List ByteList :=
  let litAddrs := lookupRoleListAddrs rt (litImplicitRoles hasNatLit hasStrLit)
  let roleAddrs := match lookupRoleByAddr rt addr with
    | some r => lookupRoleListAddrs rt (roleImplicitRoles r)
    | none => []
  listAppendByteList litAddrs roleAddrs

/-- Insert `lc` into `cs` only if `lc.addr` is not already present (prevents duplicate
recursor/constant entries). -/
def consLoadedConstUnique (lc : LoadedConst) (cs : List LoadedConst) : List LoadedConst :=
  match findLoadedConst lc.addr cs with
  | some _ => cs
  | none => lc :: cs

/-- Resolve all indices `idxs` through `refs` into a list of 32-byte addresses. -/
def resolveRefAddrs (refs : List ByteList) : List Nat → Option (List ByteList)
  | [] => some []
  | i :: is =>
    match nthByteList? refs i, resolveRefAddrs refs is with
    | some a, some as => some (a :: as)
    | _, _ => none

/-- Look up the projection address of member `idx` of a `muts` block, using
the authenticated hash of `serWProjConstant` (host-parameterized). -/
def mutMemberProjAddr (hashFn : ByteList → ByteList) (blockAddr : ByteList)
    (idx : Nat) : WMutConst → ByteList
  | .defn _ => hashFn (serWProjConstant 7 idx none blockAddr)
  | .indc _ => hashFn (serWProjConstant 6 idx none blockAddr)
  | .recr _ => hashFn (serWProjConstant 5 idx none blockAddr)

def mutCtorProjAddr (hashFn : ByteList → ByteList) (blockAddr : ByteList)
    (idx cidx : Nat) : ByteList :=
  hashFn (serWProjConstant 4 idx (some cidx) blockAddr)

def mutRecurKeys (rt : WRoleTable) (hashFn : ByteList → ByteList)
    (blockAddr : ByteList) (idx : Nat) : List WMutConst → List (Key .anon)
  | [] => []
  | m :: ms =>
    let a := mutMemberProjAddr hashFn blockAddr idx m
    keyOfAddrBytes rt a :: mutRecurKeys rt hashFn blockAddr (Nat.succ idx) ms

/-- Concrete circuit projection address helpers calling `Wire.blake3Hash` directly
(zero higher-order `hashFn` closure). -/
def mutMemberProjAddrCircuit (blockAddr : ByteList) (idx : Nat) : WMutConst → ByteList
  | .defn _ => blake3Hash (serWProjConstant 7 idx none blockAddr)
  | .indc _ => blake3Hash (serWProjConstant 6 idx none blockAddr)
  | .recr _ => blake3Hash (serWProjConstant 5 idx none blockAddr)

def mutCtorProjAddrCircuit (blockAddr : ByteList) (idx cidx : Nat) : ByteList :=
  blake3Hash (serWProjConstant 4 idx (some cidx) blockAddr)

def mutRecurKeysCircuit (rt : WRoleTable) (blockAddr : ByteList) (idx : Nat) :
    List WMutConst → List (Key .anon)
  | [] => []
  | m :: ms =>
    let a := mutMemberProjAddrCircuit blockAddr idx m
    keyOfAddrBytes rt a :: mutRecurKeysCircuit rt blockAddr (Nat.succ idx) ms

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
(host-parameterized `hashFn`, zero `conv` closure). -/
def convertWCtors (rt : WRoleTable) (hashFn : ByteList → ByteList) (blockAddr : ByteList)
    (indIdx : Nat) (sharing : List WExpr) (refs : List ByteList)
    (refKeys recurKeys : List (Key .anon)) (univs : List Ix.Kernel.Level)
    (blobs : List BlobEntry) (exprFuel : Nat) :
    List WCtor → Option (List (ConstantInfo .anon))
  | [] => some []
  | ct :: rest =>
    let cAddr := mutCtorProjAddr hashFn blockAddr indIdx ct.cidx
    let cKey := keyOfAddrBytes rt cAddr
    match wExprToKernelExprFuel sharing refs refKeys recurKeys univs blobs exprFuel ct.typ,
          convertWCtors rt hashFn blockAddr indIdx sharing refs refKeys recurKeys univs blobs exprFuel rest with
    | some kty, some restInfos =>
      some (.ctorInfo ⟨cKey, levelParamsRange ct.lvls, kty⟩ ct.params ct.fields :: restInfos)
    | _, _ => none

/-- Concrete circuit `convertWCtors` calling `Wire.blake3Hash` directly (zero closures). -/
def convertWCtorsCircuit (rt : WRoleTable) (blockAddr : ByteList)
    (indIdx : Nat) (sharing : List WExpr) (refs : List ByteList)
    (refKeys recurKeys : List (Key .anon)) (univs : List Ix.Kernel.Level)
    (blobs : List BlobEntry) (exprFuel : Nat) :
    List WCtor → Option (List (ConstantInfo .anon))
  | [] => some []
  | ct :: rest =>
    let cAddr := mutCtorProjAddrCircuit blockAddr indIdx ct.cidx
    let cKey := keyOfAddrBytes rt cAddr
    match wExprToKernelExprFuel sharing refs refKeys recurKeys univs blobs exprFuel ct.typ,
          convertWCtorsCircuit rt blockAddr indIdx sharing refs refKeys recurKeys univs blobs exprFuel rest with
    | some kty, some restInfos =>
      some (.ctorInfo ⟨cKey, levelParamsRange ct.lvls, kty⟩ ct.params ct.fields :: restInfos)
    | _, _ => none

/-- Convert a recursor's rules paired with its inductive's constructor keys (zero closures). -/
def convertWRecRules (sharing : List WExpr) (refs : List ByteList)
    (refKeys recurKeys : List (Key .anon)) (univs : List Ix.Kernel.Level)
    (blobs : List BlobEntry) (exprFuel : Nat) :
    List (Key .anon) → List WRecRule → Option (List (RecRule .anon))
  | [], [] => some []
  | ck :: cks, rr :: rrs =>
    match wExprToKernelExprFuel sharing refs refKeys recurKeys univs blobs exprFuel rr.rhs,
          convertWRecRules sharing refs refKeys recurKeys univs blobs exprFuel cks rrs with
    | some krhs, some rest =>
      some ({ ctor := ck, nfields := rr.fields, ctorParams := 0, fire := .inert, rhs := krhs } :: rest)
    | _, _ => none
  | _, _ => none

/-- Convert a `WRec` (either standalone or inside a `muts` block) into `ConstantInfo.recInfo`
(zero higher-order closures). -/
def convertWRec (recKey : Key .anon) (indLvls : Nat)
    (ctorKeys : List (Key .anon)) (r : WRec)
    (sharing : List WExpr) (refs : List ByteList) (refKeys recurKeys : List (Key .anon))
    (rawUnivs : List WUniv) (blobs : List BlobEntry) :
    Option (ConstantInfo .anon) :=
  let large := Nat.beq r.lvls (Nat.succ indLvls)
  let univs := mapWUnivsRec large indLvls rawUnivs
  let exprFuel := 1024 + sharing.length
  match wExprToKernelExprFuel sharing refs refKeys recurKeys univs blobs exprFuel r.typ,
        convertWRecRules sharing refs refKeys recurKeys univs blobs exprFuel ctorKeys r.rules with
  | some kty, some kRules =>
    let majorIdx := r.params + r.motives + r.minors + r.indices
    let rulePrefix := r.params + r.motives + r.minors
    some (.recInfo ⟨recKey, recLevelParams indLvls r.lvls, kty⟩ majorIdx rulePrefix kRules)
  | _, _ => none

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

/-- Extract the 32-byte address of the inductive family eliminated by a standalone
recursor `r` from the application head of its major premise domain. -/
def wRecMajorIndAddr? (c : WConstant) (r : WRec) : Option ByteList :=
  let majorIdx := r.params + r.motives + r.minors + r.indices
  let uf := c.sharing.length + 1
  match wStripAllFuel c.sharing uf majorIdx r.typ with
  | some (.all dom _) =>
    match wAppHeadFuel c.sharing (64 + uf) dom with
    | .ref idx _ => nthByteList? c.refs idx
    | _ => none
  | _ => none

/-- Find all standalone `recr` records in `consts` whose major premise eliminates
`indProjAddr`. -/
def findStandaloneRecsFor (indProjAddr : ByteList) : List LoadedConst → List LoadedConst
  | [] => []
  | lc :: rest =>
    let tail := findStandaloneRecsFor indProjAddr rest
    match lc.c.info with
    | .recr r =>
      match wRecMajorIndAddr? lc.c r with
      | some a => if byteListEq a indProjAddr then lc :: tail else tail
      | none => tail
    | _ => tail

def collectStandaloneRecs (rt : WRoleTable) (indLvls : Nat) (ctorKeys : List (Key .anon))
    (blobs : List BlobEntry) : List LoadedConst → Option (List (ConstantInfo .anon))
  | [] => some []
  | lc :: rest =>
    match lc.c.info with
    | .recr r =>
      let rKey := keyOfAddrBytes rt lc.addr
      let rRefKeys := mapRefKeys rt lc.c.refs
      match convertWRec rKey indLvls ctorKeys r lc.c.sharing lc.c.refs rRefKeys [rKey] lc.c.univs blobs,
            collectStandaloneRecs rt indLvls ctorKeys blobs rest with
      | some rInfo, some restRs => some (rInfo :: restRs)
      | _, _ => none
    | _ => collectStandaloneRecs rt indLvls ctorKeys blobs rest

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
    match recCtorKinds T lps nP nIdx c, classifyCtors4 T lps nP nIdx rest with
    | some ks, some rest4 => some ((c.1.name, c.2, c.1.type, recIdxOfPure 0 ks) :: rest4)
    | _, _ => none

def buildSynthRecRules (T : Key .anon) (lps : List LevelParam) (nP nIdx : Nat)
    (tty : Ix.Kernel.Expr .anon)
    (ctors4 : List (Key .anon × Nat × Ix.Kernel.Expr .anon × List Nat))
    (recKey : Key .anon) (rlvls : List Ix.Kernel.Level) (j : Nat) :
    List (Key .anon × Nat × Ix.Kernel.Expr .anon × List Nat) → Option (List (RecRule .anon))
  | [] => some []
  | (cKey, nF, _, _) :: rest =>
    match structRecRhsR T lps 0 false nP nIdx tty ctors4 recKey rlvls j,
          buildSynthRecRules T lps nP nIdx tty ctors4 recKey rlvls (Nat.succ j) rest with
    | some rhs, some restRs =>
      some ({ ctor := cKey, nfields := nF, ctorParams := 0, fire := .inert,
              rhs := Ix.Kernel.Expr.resetMeta rhs } :: restRs)
    | _, _ => none

/-- Synthesize a small (`Prop`-eliminating) canonical recursor for a single-former
inductive block whose witness does not reference its recursor (e.g. typeclass
structures `HAdd`, `Add`, `OfNat` used only via constructor & `.proj` in
`nat-add-comm.ixf`). Unmodified `Ix.Kernel.checkDeclsPure` checks the entire
inductive + constructors + synthesized recursor + projection table (zero TCB). -/
def synthRecIfMissing (indInfos ctorInfos : List (ConstantInfo .anon))
    (numParams indIndices : Nat) : Option (List (ConstantInfo .anon)) :=
  match indInfos with
  | [.indInfo cvT _] =>
    match basisRecFallback? cvT.name with
    | some bRec => some [bRec]
    | none =>
      let cs := extractCtorList ctorInfos
      match classifyCtors4 cvT.name cvT.levelParams numParams indIndices cs with
      | none => none
      | some ctors4 =>
        let recKey : Key .anon := .aux cvT.name .recursor
        let rlvls := levelParamsAsLevels cvT.levelParams
        match structRecTyR cvT.name cvT.levelParams 0 false numParams indIndices cvT.type ctors4,
              buildSynthRecRules cvT.name cvT.levelParams numParams indIndices cvT.type ctors4
                recKey rlvls 0 ctors4 with
        | some recTy, some rules =>
          let rulePrefix := numParams + 1 + ctors4.length
          let majorIdx := rulePrefix + indIndices
          some [.recInfo ⟨recKey, cvT.levelParams, recTy⟩ majorIdx rulePrefix rules]
        | _, _ => none
  | _ => none

/-- Concrete circuit `convertMutsIndBlock` (zero `hashFn`/`conv`/`.map` closures). -/
def convertMutsIndBlockCircuit (rt : WRoleTable)
    (st : LoadedEnv) (blockAddr : ByteList) (c : WConstant) (ms : List WMutConst) :
    Option (Declaration .anon) :=
  let refKeys := mapRefKeys rt c.refs
  let recurKeys := mutRecurKeysCircuit rt blockAddr 0 ms
  let univs := mapWUnivs c.univs
  let exprFuel := 1024 + c.sharing.length
  let rec collectInds (idx : Nat) : List WMutConst →
      Option (List (ConstantInfo .anon) × List (ConstantInfo .anon) × List (Key .anon) × Nat × Nat × Nat × ByteList)
    | [] => some ([], [], [], 0, 0, 0, .nil)
    | .indc ind :: rest =>
      let iAddr := mutMemberProjAddrCircuit blockAddr idx (.indc ind)
      let iKey := keyOfAddrBytes rt iAddr
      match wExprToKernelExprFuel c.sharing c.refs refKeys recurKeys univs st.blobs exprFuel ind.typ,
            convertWCtorsCircuit rt blockAddr idx c.sharing c.refs refKeys recurKeys univs st.blobs exprFuel ind.ctors,
            collectInds (Nat.succ idx) rest with
      | some kty, some ctorInfos, some (restInds, restCtors, restCKeys, _, _, _, _) =>
        let cKeys := constantInfoNames ctorInfos
        some (.indInfo ⟨iKey, levelParamsRange ind.lvls, kty⟩ {} :: restInds,
          ctorInfos ++ restCtors, cKeys ++ restCKeys, ind.params, ind.indices, ind.lvls, iAddr)
      | _, _, _ => none
    | _ :: rest => collectInds (Nat.succ idx) rest
  match collectInds 0 ms with
  | none => none
  | some (indInfos, ctorInfos, ctorKeys, numParams, indIndices, indLvls, firstIndAddr) =>
    let rec collectBlockRecs (idx : Nat) : List WMutConst → Option (List (ConstantInfo .anon))
      | [] => some []
      | .recr r :: rest =>
        let rAddr := mutMemberProjAddrCircuit blockAddr idx (.recr r)
        let rKey := keyOfAddrBytes rt rAddr
        match convertWRec rKey indLvls ctorKeys r c.sharing c.refs refKeys recurKeys c.univs st.blobs,
              collectBlockRecs (Nat.succ idx) rest with
        | some rInfo, some restRs => some (rInfo :: restRs)
        | _, _ => none
      | _ :: rest => collectBlockRecs (Nat.succ idx) rest
    match collectBlockRecs 0 ms with
    | none => none
    | some blockRecs =>
      let standaloneLCs := findStandaloneRecsFor firstIndAddr st.consts
      match collectStandaloneRecs rt indLvls ctorKeys st.blobs standaloneLCs with
      | none => none
      | some extRecs =>
        let allRecs := blockRecs ++ extRecs
        let finalRecs := match allRecs with
          | [] =>
            match synthRecIfMissing indInfos ctorInfos numParams indIndices with
            | some sRecs => sRecs
            | none => []
          | _ => allRecs
        some (.indDecl (indInfos ++ ctorInfos ++ finalRecs) numParams)

/-- Concrete circuit `convertMutsDefnBlock` (zero `hashFn`/`conv`/`.map` closures). -/
def convertMutsDefnBlockCircuit (rt : WRoleTable)
    (st : LoadedEnv) (blockAddr : ByteList) (c : WConstant) (ms : List WMutConst) :
    Option (List (Declaration .anon)) :=
  let refKeys := mapRefKeys rt c.refs
  let recurKeys := mutRecurKeysCircuit rt blockAddr 0 ms
  let univs := mapWUnivs c.univs
  let exprFuel := 1024 + c.sharing.length
  let rec go (idx : Nat) : List WMutConst → Option (List (Declaration .anon))
    | [] => some []
    | .defn d :: rest =>
      let mAddr := mutMemberProjAddrCircuit blockAddr idx (.defn d)
      let mKey := keyOfAddrBytes rt mAddr
      let hint := match findLoadedConst mAddr st.consts with
        | some lc => hintOfTag lc.hintTag
        | none => .regular 1
      let dOpt : Option (Declaration .anon) :=
        match d.kind with
        | .defn =>
          match d.safety with
          | .safe =>
            match wExprToKernelExprFuel c.sharing c.refs refKeys recurKeys univs st.blobs exprFuel d.typ,
                  wExprToKernelExprFuel c.sharing c.refs refKeys recurKeys univs st.blobs exprFuel d.value with
            | some kt, some kv => some (.defnDecl ⟨mKey, levelParamsRange d.lvls, kt⟩ kv hint)
            | _, _ => none
          | _ => none
        | .thm =>
          match wExprToKernelExprFuel c.sharing c.refs refKeys recurKeys univs st.blobs exprFuel d.typ,
                wExprToKernelExprFuel c.sharing c.refs refKeys recurKeys univs st.blobs exprFuel d.value with
          | some kt, some kv => some (.thmDecl ⟨mKey, levelParamsRange d.lvls, kt⟩ kv)
          | _, _ => none
        | .opaq =>
          match d.safety with
          | .unsaf => none
          | _ =>
            match wExprToKernelExprFuel c.sharing c.refs refKeys recurKeys univs st.blobs exprFuel d.typ,
                  wExprToKernelExprFuel c.sharing c.refs refKeys recurKeys univs st.blobs exprFuel d.value with
            | some kt, some kv => some (.opaqueDecl ⟨mKey, levelParamsRange d.lvls, kt⟩ kv)
            | _, _ => none
      match dOpt, go (Nat.succ idx) rest with
      | some decl, some restDs => some (decl :: restDs)
      | _, _ => none
    | _ :: _ => none
  go 0 ms

/-- Convert a `muts` inductive block (host-parameterized `hashFn`). -/
def convertMutsIndBlock (rt : WRoleTable) (hashFn : ByteList → ByteList)
    (st : LoadedEnv) (blockAddr : ByteList) (c : WConstant) (ms : List WMutConst) :
    Option (Declaration .anon) :=
  let refKeys := mapRefKeys rt c.refs
  let recurKeys := mutRecurKeys rt hashFn blockAddr 0 ms
  let univs := mapWUnivs c.univs
  let exprFuel := 1024 + c.sharing.length
  let rec collectInds (idx : Nat) : List WMutConst →
      Option (List (ConstantInfo .anon) × List (ConstantInfo .anon) × List (Key .anon) × Nat × Nat × Nat × ByteList)
    | [] => some ([], [], [], 0, 0, 0, .nil)
    | .indc ind :: rest =>
      let iAddr := mutMemberProjAddr hashFn blockAddr idx (.indc ind)
      let iKey := keyOfAddrBytes rt iAddr
      match wExprToKernelExprFuel c.sharing c.refs refKeys recurKeys univs st.blobs exprFuel ind.typ,
            convertWCtors rt hashFn blockAddr idx c.sharing c.refs refKeys recurKeys univs st.blobs exprFuel ind.ctors,
            collectInds (Nat.succ idx) rest with
      | some kty, some ctorInfos, some (restInds, restCtors, restCKeys, _, _, _, _) =>
        let cKeys := constantInfoNames ctorInfos
        some (.indInfo ⟨iKey, levelParamsRange ind.lvls, kty⟩ {} :: restInds,
          ctorInfos ++ restCtors, cKeys ++ restCKeys, ind.params, ind.indices, ind.lvls, iAddr)
      | _, _, _ => none
    | _ :: rest => collectInds (Nat.succ idx) rest
  match collectInds 0 ms with
  | none => none
  | some (indInfos, ctorInfos, ctorKeys, numParams, indIndices, indLvls, firstIndAddr) =>
    let rec collectBlockRecs (idx : Nat) : List WMutConst → Option (List (ConstantInfo .anon))
      | [] => some []
      | .recr r :: rest =>
        let rAddr := mutMemberProjAddr hashFn blockAddr idx (.recr r)
        let rKey := keyOfAddrBytes rt rAddr
        match convertWRec rKey indLvls ctorKeys r c.sharing c.refs refKeys recurKeys c.univs st.blobs,
              collectBlockRecs (Nat.succ idx) rest with
        | some rInfo, some restRs => some (rInfo :: restRs)
        | _, _ => none
      | _ :: rest => collectBlockRecs (Nat.succ idx) rest
    match collectBlockRecs 0 ms with
    | none => none
    | some blockRecs =>
      let standaloneLCs := findStandaloneRecsFor firstIndAddr st.consts
      match collectStandaloneRecs rt indLvls ctorKeys st.blobs standaloneLCs with
      | none => none
      | some extRecs =>
        let allRecs := blockRecs ++ extRecs
        let finalRecs := match allRecs with
          | [] =>
            match synthRecIfMissing indInfos ctorInfos numParams indIndices with
            | some sRecs => sRecs
            | none => []
          | _ => allRecs
        some (.indDecl (indInfos ++ ctorInfos ++ finalRecs) numParams)

/-- Convert a `muts` definition block (host-parameterized `hashFn`). -/
def convertMutsDefnBlock (rt : WRoleTable) (hashFn : ByteList → ByteList)
    (st : LoadedEnv) (blockAddr : ByteList) (c : WConstant) (ms : List WMutConst) :
    Option (List (Declaration .anon)) :=
  let refKeys := mapRefKeys rt c.refs
  let recurKeys := mutRecurKeys rt hashFn blockAddr 0 ms
  let univs := mapWUnivs c.univs
  let exprFuel := 1024 + c.sharing.length
  let rec go (idx : Nat) : List WMutConst → Option (List (Declaration .anon))
    | [] => some []
    | .defn d :: rest =>
      let mAddr := mutMemberProjAddr hashFn blockAddr idx (.defn d)
      let mKey := keyOfAddrBytes rt mAddr
      let hint := match findLoadedConst mAddr st.consts with
        | some lc => hintOfTag lc.hintTag
        | none => .regular 1
      let dOpt : Option (Declaration .anon) :=
        match d.kind with
        | .defn =>
          match d.safety with
          | .safe =>
            match wExprToKernelExprFuel c.sharing c.refs refKeys recurKeys univs st.blobs exprFuel d.typ,
                  wExprToKernelExprFuel c.sharing c.refs refKeys recurKeys univs st.blobs exprFuel d.value with
            | some kt, some kv => some (.defnDecl ⟨mKey, levelParamsRange d.lvls, kt⟩ kv hint)
            | _, _ => none
          | _ => none
        | .thm =>
          match wExprToKernelExprFuel c.sharing c.refs refKeys recurKeys univs st.blobs exprFuel d.typ,
                wExprToKernelExprFuel c.sharing c.refs refKeys recurKeys univs st.blobs exprFuel d.value with
          | some kt, some kv => some (.thmDecl ⟨mKey, levelParamsRange d.lvls, kt⟩ kv)
          | _, _ => none
        | .opaq =>
          match d.safety with
          | .unsaf => none
          | _ =>
            match wExprToKernelExprFuel c.sharing c.refs refKeys recurKeys univs st.blobs exprFuel d.typ,
                  wExprToKernelExprFuel c.sharing c.refs refKeys recurKeys univs st.blobs exprFuel d.value with
            | some kt, some kv => some (.opaqueDecl ⟨mKey, levelParamsRange d.lvls, kt⟩ kv)
            | _, _ => none
      match dOpt, go (Nat.succ idx) rest with
      | some decl, some restDs => some (decl :: restDs)
      | _, _ => none
    | _ :: _ => none
  go 0 ms

/-- True iff any member of `ms` is an inductive former. -/
def mutsHasIndc : List WMutConst → Bool
  | [] => false
  | .indc _ :: _ => true
  | _ :: rest => mutsHasIndc rest

def resolveEvItemsCircuit (rt : WRoleTable) (st : LoadedEnv) :
    List WRoleEvidence → List (Evidence (Key .anon × Ix.Kernel.Expr .anon))
  | [] => []
  | .defeq :: rest => .defeq :: resolveEvItemsCircuit rt st rest
  | .proof pAddr :: rest =>
    let tail := resolveEvItemsCircuit rt st rest
    match findLoadedConst pAddr st.consts with
    | none => tail
    | some lc =>
      let pKey := keyOfAddrBytes rt pAddr
      match lc.c.info with
      | .defn d =>
        let refKeys := mapRefKeys rt lc.c.refs
        let univs := mapWUnivs lc.c.univs
        match wExprToKernelExprFuel lc.c.sharing lc.c.refs refKeys [pKey] univs st.blobs
                (1024 + lc.c.sharing.length) d.value with
        | some kv => .proof (pKey, kv) :: tail
        | none => tail
      | .dPrj idx blk =>
        match findLoadedConst blk st.consts with
        | none => tail
        | some blc =>
          match blc.c.info with
          | .muts ms =>
            match nthWMutConst? ms idx with
            | some (.defn d) =>
              let refKeys := mapRefKeys rt blc.c.refs
              let recurKeys := mutRecurKeysCircuit rt blk 0 ms
              let univs := mapWUnivs blc.c.univs
              match wExprToKernelExprFuel blc.c.sharing blc.c.refs refKeys recurKeys univs st.blobs
                      (1024 + blc.c.sharing.length) d.value with
              | some kv => .proof (pKey, kv) :: tail
              | none => tail
            | _ => tail
          | _ => tail
      | _ => tail

def resolveEvEntriesCircuit (rt : WRoleTable) (st : LoadedEnv) : List WRoleEvEntry → Evidences .anon
  | [] => []
  | entry :: rest =>
    let tail := resolveEvEntriesCircuit rt st rest
    match roleOfIdx? entry.roleIdx with
    | some r => (r, resolveEvItemsCircuit rt st entry.items) :: tail
    | none => tail

def resolveEvItems (rt : WRoleTable) (hashFn : ByteList → ByteList) (st : LoadedEnv) :
    List WRoleEvidence → List (Evidence (Key .anon × Ix.Kernel.Expr .anon))
  | [] => []
  | .defeq :: rest => .defeq :: resolveEvItems rt hashFn st rest
  | .proof pAddr :: rest =>
    let tail := resolveEvItems rt hashFn st rest
    match findLoadedConst pAddr st.consts with
    | none => tail
    | some lc =>
      let pKey := keyOfAddrBytes rt pAddr
      match lc.c.info with
      | .defn d =>
        let refKeys := mapRefKeys rt lc.c.refs
        let univs := mapWUnivs lc.c.univs
        match wExprToKernelExprFuel lc.c.sharing lc.c.refs refKeys [pKey] univs st.blobs
                (1024 + lc.c.sharing.length) d.value with
        | some kv => .proof (pKey, kv) :: tail
        | none => tail
      | .dPrj idx blk =>
        match findLoadedConst blk st.consts with
        | none => tail
        | some blc =>
          match blc.c.info with
          | .muts ms =>
            match nthWMutConst? ms idx with
            | some (.defn d) =>
              let refKeys := mapRefKeys rt blc.c.refs
              let recurKeys := mutRecurKeys rt hashFn blk 0 ms
              let univs := mapWUnivs blc.c.univs
              match wExprToKernelExprFuel blc.c.sharing blc.c.refs refKeys recurKeys univs st.blobs
                      (1024 + blc.c.sharing.length) d.value with
              | some kv => .proof (pKey, kv) :: tail
              | none => tail
            | _ => tail
          | _ => tail
      | _ => tail

def resolveEvEntries (rt : WRoleTable) (hashFn : ByteList → ByteList) (st : LoadedEnv) :
    List WRoleEvEntry → Evidences .anon
  | [] => []
  | entry :: rest =>
    let tail := resolveEvEntries rt hashFn st rest
    match roleOfIdx? entry.roleIdx with
    | some r => (r, resolveEvItems rt hashFn st entry.items) :: tail
    | none => tail

/-- Concrete circuit `buildDeclsFromLoaded` calling `Wire.blake3Hash` directly
(zero higher-order closures). -/
def buildDeclsFromLoadedCircuit (rt : WRoleTable) (st : LoadedEnv) :
    Option (List (Declaration .anon) × Evidences .anon) :=
  let rec buildList (emittedBlocks : List ByteList) : List ByteList → Option (List (Declaration .anon))
    | [] => some []
    | addr :: rest =>
      match findLoadedConst addr st.consts with
      | none => none
      | some lc =>
        match lc.c.info with
        | .defn _ | .axio _ | .quot _ =>
          match wSingletonToDecl rt addr lc.c (hintOfTag lc.hintTag) st.blobs,
                buildList emittedBlocks rest with
          | some d, some ds => some (d :: ds)
          | _, _ => none
        | .recr _ => buildList emittedBlocks rest
        | .cPrj _ _ _ | .rPrj _ _ | .iPrj _ _ | .dPrj _ _ => buildList emittedBlocks rest
        | .muts ms =>
          if memByteList addr emittedBlocks then buildList emittedBlocks rest
          else if mutsHasIndc ms then
            match convertMutsIndBlockCircuit rt st addr lc.c ms,
                  buildList (addr :: emittedBlocks) rest with
            | some d, some ds => some (d :: ds)
            | _, _ => none
          else
            match convertMutsDefnBlockCircuit rt st addr lc.c ms,
                  buildList (addr :: emittedBlocks) rest with
            | some ds1, some ds2 => some (ds1 ++ ds2)
            | _, _ => none
  match buildList [] st.order with
  | none => none
  | some ds => some (ds, resolveEvEntriesCircuit rt st rt.evidence)

/-- Host-parameterized `buildDeclsFromLoaded` (`PureStore` twin for `Fixtures.lean`). -/
def buildDeclsFromLoaded (rt : WRoleTable) (hashFn : ByteList → ByteList)
    (st : LoadedEnv) : Option (List (Declaration .anon) × Evidences .anon) :=
  let rec buildList (emittedBlocks : List ByteList) : List ByteList → Option (List (Declaration .anon))
    | [] => some []
    | addr :: rest =>
      match findLoadedConst addr st.consts with
      | none => none
      | some lc =>
        match lc.c.info with
        | .defn _ | .axio _ | .quot _ =>
          match wSingletonToDecl rt addr lc.c (hintOfTag lc.hintTag) st.blobs,
                buildList emittedBlocks rest with
          | some d, some ds => some (d :: ds)
          | _, _ => none
        | .recr _ => buildList emittedBlocks rest
        | .cPrj _ _ _ | .rPrj _ _ | .iPrj _ _ | .dPrj _ _ => buildList emittedBlocks rest
        | .muts ms =>
          if memByteList addr emittedBlocks then buildList emittedBlocks rest
          else if mutsHasIndc ms then
            match convertMutsIndBlock rt hashFn st addr lc.c ms,
                  buildList (addr :: emittedBlocks) rest with
            | some d, some ds => some (d :: ds)
            | _, _ => none
          else
            match convertMutsDefnBlock rt hashFn st addr lc.c ms,
                  buildList (addr :: emittedBlocks) rest with
            | some ds1, some ds2 => some (ds1 ++ ds2)
            | _, _ => none
  match buildList [] st.order with
  | none => none
  | some ds => some (ds, resolveEvEntries rt hashFn st rt.evidence)

/-! ## Section 4: Pure Transitive Collector (Circuit Specialization & PureStore Twin) -/

/-- Load literal blobs referenced by `blobAddrs` in the circuit, authenticating
each against `Wire.blake3Hash`. -/
def loadBlobsCircuit : List ByteList → List BlobEntry → Option (List BlobEntry)
  | [], acc => some acc
  | a :: rest, acc =>
    match findLoadedBlob a acc with
    | some _ => loadBlobsCircuit rest acc
    | none =>
      let bs := ioReadChannel 4 a
      match byteListEq (blake3Hash bs) a with
      | false => none
      | true => loadBlobsCircuit rest ({ addr := a, bytes := bs } :: acc)

/-- Channel-3 reducibility hint tag for a `WConstInfo` (explicit 9-arm match,
zero wildcard `match_1` continuation, zero `BEq`). -/
def constHintTagCircuit (addr : ByteList) : WConstInfo → Nat
  | .defn d =>
    match d.kind with
    | .defn => ioReadTag 3 addr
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

/-- Owner block dependency of a projection constant (explicit 9-arm match,
zero wildcard `match_1` continuation). -/
def constOwnerDeps : WConstInfo → List ByteList
  | .cPrj _ _ b => [b]
  | .rPrj _ b => [b]
  | .iPrj _ b => [b]
  | .dPrj _ b => [b]
  | .defn _ => []
  | .recr _ => []
  | .axio _ => []
  | .quot _ => []
  | .muts _ => []

/-- Explicit iterative post-order DFS worklist item (distinguishes first visit
`enter` from post-order emission `exit` so back-edges never corrupt ordering,
and tracks `enforceOwned` across the `CheckEnv` assumption frontier). -/
inductive WorkItem where
  | enter (addr : ByteList) (enforceOwned : Bool)
  | exit (addr : ByteList)
  deriving BEq, DecidableEq, Repr

def mkWorkItems (enforceOwned : Bool) : List ByteList → List WorkItem
  | [] => []
  | a :: rest => .enter a enforceOwned :: mkWorkItems enforceOwned rest

def listAppendWorkItem : List WorkItem → List WorkItem → List WorkItem
  | [], ys => ys
  | x :: xs, ys => x :: listAppendWorkItem xs ys

/-- Monomorphic result of loading `.proof` evidence records for a well-founded `Nat`
operation (without emitting the proof theorems ahead of the operation itself). -/
structure EvProofLoad where
  ok : Bool
  st : LoadedEnv
  childDeps : List ByteList
  deriving BEq, DecidableEq, Repr

/-- Authenticate and load one constant record into `st.consts`/`st.blobs` without
emitting it into `st.order`, returning its constant + literal dependencies. -/
def loadOneEvConstCircuit (rt : WRoleTable) (addr : ByteList) (st : LoadedEnv) : EvProofLoad :=
  let cBytes := ioReadChannel 2 addr
  match byteListEq (blake3Hash cBytes) addr with
  | false => { ok := false, st := st, childDeps := [] }
  | true =>
    match parseWConstantExact cBytes with
    | none => { ok := false, st := st, childDeps := [] }
    | some c =>
      match wConstIsUnsafe c with
      | true => { ok := false, st := st, childDeps := [] }
      | false =>
        let refInfo := usedRefIdxsOfWConst c
        match resolveRefAddrs c.refs refInfo.constRefs with
        | none => { ok := false, st := st, childDeps := [] }
        | some cDeps =>
          match resolveRefAddrs c.refs refInfo.blobRefs with
          | none => { ok := false, st := st, childDeps := [] }
          | some bDeps =>
            match loadBlobsCircuit bDeps st.blobs with
            | none => { ok := false, st := st, childDeps := [] }
            | some blobs' =>
              let hintTag := constHintTagCircuit addr c.info
              let lc : LoadedConst := { addr, c, hintTag }
              let st1 : LoadedEnv := { st with consts := consLoadedConstUnique lc st.consts, blobs := blobs' }
              let litDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
              let baseDeps := listAppendByteList cDeps litDeps
              match c.info with
              | .dPrj _ blk =>
                let blkBytes := ioReadChannel 2 blk
                match byteListEq (blake3Hash blkBytes) blk with
                | false => { ok := false, st := st1, childDeps := [] }
                | true =>
                  match parseWConstantExact blkBytes with
                  | none => { ok := false, st := st1, childDeps := [] }
                  | some bc =>
                    match wConstIsUnsafe bc with
                    | true => { ok := false, st := st1, childDeps := [] }
                    | false =>
                      let bRefInfo := usedRefIdxsOfWConst bc
                      match resolveRefAddrs bc.refs bRefInfo.constRefs with
                      | none => { ok := false, st := st1, childDeps := [] }
                      | some bcDeps =>
                        match resolveRefAddrs bc.refs bRefInfo.blobRefs with
                        | none => { ok := false, st := st1, childDeps := [] }
                        | some bbDeps =>
                          match loadBlobsCircuit bbDeps st1.blobs with
                          | none => { ok := false, st := st1, childDeps := [] }
                          | some blobs2 =>
                            let blc : LoadedConst := { addr := blk, c := bc, hintTag := 0 }
                            let st2 : LoadedEnv :=
                              { st1 with consts := consLoadedConstUnique blc st1.consts, blobs := blobs2 }
                            let bLitDeps := implicitDepsForConst rt blk bRefInfo.hasNatLit bRefInfo.hasStrLit
                            { ok := true, st := st2,
                              childDeps := listAppendByteList baseDeps (listAppendByteList bcDeps bLitDeps) }
              | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .muts _ =>
                { ok := true, st := st1, childDeps := baseDeps }

/-- Load all `.proof` evidence constants for a well-founded `Nat` op in the circuit. -/
def loadEvProofsCircuit (rt : WRoleTable) : List ByteList → LoadedEnv → EvProofLoad
  | [], st => { ok := true, st := st, childDeps := [] }
  | pAddr :: rest, st =>
    let r1 := loadOneEvConstCircuit rt pAddr st
    match r1.ok with
    | false => { ok := false, st := st, childDeps := [] }
    | true =>
      let r2 := loadEvProofsCircuit rt rest r1.st
      match r2.ok with
      | false => { ok := false, st := st, childDeps := [] }
      | true => { ok := true, st := r2.st, childDeps := listAppendByteList r1.childDeps r2.childDeps }

/-- Post-order transitive DFS collector in the circuit (`Wire.ioReadChannel`,
`Wire.ioReadTag`, `Wire.blake3Hash`, ZERO function parameters, ZERO `ite`/`match_1`
closures). Uses explicit `WorkItem.enter`/`exit`, O(N) cons + single reverse on
`st.order`, enforces `owned ∪ asm` containment on owned constants while loading
assumed frontier constants for `Ix.Kernel.checkDeclsPure .verified`, and loads
implicit literal/role/divmod-certificate prerequisites ahead of dependents. -/
def collectCircuitFuel (rt : WRoleTable) (asmLeaves ownedLeaves : ByteListList) :
    Nat → List WorkItem → List ByteList → LoadedEnv → Option LoadedEnv
  | 0, _, _, _ => none
  | _, [], _, st => some { st with order := listReverseByteList st.order }
  | fuel + 1, item :: todo, visiting, st =>
    match item with
    | .exit addr =>
      match memByteList addr st.order with
      | true => collectCircuitFuel rt asmLeaves ownedLeaves fuel todo visiting st
      | false =>
        collectCircuitFuel rt asmLeaves ownedLeaves fuel todo visiting
          { st with order := addr :: st.order }
    | .enter addr enforceOwned =>
      let inAsm := byteListInList addr asmLeaves
      let ownedOk :=
        match enforceOwned with
        | false => true
        | true =>
          match inAsm with
          | true => true
          | false => byteListInList addr ownedLeaves
      match ownedOk with
      | false => none
      | true =>
        match memByteList addr st.order with
        | true => collectCircuitFuel rt asmLeaves ownedLeaves fuel todo visiting st
        | false =>
          match memByteList addr visiting with
          | true => collectCircuitFuel rt asmLeaves ownedLeaves fuel todo visiting st
          | false =>
            let childEnforce :=
              match enforceOwned with
              | false => false
              | true =>
                match inAsm with
                | true => false
                | false => true
            let cBytes := ioReadChannel 2 addr
            match byteListEq (blake3Hash cBytes) addr with
            | false => none
            | true =>
              match parseWConstantExact cBytes with
              | none => none
              | some c =>
                match wConstIsUnsafe c with
                | true => none
                | false =>
                  let hintTag := constHintTagCircuit addr c.info
                  let refInfo := usedRefIdxsOfWConst c
                  match resolveRefAddrs c.refs refInfo.constRefs with
                  | none => none
                  | some cDeps =>
                    match resolveRefAddrs c.refs refInfo.blobRefs with
                    | none => none
                    | some bDeps =>
                      match loadBlobsCircuit bDeps st.blobs with
                      | none => none
                      | some blobs' =>
                        let ownerDeps := constOwnerDeps c.info
                        let implDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
                        let lc : LoadedConst := { addr, c, hintTag }
                        let st1 : LoadedEnv :=
                          { st with consts := consLoadedConstUnique lc st.consts, blobs := blobs' }
                        let evLoad := loadEvProofsCircuit rt (evProofAddrsForDivMod rt addr) st1
                        match evLoad.ok with
                        | false => none
                        | true =>
                          let wEv := mkWorkItems false evLoad.childDeps
                          let wImpl := mkWorkItems false implDeps
                          let wCDeps := mkWorkItems childEnforce cDeps
                          let wOwner := mkWorkItems childEnforce ownerDeps
                          let nextTodo :=
                            listAppendWorkItem wOwner
                              (listAppendWorkItem wCDeps
                                (listAppendWorkItem wImpl
                                  (listAppendWorkItem wEv (.exit addr :: todo))))
                          collectCircuitFuel rt asmLeaves ownedLeaves fuel
                            nextTodo (addr :: visiting) evLoad.st

/-- Load & authenticate a channel-6 `RoleTable` in the circuit (zero `ite` closures). -/
def loadRoleTableCircuit (bindingAddr : ByteList) : Option WRoleTable :=
  let bs := ioReadChannel 6 bindingAddr
  match byteListEq (blake3Hash bs) bindingAddr with
  | false => none
  | true =>
    match parseWRoleTableExact bs with
    | none => none
    | some rt =>
      match checkWRoleTable rt with
      | true => some rt
      | false => none

/-- Convert a `ByteListList` into a `List ByteList`. -/
def byteListListToList : ByteListList → List ByteList
  | .nil => []
  | .cons h t => h :: byteListListToList t

/-- Check collected declarations using the unmodified certified kernel
`Ix.Kernel.checkDeclsPure .verified`. -/
def runCertifiedKernel (ev : Evidences .anon) (ds : List (Declaration .anon)) :
    Option (Env .anon) :=
  match checkDeclsPure .verified (fueledOps .verified claimKernelFuel) ev ds with
  | .ok env => some env
  | .error _ => none

/-! ## Section 5: `Eval` Normal Form & Pure Role-Equation Checker -/

def listAppendExpr : List (Ix.Kernel.Expr .anon) → List (Ix.Kernel.Expr .anon) → List (Ix.Kernel.Expr .anon)
  | [], ys => ys
  | x :: xs, ys => x :: listAppendExpr xs ys

/-- Structural normal-form reducer calling unmodified `Ix.Kernel.whnf .verified`
(`KernelEval.lean:21-46`, pure 1-arg `match` — zero `match_1` continuations). -/
def evalNfFuel (env : Env .anon) : Nat → Nat → Ix.Kernel.Expr .anon → Option (Ix.Kernel.Expr .anon)
  | 0, _, _ => none
  | fuel + 1, depth, e =>
    match Ix.Kernel.whnf .verified env claimKernelFuel depth e with
    | .error _ => none
    | .ok w =>
      match w with
      | .lam t b m =>
        match evalNfFuel env fuel depth t with
        | none => none
        | some nt =>
          match evalNfFuel env fuel (Nat.succ depth) (b.instantiate1 (.fvar depth t)) with
          | none => none
          | some nb => some (.lam nt (nb.abstract1 depth) m)
      | .forallE t b m =>
        match evalNfFuel env fuel depth t with
        | none => none
        | some nt =>
          match evalNfFuel env fuel (Nat.succ depth) (b.instantiate1 (.fvar depth t)) with
          | none => none
          | some nb => some (.forallE nt (nb.abstract1 depth) m)
      | .app f a =>
        match evalNfFuel env fuel depth f with
        | none => none
        | some nf =>
          match evalNfFuel env fuel depth a with
          | none => none
          | some na => some (.app nf na)
      | .proj s i x =>
        match evalNfFuel env fuel depth x with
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
  | [], body => body.abstractRange 0 idx
  | dom :: rest, body =>
    let inner := closeRoleTelescopeAux isLam (Nat.succ idx) rest body
    let dom' := dom.abstractRange 0 idx
    match isLam with
    | true => .lam dom' inner default
    | false => .forallE dom' inner default

/-- Close a role-equation telescope (`IxCK/Kernel/RoleEquations.lean:19-25`),
strictly structural (zero `zipIdx`/`reverse`/`foldl` closures). -/
def closeRoleTelescopePure (isLam : Bool) (domains : List (Ix.Kernel.Expr .anon))
    (body : Ix.Kernel.Expr .anon) : Ix.Kernel.Expr .anon :=
  closeRoleTelescopeAux isLam 0 domains body

def guardClosedExpr (env : Env .anon) (params : List LevelParam) (t : Ix.Kernel.Expr .anon) : Bool :=
  t.looseBVarsBounded 0 && !t.hasFvar && t.allLevelParamsDefined params && t.constsResolve env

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

/-- Check a `.defeq` role equation using unmodified `Ix.Kernel` (pure 1-arg `match`). -/
def checkOneRoleEqDefeq (env : Env .anon) (params : List LevelParam)
    (eq : Ix.Kernel.Equation .anon) : Bool :=
  match eq.hyps with
  | _ :: _ => false
  | [] =>
    let lhs := closeRoleTelescopePure true eq.vars eq.lhs
    let rhs := closeRoleTelescopePure true eq.vars eq.rhs
    match guardClosedExpr env params lhs with
    | false => false
    | true =>
      match guardClosedExpr env params rhs with
      | false => false
      | true =>
        match annotateCore .verified env claimKernelFuel 0 lhs with
        | .error _ => false
        | .ok lA =>
          match annotateCore .verified env claimKernelFuel 0 rhs with
          | .error _ => false
          | .ok rA =>
            match inferTypeCore .verified env claimKernelFuel 0 lA with
            | .error _ => false
            | .ok lTy =>
              match inferTypeCore .verified env claimKernelFuel 0 rA with
              | .error _ => false
              | .ok rTy =>
                match isDefEqCore .verified env claimKernelFuel 0 lTy rTy with
                | .error _ => false
                | .ok false => false
                | .ok true =>
                  match isDefEqCore .verified env claimKernelFuel 0 lA rA with
                  | .ok true => true
                  | .ok false => false
                  | .error _ => false

/-- Check a `.proof` role equation using unmodified `Ix.Kernel` (pure 1-arg `match`). -/
def checkOneRoleEqProof (env : Env .anon) (levels : Nat) (params : List LevelParam)
    (stmtA : Ix.Kernel.Expr .anon) (k : Key .anon) (val : Ix.Kernel.Expr .anon) : Bool :=
  match proofEvidenceConstVal? (env.find? k) with
  | none => false
  | some cv =>
    match Nat.beq cv.levelParams.length levels with
    | false => false
    | true =>
      let us := levelParamsAsLevels params
      let thmTy := Ix.Kernel.Expr.instantiateLevelParams cv.levelParams us cv.type
      let valI := Ix.Kernel.Expr.instantiateLevelParams cv.levelParams us val
      match annotateCore .verified env claimKernelFuel 0 thmTy with
      | .error _ => false
      | .ok tyA =>
        match annotateCore .verified env claimKernelFuel 0 valI with
        | .error _ => false
        | .ok valA =>
          match inferTypeCore .verified env claimKernelFuel 0 valA with
          | .error _ => false
          | .ok vTy =>
            match isDefEqCore .verified env claimKernelFuel 0 tyA stmtA with
            | .error _ => false
            | .ok false => false
            | .ok true =>
              match isDefEqCore .verified env claimKernelFuel 0 vTy stmtA with
              | .ok true => true
              | .ok false => false
              | .error _ => false

/-- Check one `.eqns` role equation against its evidence using unmodified
`Ix.Kernel.{annotateCore, inferTypeCore, ensureSortCore, isDefEqCore}` (zero `Cached`,
pure 1-arg `match`, zero `match_1` continuations). -/
def checkOneRoleEqPure (env : Env .anon) (levels : Nat)
    (eq : Ix.Kernel.Equation .anon) (ev : Evidence (Key .anon × Ix.Kernel.Expr .anon)) : Bool :=
  let params := levelParamsRange levels
  let eqExpr : Ix.Kernel.Expr .anon :=
    .app (.app (.app (.const eqName [eq.level]) eq.carrier) eq.lhs) eq.rhs
  let stmt := closeRoleTelescopePure false (listAppendExpr eq.vars eq.hyps) eqExpr
  match guardClosedExpr env params stmt with
  | false => false
  | true =>
    match annotateCore .verified env claimKernelFuel 0 stmt with
    | .error _ => false
    | .ok stmtA =>
      match inferTypeCore .verified env claimKernelFuel 0 stmtA with
      | .error _ => false
      | .ok sTy =>
        match ensureSortCore .verified env claimKernelFuel 0 sTy with
        | .error _ => false
        | .ok _ =>
          match ev with
          | .defeq => checkOneRoleEqDefeq env params eq
          | .proof p => checkOneRoleEqProof env levels params stmtA p.1 p.2

def checkEqEvPairs (env : Env .anon) (levels : Nat)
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
      match checkOneRoleEqPure env levels eq e with
      | false => false
      | true => checkEqEvPairs env levels eqs' es'

def checkRoleEquationsAux (env : Env .anon) (evs : Evidences .anon) : List WRoleBinding → Bool
  | [] => true
  | b :: rest =>
    match roleOfIdx? b.roleIdx with
    | none => false
    | some r =>
      let ok := match r.spec (md := .anon) with
        | .eqns levels _ eqs => checkEqEvPairs env levels eqs (Evidences.of evs r)
        | .block _ => true
        | .anchor _ _ => true
        | .ops _ _ => true
        | .axiom _ _ => true
      match ok with
      | false => false
      | true => checkRoleEquationsAux env evs rest

/-- Check all `.eqns` role specifications present in `rt` after `checkDeclsPure` accepts `env`
(strictly structural, zero `.all`/`.zip` closures). -/
def checkRoleEquationsPure (env : Env .anon) (rt : WRoleTable) (evs : Evidences .anon) : Bool :=
  checkRoleEquationsAux env evs rt.bound

/-! ## Section 6: Circuit Verifiers for `Check`, `CheckEnv`, `Eval`, `Binding` & Unified `verifyClaimCircuit` -/

/-- Valid kernel-checking validator tags (`KernelRoles.lean:369-375`, `KernelClaim.lean:1899-1925`). -/
def isCheckValidator (v : Nat) : Bool :=
  Nat.beq v 3 || Nat.beq v 4 || Nat.beq v 10 || Nat.beq v 11

/-- Check trailing claim bytes after `optAsm`: validators `10`/`11` carry an
extra 32-byte `eval_root` address before EOF; others must end immediately at EOF. -/
def checkTrailingRest (validator : Nat) (rest : ByteList) : Bool :=
  match Nat.beq validator 10 || Nat.beq validator 11 with
  | true =>
    let pEval := parseAddrBytes rest
    match pEval.ok, pEval.rest with
    | true, .nil => true
    | _, _ => false
  | false =>
    match rest with
    | .nil => true
    | .cons _ _ => false

/-- Authenticate optional user-axioms tree on channel 1 (fail-closed if present and malformed). -/
def axiomsTreeOkCircuit (hasAxioms : Bool) (axiomsAddr : ByteList) : Bool :=
  match hasAxioms with
  | false => true
  | true => (loadAssumptionTreeCircuit axiomsAddr).ok

/-- Variant 4 (`Check`) circuit verifier (strictly first-order, zero closures). -/
def verifyCheckCircuit (validator : Nat) (payload : ByteList) : Nat :=
  match isCheckValidator validator with
  | false => 0
  | true =>
    let pCtx := parseClaimContext payload
    match pCtx.ok with
    | false => 0
    | true =>
      let pTarget := parseAddrBytes pCtx.rest
      match pTarget.ok with
      | false => 0
      | true =>
        let pAsm := parseOptAddr pTarget.rest
        match pAsm.ok with
        | false => 0
        | true =>
          match checkTrailingRest validator pAsm.rest with
          | false => 0
          | true =>
            match axiomsTreeOkCircuit pCtx.hasAxioms pCtx.axiomsAddr with
            | false => 0
            | true =>
              match loadRoleTableCircuit pCtx.bindingAddr with
              | none => 0
              | some rt =>
                match addrIsInertRole rt pTarget.addrBytes with
                | true => 0
                | false =>
                  let asmRes : ParseATreeLoad :=
                    match pAsm.hasAddr with
                    | true => loadAssumptionTreeCircuit pAsm.addrBytes
                    | false => { ok := true, leaves := .nil }
                  match asmRes.ok with
                  | false => 0
                  | true =>
                    let asmLeaves := asmRes.leaves
                    match byteListInList pTarget.addrBytes asmLeaves with
                    | true => 0
                    | false =>
                      match collectCircuitFuel rt asmLeaves .nil claimWalkFuel
                              [.enter pTarget.addrBytes false] [] default with
                      | none => 0
                      | some st =>
                        match buildDeclsFromLoadedCircuit rt st with
                        | none => 0
                        | some (ds, ev) =>
                          match runCertifiedKernel ev ds with
                          | some _ => 1
                          | none => 0

/-- Variant 5 (`CheckEnv`) circuit verifier (strictly first-order, zero closures). -/
def verifyCheckEnvCircuit (validator : Nat) (payload : ByteList) : Nat :=
  match isCheckValidator validator with
  | false => 0
  | true =>
    let pCtx := parseClaimContext payload
    match pCtx.ok with
    | false => 0
    | true =>
      let pRoot := parseAddrBytes pCtx.rest
      match pRoot.ok with
      | false => 0
      | true =>
        let pAsm := parseOptAddr pRoot.rest
        match pAsm.ok with
        | false => 0
        | true =>
          match checkTrailingRest validator pAsm.rest with
          | false => 0
          | true =>
            match axiomsTreeOkCircuit pCtx.hasAxioms pCtx.axiomsAddr with
            | false => 0
            | true =>
              match loadRoleTableCircuit pCtx.bindingAddr with
              | none => 0
              | some rt =>
                let rootRes := loadAssumptionTreeCircuit pRoot.addrBytes
                match rootRes.ok with
                | false => 0
                | true =>
                  match rootRes.leaves with
                  | .nil => 0
                  | ownedLeaves =>
                    let ownedList := byteListListToList ownedLeaves
                    match anyAddrIsInertRole rt ownedList with
                    | true => 0
                    | false =>
                      let asmRes : ParseATreeLoad :=
                        match pAsm.hasAddr with
                        | true => loadAssumptionTreeCircuit pAsm.addrBytes
                        | false => { ok := true, leaves := .nil }
                      match asmRes.ok with
                      | false => 0
                      | true =>
                        let asmLeaves := asmRes.leaves
                        match anyByteListInList ownedList asmLeaves with
                        | true => 0
                        | false =>
                          match collectCircuitFuel rt asmLeaves ownedLeaves claimWalkFuel
                                  (mkWorkItems pAsm.hasAddr ownedList) [] default with
                          | none => 0
                          | some st =>
                            match buildDeclsFromLoadedCircuit rt st with
                            | none => 0
                            | some (ds, ev) =>
                              match runCertifiedKernel ev ds with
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

/-- Check `Eval` normal-form equivalence of `(inKey, outKey)` in `env` modulo binder
metadata (`Ix.Kernel.Expr.resetMeta`, matching `KernelEval.lean:71,91`), pure 1-arg `match`. -/
def checkEvalEnvPair (env : Env .anon) (inKey outKey : Key .anon) : Nat :=
  match evalInputConst? (env.find? inKey) with
  | none => 0
  | some pIn =>
    match evalOutputConst? (env.find? outKey) with
    | none => 0
    | some pOut =>
      match Nat.beq pIn.1.levelParams.length pOut.1.levelParams.length with
      | false => 0
      | true =>
        match Ix.Kernel.Expr.resetMeta pIn.1.type == Ix.Kernel.Expr.resetMeta pOut.1.type with
        | false => 0
        | true =>
          match evalNfFuel env 1024 0 pIn.2 with
          | none => 0
          | some nf =>
            match Ix.Kernel.Expr.resetMeta nf == Ix.Kernel.Expr.resetMeta pOut.2 with
            | true => 1
            | false => 0

/-- Variant 3 (`Eval`, `validator == 3`) circuit verifier (strictly first-order, zero closures). -/
def verifyEvalCircuit (validator : Nat) (payload : ByteList) : Nat :=
  match Nat.beq validator 3 with
  | false => 0
  | true =>
    let pCtx := parseClaimContext payload
    match pCtx.ok with
    | false => 0
    | true =>
      let pIn := parseAddrBytes pCtx.rest
      match pIn.ok with
      | false => 0
      | true =>
        let pOut := parseAddrBytes pIn.rest
        match pOut.ok with
        | false => 0
        | true =>
          let pAsm := parseOptAddr pOut.rest
          match pAsm.ok with
          | false => 0
          | true =>
            match pAsm.rest with
            | .cons _ _ => 0
            | .nil =>
              match axiomsTreeOkCircuit pCtx.hasAxioms pCtx.axiomsAddr with
              | false => 0
              | true =>
                match loadRoleTableCircuit pCtx.bindingAddr with
                | none => 0
                | some rt =>
                  let asmRes : ParseATreeLoad :=
                    match pAsm.hasAddr with
                    | true => loadAssumptionTreeCircuit pAsm.addrBytes
                    | false => { ok := true, leaves := .nil }
                  match asmRes.ok with
                  | false => 0
                  | true =>
                    let asmLeaves := asmRes.leaves
                    match byteListInList pIn.addrBytes asmLeaves || byteListInList pOut.addrBytes asmLeaves with
                    | true => 0
                    | false =>
                      match collectCircuitFuel rt asmLeaves .nil claimWalkFuel
                              [.enter pIn.addrBytes false, .enter pOut.addrBytes false] [] default with
                      | none => 0
                      | some st =>
                        match buildDeclsFromLoadedCircuit rt st with
                        | none => 0
                        | some (ds, ev) =>
                          match runCertifiedKernel ev ds with
                          | none => 0
                          | some env =>
                            checkEvalEnvPair env (keyOfAddrBytes rt pIn.addrBytes)
                              (keyOfAddrBytes rt pOut.addrBytes)

/-- Variant 10 (`Binding`, `validator == 3`) circuit verifier (strictly first-order, zero closures). -/
def verifyBindingCircuit (validator : Nat) (payload : ByteList) : Nat :=
  match Nat.beq validator 3 with
  | false => 0
  | true =>
    let pSpec := parseAddrBytes payload
    match pSpec.ok && byteListEq pSpec.addrBytes specDigestBytes with
    | false => 0
    | true =>
      let pBind := parseAddrBytes pSpec.rest
      match pBind.ok with
      | false => 0
      | true =>
        match pBind.rest with
        | .cons _ _ => 0
        | .nil =>
          match loadRoleTableCircuit pBind.addrBytes with
          | none => 0
          | some rt =>
            let roleAddrs := bindingAddrs rt.bound
            let evAddrs := collectEvProofAddrs rt.evidence
            match collectCircuitFuel rt .nil .nil claimWalkFuel
                    (listAppendWorkItem (mkWorkItems false roleAddrs) (mkWorkItems false evAddrs)) [] default with
            | none => 0
            | some st =>
              match buildDeclsFromLoadedCircuit rt st with
              | none => 0
              | some (ds, ev) =>
                match runCertifiedKernel ev ds with
                | none => 0
                | some env =>
                  match checkRoleEquationsPure env rt ev with
                  | true => 1
                  | false => 0

/-- **Unified `IxVM::verify_claim` circuit entrypoint (8-field public ABI)**:
reads & authenticates the claim stream against `[d0..d7]`, parses the exact
TagN(4) header, dispatches all 6 valid claim variants (`3=Eval`, `4=Check`,
`5=CheckEnv`, `6=Reveal`, `7=Contains`, `10=Binding`), and rejects variant `9`
and any malformed/unauthenticated claim with `0`. -/
def verifyClaimCircuit (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let claimBytes := ioReadClaim d0 d1 d2 d3 d4 d5 d6 d7
  let expected : DigestWords := { w0 := d0, w1 := d1, w2 := d2, w3 := d3, w4 := d4, w5 := d5, w6 := d6, w7 := d7 }
  match digestWordsEq (blake3HashWords claimBytes) expected with
  | false => 0
  | true =>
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
zero `Ix.Kernel` / `Option` / `List` / `BEq` / `Decidable` closures — directly provable
with C5 `IxVMIO` + `Blake3`). -/
def verifyContainsEntry (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let claimBytes := ioReadClaim d0 d1 d2 d3 d4 d5 d6 d7
  let expected : DigestWords := { w0 := d0, w1 := d1, w2 := d2, w3 := d3, w4 := d4, w5 := d5, w6 := d6, w7 := d7 }
  match digestWordsEq (blake3HashWords claimBytes) expected with
  | false => 0
  | true =>
    let hdr := parseClaimHeader claimBytes
    match hdr.ok with
    | false => 0
    | true =>
      match hdr.kind with
      | .contains => verifyContainsCircuit hdr.validator hdr.rest
      | _ => 0

/-- **Standalone `Reveal`-only `IxVM::verify_claim` ABI entrypoint** (first-order,
zero `Ix.Kernel` / `[BEq]` / `hashFn` closures — directly provable with C5 `IxVMIO` + `Blake3`). -/
def verifyRevealEntry (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let claimBytes := ioReadClaim d0 d1 d2 d3 d4 d5 d6 d7
  let expected : DigestWords := { w0 := d0, w1 := d1, w2 := d2, w3 := d3, w4 := d4, w5 := d5, w6 := d6, w7 := d7 }
  match digestWordsEq (blake3HashWords claimBytes) expected with
  | false => 0
  | true =>
    let hdr := parseClaimHeader claimBytes
    match hdr.ok with
    | false => 0
    | true =>
      match hdr.kind with
      | .reveal => verifyRevealCircuit hdr.validator hdr.rest
      | _ => 0

/-! ## Section 7: Pure Host-Testable Witness Store Twin (For Real Fixture `#guard` Tests) -/

/-- Pure in-memory witness store mirroring `crates/ixvm`'s channels `0, 1, 2, 3, 4, 6`. -/
structure PureStore where
  claimBytes : ByteList := .nil
  trees : List (ByteList × ByteList) := []
  consts : List (ByteList × ByteList) := []
  blobs : List (ByteList × ByteList) := []
  roles : List (ByteList × ByteList) := []
  tags : List (ByteList × Nat) := []
  deriving BEq, DecidableEq, Repr, Inhabited

def storeLookupBytes (k : ByteList) : List (ByteList × ByteList) → Option ByteList
  | [] => none
  | (a, v) :: rest => if byteListEq a k then some v else storeLookupBytes k rest

def storeLookupTag (k : ByteList) : List (ByteList × Nat) → Nat
  | [] => 0
  | (a, v) :: rest => if byteListEq a k then v else storeLookupTag k rest

def loadBlobsPure (store : PureStore) (hashFn : ByteList → ByteList) :
    List ByteList → List BlobEntry → Option (List BlobEntry)
  | [], acc => some acc
  | a :: rest, acc =>
    match findLoadedBlob a acc with
    | some _ => loadBlobsPure store hashFn rest acc
    | none =>
      match storeLookupBytes a store.blobs with
      | none => none
      | some bs =>
        match byteListEq (hashFn bs) a with
        | false => none
        | true => loadBlobsPure store hashFn rest ({ addr := a, bytes := bs } :: acc)

def loadOneEvConstPure (store : PureStore) (hashFn : ByteList → ByteList)
    (rt : WRoleTable) (addr : ByteList) (st : LoadedEnv) : EvProofLoad :=
  match storeLookupBytes addr store.consts with
  | none => { ok := false, st := st, childDeps := [] }
  | some cBytes =>
    match byteListEq (hashFn cBytes) addr with
    | false => { ok := false, st := st, childDeps := [] }
    | true =>
      match parseWConstantExact cBytes with
      | none => { ok := false, st := st, childDeps := [] }
      | some c =>
        match wConstIsUnsafe c with
        | true => { ok := false, st := st, childDeps := [] }
        | false =>
          let refInfo := usedRefIdxsOfWConst c
          match resolveRefAddrs c.refs refInfo.constRefs, resolveRefAddrs c.refs refInfo.blobRefs with
          | some cDeps, some bDeps =>
            match loadBlobsPure store hashFn bDeps st.blobs with
            | none => { ok := false, st := st, childDeps := [] }
            | some blobs' =>
              let hintTag := match c.info with
                | .defn d => if d.kind == .defn then storeLookupTag addr store.tags else 0
                | _ => 0
              let lc : LoadedConst := { addr, c, hintTag }
              let st1 : LoadedEnv := { st with consts := consLoadedConstUnique lc st.consts, blobs := blobs' }
              let litDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
              let baseDeps := listAppendByteList cDeps litDeps
              match c.info with
              | .dPrj _ blk =>
                match storeLookupBytes blk store.consts with
                | none => { ok := false, st := st1, childDeps := [] }
                | some blkBytes =>
                  if !byteListEq (hashFn blkBytes) blk then { ok := false, st := st1, childDeps := [] }
                  else match parseWConstantExact blkBytes with
                  | none => { ok := false, st := st1, childDeps := [] }
                  | some bc =>
                    if wConstIsUnsafe bc then { ok := false, st := st1, childDeps := [] }
                    else
                      let bRefInfo := usedRefIdxsOfWConst bc
                      match resolveRefAddrs bc.refs bRefInfo.constRefs, resolveRefAddrs bc.refs bRefInfo.blobRefs with
                      | some bcDeps, some bbDeps =>
                        match loadBlobsPure store hashFn bbDeps st1.blobs with
                        | none => { ok := false, st := st1, childDeps := [] }
                        | some blobs2 =>
                          let blc : LoadedConst := { addr := blk, c := bc, hintTag := 0 }
                          let st2 : LoadedEnv :=
                            { st1 with consts := consLoadedConstUnique blc st1.consts, blobs := blobs2 }
                          let bLitDeps := implicitDepsForConst rt blk bRefInfo.hasNatLit bRefInfo.hasStrLit
                          { ok := true, st := st2,
                            childDeps := listAppendByteList baseDeps (listAppendByteList bcDeps bLitDeps) }
                      | _, _ => { ok := false, st := st1, childDeps := [] }
              | _ => { ok := true, st := st1, childDeps := baseDeps }
          | _, _ => { ok := false, st := st, childDeps := [] }

def loadEvProofsPure (store : PureStore) (hashFn : ByteList → ByteList) (rt : WRoleTable) :
    List ByteList → LoadedEnv → EvProofLoad
  | [], st => { ok := true, st := st, childDeps := [] }
  | pAddr :: rest, st =>
    let r1 := loadOneEvConstPure store hashFn rt pAddr st
    if !r1.ok then { ok := false, st := st, childDeps := [] }
    else
      let r2 := loadEvProofsPure store hashFn rt rest r1.st
      if !r2.ok then { ok := false, st := st, childDeps := [] }
      else { ok := true, st := r2.st, childDeps := listAppendByteList r1.childDeps r2.childDeps }

def collectPureFuel (store : PureStore) (hashFn : ByteList → ByteList)
    (rt : WRoleTable) (asmLeaves ownedLeaves : ByteListList) :
    Nat → List WorkItem → List ByteList → LoadedEnv → Option LoadedEnv
  | 0, _, _, _ => none
  | _, [], _, st => some { st with order := listReverseByteList st.order }
  | fuel + 1, item :: todo, visiting, st =>
    match item with
    | .exit addr =>
      if memByteList addr st.order then
        collectPureFuel store hashFn rt asmLeaves ownedLeaves fuel todo visiting st
      else
        collectPureFuel store hashFn rt asmLeaves ownedLeaves fuel todo visiting
          { st with order := addr :: st.order }
    | .enter addr enforceOwned =>
      let inAsm := byteListInList addr asmLeaves
      if enforceOwned && !inAsm && !byteListInList addr ownedLeaves then
        none
      else if memByteList addr st.order || memByteList addr visiting then
        collectPureFuel store hashFn rt asmLeaves ownedLeaves fuel todo visiting st
      else
        let childEnforce := enforceOwned && !inAsm
        match storeLookupBytes addr store.consts with
        | none => none
        | some cBytes =>
          if !byteListEq (hashFn cBytes) addr then none
          else
            match parseWConstantExact cBytes with
            | none => none
            | some c =>
              if wConstIsUnsafe c then none
              else
                let hintTag := match c.info with
                  | .defn d => if d.kind == .defn then storeLookupTag addr store.tags else 0
                  | _ => 0
                let refInfo := usedRefIdxsOfWConst c
                match resolveRefAddrs c.refs refInfo.constRefs, resolveRefAddrs c.refs refInfo.blobRefs with
                | some cDeps, some bDeps =>
                  match loadBlobsPure store hashFn bDeps st.blobs with
                  | none => none
                  | some blobs' =>
                    let ownerDeps := constOwnerDeps c.info
                    let implDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
                    let lc : LoadedConst := { addr, c, hintTag }
                    let st1 : LoadedEnv :=
                      { st with consts := consLoadedConstUnique lc st.consts, blobs := blobs' }
                    let evLoad := loadEvProofsPure store hashFn rt (evProofAddrsForDivMod rt addr) st1
                    if !evLoad.ok then none
                    else
                      let nextTodo :=
                        listAppendWorkItem (mkWorkItems childEnforce ownerDeps)
                          (listAppendWorkItem (mkWorkItems childEnforce cDeps)
                            (listAppendWorkItem (mkWorkItems false implDeps)
                              (listAppendWorkItem (mkWorkItems false evLoad.childDeps)
                                (.exit addr :: todo))))
                      collectPureFuel store hashFn rt asmLeaves ownedLeaves fuel
                        nextTodo (addr :: visiting) evLoad.st
                | _, _ => none

/-- Pure host-testable `Check` verification sharing 100% of `IxonWire`,
`buildDeclsFromLoaded`, and unmodified `Ix.Kernel.checkDeclsPure .verified`. -/
def verifyCheckPure (store : PureStore) (hashFn : ByteList → ByteList)
    (bindingAddr targetAddr : ByteList) : Option (Env .anon) :=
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
          match addrIsInertRole rt targetAddr with
          | true => none
          | false =>
            match collectPureFuel store hashFn rt .nil .nil claimWalkFuel
                    [.enter targetAddr false] [] default with
            | none => none
            | some st =>
              match buildDeclsFromLoaded rt hashFn st with
              | none => none
              | some (ds, ev) => runCertifiedKernel ev ds

/-- Pure host-testable `CheckEnv` verification sharing 100% of `IxonWire`,
`verifyAssumptionTreeWith`, `buildDeclsFromLoaded`, and unmodified `Ix.Kernel.checkDeclsPure .verified`. -/
def verifyCheckEnvPure (store : PureStore) (hashFn : ByteList → ByteList)
    (bindingAddr ownedRootAddr : ByteList) : Option (Env .anon) :=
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
              let ownedList := byteListListToList ownedLeaves
              match anyAddrIsInertRole rt ownedList with
              | true => none
              | false =>
                match collectPureFuel store hashFn rt .nil ownedLeaves claimWalkFuel
                        (mkWorkItems true ownedList) [] default with
                | none => none
                | some st =>
                  match buildDeclsFromLoaded rt hashFn st with
                  | none => none
                  | some (ds, ev) => runCertifiedKernel ev ds

/-- Pure host-testable `CheckEnv` with optional assumption-frontier tree (exact twin of
`verifyCheckEnvCircuit` for Case 4 / Case 15 parity testing). -/
def verifyCheckEnvWithAsmPure (store : PureStore) (hashFn : ByteList → ByteList)
    (bindingAddr ownedRootAddr : ByteList) (asmRoot? : Option ByteList) : Option (Env .anon) :=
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
              let ownedList := byteListListToList ownedLeaves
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
                  match anyByteListInList ownedList asmLeaves with
                  | true => none
                  | false =>
                    match collectPureFuel store hashFn rt asmLeaves ownedLeaves claimWalkFuel
                            (mkWorkItems asmRoot?.isSome ownedList) [] default with
                    | none => none
                    | some st =>
                      match buildDeclsFromLoaded rt hashFn st with
                      | none => none
                      | some (ds, ev) => runCertifiedKernel ev ds

/-- Pure host-testable `Eval` verification sharing 100% of `IxonWire`,
`buildDeclsFromLoaded`, unmodified `Ix.Kernel.checkDeclsPure .verified`, and `evalNfFuel`. -/
def verifyEvalPure (store : PureStore) (hashFn : ByteList → ByteList)
    (bindingAddr inAddr outAddr : ByteList) : Option (Env .anon) :=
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
          match collectPureFuel store hashFn rt .nil .nil claimWalkFuel
                  [.enter inAddr false, .enter outAddr false] [] default with
          | none => none
          | some st =>
            match buildDeclsFromLoaded rt hashFn st with
            | none => none
            | some (ds, ev) =>
              match runCertifiedKernel ev ds with
              | none => none
              | some env =>
                let inKey := keyOfAddrBytes rt inAddr
                let outKey := keyOfAddrBytes rt outAddr
                match env.find? inKey, env.find? outKey with
                | some (.defnInfo cvIn vIn _), some (.defnInfo cvOut vOut _) =>
                  match Nat.beq cvIn.levelParams.length cvOut.levelParams.length &&
                        (Ix.Kernel.Expr.resetMeta cvIn.type == Ix.Kernel.Expr.resetMeta cvOut.type) with
                  | false => none
                  | true =>
                    match evalNfFuel env 1024 0 vIn with
                    | some nf =>
                      match Ix.Kernel.Expr.resetMeta nf == Ix.Kernel.Expr.resetMeta vOut with
                      | true => some env
                      | false => none
                    | none => none
                | some (.thmInfo cvIn vIn), some (.defnInfo cvOut vOut _) =>
                  match Nat.beq cvIn.levelParams.length cvOut.levelParams.length &&
                        (Ix.Kernel.Expr.resetMeta cvIn.type == Ix.Kernel.Expr.resetMeta cvOut.type) with
                  | false => none
                  | true =>
                    match evalNfFuel env 1024 0 vIn with
                    | some nf =>
                      match Ix.Kernel.Expr.resetMeta nf == Ix.Kernel.Expr.resetMeta vOut with
                      | true => some env
                      | false => none
                    | none => none
                | _, _ => none

/-- Pure host-testable `Binding` verification sharing 100% of `IxonWire`,
`buildDeclsFromLoaded`, unmodified `Ix.Kernel.checkDeclsPure .verified`, and `checkRoleEquationsPure`. -/
def verifyBindingPure (store : PureStore) (hashFn : ByteList → ByteList)
    (bindingAddr : ByteList) : Option (Env .anon) :=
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
          match collectPureFuel store hashFn rt .nil .nil claimWalkFuel
                  (listAppendWorkItem (mkWorkItems false roleAddrs) (mkWorkItems false evAddrs)) [] default with
          | none => none
          | some st =>
            match buildDeclsFromLoaded rt hashFn st with
            | none => none
            | some (ds, ev) =>
              match runCertifiedKernel ev ds with
              | none => none
              | some env =>
                match checkRoleEquationsPure env rt ev with
                | true => some env
                | false => none

end IxCCAiur.IxVM.ClaimVerify
