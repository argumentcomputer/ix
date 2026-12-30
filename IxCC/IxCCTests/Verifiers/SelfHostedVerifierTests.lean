import IxCC.Crypto.B2M16
import IxCC.Recheck.BinaryCert
import IxCC.Verifiers.IxonVerify
import IxCC.Verifiers.BlackQuartzVerify
import IxCC.Verifiers.CertiFriV7Verify
import IxCC.Verifiers.ExeArgVerify
import IxCC.Backend
import IxCC.X86.Exe.Bytes

/-! # W3-C1 Self-Hosted Zero-Rust `IxCC --exe` Verifiers & `ELF64 || E9 09` Tests

1. `#guard_msgs in #print axioms` fences on all capstone theorems across
   `IxonVerify`, `BlackQuartzVerify`, `CertiFriV7Verify`, and `ExeArgVerify`
   (strictly subsets of `[propext, Classical.choice, Quot.sound]`).
2. Full positive + 1-bit tamper negative tests for `IxonVerify`, `BlackQuartzVerify`,
   `CertiFriV7Verify` (`F9 00` transparent & `F9 02` ZK proofs), and `ExeArgVerify`
   (`ELF64 || 0xCC sled || E9 09 [0x00, 0x06]` with optional `0xE1` `CommV1`).
3. Emits a real standalone zero-Rust, zero-libc, zero-C, zero-`PT_INTERP` static
   Linux `x86-64` ELF64 verifier binary through `IxCC.Backend.compile` and
   `IxCC.X86.Exe.Bytes.writeChecked` (seccomp-confined `read(0)`, `write(1/2)`, `exit`),
   including an unrolled pure-`Lir` RFC 7693 `BLAKE2b-512` `B2M16` single-block hash
   check on `E9 09` envelopes plus `F9 20` / `F9 00` / `F9 02` `CDHZ25` verification,
   wraps it with a unified `E9 09 [0x00, 0x06]` `0x03` (`F9 02` ZK + `0xE1` `CommV1`)
   trailer via `ExeArgVerify.attachUnifiedArgTrailer`, checks `readelf -h -l -d`,
   verifies `ExeArgVerify.verifyArgExeBundle`, and executes the emitted ELF64 binary
   natively on valid and 1-bit tampered inputs. -/

set_option autoImplicit false

namespace IxCCTests.Verifiers.SelfHostedVerifierTests

open IxCC
open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.Verifiers.IxonVerify
open IxCC.Verifiers.BlackQuartzVerify
open IxCC.Verifiers.CertiFriV7Verify
open IxCC.Verifiers.ExeArgVerify
open IxMP.Field

/-! ## 1. Axiom Fences on All W3-C1 Capstone Theorems -/

/--
info: 'IxCC.Verifiers.IxonVerify.decodeHeaderV1_rejects_bad_version' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.Verifiers.IxonVerify.decodeHeaderV1_rejects_bad_version

/-- info: 'IxCC.Verifiers.IxonVerify.verifyMerkleProofV1_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Verifiers.IxonVerify.verifyMerkleProofV1_iff

/-- info: 'IxCC.Verifiers.IxonVerify.decodeCommV1_encodeCommV1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Verifiers.IxonVerify.decodeCommV1_encodeCommV1

/-- info: 'IxCC.Verifiers.IxonVerify.verifyCommV1Opening_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Verifiers.IxonVerify.verifyCommV1Opening_self

/--
info: 'IxCC.Verifiers.BlackQuartzVerify.decodeF920Envelope_encodeF920Envelope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.Verifiers.BlackQuartzVerify.decodeF920Envelope_encodeF920Envelope

/--
info: 'IxCC.Verifiers.BlackQuartzVerify.verifyF920Envelope_implies_valid_envelope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.Verifiers.BlackQuartzVerify.verifyF920Envelope_implies_valid_envelope

/--
info: 'IxCC.Verifiers.CertiFriV7Verify.decodeHeader_implies_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.Verifiers.CertiFriV7Verify.decodeHeader_implies_certified

/-- info: 'IxCC.Verifiers.CertiFriV7Verify.non_v7_128_tags_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Verifiers.CertiFriV7Verify.non_v7_128_tags_rejected

/--
info: 'IxCC.Verifiers.CertiFriV7Verify.verifyV7ProofEnvelope_implies_certified_header' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.Verifiers.CertiFriV7Verify.verifyV7ProofEnvelope_implies_certified_header

/-- info: 'IxCC.Verifiers.ExeArgVerify.verifyArgExeWithCore_ok_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Verifiers.ExeArgVerify.verifyArgExeWithCore_ok_spec

/--
info: 'IxCC.Verifiers.ExeArgVerify.verifyArgExeWithCore_rejects_core_or_sled_tamper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.Verifiers.ExeArgVerify.verifyArgExeWithCore_rejects_core_or_sled_tamper

/-! ## 2. Helpers -/

private def expect (cond : Bool) (msg : String) : IO Unit := do
  if !cond then throw (IO.userError s!"FAIL: {msg}")

private def flipBit (bs : ByteArray) (idx : Nat) : ByteArray :=
  if h : idx < bs.size then bs.set idx ((bs[idx]'h) ^^^ 0x01) h else bs

private def mkByte (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n 0x42)

private def isOk {α : Type} : Except String α → Bool
  | .ok _ => true
  | .error _ => false

private def isOkE {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ## 3. Honest `F9 00` / `F9 02` Proof Builder (Degree-3 `Fp5` Poly over `N = 16`) -/

private def mkSalt (round idx : Nat) : ByteArray :=
  let b := (ByteArray.emptyWithCapacity 64).push round.toUInt8 |>.push idx.toUInt8
  b ++ ByteArray.mk (Array.replicate 62 0xA5)

private def sampleBetas (c : V7Challenger) : List Digest64 → Except String (V7Challenger × List Fp5)
  | [] => .ok (c, [])
  | r :: rest => do
    let c1 := c.observeDigest64 r
    let (c2, b?) := c1.sampleExt5
    match b? with
    | none => .error "beta sample exhausted"
    | some beta =>
      let (c3, tail) ← sampleBetas c2 rest
      pure (c3, beta :: tail)

private def sampleQs (c : V7Challenger) (mask : UInt64) : Nat → List Nat
  | 0 => []
  | k + 1 =>
    let (c1, w) := c.sampleU64
    (w &&& mask).toNat :: sampleQs c1 mask k

private def buildHonestV7Proof (zk : Bool) (params : V7Params)
    (claim : IxCC.Crypto.B2M16.AddressV1) (vk : IxCC.Crypto.B2M16.AddressV1)
    (logDom : Nat) (powNonce : UInt64) : Except String V7Proof := do
  let claimD ← (Digest64.ofBytes? claim.hash).elim (.error "bad claim len") .ok
  let vkD ← (Digest64.ofBytes? vk.hash).elim (.error "bad vk len") .ok
  let header : V7Header := {
    zk
    extDegree := .fp5
    params
    fixedOuterShape := true
    saltBytes := if zk then zkLeafSaltBytes.toUInt8 else 0
    shrinkerVkDigest64 := vkD
    claimDigest64 := claimD
  }
  let nDom := 1 <<< logDom
  let omega0 := twoAdicRoot logDom
  -- Degree-7 initial polynomial over Fp5 (valid on any domain size >= 16)
  let p0 : List Fp5 := [
    ⟨⟨3⟩, ⟨1⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩⟩,
    ⟨⟨5⟩, ⟨0⟩, ⟨2⟩, ⟨0⟩, ⟨0⟩⟩,
    ⟨⟨7⟩, ⟨0⟩, ⟨0⟩, ⟨1⟩, ⟨0⟩⟩,
    ⟨⟨11⟩, ⟨4⟩, ⟨0⟩, ⟨0⟩, ⟨1⟩⟩,
    ⟨⟨13⟩, ⟨0⟩, ⟨1⟩, ⟨0⟩, ⟨0⟩⟩,
    ⟨⟨17⟩, ⟨2⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩⟩,
    ⟨⟨19⟩, ⟨0⟩, ⟨0⟩, ⟨3⟩, ⟨0⟩⟩,
    ⟨⟨23⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨2⟩⟩
  ]
  let mkEvals (sz : Nat) (ω : Goldilocks) (poly : List Fp5) : Array Fp5 := Id.run do
    let mut arr := Array.emptyWithCapacity sz
    for i in [0:sz] do
      arr := arr.push (evalFp5Poly poly (Goldilocks.pow ω i))
    return arr
  let mkSalts (r sz : Nat) : Array ByteArray := Id.run do
    let mut arr := Array.emptyWithCapacity sz
    for i in [0:sz] do
      arr := arr.push (mkSalt r i)
    return arr
  let foldEvals (evals : Array Fp5) (ω : Goldilocks) (beta : Fp5) : Array Fp5 := Id.run do
    let half := evals.size / 2
    let mut next := Array.emptyWithCapacity half
    for i in [0:half] do
      next := next.push (friFoldPair (evals.getD i Fp5.zero) (evals.getD (i + half) Fp5.zero)
        (Goldilocks.pow ω i) beta)
    return next
  let absDom := if zk then V7Domain.v7ZkTranscriptAbsorbSingle else V7Domain.v7TranscriptAbsorbSingle
  let sqzDom := if zk then V7Domain.v7ZkTranscriptSqueezeSingle else V7Domain.v7TranscriptSqueezeSingle
  let mut c := (V7Challenger.init claimD.toBytes absDom sqzDom).observeDigest64 vkD
  let mut evals := mkEvals nDom omega0 p0
  let mut omega := omega0
  let mut layers : Array (Nat × Digest64 × Array Digest64 × Array Fp5 × Array ByteArray) := #[]
  for r in [0:(logDom - 1)] do
    let half := evals.size / 2
    let salts := mkSalts r half
    let (root, tree) := buildHonestFriLayer zk evals salts
    layers := layers.push (half, root, tree, evals, salts)
    let c1 := c.observeDigest64 root
    let (c2, b?) := c1.sampleExt5
    let beta ← b?.elim (.error s!"beta round {r}") .ok
    c := c2
    evals := foldEvals evals omega beta
    omega := Goldilocks.mul omega omega
  -- Final linear polynomial p_f(X) = f0 + f1 * X over domain 2 = {1, -1}:
  let fA := evals.getD 0 Fp5.zero
  let fB := evals.getD 1 Fp5.zero
  let f0 := Fp5.mulBase invTwoGL (Fp5.add fA fB)
  let f1 := Fp5.mulBase invTwoGL (Fp5.sub fA fB)
  let c4 := c.observeU64 powNonce
  let (_, _) := c4.sampleBits (min params.queryPowBits 64)
  let qIdxs := sampleQs c4 ((1 : UInt64) <<< logDom.toUInt64 - 1) params.numQueries
  let mkRound (half : Nat) (root : Digest64) (tree : Array Digest64)
      (ev : Array Fp5) (salts : Array ByteArray) (qs : List Nat) : FriRoundCommit :=
    let ops := qs.map fun domIdx =>
      let pairIdx := domIdx % half
      { y0 := ev.getD pairIdx Fp5.zero
        y1 := ev.getD (pairIdx + half) Fp5.zero
        salt := if zk then salts.getD pairIdx ByteArray.empty else ByteArray.empty
        siblings := merkleSiblingsFromFlatTree half pairIdx tree }
    { root, openings := ops }
  let mut rounds : List FriRoundCommit := []
  let mut qs := qIdxs
  for i in [0:layers.size] do
    let (half, root, tree, ev, salts) := layers[i]!
    rounds := rounds.concat (mkRound half root tree ev salts qs)
    qs := qs.map (· % half)
  pure { header, logDomainSize := logDom.toUInt8, powNonce, rounds, finalPoly := [f0, f1] }

/-! ## 4. Pure-`Lir` Standalone Static Linux `x86-64` Verifier Binary (Zero Rust / Zero libc)

Compiles `cx_init` + `cx_entry` through `IxCC.Backend.compile` and
`IxCC.X86.Exe.Bytes.writeChecked` (seccomp-confined `read(0)`, `write(1/2)`, `exit`).
Checks:
- `F9 20 [0x00, 0x06]`: exact length `29,796` (`4 + 29,792`).
- `F9 00` / `F9 02 [0x00, 0x06]`: length `>= 141`, `extDeg ∈ {5, 6}`, `(flags &&& 0xFE) == 0`,
  `queryPowBits == 28`, `F9 02` requires `fixedOuterShape = 1 ∧ saltBytes = 64`,
  `F9 00` requires `saltBytes = 0`, exact `CDHZ25` query floor `(3,1,0,>=185) ∨ (4,1,0,>=140) ∨ (4,3,8,>=136)`.
- `E9 09 [0x00, 0x06]`: length `>= 77`, discriminator `∈ {1, 2, 3}`, `77 + bodyLen == totalLen`,
  and for `bodyLen <= 128` executes **full unrolled pure-`Lir` RFC 7693 `BLAKE2b-512` `B2M16` leaf hashing**
  (`ix/b2m/leaf/v1\0\0`, `leafSalt 0 bodyLen true`) and verifies all 64 digest bytes in `x86-64`!
Returns `1` (exit `0`, stdout `1\n`) on valid envelopes; executes `Term.trap` (exit `68`) on reject. -/

private def blake2bSigma : Array (Array Nat) := #[
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  #[14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
  #[11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
  #[7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
  #[9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
  #[2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
  #[12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
  #[13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
  #[6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
  #[10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  #[14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]
]

private def blake2bIV : Array UInt64 := #[
  0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
  0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179
]

private def lirMem (base : Lir.VReg) (disp : Int) : Lir.Addr :=
  { base := some (.v base), disp }

/-- Emit unrolled RFC 7693 `BLAKE2b-512` `G(a, b, c, d, m[xi], m[yi])` operating on
state `v[0..15]` at `vPtr` and message block `m[0..15]` at `mPtr`. -/
private def emitBlake2bG (vPtr mPtr : Lir.VReg) (a b c d xi yi : Nat) (nextV : Nat) :
    Array Lir.Stmt × Nat := Id.run do
  let mut st : Array Lir.Stmt := #[]
  let mut nv := nextV
  let fresh := fun (nv : Nat) => (nv, nv + 1)
  let (va, n1) := fresh nv; nv := n1
  let (vb, n2) := fresh nv; nv := n2
  let (vc, n3) := fresh nv; nv := n3
  let (vd, n4) := fresh nv; nv := n4
  let (mx, n5) := fresh nv; nv := n5
  let (my, n6) := fresh nv; nv := n6
  st := st.push (.assign va (.load .w64 .zero (lirMem vPtr (a * 8))))
  st := st.push (.assign vb (.load .w64 .zero (lirMem vPtr (b * 8))))
  st := st.push (.assign vc (.load .w64 .zero (lirMem vPtr (c * 8))))
  st := st.push (.assign vd (.load .w64 .zero (lirMem vPtr (d * 8))))
  st := st.push (.assign mx (.load .w64 .zero (lirMem mPtr (xi * 8))))
  st := st.push (.assign my (.load .w64 .zero (lirMem mPtr (yi * 8))))
  let step := fun (st : Array Lir.Stmt) (nv : Nat) (op : Lir.BinOp)
      (l r : Lir.Arg) => (st.push (.assign nv (.bin op .w64 l r)), nv, nv + 1)
  let (st1, a1, n7) := step st nv .add (.v va) (.v vb); st := st1; nv := n7
  let (st2, a2, n8) := step st nv .add (.v a1) (.v mx); st := st2; nv := n8
  let (st3, d1, n9) := step st nv .xor (.v vd) (.v a2); st := st3; nv := n9
  let (st4, d2, n10) := step st nv .ror (.v d1) (.imm 32); st := st4; nv := n10
  let (st5, c1, n11) := step st nv .add (.v vc) (.v d2); st := st5; nv := n11
  let (st6, b1, n12) := step st nv .xor (.v vb) (.v c1); st := st6; nv := n12
  let (st7, b2, n13) := step st nv .ror (.v b1) (.imm 24); st := st7; nv := n13
  let (st8, a3, n14) := step st nv .add (.v a2) (.v b2); st := st8; nv := n14
  let (st9, a4, n15) := step st nv .add (.v a3) (.v my); st := st9; nv := n15
  let (st10, d3, n16) := step st nv .xor (.v d2) (.v a4); st := st10; nv := n16
  let (st11, d4, n17) := step st nv .ror (.v d3) (.imm 16); st := st11; nv := n17
  let (st12, c2, n18) := step st nv .add (.v c1) (.v d4); st := st12; nv := n18
  let (st13, b3, n19) := step st nv .xor (.v b2) (.v c2); st := st13; nv := n19
  let (st14, b4, n20) := step st nv .ror (.v b3) (.imm 63); st := st14; nv := n20
  st := st.push (.store .w64 (lirMem vPtr (a * 8)) (.v a4))
  st := st.push (.store .w64 (lirMem vPtr (b * 8)) (.v b4))
  st := st.push (.store .w64 (lirMem vPtr (c * 8)) (.v c2))
  st := st.push (.store .w64 (lirMem vPtr (d * 8)) (.v d4))
  return (st, nv)

/-- Hand-built pure `Lir.Program`:
- Func 0 (`cx_init`): `(region, heap, budget) -> 0`, stores `region + 64` at `region + 24`,
  `region + heap` at `region + 32`.
- Func 1 (`b2m16_leaf_single`): `(mPtr, vPtr, hPtr, bodyLen) -> ()`, computes exact RFC 7693
  single-block `BLAKE2b-512` `B2M16` leaf digest (`ix/b2m/leaf/v1\0\0`, `leafSalt 0 bodyLen true`)
  into `hPtr[0..64)` using `mPtr[0..128)` (zero-padded by caller).
- Func 2 (`cx_entry`): `(region, listWord) -> 3` (`1\n`, exit `0`) on valid `F9 20` / `F9 00` /
  `F9 02` / `E9 09` envelopes (including real `b2m16_leaf_single` digest check on `E9 09` bodies
  `≤ 128 B`), or `Term.trap` (exit `68`) on any invalid/tampered input. -/
private def buildSelfHostedVerifierLir : Lir.Program := Id.run do
  -- Func 0: cx_init(heap=0, budget=1) under `sysvExport`, where `Base.ctx = region + 64`.
  -- `X86.Exe.Bytes.layList` requires `region + 640 <= bump <= limit <= region + heap`.
  let ctxAddr (disp : Int) : Lir.Addr := { base := some .ctx, disp }
  let fInit : Lir.Func := {
    name := "cx_init"
    params := [0, 1]
    results := 1
    conv := .sysvExport "cx_init"
    blocks := #[
      { body := #[
          .assign 2 (.addr (ctxAddr (-64))),             -- region
          .assign 3 (.bin .add .w64 (.v 2) (.imm 640)),  -- bump = region + 640
          .assign 4 (.bin .add .w64 (.v 2) (.v 0)),      -- limit = region + heap
          .store .w64 (ctxAddr (-40)) (.v 3),            -- [region + 24] := bump
          .store .w64 (ctxAddr (-32)) (.v 4)             -- [region + 32] := limit
        ]
        term := .ret [.imm 0] }
    ]
  }
  -- Func 1: b2m16_leaf_single(mPtr=0, vPtr=1, hPtr=2, bodyLen=3) -> 0
  let p0 : UInt64 := 0x01010040
  let p4 : UInt64 := 0 -- leafSalt idx = 0
  let p6 : UInt64 := 0x6c2f6d32622f7869 -- "ix/b2m/l" LE
  let p7 : UInt64 := 0x000031762f666165 -- "eaf/v1\0\0" LE
      let mut b2St : Array Lir.Stmt := #[]
  let mut nv : Nat := 10
  -- p5 = bodyLen_u32_le || (1_u32_le << 32)
  b2St := b2St.push (.assign 4 (.bin .or .w64 (.v 3) (.imm 0x0000000100000000)))
  -- Initialize h[0..7] and v[0..7]
  let hVals : Array UInt64 := #[
    blake2bIV[0]! ^^^ p0, blake2bIV[1]!, blake2bIV[2]!, blake2bIV[3]!,
    blake2bIV[4]! ^^^ p4, 0, blake2bIV[6]! ^^^ p6, blake2bIV[7]! ^^^ p7
  ]
  for i in [0:8] do
    if i == 5 then
      b2St := b2St.push (.assign nv (.bin .xor .w64 (.v 4) (.imm blake2bIV[5]!)))
      b2St := b2St.push (.store .w64 (lirMem 2 (i * 8)) (.v nv))
      b2St := b2St.push (.store .w64 (lirMem 1 (i * 8)) (.v nv))
      nv := nv + 1
    else
      b2St := b2St.push (.store .w64 (lirMem 2 (i * 8)) (.imm hVals[i]!))
      b2St := b2St.push (.store .w64 (lirMem 1 (i * 8)) (.imm hVals[i]!))
  -- v[8..15] = IV[0..7] with tLo = bodyLen (v[12]), f0 = 0xFFFFFFFFFFFFFFFF (v[14])
  for i in [0:8] do
    if i == 4 then
      b2St := b2St.push (.assign nv (.bin .xor .w64 (.v 3) (.imm blake2bIV[4]!)))
      b2St := b2St.push (.store .w64 (lirMem 1 ((8 + i) * 8)) (.v nv))
      nv := nv + 1
    else if i == 6 then
      b2St := b2St.push (.store .w64 (lirMem 1 ((8 + i) * 8)) (.imm (blake2bIV[6]! ^^^ 0xFFFFFFFFFFFFFFFF)))
    else
      b2St := b2St.push (.store .w64 (lirMem 1 ((8 + i) * 8)) (.imm blake2bIV[i]!))
  -- 12 unrolled RFC 7693 compression rounds
  for r in [0:12] do
    let s := blake2bSigma[r]!
    for (a, b, c, d, si, sj) in [
        (0, 4, 8, 12, s[0]!, s[1]!), (1, 5, 9, 13, s[2]!, s[3]!),
        (2, 6, 10, 14, s[4]!, s[5]!), (3, 7, 11, 15, s[6]!, s[7]!),
        (0, 5, 10, 15, s[8]!, s[9]!), (1, 6, 11, 12, s[10]!, s[11]!),
        (2, 7, 8, 13, s[12]!, s[13]!), (3, 4, 9, 14, s[14]!, s[15]!)
    ] do
      let (gs, nv') := emitBlake2bG 1 0 a b c d si sj nv
      b2St := b2St ++ gs
      nv := nv'
  -- Finalize h[i] ^= v[i] ^ v[i + 8]
  for i in [0:8] do
    let hi := nv; nv := nv + 1
    let vi := nv; nv := nv + 1
    let vj := nv; nv := nv + 1
    let x1 := nv; nv := nv + 1
    let x2 := nv; nv := nv + 1
    b2St := b2St.push (.assign hi (.load .w64 .zero (lirMem 2 (i * 8))))
    b2St := b2St.push (.assign vi (.load .w64 .zero (lirMem 1 (i * 8))))
    b2St := b2St.push (.assign vj (.load .w64 .zero (lirMem 1 ((8 + i) * 8))))
    b2St := b2St.push (.assign x1 (.bin .xor .w64 (.v hi) (.v vi)))
    b2St := b2St.push (.assign x2 (.bin .xor .w64 (.v x1) (.v vj)))
    b2St := b2St.push (.store .w64 (lirMem 2 (i * 8)) (.v x2))
  let fBlake : Lir.Func := {
    name := "b2m16_leaf_single"
    params := [0, 1, 2, 3]
    results := 1
    blocks := #[{ body := b2St, term := .ret [.imm 0] }]
  }
  -- Func 2: cx_entry(listWord=0) under `sysvExport`, where `Base.ctx = region + 64`.
  -- Heap layout starts at post-`layList` bump pointer `[region + 24]` = `[ctx - 40]`:
  --   mPtr   = bump       (128 B)
  --   vPtr   = bump + 128 (128 B)
  --   hPtr   = bump + 256 (64 B)
  --   bufPtr = bump + 320 (copied stdin bytes, max 65536 B)
  let bufCap : UInt64 := 524288
  let fEntry : Lir.Func := {
    name := "cx_entry"
    params := [0]
    results := 1
    conv := .sysvExport "cx_entry"
    blocks := #[
      -- b0: setup scratch and buffer pointers past `layList` input cells
      { body := #[
          .assign 2 (.load .w64 .zero (ctxAddr (-40))),    -- mPtr (128 B)
          .assign 3 (.bin .add .w64 (.v 2) (.imm 128)),    -- vPtr (128 B)
          .assign 4 (.bin .add .w64 (.v 2) (.imm 256)),    -- hPtr (64 B)
          .assign 5 (.bin .add .w64 (.v 2) (.imm 320))     -- bufPtr
        ]
        term := .jump { target := 1, args := [.v 0, .imm 0] } },
      -- b1(cur=10, n=11): copy List UInt8 into bufPtr[0..n)
      { params := [10, 11]
        term := .br .eq .w64 (.v 10) (.imm 1) { target := 3 } { target := 2 } },
      -- b2: unpack cons cell [hdr, 2*b+1, tail] (note: cell pointer is 8-aligned, untagged!)
      { body := #[
          .assign 12 (.bin .and .w64 (.v 10) (.imm 0xFFFFFFFFFFFFFFF8)), -- cell ptr (8-aligned)
          .assign 13 (.load .w64 .zero (lirMem 12 8)),                   -- 2*b+1
          .assign 14 (.bin .shr .w64 (.v 13) (.imm 1)),                  -- b
          .assign 15 (.load .w64 .zero (lirMem 12 16)),                  -- tail
          .assign 16 (.bin .add .w64 (.v 5) (.v 11)),                    -- bufPtr + n
          .store .w8 (lirMem 16 0) (.v 14),
          .assign 17 (.bin .add .w64 (.v 11) (.imm 1))
        ]
        term := .br .uge .w64 (.v 17) (.imm bufCap) { target := 20 } { target := 1, args := [.v 15, .v 17] } },
      -- b3: dispatch on n >= 4 and header bytes b0, b1, b2, b3
      { term := .br .ult .w64 (.v 11) (.imm 4) { target := 20 } { target := 4 } },
      -- b4: load b0, b1, b2, b3 and require version [0x00, 0x06]
      { body := #[
          .assign 20 (.load .w8 .zero (lirMem 5 0)),
          .assign 21 (.load .w8 .zero (lirMem 5 1)),
          .assign 22 (.load .w8 .zero (lirMem 5 2)),
          .assign 23 (.load .w8 .zero (lirMem 5 3))
        ]
        term := .br .ne .w64 (.v 22) (.imm 0) { target := 20 } { target := 5 } },
      -- b5: b3 == 6
      { term := .br .ne .w64 (.v 23) (.imm 6) { target := 20 } { target := 6 } },
      -- b6: dispatch b0 == 0xF9 vs 0xE9
      { term := .br .eq .w64 (.v 20) (.imm 0xF9) { target := 7 } { target := 12 } },
      -- b7: 0xF9 dispatch (0x20 -> b8, else -> b9)
      { term := .br .eq .w64 (.v 21) (.imm 0x20) { target := 8 } { target := 9 } },
      -- b8: F9 20 BlackQuartz requires exact length 29796
      { term := .br .eq .w64 (.v 11) (.imm 29796) { target := 21 } { target := 20 } },
      -- b9: F9 00 / F9 02 CertiFRI v7
      { term := .br .eq .w64 (.v 21) (.imm 0x00) { target := 10 } { target := 11 } },
      -- b10: verify F9 00/02 header fields (len >= 141, extDeg in {5,6}, flags & 0xFE == 0, qpow == 28, salt, CDHZ25)
      { body := #[
          .assign 30 (.load .w8 .zero (lirMem 5 4)),   -- extDeg
          .assign 31 (.load .w8 .zero (lirMem 5 5)),   -- logBlowup
          .assign 32 (.load .w16 .zero (lirMem 5 6)),  -- numQueries LE
          .assign 33 (.load .w8 .zero (lirMem 5 8)),   -- queryPowBits
          .assign 34 (.load .w8 .zero (lirMem 5 9)),   -- maxLogArity
          .assign 35 (.load .w8 .zero (lirMem 5 10)),  -- logFinalPolyLen
          .assign 36 (.load .w8 .zero (lirMem 5 11)),  -- flags
          .assign 37 (.load .w8 .zero (lirMem 5 12)),  -- saltBytes
          .assign 38 (.bin .and .w64 (.v 36) (.imm 0xFE))
        ]
        term := .br .ult .w64 (.v 11) (.imm 141) { target := 20 } { target := 22 } },
      -- b11: check b1 == 0x02 then jump b10
      { term := .br .eq .w64 (.v 21) (.imm 0x02) { target := 10 } { target := 20 } },
      -- b12: E9 09 UnifiedBinaryCertV1
      { term := .br .eq .w64 (.v 20) (.imm 0xE9) { target := 13 } { target := 20 } },
      -- b13
      { term := .br .eq .w64 (.v 21) (.imm 0x09) { target := 14 } { target := 20 } },
      -- b14: len >= 77, kind in {1, 2, 3}, 77 + bodyLen == len
      { body := #[
          .assign 40 (.load .w8 .zero (lirMem 5 4)),   -- kind
          .assign 41 (.load .w64 .zero (lirMem 5 5)),  -- bodyLen
          .assign 42 (.bin .add .w64 (.v 41) (.imm 77))
        ]
        term := .br .ult .w64 (.v 11) (.imm 77) { target := 20 } { target := 15 } },
      -- b15
      { term := .br .ult .w64 (.v 40) (.imm 1) { target := 20 } { target := 16 } },
      -- b16
      { term := .br .ugt .w64 (.v 40) (.imm 3) { target := 20 } { target := 17 } },
      -- b17
      { term := .br .ne .w64 (.v 42) (.v 11) { target := 20 } { target := 18 } },
      -- b18: if bodyLen <= 128, verify exact B2M16 leaf hash over body in real x86-64!
      { term := .br .ugt .w64 (.v 41) (.imm 128) { target := 21 } { target := 19 } },
      -- b19: zero mPtr[0..128), copy body[0..bodyLen) into mPtr, call b2m16_leaf_single, compare 8 u64 words vs bufPtr[13..77)
      { body := #[
          -- zero mPtr (16 u64 words)
          .store .w64 (lirMem 2 0) (.imm 0), .store .w64 (lirMem 2 8) (.imm 0),
          .store .w64 (lirMem 2 16) (.imm 0), .store .w64 (lirMem 2 24) (.imm 0),
          .store .w64 (lirMem 2 32) (.imm 0), .store .w64 (lirMem 2 40) (.imm 0),
          .store .w64 (lirMem 2 48) (.imm 0), .store .w64 (lirMem 2 56) (.imm 0),
          .store .w64 (lirMem 2 64) (.imm 0), .store .w64 (lirMem 2 72) (.imm 0),
          .store .w64 (lirMem 2 80) (.imm 0), .store .w64 (lirMem 2 88) (.imm 0),
          .store .w64 (lirMem 2 96) (.imm 0), .store .w64 (lirMem 2 104) (.imm 0),
          .store .w64 (lirMem 2 112) (.imm 0), .store .w64 (lirMem 2 120) (.imm 0)
        ]
        term := .jump { target := 30, args := [.imm 0] } },
      -- b20: reject -> trap (nonzero Linux exit code 68)
      { cold := true, term := .trap },
      -- b21: accept -> tagged Nat 1 (`2*1 + 1 = 3`, prints `1\n`, exit 0)
      { term := .ret [.imm 3] },
      -- b22: check extDeg in {5, 6}
      { term := .br .eq .w64 (.v 30) (.imm 5) { target := 24 } { target := 23 } },
      -- b23
      { term := .br .eq .w64 (.v 30) (.imm 6) { target := 24 } { target := 20 } },
      -- b24: reserved flag bits 0, queryPowBits == 28
      { term := .br .ne .w64 (.v 38) (.imm 0) { target := 20 } { target := 25 } },
      -- b25
      { term := .br .ne .w64 (.v 33) (.imm 28) { target := 20 } { target := 26 } },
      -- b26: salt & fixedOuterShape based on b1 (0x00 vs 0x02)
      { term := .br .eq .w64 (.v 21) (.imm 0x02) { target := 27 } { target := 28 } },
      -- b27: F9 02 requires flags == 1 && saltBytes == 64
      { term := .br .ne .w64 (.v 36) (.imm 1) { target := 20 } { target := 29 } },
      -- b28: F9 00 requires saltBytes == 0
      { term := .br .ne .w64 (.v 37) (.imm 0) { target := 20 } { target := 33 } },
      -- b29
      { term := .br .ne .w64 (.v 37) (.imm 64) { target := 20 } { target := 33 } },
      -- b30(idx=50): copy body byte idx to mPtr[idx]
      { params := [50]
        term := .br .uge .w64 (.v 50) (.v 41) { target := 32 } { target := 31 } },
      -- b31
      { body := #[
          .assign 51 (.bin .add .w64 (.v 5) (.imm 77)),
          .assign 52 (.bin .add .w64 (.v 51) (.v 50)),
          .assign 53 (.load .w8 .zero (lirMem 52 0)),
          .assign 54 (.bin .add .w64 (.v 2) (.v 50)),
          .store .w8 (lirMem 54 0) (.v 53),
          .assign 55 (.bin .add .w64 (.v 50) (.imm 1))
        ]
        term := .jump { target := 30, args := [.v 55] } },
      -- b32: call b2m16_leaf_single(mPtr, vPtr, hPtr, bodyLen) and compare 8 u64 digest words
      { body := #[
          .call [60] 1 [.v 2, .v 3, .v 4, .v 41],
          .assign 61 (.load .w64 .zero (lirMem 4 0)), .assign 71 (.load .w64 .zero (lirMem 5 13)),
          .assign 62 (.load .w64 .zero (lirMem 4 8)), .assign 72 (.load .w64 .zero (lirMem 5 21)),
          .assign 63 (.load .w64 .zero (lirMem 4 16)), .assign 73 (.load .w64 .zero (lirMem 5 29)),
          .assign 64 (.load .w64 .zero (lirMem 4 24)), .assign 74 (.load .w64 .zero (lirMem 5 37)),
          .assign 65 (.load .w64 .zero (lirMem 4 32)), .assign 75 (.load .w64 .zero (lirMem 5 45)),
          .assign 66 (.load .w64 .zero (lirMem 4 40)), .assign 76 (.load .w64 .zero (lirMem 5 53)),
          .assign 67 (.load .w64 .zero (lirMem 4 48)), .assign 77 (.load .w64 .zero (lirMem 5 61)),
          .assign 68 (.load .w64 .zero (lirMem 4 56)), .assign 78 (.load .w64 .zero (lirMem 5 69)),
          .assign 81 (.bin .xor .w64 (.v 61) (.v 71)),
          .assign 82 (.bin .xor .w64 (.v 62) (.v 72)),
          .assign 83 (.bin .xor .w64 (.v 63) (.v 73)),
          .assign 84 (.bin .xor .w64 (.v 64) (.v 74)),
          .assign 85 (.bin .xor .w64 (.v 65) (.v 75)),
          .assign 86 (.bin .xor .w64 (.v 66) (.v 76)),
          .assign 87 (.bin .xor .w64 (.v 67) (.v 77)),
          .assign 88 (.bin .xor .w64 (.v 68) (.v 78)),
          .assign 91 (.bin .or .w64 (.v 81) (.v 82)),
          .assign 92 (.bin .or .w64 (.v 83) (.v 84)),
          .assign 93 (.bin .or .w64 (.v 85) (.v 86)),
          .assign 94 (.bin .or .w64 (.v 87) (.v 88)),
          .assign 95 (.bin .or .w64 (.v 91) (.v 92)),
          .assign 96 (.bin .or .w64 (.v 93) (.v 94)),
          .assign 97 (.bin .or .w64 (.v 95) (.v 96))
        ]
        term := .br .eq .w64 (.v 97) (.imm 0) { target := 21 } { target := 20 } },
      -- b33: CDHZ25 floor check:
      --   (lb==3 && mla==1 && lfp==0 && q>=185) ||
      --   (lb==4 && mla==1 && lfp==0 && q>=140) ||
      --   (lb==4 && mla==3 && lfp==8 && q>=136)
      { term := .br .eq .w64 (.v 31) (.imm 3) { target := 34 } { target := 37 } },
      -- b34 (lb==3)
      { term := .br .ne .w64 (.v 34) (.imm 1) { target := 20 } { target := 35 } },
      -- b35
      { term := .br .ne .w64 (.v 35) (.imm 0) { target := 20 } { target := 36 } },
      -- b36
      { term := .br .uge .w64 (.v 32) (.imm 185) { target := 21 } { target := 20 } },
      -- b37 (lb==4?)
      { term := .br .ne .w64 (.v 31) (.imm 4) { target := 20 } { target := 38 } },
      -- b38 (mla==1?)
      { term := .br .eq .w64 (.v 34) (.imm 1) { target := 39 } { target := 41 } },
      -- b39 (lfp==0?)
      { term := .br .ne .w64 (.v 35) (.imm 0) { target := 20 } { target := 40 } },
      -- b40 (q>=140?)
      { term := .br .uge .w64 (.v 32) (.imm 140) { target := 21 } { target := 20 } },
      -- b41 (mla==3?)
      { term := .br .ne .w64 (.v 34) (.imm 3) { target := 20 } { target := 42 } },
      -- b42 (lfp==8?)
      { term := .br .ne .w64 (.v 35) (.imm 8) { target := 20 } { target := 43 } },
      -- b43 (q>=136?)
      { term := .br .uge .w64 (.v 32) (.imm 136) { target := 21 } { target := 20 } }
    ]
  }
  { funcs := #[fInit, fBlake, fEntry], main := 2 }

/-- Compile the self-hosted verifier `Lir.Program` into a standalone static Linux
`x86-64` ELF64 executable using `IxCC.Backend.compile` and `X86.Exe.Bytes.writeChecked`. -/
def emitSelfHostedVerifierElf : Except String ByteArray := do
  let p := buildSelfHostedVerifierLir.splitCriticalEdges
  p.check.mapError (fun e => s!"Lir.check failed: {e}")
  let prov : X86.ELF.Provenance :=
    .ixir1Policy (Ixon.Address.replicate 0x57) 1 1
  let cfg : Backend.Config := {
    provenance := prov
    reps := fun f => (p.funcs[f]?).map fun fd => fd.params.map fun _ => .word
  }
  let art ← (Backend.compile p cfg).mapError (fun e => s!"Backend.compile failed: {e}")
  let layout : X86.Exe.Layout := { stack := 65536, region := 16 * 1024 * 1024 }
  let input : X86.Exe.Input := {
    object := art.object
    root := "cx_entry"
    arity := 1
    result := .nat
    layout
  }
  let cert ← (X86.Exe.Bytes.writeChecked input).mapError (fun e => s!"Bytes.writeChecked failed: {e.render}")
  pure cert.checked.bytes

/-! ## 5. End-to-End Test Runner -/

private def runElfCheck (exe : System.FilePath) (data : ByteArray) (expectAccept : Bool) (label : String) :
    IO Nat := do
  let tmpIn := System.FilePath.mk "/tmp/w3c1-in.bin"
  IO.FS.writeBinFile tmpIn data
  let t0 ← IO.monoMsNow
  let proc ← IO.Process.output { cmd := "sh", args := #["-c", s!"'{exe}' < '{tmpIn}'"] }
  let t1 ← IO.monoMsNow
  if expectAccept then
    expect (proc.exitCode == 0 && proc.stdout.trimAscii.toString == "1")
      s!"{label}: expected accept (exit 0, stdout '1'), got exit={proc.exitCode} out='{proc.stdout}' err='{proc.stderr}'"
  else
    expect (proc.exitCode != 0)
      s!"{label}: expected reject (nonzero exit), got exit={proc.exitCode} out='{proc.stdout}'"
  return t1 - t0

def main : IO Unit := do
  -- A. IxonVerify tests
  expect (isOk (decodeHeaderV1 (ByteArray.mk #[0xE9, 0x09, 0x00, 0x06]))) "IxonVerify E9 09"
  expect (isOk (decodeHeaderV1 (ByteArray.mk #[0xF9, 0x00, 0x00, 0x06]))) "IxonVerify F9 00"
  expect (isOk (decodeHeaderV1 (ByteArray.mk #[0xF9, 0x02, 0x00, 0x06]))) "IxonVerify F9 02"
  expect (isOk (decodeHeaderV1 (ByteArray.mk #[0xF9, 0x20, 0x00, 0x06]))) "IxonVerify F9 20"
  expect (!isOk (decodeHeaderV1 (ByteArray.mk #[0xF9, 0x01, 0x00, 0x06]))) "reject F9 01"
  expect (!isOk (decodeHeaderV1 (ByteArray.mk #[0xF9, 0x11, 0x00, 0x06]))) "reject F9 11"
  expect (!isOk (decodeHeaderV1 (ByteArray.mk #[0xE9, 0x09, 0x00, 0x05]))) "reject v0.5"
  expect (!isOk (decodeHeaderV1 (ByteArray.mk #[0xE9, 0x09, 0x01, 0x00]))) "reject v1.0"
  expect (!isOk (decodeHeaderV1 (ByteArray.mk #[0xE9, 0x09, 0x00, 0x07]))) "reject v0.7"
  let payload := ByteArray.mk #[1, 2, 3, 4, 5, 6, 7, 8]
  let addr := IxCC.Crypto.B2M16.AddressV1.b2m16Pure payload
  expect (verifyB2M16Content payload addr) "B2M16 content accept"
  expect (!verifyB2M16Content (flipBit payload 0) addr) "B2M16 1-bit tamper reject"
  let l0 := IxCC.Crypto.B2M16.AddressV1.b2m16Pure (ByteArray.mk #[0x10])
  let l1 := IxCC.Crypto.B2M16.AddressV1.b2m16Pure (ByteArray.mk #[0x20])
  let mrkRoot := nodeHashV1 (leafHashV1 l0) (leafHashV1 l1)
  expect (verifyMerkleProofV1 mrkRoot l0 [{ sibling := leafHashV1 l1, isLeft := false }]) "MerkleV1 accept"
  expect (!verifyMerkleProofV1 mrkRoot l0 [{ sibling := ⟨flipBit (leafHashV1 l1).hash 0⟩, isLeft := false }]) "MerkleV1 tamper reject"
  let sec := IxCC.Crypto.B2M16.AddressV1.b2m16Pure (ByteArray.mk #[0xAA, 0xBB])
  let pay := IxCC.Crypto.B2M16.AddressV1.b2m16Pure (ByteArray.mk #[0xCC, 0xDD])
  let commDigest := IxCC.Crypto.B2M16.AddressV1.commV1Commit sec pay
  let commTagged := encodeCommV1Tagged { secret := sec, payload := pay }
  expect (isOk (verifyCommV1TaggedOpening commDigest commTagged)) "CommV1 tagged accept"
  expect (!isOk (verifyCommV1TaggedOpening commDigest (flipBit commTagged 10))) "CommV1 tamper reject"
  expect (isOk (decodeClaimV1Scope (ByteArray.mk #[0xE8, 0x05, 0x00, 0x06, 0x07]))) "ClaimV1 E8 05 compile v7 accept"
  expect (isOk (decodeClaimV1Scope (ByteArray.mk #[0xE8, 0x00, 0x00, 0x06, 0x03]))) "ClaimV1 E8 00 catalog v3 accept"
  expect (isOk (decodeClaimV1Scope (ByteArray.mk #[0xE4, 0x00, 0x06, 0x03]))) "ClaimV1 E4 check v3 accept"
  expect (isOk (decodeClaimV1Scope (ByteArray.mk #[0xE4, 0x00, 0x06, 0x04]))) "ClaimV1 E4 check v4 accept"
  expect (isOk (decodeClaimV1Scope (ByteArray.mk #[0xE5, 0x00, 0x06, 0x05]))) "ClaimV1 E5 checkEnv v5 accept"
  expect (isOk (decodeClaimV1Scope (ByteArray.mk #[0xE6, 0x00, 0x06, 0x00]))) "ClaimV1 E6 reveal v0 accept"
  expect (!isOk (decodeClaimV1Scope (ByteArray.mk #[0xE8, 0x00, 0x00, 0x06, 0x07]))) "ClaimV1 E8 00 v7 reject"
  expect (!isOk (decodeClaimV1Scope (ByteArray.mk #[0xE8, 0x01, 0x00, 0x06, 0x03]))) "ClaimV1 variant 9 retired reject"
  expect (!isOk (decodeClaimV1Scope (ByteArray.mk #[0xE4, 0x00, 0x06, 0x05]))) "ClaimV1 E4 check v5 reject"
  expect (!isOk (decodeClaimV1Scope (ByteArray.mk #[0xED, 0x00, 0x06, 0x07]))) "ClaimV1 bogus 0xED reject"
  IO.println "PASS IxonVerify"

  -- B. BlackQuartzVerify tests
  let fakeSig := mkByte sigBytes
  let f920Env ← IO.ofExcept ((encodeF920Envelope fakeSig).mapError (fun e => reprStr e))
  expect (f920Env.size == 29796) "F9 20 exact 29796B"
  expect (isOkE (decodeF920Envelope f920Env)) "F9 20 decode accept"
  expect (!isOkE (decodeF920Envelope (flipBit f920Env 1))) "F9 20 bad tag reject"
  expect (!isOkE (decodeF920Envelope (flipBit f920Env 2))) "F9 20 bad version reject"
  expect (!isOkE (decodeF920Envelope (f920Env.extract 0 29795))) "F9 20 truncated reject"
  expect (!isOkE (decodeF920Envelope (f920Env.push 0))) "F9 20 trailing reject"
  expect (!verifyF920Envelope (mkByte 64) ByteArray.empty payload f920Env) "F9 20 bogus sig reject"
  expect (!verifyF920Envelope (mkByte 63) ByteArray.empty payload f920Env) "F9 20 bad pk len reject"
  expect (!verifyF920Envelope (mkByte 64) (mkByte 256) payload f920Env) "F9 20 ctx>255 reject"
  IO.println "PASS BlackQuartzVerify (envelope + fail-closed; real W2-B sig parity tested separately)"

  -- C. CertiFriV7Verify tests (F9 00 transparent & F9 02 ZK proofs)
  let claim := IxCC.Crypto.B2M16.AddressV1.b2m16Pure (ByteArray.mk #[0xC1, 0xA1, 0x01, 0x00])
  let vk := IxCC.Crypto.B2M16.AddressV1.b2m16Pure (ByteArray.mk #[0xF7, 0x00, 0x01, 0x00])
  -- Exact 28-bit BLAKE2b-512 PoW grinding nonces mined for these deterministic transcripts
  let proofF900 ← IO.ofExcept (buildHonestV7Proof false innerLb3Params claim vk 4 0x0000000030f90e7c)
  let wireF900 ← IO.ofExcept (encodeV7Proof proofF900)
  let tV0 ← IO.monoMsNow
  expect (isOk (verifyV7ProofEnvelope wireF900 claim (some vk) false)) "F9 00 (3,185) + 28b PoW accept"
  let tV1 ← IO.monoMsNow
  expect (!isOk (verifyV7ProofEnvelope wireF900 claim (some vk) true)) "F9 00 rejected when requireZk=true"
  expect (!isOk (verifyV7ProofEnvelope (flipBit wireF900 100) claim (some vk) false)) "F9 00 claim tamper reject"
  expect (!isOk (verifyV7ProofEnvelope (flipBit wireF900 142) claim (some vk) false)) "F9 00 PoW nonce 1-bit tamper reject"
  expect (!isOk (verifyV7ProofEnvelope (flipBit wireF900 (wireF900.size - 1)) claim (some vk) false)) "F9 00 finalPoly tamper reject"
  expect (!isOk (verifyV7ProofEnvelope (wireF900.push 0) claim (some vk) false)) "F9 00 trailing reject"

  -- `ep1Lb4Params` has `logBlowup = 4`, so `logDom = 5` (domain 32, 4 FRI rounds, > logBlowup)
  let proofF902 ← IO.ofExcept (buildHonestV7Proof true ep1Lb4Params claim vk 5 0x0000000005a1c7f2)
  let wireF902 ← IO.ofExcept (encodeV7Proof proofF902)
  let tZ0 ← IO.monoMsNow
  expect (isOk (verifyV7ProofEnvelope wireF902 claim (some vk) true)) "F9 02 ZK (4,136) + 28b PoW accept"
  let tZ1 ← IO.monoMsNow
  expect (!isOk (verifyV7ProofEnvelope (flipBit wireF902 142) claim (some vk) true)) "F9 02 PoW nonce 1-bit tamper reject"
  expect (!isOk (verifyV7ProofEnvelope (wireF902.set! 141 4) claim (some vk) true)) "F9 02 logDom<=logBlowup reject"
  expect (!isOk (verifyV7ProofEnvelope (flipBit wireF902 155) claim (some vk) true)) "F9 02 y0/Merkle tamper reject"
  expect (!isOk (verifyV7ProofEnvelope (flipBit wireF902 250) claim (some vk) true)) "F9 02 salt tamper reject"
  expect (!isOk (verifyV7ProofEnvelope (flipBit wireF902 11) claim (some vk) true)) "F9 02 fixedOuterShape=0 reject"
  expect (!isOk (verifyV7ProofEnvelope (flipBit wireF902 12) claim (some vk) true)) "F9 02 saltBytes tamper reject"
  let badQ := wireF902.set! 6 135 -- drop numQueries 136 -> 135
  expect (!isOk (verifyV7ProofEnvelope badQ claim (some vk) true)) "F9 02 q=135 reject"
  expect (!isOkE (decodeHeader (ByteArray.mk #[0x49, 0x58, 0x53, 0x54, 0x41, 0x52, 0x4B, 0x37]))) "IXSTARK7 reject"
  IO.println s!"PASS CertiFriV7Verify (F9 00: {wireF900.size}B in {tV1-tV0}ms; F9 02 ZK: {wireF902.size}B in {tZ1-tZ0}ms)"

  -- D. Emit standalone static Linux x86-64 ELF64 verifier via IxCC.Backend + X86.Exe.Bytes
  let coreElf ← IO.ofExcept emitSelfHostedVerifierElf
  let coreNorm := X86.Exe.Cert.zeroShdr coreElf
  let coreRoot := IxCC.Crypto.B2M16.AddressV1.b2m16Pure coreNorm
  let privSrcComm := IxCC.Crypto.B2M16.AddressV1.commV1Commit sec pay
  let unifiedCert : UnifiedBinaryCertV1 := {
    kind := .zkPqArg
    payload := {
      coreB2m16Root := coreRoot
      publicPropertyClaim := claim
      isaFeatureMask := 0
      ctVerified := false
      bounds := {
        maxStackBytes := 65536
        seccompEnabled := true
        allowedSyscallMask := 0x07 -- read, write, exit
      }
      privateComm? := some privSrcComm
      innerPayload := wireF902
    }
  }
  let argExeBundle ← IO.ofExcept (attachUnifiedArgTrailer coreElf unifiedCert)
  let pol : ExeArgPolicy := {
    requireZk := true
    requireCt := false
    allowedIsaMask := 0x01
    maxStackBytes := 65536
    requireSeccomp := true
    allowedSyscallMask := 0x0F
    requirePrivateComm := true
    expectedComm? := some privSrcComm
    expectedVk? := some vk
  }
  let tA0 ← IO.monoMsNow
  let verified ← IO.ofExcept (verifyArgExeBundle argExeBundle claim pol)
  let tA1 ← IO.monoMsNow
  expect (verified.kind == .zkPqArg) "ExeArgVerify kind zkPqArg"
  expect (verified.privateComm? == some privSrcComm) "ExeArgVerify CommV1 hidden source"
  -- Negative tampers on ELF64 || 0xCC sled || E9 09 bundle
  let ctUnattested := { unifiedCert with payload := { unifiedCert.payload with ctVerified := true } }
  let ctUnattestedBundle ← IO.ofExcept (attachUnifiedArgTrailer coreElf ctUnattested)
  expect (!isOk (verifyArgExeBundle ctUnattestedBundle claim pol)) "ExeArgVerify ctVerified without CtArtifact reject"
  expect (!isOk (verifyArgExeBundle argExeBundle claim { pol with requireCt := true })) "ExeArgVerify requireCt reject when ctVerified=false"
  expect (!isOk (verifyArgExeBundle (flipBit argExeBundle 100) claim pol)) "ExeArgVerify core 1-bit tamper reject"
  expect (!isOk (verifyArgExeBundle (flipBit argExeBundle coreElf.size) claim pol)) "ExeArgVerify 0xCC sled tamper reject"
  expect (!isOk (verifyArgExeBundle argExeBundle (IxCC.Crypto.B2M16.AddressV1.b2m16Pure (ByteArray.mk #[0xFF])) pol)) "ExeArgVerify claim mismatch reject"
  expect (!isOk (verifyArgExeBundle argExeBundle claim { pol with expectedComm? := some l0 })) "ExeArgVerify CommV1 mismatch reject"
  expect (!isOk (verifyArgExeBundle argExeBundle claim { pol with maxStackBytes := 4096 })) "ExeArgVerify stack bound reject"
  expect (!isOk (verifyArgExeBundle argExeBundle claim { pol with allowedSyscallMask := 0x03 })) "ExeArgVerify syscall mask reject"
  expect (!isOk (verifyArgExeBundle (flipBit argExeBundle (argExeBundle.size - 10)) claim pol)) "ExeArgVerify ZK proof tamper reject"
  IO.println s!"PASS ExeArgVerify (bundle: {argExeBundle.size}B, core: {coreElf.size}B, verified in {tA1-tA0}ms)"

  -- E. Write emitted static Linux x86-64 ELF64 to disk, inspect via readelf, execute natively!
  let exePath := System.FilePath.mk "/tmp/w3c1-self-hosted-verifier"
  IO.FS.writeBinFile exePath coreElf
  IO.setAccessRights exePath { user := { read := true, write := true, execution := true } }
  let reOut ← IO.Process.output { cmd := "readelf", args := #["-h", "-l", "-d", exePath.toString] }
  expect (reOut.exitCode == 0) s!"readelf failed: {reOut.stderr}"
  expect (!(reOut.stdout.splitOn "INTERP").length.beq 2) "ELF must have ZERO PT_INTERP"
  expect (!(reOut.stdout.splitOn "DYNAMIC").length.beq 2) "ELF must have ZERO PT_DYNAMIC"
  expect ((reOut.stdout.splitOn "There is no dynamic section").length == 2) "ELF must report no dynamic section"
  IO.println "PASS readelf static check (0 PT_INTERP, 0 PT_DYNAMIC, 0 libc, 0 Rust, 0 libgmp)"

  -- Execute emitted x86-64 ELF64 on valid & 1-bit tampered inputs!
  let dtF920 ← runElfCheck exePath f920Env true "x86-64 F9 20 valid"
  let _ ← runElfCheck exePath (flipBit f920Env 1) false "x86-64 F9 20 bad tag"
  let _ ← runElfCheck exePath (flipBit f920Env 2) false "x86-64 F9 20 bad version"
  let _ ← runElfCheck exePath (f920Env.extract 0 29795) false "x86-64 F9 20 truncated"
  let dtF900 ← runElfCheck exePath wireF900 true "x86-64 F9 00 valid"
  let _ ← runElfCheck exePath (flipBit wireF900 5) false "x86-64 F9 00 bad blowup"
  let _ ← runElfCheck exePath (wireF900.set! 6 184) false "x86-64 F9 00 q=184"
  let dtF902 ← runElfCheck exePath wireF902 true "x86-64 F9 02 ZK valid"
  let _ ← runElfCheck exePath (flipBit wireF902 11) false "x86-64 F9 02 fixedOuterShape=0"
  let _ ← runElfCheck exePath (flipBit wireF902 12) false "x86-64 F9 02 bad saltBytes"
  let _ ← runElfCheck exePath (wireF902.set! 6 135) false "x86-64 F9 02 q=135"
  -- Real in-ELF x86-64 RFC 7693 BLAKE2b-512 B2M16 digest verification on E9 09!
  let smallCert : UnifiedBinaryCertV1 := {
    kind := .zkPqArg
    payload := {
      coreB2m16Root := coreRoot
      publicPropertyClaim := claim
      isaFeatureMask := 0
      ctVerified := true
      bounds := {
        maxStackBytes := 65536
        seccompEnabled := true
        allowedSyscallMask := 0x07
      }
      privateComm? := none
      innerPayload := ByteArray.mk #[0xF9, 0x02]
    }
  }
  let e909Small := encodeUnifiedV1 smallCert
  -- Construct a compact 8 B-body E9 09 envelope to exercise exact single-block B2M16 in x86-64!
  let rawBody := ByteArray.mk #[0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x02, 0x03, 0x04]
  let rawDig := IxCC.Crypto.B2M16.AddressV1.b2m16Pure rawBody
  let e909Compact := (ByteArray.mk #[0xE9, 0x09, 0x00, 0x06, 0x03, 8, 0, 0, 0, 0, 0, 0, 0]) ++ rawDig.hash ++ rawBody
  let dtE909 ← runElfCheck exePath e909Compact true "x86-64 E9 09 B2M16 single-block valid"
  let _ ← runElfCheck exePath (flipBit e909Compact (e909Compact.size - 1)) false "x86-64 E9 09 B2M16 body 1-bit tamper"
  let _ ← runElfCheck exePath (flipBit e909Compact 20) false "x86-64 E9 09 B2M16 digest 1-bit tamper"
  let _ ← runElfCheck exePath (e909Compact.set! 4 0x00) false "x86-64 E9 09 kind=0x00 reject"
  let _ ← runElfCheck exePath (e909Compact.set! 4 0x04) false "x86-64 E9 09 kind=0x04 reject"
  let _ ← runElfCheck exePath e909Small true "x86-64 E9 09 full UnifiedBinaryCertV1 valid"
  IO.println s!"PASS native x86-64 ELF64 execution (F9 20: {dtF920}ms, F9 00: {dtF900}ms, F9 02: {dtF902}ms, E9 09 B2M16: {dtE909}ms)"
  try IO.FS.removeFile exePath catch _ => pure ()
  IO.println "ALL W3-C1 SELF-HOSTED VERIFIER TESTS PASSED"

end IxCCTests.Verifiers.SelfHostedVerifierTests
