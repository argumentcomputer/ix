import Ix.Cert.ProgramBridge.ShrinkerVk
import Ix.Cert.MultiStark.OuterCompact

set_option autoImplicit false

/-! # Multi-hop `LeanTiling2V1` shrinker VK digest (`hops ∈ 1..=8`, `lowering = 3`)

Mathlib-free, `CryptixProofs`-free definitions and separation theorems for the
`LeanTiling2V1` shrinker VK preimage and BLAKE3 digest, mirroring
`compute_aiur_shrinker_vk_digest_with_hops` in `crates/stark-shrinker/src/aiur_shrinker.rs`.

Split out from `Ix.Cert.ProgramBridge.OuterTiling2Key` so host CLI tests
(`Tests.Ix.PureVerifyCli` in `IxTests`) can check Rust↔Lean digest parity
without pulling in `Mathlib`, `CryptixProofs`, or `MultiStark`. -/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- A pinned predecessor hop inside a multi-hop (`hops ∈ 2..=8`) shrinker VK preimage,
mirroring `HopPin` in `crates/stark-shrinker/src/aiur_shrinker.rs`. When `tiling2Spec?` is `none`,
the hop is a wide 18-word `CompressWrap` / `FixedHop` hop; when `some spec`, it is an intermediate
`LeanTiling2V1` hop whose `Tiling2ClaimSpec` is bound into the domain-tagged suffix of
`outerTiling2ShrinkerVkPreimage`. -/
structure HopPin where
  vkDigest : Digest
  entryCallChannel : Nat
  entryFnIndex : Nat
  tiling2Spec? : Option Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec := none
  deriving DecidableEq, Repr

/-- Domain separation tag appended to `outerTiling2ShrinkerVkPreimage` whenever any predecessor hop
carries `tiling2Spec? = some _` (mirroring `crates/stark-shrinker/src/aiur_shrinker.rs`). -/
def hopTiling2ShapesTag : List UInt8 :=
  "ix.shrinker.hop_tiling2_shapes.v1".toUTF8.toList

/-- Outermost `LeanTiling2V1` binding hashed into `outerTiling2ShrinkerVkPreimage` /
`outerZkTiling2ShrinkerVkPreimage` so `shrinker_vk_digest` commits to BOTH the outermost
entrypoint name (e.g. `"CompressWrap::verify_root"`, `"MultiStark::verify_multi_stark_proof"`,
`"FixedHop::verify_root"`, or `"FixedHop::verify_pinned"`) AND the full outermost
`Tiling2ClaimSpec` (`shardWidth`, `requestTemplate.size`, and every row's length and words). -/
structure OuterTiling2Binding where
  entrypoint : String
  claimSpec : Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec
  deriving BEq, DecidableEq, Repr

/-- Domain separation tag appended to `outerTiling2ShrinkerVkPreimage` /
`outerZkTiling2ShrinkerVkPreimage` to bind the outermost `LeanTiling2V1` entrypoint name and
full `Tiling2ClaimSpec` (`OUTER_TILING2_BINDING_TAG` in
`crates/stark-shrinker/src/aiur_shrinker.rs`). -/
def outerTiling2BindingTag : List UInt8 :=
  "ix.shrinker.outer_tiling2_binding.v1".toUTF8.toList

/-- Canonical little-endian byte encoding of a `Tiling2ClaimSpec`
(`hash_tiling2_claim_shape` in `crates/stark-shrinker/src/aiur_shrinker.rs`). -/
def encTiling2ClaimSpec (spec : Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec) : List UInt8 :=
  encU64 spec.shardWidth ++ encU64 spec.requestTemplate.size ++
    spec.requestTemplate.toList.flatMap (fun row =>
      encU64 row.size ++ row.toList.flatMap encU64)

/-- Canonical domain-tagged byte encoding of an outermost `LeanTiling2V1` binding:
`outerTiling2BindingTag ++ encU32 entrypoint.toUTF8.size ++ entrypoint.toUTF8 ++ encTiling2ClaimSpec claimSpec`. -/
def encOuterTiling2Binding (b : OuterTiling2Binding) : List UInt8 :=
  let epBytes := b.entrypoint.toUTF8.toList
  outerTiling2BindingTag ++ encU32 epBytes.length ++ epBytes ++ encTiling2ClaimSpec b.claimSpec

/-- **The preimage of the `shrinker_vk_digest` for a transparent `LeanTiling2V1` outer key**
(`compute_aiur_shrinker_vk_digest_with_hops` in `crates/stark-shrinker/src/aiur_shrinker.rs`):
envelope version `3`, mode `--stark-128` (tag `1`), protocol `6`, extension degree `3`, tensor
batching (`1`), `compact-v1` codec (`1`), `hops` (`1..=8`), `lean-tiling2-v1` lowering (tag `3`),
pinned key policy (tag `0`); commitment and FRI parameters plus `zk_randomizer_width = 0` and
`min_log_degree = 0`; the primary claim header words `(entryWord0, entryWord1)` matching Rust
`Tiling2ClaimShape::entry_header_words()` (`(bus_code_0, root_key)` chunked, or `(bus_code_0, 0)`
unchunked); ordered `hopPins` (length `hops - 1`); the final outer key's digest and fixed-trace
roots; when at least one predecessor hop has `tiling2Spec? = some _`, the domain-tagged per-hop
`Tiling2ClaimSpec` suffix; and when `outerBinding? = some b` (always supplied for `LeanTiling2V1`
in Rust), the domain-tagged outermost entrypoint name and full outermost `Tiling2ClaimSpec`
(`encOuterTiling2Binding b`). -/
def outerTiling2ShrinkerVkPreimage (k : Key) (entryWord0 entryWord1 hops : Nat)
    (hopPins : List HopPin) (outerBinding? : Option OuterTiling2Binding := none) : List UInt8 :=
  let base :=
    encU16 3 ++ encU8 1 ++ encU16 6 ++ encU16 3 ++ encU8 1 ++ encU8 1 ++ encU8 hops ++ encU8 3 ++
      encU8 0 ++
      ([k.params.logBlowup, k.params.capHeight, k.params.logFinalPolyLen, k.params.maxLogArity,
        k.params.numQueries, k.params.commitPowBits, k.params.queryPowBits, 0, 0].flatMap encU16) ++
      encU64 entryWord0 ++ encU64 entryWord1 ++ encU8 hopPins.length ++
      hopPins.flatMap (fun p => encDigest p.vkDigest ++ encU64 p.entryCallChannel ++ encU64 p.entryFnIndex) ++
      encDigest k.vkDigest ++
      (match k.preprocessedCommit with
        | none => encU8 0
        | some roots => encU8 1 ++ encU16 roots.size ++ roots.toList.flatMap encDigest)
  let withHops :=
    if hopPins.any (fun p => p.tiling2Spec?.isSome) then
      base ++ hopTiling2ShapesTag ++
        hopPins.flatMap (fun p =>
          match p.tiling2Spec? with
          | none => encU8 0
          | some spec => encU8 1 ++ encTiling2ClaimSpec spec)
    else
      base
  match outerBinding? with
  | none => withHops
  | some b => withHops ++ encOuterTiling2Binding b

/-- **The `shrinker_vk_digest` of a transparent `LeanTiling2V1` outer key.** -/
def outerTiling2ShrinkerVkDigest (k : Key) (entryWord0 entryWord1 hops : Nat)
    (hopPins : List HopPin) (outerBinding? : Option OuterTiling2Binding := none) : Digest :=
  Blake3.deriveKey shrinkerVkContext
    ⟨(outerTiling2ShrinkerVkPreimage k entryWord0 entryWord1 hops hopPins outerBinding?).toArray⟩

/-- **The preimage of the `shrinker_vk_digest` for a hiding (`--stark-zk`) `LeanTiling2V1` outer key**
(`compute_aiur_shrinker_vk_digest_with_hops` in `crates/stark-shrinker/src/aiur_shrinker.rs`,
mode `ShrinkMode::Stark128Zk = 2`): identical byte-for-byte to `outerTiling2ShrinkerVkPreimage`
except with mode byte `encU8 2`, hiding parameters `k.randomizerWidth` and `k.minLogDegree` as
the final two `u16` parameters in the 9-element FRI/ZK parameter tuple, and `k.key.*` for the
underlying key parameters, digest, and salted preprocessed commitment roots (`hops ∈ 1..=8`). -/
def outerZkTiling2ShrinkerVkPreimage (k : ZkKey) (entryWord0 entryWord1 hops : Nat)
    (hopPins : List HopPin) (outerBinding? : Option OuterTiling2Binding := none) : List UInt8 :=
  let base :=
    encU16 3 ++ encU8 2 ++ encU16 6 ++ encU16 3 ++ encU8 1 ++ encU8 1 ++ encU8 hops ++ encU8 3 ++
      encU8 0 ++
      ([k.key.params.logBlowup, k.key.params.capHeight, k.key.params.logFinalPolyLen,
        k.key.params.maxLogArity, k.key.params.numQueries, k.key.params.commitPowBits,
        k.key.params.queryPowBits, k.randomizerWidth, k.minLogDegree].flatMap encU16) ++
      encU64 entryWord0 ++ encU64 entryWord1 ++ encU8 hopPins.length ++
      hopPins.flatMap (fun p => encDigest p.vkDigest ++ encU64 p.entryCallChannel ++ encU64 p.entryFnIndex) ++
      encDigest k.key.vkDigest ++
      (match k.key.preprocessedCommit with
        | none => encU8 0
        | some roots => encU8 1 ++ encU16 roots.size ++ roots.toList.flatMap encDigest)
  let withHops :=
    if hopPins.any (fun p => p.tiling2Spec?.isSome) then
      base ++ hopTiling2ShapesTag ++
        hopPins.flatMap (fun p =>
          match p.tiling2Spec? with
          | none => encU8 0
          | some spec => encU8 1 ++ encTiling2ClaimSpec spec)
    else
      base
  match outerBinding? with
  | none => withHops
  | some b => withHops ++ encOuterTiling2Binding b

/-- **The `shrinker_vk_digest` of a hiding (`--stark-zk`) `LeanTiling2V1` outer key.** -/
def outerZkTiling2ShrinkerVkDigest (k : ZkKey) (entryWord0 entryWord1 hops : Nat)
    (hopPins : List HopPin) (outerBinding? : Option OuterTiling2Binding := none) : Digest :=
  Blake3.deriveKey shrinkerVkContext
    ⟨(outerZkTiling2ShrinkerVkPreimage k entryWord0 entryWord1 hops hopPins outerBinding?).toArray⟩

/-- **Mode separation between transparent (`--stark-128`, tag `1`) and hiding (`--stark-zk`,
tag `2`) `LeanTiling2V1` shrinker VK preimages** for arbitrary outermost bindings: the preimages
always differ at byte index `2`. -/
theorem outerTiling2ShrinkerVkPreimage_ne_zk_bound (k : Key) (zk : ZkKey)
    (e0 e1 h0 e0' e1' h1 : Nat) (pins pins' : List HopPin)
    (ob ob' : Option OuterTiling2Binding) :
    outerTiling2ShrinkerVkPreimage k e0 e1 h0 pins ob ≠
      outerZkTiling2ShrinkerVkPreimage zk e0' e1' h1 pins' ob' := by
  intro heq
  have h1 : encU16 3 ++ encU8 1 = [(3 : UInt8), 0, 1] := rfl
  have h2 : encU16 3 ++ encU8 2 = [(3 : UInt8), 0, 2] := rfl
  have hget := congrArg (fun l => l[2]?) heq
  unfold outerTiling2ShrinkerVkPreimage outerZkTiling2ShrinkerVkPreimage at hget
  dsimp only at hget
  cases ob <;> cases ob' <;>
    cases ha : (pins.any fun p => p.tiling2Spec?.isSome) <;>
    cases hb : (pins'.any fun p => p.tiling2Spec?.isSome) <;>
    simp only [ha, hb, ↓reduceIte, Bool.false_eq_true] at hget <;>
    simp only [List.append_assoc, h1, h2] at hget <;>
    simp at hget

/-- **Mode separation between transparent (`--stark-128`, tag `1`) and hiding (`--stark-zk`,
tag `2`) `LeanTiling2V1` shrinker VK preimages**: the preimages always differ at byte index `2`,
regardless of keys, entry header words, hop counts, or predecessor hop pins. -/
theorem outerTiling2ShrinkerVkPreimage_ne_zk (k : Key) (zk : ZkKey)
    (e0 e1 h0 e0' e1' h1 : Nat) (pins pins' : List HopPin) :
    outerTiling2ShrinkerVkPreimage k e0 e1 h0 pins ≠
      outerZkTiling2ShrinkerVkPreimage zk e0' e1' h1 pins' :=
  outerTiling2ShrinkerVkPreimage_ne_zk_bound k zk e0 e1 h0 e0' e1' h1 pins pins' none none

/-- Outermost binding separation: any bound `LeanTiling2V1` shrinker VK preimage is strictly
longer than (and hence never collides with) an unbound preimage for the same key and hops. -/
theorem outerTiling2ShrinkerVkPreimage_bound_ne_unbound (k : Key)
    (e0 e1 h : Nat) (pins : List HopPin) (b : OuterTiling2Binding) :
    outerTiling2ShrinkerVkPreimage k e0 e1 h pins (some b) ≠
      outerTiling2ShrinkerVkPreimage k e0 e1 h pins none := by
  intro heq
  have hlen := congrArg List.length heq
  unfold outerTiling2ShrinkerVkPreimage at hlen
  dsimp only at hlen
  have hpos : 0 < (encOuterTiling2Binding b).length := by
    unfold encOuterTiling2Binding
    simp only [List.length_append]
    have h4 : (encU32 b.entrypoint.toUTF8.toList.length).length = 4 := rfl
    omega
  rw [List.length_append] at hlen
  omega

/-- Outermost binding sensitivity (transparent): distinct `encOuterTiling2Binding` encodings
always produce distinct `outerTiling2ShrinkerVkPreimage` byte lists. -/
theorem outerTiling2ShrinkerVkPreimage_ne_of_outerBinding_ne (k : Key)
    (e0 e1 h : Nat) (pins : List HopPin) {b1 b2 : OuterTiling2Binding}
    (hne : encOuterTiling2Binding b1 ≠ encOuterTiling2Binding b2) :
    outerTiling2ShrinkerVkPreimage k e0 e1 h pins (some b1) ≠
      outerTiling2ShrinkerVkPreimage k e0 e1 h pins (some b2) := by
  intro heq
  unfold outerTiling2ShrinkerVkPreimage at heq
  dsimp only at heq
  exact hne (List.append_cancel_left heq)

/-- Outermost binding sensitivity (hiding `--stark-zk`): distinct `encOuterTiling2Binding`
encodings always produce distinct `outerZkTiling2ShrinkerVkPreimage` byte lists. -/
theorem outerZkTiling2ShrinkerVkPreimage_ne_of_outerBinding_ne (k : ZkKey)
    (e0 e1 h : Nat) (pins : List HopPin) {b1 b2 : OuterTiling2Binding}
    (hne : encOuterTiling2Binding b1 ≠ encOuterTiling2Binding b2) :
    outerZkTiling2ShrinkerVkPreimage k e0 e1 h pins (some b1) ≠
      outerZkTiling2ShrinkerVkPreimage k e0 e1 h pins (some b2) := by
  intro heq
  unfold outerZkTiling2ShrinkerVkPreimage at heq
  dsimp only at heq
  exact hne (List.append_cancel_left heq)

/-! ## Axiom audit -/

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkPreimage_ne_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2ShrinkerVkPreimage_ne_zk

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkPreimage_ne_zk_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2ShrinkerVkPreimage_ne_zk_bound

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkPreimage_bound_ne_unbound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2ShrinkerVkPreimage_bound_ne_unbound

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkPreimage_ne_of_outerBinding_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2ShrinkerVkPreimage_ne_of_outerBinding_ne

/-- info: 'Ix.Cert.ProgramBridge.outerZkTiling2ShrinkerVkPreimage_ne_of_outerBinding_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms outerZkTiling2ShrinkerVkPreimage_ne_of_outerBinding_ne

end Ix.Cert.ProgramBridge
