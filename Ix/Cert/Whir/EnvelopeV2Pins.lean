/-
  Frozen Option 1A (`DOM_V7_VK_AUTH`) Pinned Inner Verifying Keys (`Ix.Cert.Whir.EnvelopeV2Pins`).

  Split out of `Ix.Cert.Whir.EnvelopeV2` (same `Ix.Cert.Whir` namespace) so key rotations
  only invalidate pin-checking modules and never rebuild pin-free wire framing callers.

  Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`.
-/

module

public import Ix.Cert.Whir.EnvelopeV2

set_option autoImplicit false

@[expose] public section

namespace Ix.Cert.Whir

open Ix.Crypto.Blake2b512

/-! ## Frozen Pinned Option 1A (`DOM_V7_VK_AUTH`) Digests (`tools/formal-aiur.keys`) -/

/-- Frozen Option 1A (`Blake2bDomain.v7VkAuth`, `"ix/v7/vk/auth\0\0\0"`) Pure Protocol `v7`
systems admitted as pinned Option D2 inner VKs (`tools/formal-aiur.keys` and
`whir-d2-interface-spec.md` §3.1). Every pinned digest cryptographically binds
`v7_vk_digest_64`, `stage_1_pinning`, `cap_height`, ALL FRI params, `n_circ`, per-circuit
`(prep_h, prep_idx, num_publics = 20)`, `has_prep`, AND `prep_commit`. -/
inductive PinnedAggrV7Program where
  | aggregationV7
  | aggregationV7A
  | aggregationV7C
  | hop25Tiling2V7A
  | hop25Tiling2V7C
  deriving BEq, DecidableEq, Repr, Inhabited

namespace PinnedAggrV7Program

def programName : PinnedAggrV7Program → String
  | .aggregationV7 => "aggregation-v7"
  | .aggregationV7A => "aggregation-v7-a"
  | .aggregationV7C => "aggregation-v7-c"
  | .hop25Tiling2V7A => "hop25-tiling2-v7-a"
  | .hop25Tiling2V7C => "hop25-tiling2-v7-c"

/-- Key name of the standalone `vk-b2m16 <key> <128-hex>` pin in `tools/formal-aiur.keys`. -/
def formalKeysKeyName : PinnedAggrV7Program → String
  | .aggregationV7 => "aggregation-v7-vk-auth64"
  | .aggregationV7A => "aggregation-v7-a-vk-auth64"
  | .aggregationV7C => "aggregation-v7-c-vk-auth64"
  | .hop25Tiling2V7A => "hop25-tiling2-v7-a-vk64"
  | .hop25Tiling2V7C => "hop25-tiling2-v7-c-vk64"

/-- True iff this pinned inner VK is a `Hop 2.5` narrow-tiling shrinker (`FixedHopV7Full`). -/
def isHop25 : PinnedAggrV7Program → Bool
  | .hop25Tiling2V7A | .hop25Tiling2V7C => true
  | _ => false

/-- Exact 128-char lowercase hex of the Option 1A (`DOM_V7_VK_AUTH`) authenticated VK digest
from `tools/formal-aiur.keys`. -/
def vkDigest64Hex : PinnedAggrV7Program → String
  | .aggregationV7 =>
    "2c7f02f75e2826c3146373c47b39da7326ba06089075e4c447774f96aa2cce9c3fe0ea35790c7d15ade36f04f342054986a61d0aa37ea17f12a350efc3394502"
  | .aggregationV7A =>
    "00a0545cb6ce712d067efbc96e26111c7a811b6ec973f192a2c926ea2031a3b9ed7d8136abbed9c396783beeb373f1336c46570f74f178435885b2f9565ceabd"
  | .aggregationV7C =>
    "40d039f0d30b9ce5eda586e7551edcc78ceb4748cf708857602c2e86d5d34d8891c517162525b0cb9db9a401e0ce8ec0626e98bbef5424d31353de1a90abb88e"
  | .hop25Tiling2V7A =>
    "e29c1245a7537e14dbc3ef8315f61074bf2e48a0183620fb2ef5d889ba41345c90ac13dc318bf501686bb36df2603103658ae6a7acbe8698272eda3192a5fcb6"
  | .hop25Tiling2V7C =>
    "2bee9f707b099b568fb936e500ff9258aadd61bafcb44ea124923308387bc34d3d58da8b9d87d952ae2a5bc50ed6ac9ec70fc564d139fdf41dcfd7d5b7dbe65f"

/-- Frozen Option 1A `Digest64` (8 little-endian `UInt64` words) for each pinned inner VK
(`Blake2bDomain.v7VkAuth`, matching `tools/formal-aiur.keys` bit-for-bit). -/
def vkDigest64 : PinnedAggrV7Program → Digest64
  | .aggregationV7 =>
    ⟨0xc326285ef7027f2c, 0x73da397bc4736314, 0xc4e475900806ba26, 0x9cce2caa964f7747,
     0x157d0c7935eae03f, 0x490542f3046fe3ad, 0x7fa17ea30a1da686, 0x024539c3ef50a312⟩
  | .aggregationV7A =>
    ⟨0x2d71ceb65c54a000, 0x1c11266ec9fb7e06, 0x92f173c96e1b817a, 0xb9a33120ea26c9a2,
     0xc3d9beab36817ded, 0x33f173b3ee3b7896, 0x4378f1740f57466c, 0xbdea5c56f9b28558⟩
  | .aggregationV7C =>
    ⟨0xe59c0bd3f039d040, 0xc7dc1e55e786a5ed, 0x578870cf4847eb8c, 0x884dd3d5862e2c60,
     0xcbb025251617c591, 0xc08ecee001a4b99d, 0xd32454efbb986e62, 0x8eb8ab901ade5313⟩
  | .hop25Tiling2V7A =>
    ⟨0x147e53a745129ce2, 0x7410f61583efc3db, 0xfb203618a0482ebf, 0x5c3441ba89d8f52e,
     0x01f58b31dc13ac90, 0x033160f26db36b68, 0x9886beaca7e68a65, 0xb6fca59231da2e27⟩
  | .hop25Tiling2V7C =>
    ⟨0x569b097b709fee2b, 0x5892ff00e536b98f, 0xa14eb4fcba61ddaa, 0x4dc37b3808339224,
     0x52d9879d8bda583d, 0x9eacd60ec55b2aae, 0xf4fd39d164c50fc7, 0x5fe6dbb7d5d7cf1d⟩

/-- Optional Option 1A `DOM_V7_VK_AUTH` slot for `aggregation-v7-c`. -/
def optionalAggregationV7CVk64? : Option Digest64 := some aggregationV7C.vkDigest64

/-- Optional Option 1A `DOM_V7_VK_AUTH` slot for `hop25-tiling2-v7-c`. -/
def optionalHop25Tiling2V7CVk64? : Option Digest64 := some hop25Tiling2V7C.vkDigest64

def all : List PinnedAggrV7Program :=
  [.aggregationV7, .aggregationV7A, .aggregationV7C, .hop25Tiling2V7A, .hop25Tiling2V7C]

def ofProgramName? : String → Option PinnedAggrV7Program
  | "aggregation-v7" => some .aggregationV7
  | "aggregation-v7-a" => some .aggregationV7A
  | "aggregation-v7-c" => some .aggregationV7C
  | "hop25-tiling2-v7-a" => some .hop25Tiling2V7A
  | "hop25-tiling2-v7-c" => some .hop25Tiling2V7C
  | _ => none

/-- Identify which pinned Option 1A inner program owns `d`, if any. -/
def ofVkDigest64? (d : Digest64) : Option PinnedAggrV7Program :=
  if d = aggregationV7.vkDigest64 then some .aggregationV7
  else if d = aggregationV7A.vkDigest64 then some .aggregationV7A
  else if d = aggregationV7C.vkDigest64 then some .aggregationV7C
  else if d = hop25Tiling2V7A.vkDigest64 then some .hop25Tiling2V7A
  else if d = hop25Tiling2V7C.vkDigest64 then some .hop25Tiling2V7C
  else none

/-- True iff `d` equals one of the 5 frozen Option 1A pinned inner VK digests. -/
def isPinnedVk64 (d : Digest64) : Bool :=
  (ofVkDigest64? d).isSome

/-- Kernel-checked: all 5 active pinned `Digest64` words match their exact `tools/formal-aiur.keys`
hex digests bit-for-bit. -/
theorem vkDigest64_toHex_matches_keys :
    aggregationV7.vkDigest64.toHex = aggregationV7.vkDigest64Hex ∧
    aggregationV7A.vkDigest64.toHex = aggregationV7A.vkDigest64Hex ∧
    aggregationV7C.vkDigest64.toHex = aggregationV7C.vkDigest64Hex ∧
    hop25Tiling2V7A.vkDigest64.toHex = hop25Tiling2V7A.vkDigest64Hex ∧
    hop25Tiling2V7C.vkDigest64.toHex = hop25Tiling2V7C.vkDigest64Hex := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Kernel-checked: all 5 active frozen Option 1A pinned digests are pairwise distinct. -/
theorem vkDigest64_pairwise_distinct :
    aggregationV7.vkDigest64 ≠ aggregationV7A.vkDigest64 ∧
    aggregationV7.vkDigest64 ≠ aggregationV7C.vkDigest64 ∧
    aggregationV7.vkDigest64 ≠ hop25Tiling2V7A.vkDigest64 ∧
    aggregationV7.vkDigest64 ≠ hop25Tiling2V7C.vkDigest64 ∧
    aggregationV7A.vkDigest64 ≠ aggregationV7C.vkDigest64 ∧
    aggregationV7A.vkDigest64 ≠ hop25Tiling2V7A.vkDigest64 ∧
    aggregationV7A.vkDigest64 ≠ hop25Tiling2V7C.vkDigest64 ∧
    aggregationV7C.vkDigest64 ≠ hop25Tiling2V7A.vkDigest64 ∧
    aggregationV7C.vkDigest64 ≠ hop25Tiling2V7C.vkDigest64 ∧
    hop25Tiling2V7A.vkDigest64 ≠ hop25Tiling2V7C.vkDigest64 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
         by decide, by decide, by decide, by decide, by decide⟩

theorem isPinnedVk64_iff (d : Digest64) :
    isPinnedVk64 d = true ↔
      d = aggregationV7.vkDigest64 ∨
      d = aggregationV7A.vkDigest64 ∨
      d = aggregationV7C.vkDigest64 ∨
      d = hop25Tiling2V7A.vkDigest64 ∨
      d = hop25Tiling2V7C.vkDigest64 := by
  unfold isPinnedVk64 ofVkDigest64?
  by_cases h1 : d = aggregationV7.vkDigest64
  · simp [h1]
  · by_cases h2 : d = aggregationV7A.vkDigest64
    · simp only [h1, ↓reduceIte]; simp [h2]
    · by_cases h3 : d = aggregationV7C.vkDigest64
      · simp only [h1, h2, ↓reduceIte]; simp [h3]
      · by_cases h4 : d = hop25Tiling2V7A.vkDigest64
        · simp only [h1, h2, h3, ↓reduceIte]; simp [h4]
        · by_cases h5 : d = hop25Tiling2V7C.vkDigest64
          · simp only [h1, h2, h3, h4, ↓reduceIte]; simp [h5]
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; simp

theorem ofVkDigest64_sound {d : Digest64} {prog : PinnedAggrV7Program}
    (h : ofVkDigest64? d = some prog) : d = prog.vkDigest64 := by
  unfold ofVkDigest64? at h
  by_cases h1 : d = aggregationV7.vkDigest64
  · simp only [h1, ↓reduceIte] at h; cases h; exact h1
  · by_cases h2 : d = aggregationV7A.vkDigest64
    · simp only [h1, ↓reduceIte] at h; simp only [h2, ↓reduceIte] at h; cases h; exact h2
    · by_cases h3 : d = aggregationV7C.vkDigest64
      · simp only [h1, h2, ↓reduceIte] at h; simp only [h3, ↓reduceIte] at h; cases h; exact h3
      · by_cases h4 : d = hop25Tiling2V7A.vkDigest64
        · simp only [h1, h2, h3, ↓reduceIte] at h; simp only [h4, ↓reduceIte] at h; cases h; exact h4
        · by_cases h5 : d = hop25Tiling2V7C.vkDigest64
          · simp only [h1, h2, h3, h4, ↓reduceIte] at h; simp only [h5, ↓reduceIte] at h; cases h; exact h5
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte] at h; cases h

end PinnedAggrV7Program

/-- Convenience alias: true iff `d` matches one of the 5 frozen Option 1A pinned inner VK digests
(`aggregation-v7{,-a,-c}-vk-auth64` and `hop25-tiling2-v7-{a,c}-vk64`). -/
def isPinnedAggrV7Vk64 (d : Digest64) : Bool :=
  PinnedAggrV7Program.isPinnedVk64 d

/-! ## Axiom Audit Fences -/

/-- info: 'Ix.Cert.Whir.PinnedAggrV7Program.vkDigest64_toHex_matches_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.PinnedAggrV7Program.vkDigest64_toHex_matches_keys

end Ix.Cert.Whir
