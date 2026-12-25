import IxCCAiur.Compression.Refine.EndToEnd.LadderSpecE2E
import CryptixProofs.CertiFRI.P3.KeyCanonical
import CryptixProofs.CertiFRI.P3.ZkKeyCanonical
import CryptixProofs.CertiFRI.P3.FixedKeygenEq
import CryptixProofs.CertiFRI.P3.KeygenZkEq

/-!
# The pinned key bytes of a ladder hop and the key of its specification

In the ladder conclusions (`LadderSpecE2E.lean`) the key of hop `i` is generated inside the
experiment: `(hops i).spec.setupO` computes the Merkle root of the hop's fixed traces by queries to
the experiment's oracle, and the adversary and the acceptance predicate see the bytes
`(hops i).spec.vkBytesO d` for that root `d`. The pinned key of the hop is a fixed byte string,
`(hops i).vkBytes`, whose root was computed with BLAKE3.

`PinnedKeyIsModelKey h` states how the two are related: the key generation of `h.spec`, run with
keyed BLAKE3 (`Encoding.keyedDigest`) as its oracle, returns a root at which `h.spec.vkBytesO` is
exactly `h.vkBytes`.

* It holds of a wide pinned hop and of each of the six narrow constructors
  (`pinnedKeyIsModelKey_wide`, `pinnedKeyIsModelKey_narrow`) from fields of the hop alone:
  `decodeKey vkBytes = some key`, and the fixed-root fact (inside `keyChecksPinnedImported` for a
  pinned hop, the field `hRoot` for a terminal hop). The other ingredient, that the key encodes to
  the bytes it was decoded from, is a theorem of CertiFRI (`encodeKey_of_decodeKey`,
  `encodeZkKey_of_decodeZkKey`), not a check.
* For a `LadderHop.stated h` it is a property of the hop's own `spec` and `vkBytes`, which
  `WideStatedHop` does not relate; whoever builds the stated hop proves it
  (`pinnedKey_run_keyedDigest` is the argument for a pinned key).
* `pinnedKeyIsModelKey_firstLadder` gives it for every hop of a ladder with a first hop that has it.

## What this does and does not say about "the pinned key"

The bounds are probabilities over a uniformly random oracle, and under a random oracle the
generated root is not the pinned one. What is proved here is that the experiment's key generation,
at the oracle keyed BLAKE3, produces the pinned bytes. So the conclusions speak of the pinned keys
exactly when the experiment's oracle is read as keyed BLAKE3: the random-oracle reading of BLAKE3
for the key generation, the same reading that every other query of the experiment already needs.
No other assumption about the key enters. This file does not restate the relation per outcome of
the joint experiment (for an oracle agreeing with the final log, the generated root is the root
under that oracle); CertiFRI has that form for the one-hop experiment
(`ByteLinkPinnedFixed.root_of_keyedExperiment`).
-/

set_option autoImplicit false

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Cryptix.CertiFRI.P3.VerifyBytesZkKeyed Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed Cryptix.CertiFRI.P3.CompactZkTransfer
open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch compactSingleOf)
open Cryptix.CertiFRI.P3.ByteFaithful (ZkSingleAttempt)
open Cryptix.CertiFRI.P3.Encoding (keyedDigest)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.ProgramBridge
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.CompressWrapMultiHopE2E
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E
open Refine.EndToEnd.WideFirstHopMultiHopE2E
open Refine.EndToEnd.LadderSpecE2E

namespace Refine.EndToEnd.LadderPinnedKeyE2E

/-- **The pinned key bytes of a hop are the key of its specification at keyed BLAKE3**: the key
generation `h.spec.setupO`, run with keyed BLAKE3 as the oracle, returns a root `d` with
`h.spec.vkBytesO d = h.vkBytes`. -/
def PinnedKeyIsModelKey (h : LadderHop) : Prop :=
  h.spec.vkBytesO (h.spec.setupO.run keyedDigest) = h.vkBytes

/-- **A key with its fixed root, at keyed BLAKE3**: if `vkBytes` decodes to `key` and the
commitment of `key` is the fixed root of `(sys, T)`, then the key generation of `(sys, T)` against
keyed BLAKE3, written into `key` and encoded, is `vkBytes`. -/
theorem key_run_keyedDigest {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some key)
    (hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    encodeKey (keyWith key ((keygenRoot sys T).run keyedDigest)) = vkBytes := by
  rw [Cryptix.CertiFRI.P3.FixedKeygenEq.run_keygenRoot,
    Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.keyWith_eq_self hRoot]
  exact Cryptix.CertiFRI.P3.Wire.encodeKey_of_decodeKey hdec

/-- **A pinned key that passes the imported key checks, at keyed BLAKE3**: the key checks
recompute the fixed root from `T`, so `key_run_keyedDigest` applies. -/
theorem pinnedKey_run_keyedDigest {P : Profile} {pre : Preset} {balance plain : Bool}
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some key) (hsys : key.toPinnedSystem = some sys)
    (hkc : P.keyChecksPinnedImported pre vkBytes T balance plain = true) :
    encodeKey (keyWith key ((keygenRoot sys T).run keyedDigest)) = vkBytes := by
  obtain ⟨k', sys', hdec', hsys', -, -, -, hroot, -⟩ :=
    Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedImported_spec hkc
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  exact key_run_keyedDigest hdec hroot

/-- **A hiding key with its fixed root, at keyed BLAKE3.** -/
theorem zkKey_run_keyedDigest {vkBytes : ByteArray} {key : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeZkKey vkBytes = some key)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    encodeZkKey (KeygenZk.zkKeyWith key ((keygenRootZk sys T).run keyedDigest)) = vkBytes := by
  have hrun : (keygenRootZk sys T).run keyedDigest = KeygenZk.fixedRootZk sys T :=
    Cryptix.CertiFRI.P3.KeygenZkEq.run_keygenRootZk sys T
  rw [hrun, Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.zkKeyWith_eq_self hRoot]
  exact Cryptix.CertiFRI.P3.Wire.encodeZkKey_of_decodeZkKey hdec

/-- The pinned key of a wide pinned hop is the key of its specification at keyed BLAKE3. -/
theorem pinnedKeyIsModelKey_wide (h : CompressWrapWidePinnedHop) :
    PinnedKeyIsModelKey (.wide h) :=
  pinnedKey_run_keyedDigest h.hdec h.hsys h.hkc

/-- The pinned key of a narrow hop (any of the six constructors) is the key of its specification
at keyed BLAKE3. -/
theorem pinnedKeyIsModelKey_narrow :
    (h : CompressWrapNarrowHop) → PinnedKeyIsModelKey (.narrow h)
  | .singleTransparent h => key_run_keyedDigest h.hdec h.hRoot
  | .mixedStrictTransparent h => key_run_keyedDigest h.hdec h.hRoot
  | .singleZkPinnedVk h => zkKey_run_keyedDigest h.hdec h.hRoot
  | .mixedStrictZkPinnedVk h => zkKey_run_keyedDigest h.hdec h.hRoot
  | .singlePinnedMultiArity h => pinnedKey_run_keyedDigest h.hdec h.hsys h.hkc
  | .mixedStrictPinnedMultiArity h => pinnedKey_run_keyedDigest h.hdec h.hsys h.hkc

/-- For a stated hop the property is about the hop's own fields. -/
theorem pinnedKeyIsModelKey_stated_iff (h : WideStatedHop) :
    PinnedKeyIsModelKey (.stated h) ↔
      h.spec.vkBytesO (h.spec.setupO.run keyedDigest) = h.vkBytes :=
  Iff.rfl

/-- **Every hop of a ladder with a first hop and `m + 1` shipped hops**: if the first hop's pinned
key is the key of its specification at keyed BLAKE3, so is every hop's. -/
theorem pinnedKeyIsModelKey_firstLadder {m : ℕ} (h0 : LadderHop)
    (tail : Fin (m + 1) → ShippedMultiHop) (hk0 : PinnedKeyIsModelKey h0) :
    ∀ i : Fin (m + 1 + 1), PinnedKeyIsModelKey (firstLadder h0 tail i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [firstLadder_zero]
    exact hk0
  · rw [firstLadder_succ]
    exact pinnedKeyIsModelKey_narrow _

/-- **The four-hop shape** (first hop, tiling2, tiling2, outer): each hop's pinned key bytes are
what its specification's key generation gives at keyed BLAKE3, provided the first hop's are. -/
theorem pinnedKeyIsModelKey_fourHop (h1 : LadderHop) (hk1 : PinnedKeyIsModelKey h1)
    (h2 h3 : ShippedPinnedHop) (h4 : ShippedNarrowHop) :
    ∀ i : Fin 4, PinnedKeyIsModelKey
      (firstLadder (m := 2) h1
        ![.pinnedIntermediate h2, .pinnedIntermediate h3, .terminalUnpinned h4] i) :=
  pinnedKeyIsModelKey_firstLadder (m := 2) h1 _ hk1

/-! ## Axiom fences -/

/-- info: 'Refine.EndToEnd.LadderPinnedKeyE2E.pinnedKeyIsModelKey_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedKeyIsModelKey_wide

/-- info: 'Refine.EndToEnd.LadderPinnedKeyE2E.pinnedKeyIsModelKey_narrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedKeyIsModelKey_narrow

/-- info: 'Refine.EndToEnd.LadderPinnedKeyE2E.pinnedKeyIsModelKey_fourHop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedKeyIsModelKey_fourHop

end Refine.EndToEnd.LadderPinnedKeyE2E
