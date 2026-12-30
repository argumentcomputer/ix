import Ix.Cert.MultiStark.PinnedVerifier

/-! # Per-key bounds, the checks (`Ix.Cert.MultiStark.KeyBoundsCore`)

Checks on a verifying key that stand in for per-proof runnable checks of the bridge from the
in-circuit verifier to CertiFRI's pinned verifier. `Ix.Cert.MultiStark.KeyBounds` proves what they
imply; this module has only the executable definitions, so that the key check `ix verify` runs
(`FixedTables.programKeyCheck`) can make them without importing the proofs.
-/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.KeyBounds

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark

/-- **The tensor bound of a system**: the widest matrix and nine openings per circuit need at
most `32` tensor challenges, and the tallest supported trace under the blowup fits `2^32`
points. -/
def tensorKeyOk {F D : Type} (sys : System F D) (d : Nat) : Bool :=
  decide (tensorNumChallenges (Admissible.maxWidthBound sys d) +
      tensorNumChallenges (9 * sys.circuits.size) ≤ defaultTensorChallengeCap)
    && decide (sys.maxLogDegree + sys.fri.logBlowup ≤ 32)

/-- **The claim length of a key**: a claim of `len` words is within CertiFRI's claims bound
(`max 3 (maxLookupLen k)` words). -/
def claimLenOk (k : Cryptix.CertiFRI.P3.Wire.Key) (len : Nat) : Bool :=
  decide (len ≤ max 3 (Ix.Cert.MultiStark.Pinned.maxLookupLen k))

/-- **The quotient domain of a system at heights up to `2^h`**: every circuit's quotient domain,
`2^(k + log₂ qd)` points, fits under `2^maxLogDegree` for every log trace height `k ≤ h`. -/
def quotientDomainOk {F D : Type} (sys : System F D) (h : Nat) : Bool :=
  sys.circuits.all fun c => decide (h + Nat.log2 c.quotientDegree ≤ sys.maxLogDegree)

end Ix.Cert.MultiStark.KeyBounds
