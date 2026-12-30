import Ix.Cert.MultiStark.BatchLogDeg23

/-! # Lookup arities in the pinned-profile audit

This module shares the executable test between the native diagnostic
and the raw integer balance proof in `GuardedArity`. -/

namespace Ix.Cert.Security

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark

/-- Key-only check. For example, a cutoff of 79 and width 140 admits
lookup arities 3 through 79 and 140, including dynamic channel tags. -/
def lookupWidthsOk (sys : System Goldilocks Digest) (cut width : ℕ) : Bool :=
  sys.circuits.all fun c => c.graph.lookups.all fun l =>
    decide (l.args.size ≤ cut ∨ l.args.size = width)

end Ix.Cert.Security
