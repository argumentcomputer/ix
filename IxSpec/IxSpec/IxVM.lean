import IxCCAiur.IxVM.VerifySemantics

/-!
# The IxVM is sound and consistent

The IxVM is IxCK written as a program that IxCC can compile into a circuit:
`IxCCAiur.IxVM.verify` (tour §7). It is given the eight words of a claim's
BLAKE3 digest and the data backing the claim, and returns `1` to accept.

The theorem: if `verify` accepts a claim that a constant type-checks, there is a
kernel environment that has a model, is consistent, and holds every constant the
claim names with an inhabited type.

Proofs are omitted (`sorry`).
-/

namespace IxCCAiur.IxVM.VerifySemantics

open Ix.Kernel
open IxCCAiur.IxVM
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify

universe w

/-- **An accepted claim is about a consistent environment.** If `verify` returns
`1` on a claim of kind "check" that carries no assumptions, then there are a role
table `rt`, loaded data `st` and a kernel environment `env` such that:

* the role table and every loaded record and blob are the data in `p`, under
  their BLAKE3 addresses;
* `env` has a model in the set theory `V`, and is consistent;
* every constant the claim names is in `env`, came from the loaded records, and
  has an inhabited type in every model. -/
theorem verify_check_seeds_inhabited (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hSC : ClaimBytesSelfContained p.claim) :
    ∃ (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon),
      AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt ∧
      LoadedEnvInv p.index st ∧
      BlobTrieAuthIn p st.blobs ∧
      (p.advice = [] → st.modelKeys = .empty) ∧
      Nonempty (Ix.Kernel.Model V env) ∧
      Ix.Kernel.Consistent env ∧
      SeedAllInhabited V rt p st env
        (parseAddrWords (parseClaimContext (parseClaimHeader p.claim).rest).rest).addr :=
  sorry

end IxCCAiur.IxVM.VerifySemantics
