module
public import Ix.Cli.FormalAggregate

/-! Compression inputs for formal aggregate roots. The compression pipeline
verifies a multi-stark batch under a trusted backend key: the formal
aggregation artifact's, checked under formal Aiur's batch policy. A root is
first wrapped once more by the artifact's `ix_aggr` program and proved as one
all-active trace shard in a fixed layout, so the compression verifier
depends on the artifact and the layout only. -/
public section
namespace Ix.Cli.FormalCompress
open Lean FormalAiur FormalAggregate

private def magic : ByteArray := "IXAGGR2\x00".toUTF8

/-- Whether `proof` (an `Ixon.Proof` payload) is a formal aggregate root. -/
def isFormalRoot (proof : ByteArray) : Bool :=
  proof.extract 0 magic.size == magic

/-- Resolve and describe the active compact 8-ary normalized-root FRI profile
from `IX_COMPACT_ROOT_LB` (`2`, `3`, or `4`; default `2`: `lb=2, q=108,
qpow=28, mla=3`). Fails fast on unknown values. -/
def compactRootProfileDesc : IO String := do
  match ← IO.getEnv "IX_COMPACT_ROOT_LB" with
  | none => return "lb=2, q=108, qpow=28, mla=3"
  | some raw =>
    match raw.trimAscii.toString.toLower with
    | "" | "2" | "lb2" => return "lb=2, q=108, qpow=28, mla=3"
    | "3" | "lb3" => return "lb=3, q=70, qpow=28, mla=3"
    | "4" | "lb4" => return "lb=4, q=58, qpow=28, mla=3"
    | other =>
      throw <| IO.userError s!"invalid IX_COMPACT_ROOT_LB={other}: expected 2, 3, or 4"

/-- Wrap the root `wrapper` once more and prove the wrap as one trace shard
with the heights of `layout` (`.ixl` bytes), on the device and within the RAM budget `p`
selects, without loading or preparing `IxVM`. The prover verifies the root first
and the normalized proof after; returns the raw normalized proof. -/
def normalize (p : Cli.Parsed) (ctx : VerifyContext) (wrapper : Ixon.Proof) (layout : ByteArray) :
    IO ByteArray := do
  let options ← hostOptions p
  FormalProver.normalizeRootAllowed ctx.aggrSystem ctx.allowed
    { device := options.device, options := options.job } layout
    (Ix.Claim.ser wrapper.claim) wrapper.proof

/-- Like `normalize`, proving the single-shard wrap under the active compact
8-ary FRI profile (`IX_COMPACT_ROOT_LB`, default `lb=2, q=108, qpow=28, mla=3,
lfp=min(8, min_log - 1)`), returning `(compactRootVk, rawNormalizedProof)`. -/
def normalizeCompact (p : Cli.Parsed) (ctx : VerifyContext) (wrapper : Ixon.Proof) (layout : ByteArray) :
    IO (ByteArray × ByteArray) := do
  let options ← hostOptions p
  FormalProver.normalizeRootCompactAllowed ctx.aggrSystem ctx.allowed
    { device := options.device, options := options.job } layout
    (Ix.Claim.ser wrapper.claim) wrapper.proof

end Ix.Cli.FormalCompress
end
