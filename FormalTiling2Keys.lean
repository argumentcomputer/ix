module

/-! The committed outer-VK and metadata manifest of the pinned multi-hop
`lean-tiling2-v1` Endpoint 1 STARK shrinker (`tools/ep1-tiling2/manifest.json`),
embedded at compile time so `ix verify` checks bundled outer-VK and metadata
digests in Lean without trusting disk files. -/

public section
namespace Ix.FormalTiling2Keys

/-- The text of `tools/ep1-tiling2/manifest.json`. -/
def text : String := include_str "tools/ep1-tiling2/manifest.json"

end Ix.FormalTiling2Keys
