module
public import Ix.MultiStark.Wire

public section
namespace Aggr

/-- Commitment and FRI parameters for aggregation proofs. -/
structure RecursionParameters where
  commitment : Aiur.CommitmentParameters
  fri : Aiur.FriParameters

/-- Compatibility default for aggregate recursion proofs. -/
def defaultRecursionParameters : RecursionParameters := {
  commitment := Aiur.defaultCommitmentParameters
  fri := Aiur.defaultFriParameters
}

/-- Stable 40-byte serialization used as the `fri_params_ser` component of the
aggregate cache key: five `u64` little-endian fields in verifying-key
order. -/
def RecursionParameters.cacheFriBytes (parameters : RecursionParameters) : ByteArray :=
  let fri := parameters.fri
  ⟨MultiStark.u64le fri.logFinalPolyLen ++ MultiStark.u64le fri.maxLogArity ++
    MultiStark.u64le fri.numQueries ++ MultiStark.u64le fri.commitProofOfWorkBits ++
    MultiStark.u64le fri.queryProofOfWorkBits⟩

def defaultStructuralAbove : Nat := 0

def aggregateGiB : Nat := 1024 * 1024 * 1024

/-- Linux `MemTotal` parser kept separate so the 92% default has a pure seam. -/
def aggregateMemTotalBytes (contents : String) : Option Nat :=
  (contents.splitOn "\n").findSome? fun line =>
    if line.startsWith "MemTotal:" then
      ((line.splitOn " ").filter (· != "") |>.drop 1).head?.bind fun kib =>
        kib.toNat?.map (· * 1024)
    else none

/-- Extract the unified cgroup v2 relative path from `/proc/self/cgroup`. -/
def aggregateCgroupV2Rel (contents : String) : Option String :=
  (contents.splitOn "\n").findSome? fun line =>
    match line.trimAscii.toString.splitOn ":" with
    | "0" :: "" :: rest => some (":".intercalate rest)
    | _ => none

/-- Extract the cgroup v1 `memory` controller relative path from `/proc/self/cgroup`. -/
def aggregateCgroupV1MemRel (contents : String) : Option String :=
  (contents.splitOn "\n").findSome? fun line =>
    match line.trimAscii.toString.splitOn ":" with
    | _ :: controllers :: rest =>
      if (controllers.splitOn ",").contains "memory" then
        some (":".intercalate rest)
      else none
    | _ => none

/-- Parse a static cgroup memory limit file (`memory.max` or `memory.limit_in_bytes`). -/
def aggregateCgroupLimitBytes (contents : String) : Option Nat :=
  let trimmed := contents.trimAscii.toString
  if trimmed.isEmpty || trimmed == "max" then none
  else match trimmed.toNat? with
    | some n => if n > 0 then some n else none
    | none => none

private def cgroupRelComponents (rel : String) : List String :=
  (rel.splitOn "/").filter fun seg => !seg.isEmpty && seg != "." && seg != ".."

private def walkCgroupLimit (root : System.FilePath) (rel : String) (filename : String) :
    IO (Option Nat) := do
  let parts := cgroupRelComponents rel
  let mut dirs : List System.FilePath := [root]
  let mut cur := root
  for seg in parts do
    cur := cur / seg
    dirs := cur :: dirs
  let mut best : Option Nat := none
  for dir in dirs do
    let text ← try IO.FS.readFile (dir / filename) catch _ => pure ""
    if let some limit := aggregateCgroupLimitBytes text then
      best := some (match best with | some b => Nat.min b limit | none => limit)
  return best

/-- Static cgroup memory ceiling (`memory.max` for cgroup v2,
`memory.limit_in_bytes` for cgroup v1), in bytes, if bounded. -/
def aggregateCgroupMemoryLimitBytes : IO (Option Nat) := do
  let cgroup ← try IO.FS.readFile "/proc/self/cgroup" catch _ => pure ""
  if let some v2Rel := aggregateCgroupV2Rel cgroup then
    if let some limit ← walkCgroupLimit (System.FilePath.mk "/sys/fs/cgroup") v2Rel "memory.max" then
      return some limit
  let v1Rel := (aggregateCgroupV1MemRel cgroup).getD ""
  walkCgroupLimit (System.FilePath.mk "/sys/fs/cgroup/memory") v1Rel "memory.limit_in_bytes"

def defaultAggregateRamBudgetBytes : IO Nat := do
  let contents ← try IO.FS.readFile "/proc/meminfo" catch _ => pure ""
  let cgroupLimit? ← aggregateCgroupMemoryLimitBytes
  return match aggregateMemTotalBytes contents, cgroupLimit? with
    | some total, some limit => Nat.min total limit / 100 * 92
    | some total, none => total / 100 * 92
    | none, some limit => limit / 100 * 92
    | none, none => 16 * aggregateGiB

end Aggr
end
