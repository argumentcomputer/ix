import Ix.Cli.BatchVerifier

/-! # The cache of passed key checks (`key-check-cache`)

`Ix.Cli.BatchVerifier.checkFixed` and `checkOuter` record a passed key check and skip the check
when the record of the current inputs is found (`cachedKeyCheck`). With stub checkers and a cache
root in a temporary directory, this entry checks that:

* after a pass, a check with the same inputs is answered from the cache: it succeeds although
  the checker installed afterwards rejects everything;
* a pass recorded for an outer key in one profile, or in one mode, is not a pass for another
  profile or for the other mode: the rejecting checker runs and the check fails;
* a pass recorded for a batch key with one program source is not a pass for another source,
  neither in the same process (`fixedCheckedRef`) nor from the disk, nor a pass for another claim
  length;
* a cache entry whose contents differ from the record (empty, garbage, the older one-line format,
  truncated) is ignored: the rejecting checker runs and the check fails.

The entry turns the cache on for itself (it is off by default) and needs `IX_NO_KEY_CHECK_CACHE`
unset, since with the cache disabled there is no hit to observe. It also checks that with the
cache off a recorded pass is not taken. -/

namespace Tests.Ix.KeyCheckCache

open Ix.Cli.BatchVerifier

/-- Whether `act` returns without throwing. -/
def passes (act : IO Unit) : IO Bool := try act; pure true catch _ => pure false

def run : IO UInt32 := do
  -- the cache is off by default; this entry turns it on for itself
  cacheEnabledRef.set (some true)
  if ← keyCheckCacheDisabled then
    IO.eprintln "[key-check-cache] IX_NO_KEY_CHECK_CACHE is set; the cache cannot be tested"
    return 1
  let failures ← IO.FS.withTempDir fun root => do
    cacheRootRef.set (some root)
    modeRef.set .lean
    let failures ← IO.mkRef (#[] : Array String)
    let expect (cond : Bool) (msg : String) : IO Unit := unless cond do failures.modify (·.push msg)
    let expectNot (cond : Bool) (msg : String) : IO Unit := expect (!cond) msg
    let key : ByteArray := ⟨#[1, 2, 3]⟩
    let fixed : ByteArray := ⟨#[4, 5, 6]⟩
    let outer (zk : Bool) (profile : String) : IO Bool :=
      passes (checkOuter "outer" zk profile key .empty .empty fixed .empty .empty
        (expectedWideEntry? := some 7))
    installOuterClaimWide fun entry _ _ _ => entry == 7
    installOuter fun _ _ _ _ _ => true
    -- a pass of the transparent `balanced` check is recorded
    installOuterKey fun zk profile _ _ => !zk && profile == "balanced"
    expect (← outer false "balanced") "the accepted outer check failed"
    installOuterKey fun _ _ _ _ => false
    expect (← outer false "balanced") "a repeated outer check is not answered from the cache"
    expectNot (← passes (checkOuter "outer" false "balanced" key .empty .empty fixed .empty .empty))
      "a cache hit bypassed the requirement for an authenticated outer entry"
    expectNot (← passes (checkOuter "outer" false "balanced" key .empty .empty fixed .empty .empty
      (expectedWideEntry? := some 8))) "a cache hit bypassed the outer entry check"
    expectNot (← outer false "fast") "a cached pass for profile balanced satisfied profile fast"
    expectNot (← outer true "balanced") "a cached transparent pass satisfied the hiding mode"
    let entry := (outerRecord false "balanced" key fixed).path (root / "outer-key-checks")
    let rendered := (outerRecord false "balanced" key fixed).render
    for bad in ["", "garbage", s!"{outerKeyCheckVersion}\n", (rendered.dropEnd 1).toString] do
      IO.FS.writeFile entry bad
      expectNot (← outer false "balanced")
        s!"a corrupted outer entry {bad.quote} was taken as a pass"
    -- batch keys: a pass for the program source `good` is recorded
    let good : ByteArray := ⟨#[7]⟩
    let other : ByteArray := ⟨#[8]⟩
    let batch (src : ByteArray) : IO Bool := passes (checkFixed "batch" 18 key (pure src))
    installFixed fun _ _ s => s == good
    expect (← batch good) "the accepted batch check failed"
    installFixed fun _ _ _ => false
    expect (← batch good) "a repeated batch check is not answered in process"
    expectNot (← batch other) "a pass for one program source satisfied another in process"
    fixedCheckedRef.set #[]
    expect (← batch good) "a recorded batch pass is not answered from the disk"
    fixedCheckedRef.set #[]
    expectNot (← batch other) "a pass for one program source satisfied another from the disk"
    expectNot (← passes (checkFixed "batch" 10 key (pure good)))
      "a pass for claim length 18 satisfied claim length 10"
    fixedCheckedRef.set #[]
    expectNot (← passes (checkFixed "batch" 10 key (pure good)))
      "a pass for claim length 18 satisfied claim length 10 from the disk"
    for bad in ["", s!"{fixedCheckVersion}\n"] do
      fixedCheckedRef.set #[]
      IO.FS.writeFile ((fixedRecord 18 key good).path (root / "key-checks")) bad
      expectNot (← batch good) s!"a corrupted batch entry {bad.quote} was taken as a pass"
    -- with the cache off (the default), a recorded pass is not taken: the rejecting check runs
    fixedCheckedRef.set #[]
    installFixed fun _ _ s => s == good
    expect (← batch good) "the accepted batch check failed before the off-cache control"
    installOuterKey fun zk profile _ _ => !zk && profile == "balanced"
    expect (← outer false "balanced") "the accepted outer check failed before the off-cache control"
    fixedCheckedRef.set #[]
    installFixed fun _ _ _ => false
    cacheEnabledRef.set (some false)
    expectNot (← batch good) "a recorded batch pass was taken with the cache off"
    installOuterKey fun _ _ _ _ => false
    expectNot (← outer false "balanced") "a recorded outer pass was taken with the cache off"
    cacheEnabledRef.set none
    modeRef.set .internal
    cacheRootRef.set none
    fixedCheckedRef.set #[]
    failures.get
  for f in failures do IO.eprintln s!"[key-check-cache] {f}"
  IO.println s!"[key-check-cache] {if failures.isEmpty then "ok" else "FAILED"}"
  return if failures.isEmpty then 0 else 1

end Tests.Ix.KeyCheckCache
