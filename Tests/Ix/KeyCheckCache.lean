import Ix.Cli.BatchVerifier

/-! # Disabled on-disk key-check cache and record separation (`key-check-cache`)

On-disk caching of key checks (`Ix.Cli.BatchVerifier.checkFixed`, `checkOuter`, and
`cachedKeyCheck`) is unconditionally disabled. With stub checkers and a temporary cache root,
this entry checks that:

* `keyCheckCacheDisabled` stays `true` by default, under `cacheEnabledRef.set (some false)`,
  under `cacheEnabledRef.set (some true)`, and in a child `IxTests key-check-cache` run with
  `IX_KEY_CHECK_CACHE=1` (which also emits the disabled warning to stderr);
* passing `checkOuter` (live-fixed and pinned-VK) and `checkFixed` calls write nothing to disk,
  and planted matching or corrupted disk entries never skip a rejecting checker (nor bypass
  authenticated outer entry checks);
* `outerRecord` produces distinct records, rendered entries, and paths for live-fixed versus
  pinned-VK checks (including `fixed = .empty` with `pinnedVk := false` vs `true`), as well as
  across modes and profiles, with `pinnedVk` defaulting to `fixed.isEmpty`;
* within the same process, `checkFixed` deduplicates matching `(claimLength, key, source)` triples
  via `fixedCheckedRef` without conflating distinct sources or claim lengths, and re-runs the
  checker once `fixedCheckedRef` is cleared. -/

namespace Tests.Ix.KeyCheckCache

open Ix.Cli.BatchVerifier

/-- Whether `act` returns without throwing. -/
def passes (act : IO Unit) : IO Bool := try act; pure true catch _ => pure false

private def plantRecord (dir : System.FilePath) (r : KeyCheckRecord) : IO System.FilePath := do
  let entry := r.path dir
  IO.FS.createDirAll (entry.parent.getD dir)
  IO.FS.writeFile entry r.render
  return entry

def run : IO UInt32 := do
  let prevOuter ← outerCheckerRef.get
  let prevOuterClaimWide ← outerClaimWideCheckerRef.get
  let prevOuterKey ← outerKeyCheckerRef.get
  let prevOuterPinned ← outerPinnedKeyCheckerRef.get
  let prevFixed ← fixedCheckerRef.get
  let failures ← IO.FS.withTempDir fun root => do
    try
      let failures ← IO.mkRef (#[] : Array String)
      let expect (cond : Bool) (msg : String) : IO Unit := unless cond do failures.modify (·.push msg)
      let expectNot (cond : Bool) (msg : String) : IO Unit := expect (!cond) msg

      cacheEnabledRef.set none
      expect (← keyCheckCacheDisabled) "keyCheckCacheDisabled must be true by default"
      cacheEnabledRef.set (some false)
      expect (← keyCheckCacheDisabled)
        "keyCheckCacheDisabled must be true under cacheEnabledRef.set (some false)"
      cacheEnabledRef.set (some true)
      expect (← keyCheckCacheDisabled)
        "keyCheckCacheDisabled must stay true under cacheEnabledRef.set (some true)"

      cacheRootRef.set (some root)
      modeRef.set .lean
      fixedCheckedRef.set #[]
      outerPinnedKeyCheckerRef.set none

      let key : ByteArray := ⟨#[1, 2, 3]⟩
      let fixed : ByteArray := ⟨#[4, 5, 6]⟩
      let outerWith (zk : Bool) (profile : String) (f : ByteArray) : IO Bool :=
        passes (checkOuter "outer" zk profile key .empty .empty f .empty .empty
          (expectedWideEntry? := some 7))
      installOuterClaimWide fun entry _ _ _ => entry == 7
      installOuter fun _ _ _ _ _ => true

      -- Live-fixed outer key check: passes with accepting checker, writes nothing to disk,
      -- and still runs/rejects with a rejecting checker even when a valid disk entry is planted.
      installOuterKey fun zk profile _ _ => !zk && profile == "balanced"
      expect (← outerWith false "balanced" fixed) "the accepted outer check failed"
      let outerDir := root / "outer-key-checks"
      let outerRec := outerRecord false "balanced" key fixed (pinnedVk := false)
      expectNot (← (outerRec.path outerDir).pathExists)
        "checkOuter wrote a disk cache file while disk caching is disabled"
      let _ ← plantRecord outerDir outerRec
      installOuterKey fun _ _ _ _ => false
      expectNot (← outerWith false "balanced" fixed)
        "a planted outer disk cache entry skipped the rejecting checker"

      -- Direct `cachedKeyCheck` ignores planted disk entries and always executes `run`.
      let directDir := root / "direct-key-checks"
      let directRec := outerRecord true "compact" key fixed (pinnedVk := false)
      let _ ← plantRecord directDir directRec
      expectNot (← cachedKeyCheck directDir directRec (pure false))
        "cachedKeyCheck skipped a rejecting checker via a planted disk entry"
      expect (← cachedKeyCheck directDir directRec (pure true))
        "cachedKeyCheck failed to return true when the checker accepted"

      -- Authenticated outer entry checks are never bypassed.
      installOuterKey fun _ _ _ _ => true
      expectNot (← passes (checkOuter "outer" false "balanced" key .empty .empty fixed .empty .empty))
        "checkOuter bypassed the requirement for an authenticated outer entry"
      expectNot (← passes (checkOuter "outer" false "balanced" key .empty .empty fixed .empty .empty
        (expectedWideEntry? := some 8))) "checkOuter bypassed the outer entry check"

      -- Pinned-VK outer key check (`fixed = .empty`): writes nothing to disk and ignores planted entries.
      installOuterPinnedKey fun zk profile _ => !zk && profile == "balanced"
      expect (← outerWith false "balanced" .empty) "the accepted pinned-VK outer check failed"
      let pinnedRec := outerRecord false "balanced" key .empty (pinnedVk := true)
      expectNot (← (pinnedRec.path outerDir).pathExists)
        "checkOuter (pinned-VK) wrote a disk cache file while disk caching is disabled"
      let _ ← plantRecord outerDir pinnedRec
      installOuterPinnedKey fun _ _ _ => false
      expectNot (← outerWith false "balanced" .empty)
        "a planted pinned-VK disk cache entry skipped the rejecting checker"

      -- `fixed = .empty` without a pinned-VK checker falls back to the live-fixed checker
      -- and still ignores any planted disk entry.
      outerPinnedKeyCheckerRef.set none
      let emptyFixedRec := outerRecord false "balanced" key .empty (pinnedVk := false)
      let _ ← plantRecord outerDir emptyFixedRec
      installOuterKey fun _ _ _ _ => false
      expectNot (← outerWith false "balanced" .empty)
        "a planted empty-fixed disk cache entry skipped the rejecting checker"

      -- `outerRecord` separates live-fixed vs pinned-VK records, including when `fixed = .empty`.
      let recFixed := outerRecord false "balanced" key fixed (pinnedVk := false)
      let recPinned := outerRecord false "balanced" key fixed (pinnedVk := true)
      let recNonEmptyDefault := outerRecord false "balanced" key fixed
      let recEmptyFixed := outerRecord false "balanced" key .empty (pinnedVk := false)
      let recEmptyPinned := outerRecord false "balanced" key .empty (pinnedVk := true)
      let recEmptyDefault := outerRecord false "balanced" key .empty
      expect (outerKeyCheckVersion != outerPinnedKeyCheckVersion)
        "outerKeyCheckVersion and outerPinnedKeyCheckVersion must differ"
      expect (recFixed.check == outerKeyCheckVersion)
        "fixed outerRecord used unexpected check version"
      expect (recPinned.check == outerPinnedKeyCheckVersion)
        "pinned-VK outerRecord used unexpected check version"
      expect (recFixed != recPinned)
        "outerRecord did not distinguish fixed from pinned-VK"
      expect (recFixed.render != recPinned.render)
        "outerRecord.render did not distinguish fixed from pinned-VK"
      expect (recFixed.path root != recPinned.path root)
        "outerRecord.path did not distinguish fixed from pinned-VK"
      expect (recEmptyFixed != recEmptyPinned)
        "outerRecord collided for empty fixed with pinnedVk := false vs true"
      expect (recEmptyFixed.render != recEmptyPinned.render)
        "outerRecord.render collided for empty fixed with pinnedVk := false vs true"
      expect (recEmptyFixed.path root != recEmptyPinned.path root)
        "outerRecord.path collided for empty fixed with pinnedVk := false vs true"
      expect (recEmptyDefault == recEmptyPinned)
        "outerRecord default pinnedVk for empty fixed must be true"
      expect (recNonEmptyDefault == recFixed)
        "outerRecord default pinnedVk for non-empty fixed must be false"
      expect (recEmptyFixed != outerRecord true "balanced" key .empty (pinnedVk := false))
        "outerRecord collided across transparent and zk modes"
      expect (recEmptyPinned != outerRecord false "fast" key .empty (pinnedVk := true))
        "outerRecord collided across profiles"

      -- Batch keys: deduplicated in process only; never written to or answered from disk.
      let good : ByteArray := ⟨#[7]⟩
      let other : ByteArray := ⟨#[8]⟩
      let batch (src : ByteArray) : IO Bool := passes (checkFixed "batch" 18 key (pure src))
      installFixed fun _ _ s => s == good
      expect (← batch good) "the accepted batch check failed"
      let batchDir := root / "key-checks"
      let batchRec := fixedRecord 18 key good
      expectNot (← (batchRec.path batchDir).pathExists)
        "checkFixed wrote a disk cache file while disk caching is disabled"
      installFixed fun _ _ _ => false
      expect (← batch good) "a repeated batch check is not answered in process"
      expectNot (← batch other) "a pass for one program source satisfied another in process"
      expectNot (← passes (checkFixed "batch" 10 key (pure good)))
        "a pass for claim length 18 satisfied claim length 10"
      let batchEntry ← plantRecord batchDir batchRec
      fixedCheckedRef.set #[]
      expectNot (← batch good)
        "a planted batch disk cache entry skipped the rejecting checker"
      for bad in ["", s!"{fixedCheckVersion}\n"] do
        fixedCheckedRef.set #[]
        IO.FS.writeFile batchEntry bad
        expectNot (← batch good) s!"a corrupted batch entry {bad.quote} was taken as a pass"

      -- Also exercise `IX_KEY_CHECK_CACHE=1` in a child `IxTests` invocation (with
      -- `IX_NO_KEY_CHECK_CACHE` unset) when not already running under it.
      if (← IO.getEnv "IX_KEY_CHECK_CACHE") != some "1" then
        let app ← IO.appPath
        if (app.fileName.getD "").contains "IxTests" then
          let child ← IO.Process.output {
            cmd := app.toString
            args := #["key-check-cache"]
            env := #[("IX_KEY_CHECK_CACHE", some "1"), ("IX_NO_KEY_CHECK_CACHE", none)]
          }
          expect (child.exitCode == 0)
            s!"key-check-cache failed under IX_KEY_CHECK_CACHE=1 (exit {child.exitCode}): {child.stderr}"
          expect (child.stderr.contains "warning: IX_KEY_CHECK_CACHE is disabled")
            s!"IX_KEY_CHECK_CACHE=1 did not warn that disk caching is disabled: {child.stderr}"

      failures.get
    finally
      cacheEnabledRef.set none
      modeRef.set .lean
      cacheRootRef.set none
      fixedCheckedRef.set #[]
      outerCheckerRef.set prevOuter
      outerClaimWideCheckerRef.set prevOuterClaimWide
      outerKeyCheckerRef.set prevOuterKey
      outerPinnedKeyCheckerRef.set prevOuterPinned
      fixedCheckerRef.set prevFixed
  for f in failures do IO.eprintln s!"[key-check-cache] {f}"
  IO.println s!"[key-check-cache] {if failures.isEmpty then "ok" else "FAILED"}"
  return if failures.isEmpty then 0 else 1

end Tests.Ix.KeyCheckCache
