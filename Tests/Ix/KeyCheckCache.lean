import Ix.Cli.BatchVerifier

/-! # In-process key checks and removal of disk key-check cache (`key-check-cache`, L5)

`Ix.Cli.BatchVerifier.checkFixed` and `checkOuter` run in-process Lean key checks with no
disk cache (`IX_KEY_CHECK_CACHE` removed in L5):

* `modeRef` defaults to `.lean` (strictest verifier everywhere, including self-checks);
* `checkOuter` always invokes the installed outer key checker and never reuses a disk cache;
* `checkOuter` refuses missing or mismatched outer entry metadata;
* `checkFixed` memoizes `(claimLength, key, source)` strictly within the current process
  (`fixedCheckedRef`) and distinguishes claim lengths and program sources; clearing
  `fixedCheckedRef` always reruns the checker (no disk fallback). -/

namespace Tests.Ix.KeyCheckCache

open Ix.Cli.BatchVerifier

/-- Whether `act` returns without throwing. -/
def passes (act : IO Unit) : IO Bool := try act; pure true catch _ => pure false

def run : IO UInt32 := do
  let failures ← IO.mkRef (#[] : Array String)
  let expect (cond : Bool) (msg : String) : IO Unit := unless cond do failures.modify (·.push msg)
  let expectNot (cond : Bool) (msg : String) : IO Unit := expect (!cond) msg
  -- Strictest default: `modeRef` starts as `.lean`
  let savedMode ← modeRef.get
  expect (savedMode == .lean) "BatchVerifier.modeRef did not default to .lean"
  try
    modeRef.set .lean
    fixedCheckedRef.set #[]
    let key : ByteArray := ⟨#[1, 2, 3]⟩
    let fixed : ByteArray := ⟨#[4, 5, 6]⟩
    let outer (zk : Bool) (profile : String) : IO Bool :=
      passes (checkOuter "outer" zk profile key .empty .empty fixed .empty .empty
        (expectedWideEntry? := some 7))
    installOuterClaimWide fun entry _ _ _ => entry == 7
    installOuter fun _ _ _ _ _ => true
    -- Transparent `balanced` check passes when checker accepts
    installOuterKey fun zk profile _ _ => !zk && profile == "balanced"
    expect (← outer false "balanced") "the accepted outer check failed"
    -- No disk cache: replacing checker with rejecting one immediately rejects the next outer check
    installOuterKey fun _ _ _ _ => false
    expectNot (← outer false "balanced")
      "a repeated outer check was unexpectedly answered from a cache instead of running the checker"
    installOuterKey fun zk profile _ _ => !zk && profile == "balanced"
    expectNot (← passes (checkOuter "outer" false "balanced" key .empty .empty fixed .empty .empty))
      "outer check succeeded without an authenticated outer entry"
    expectNot (← passes (checkOuter "outer" false "balanced" key .empty .empty fixed .empty .empty
      (expectedWideEntry? := some 8))) "outer check bypassed the outer entry check"
    expectNot (← outer false "fast") "a pass for profile balanced satisfied profile fast"
    expectNot (← outer true "balanced") "a transparent pass satisfied the hiding mode"
    -- Batch keys: in-process memoization only (`fixedCheckedRef`), no disk fallback
    let good : ByteArray := ⟨#[7]⟩
    let other : ByteArray := ⟨#[8]⟩
    let batch (src : ByteArray) : IO Bool := passes (checkFixed "batch" 18 key (pure src))
    installFixed fun _ _ s => s == good
    expect (← batch good) "the accepted batch check failed"
    installFixed fun _ _ _ => false
    expect (← batch good) "a repeated batch check is not answered in process"
    expectNot (← batch other) "a pass for one program source satisfied another in process"
    expectNot (← passes (checkFixed "batch" 10 key (pure good)))
      "a pass for claim length 18 satisfied claim length 10"
    -- Clearing in-process memoization must rerun the checker (zero disk fallback)
    fixedCheckedRef.set #[]
    expectNot (← batch good)
      "after clearing fixedCheckedRef, batch check was unexpectedly answered from disk"
  finally
    modeRef.set .lean
    fixedCheckedRef.set #[]
  let fails ← failures.get
  for f in fails do IO.eprintln s!"[key-check-cache] {f}"
  IO.println s!"[key-check-cache] {if fails.isEmpty then "ok" else "FAILED"}"
  return if fails.isEmpty then 0 else 1

end Tests.Ix.KeyCheckCache
