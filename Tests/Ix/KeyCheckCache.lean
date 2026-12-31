import Ix.Cli.BatchVerifier

/-! # In-process key checks and removal of disk key-check cache (`key-check-cache`, L5)

`Ix.Cli.BatchVerifier.checkFixed` and `checkOuter` run in-process Lean key checks with no
disk cache (`IX_KEY_CHECK_CACHE` removed in L5) and no global mutable `IO.Ref` state:

* default `Config` sets `mode := .lean` (strictest verifier everywhere, including self-checks);
* `checkOuter` always invokes the supplied outer key checker and never reuses a disk cache;
* `checkOuter` refuses missing or mismatched outer entry metadata;
* `checkFixed` memoizes `(claimLength, key, source)` strictly within an explicit caller-local
  `IO.Ref` (`memo`) and distinguishes claim lengths and program sources; clearing `memo` always
  reruns the checker (no disk fallback). -/

namespace Tests.Ix.KeyCheckCache

open Ix.Cli.BatchVerifier

/-- Whether `act` returns without throwing. -/
def passes (act : IO Unit) : IO Bool := try act; pure true catch _ => pure false

def run : IO UInt32 := do
  let failures ← IO.mkRef (#[] : Array String)
  let expect (cond : Bool) (msg : String) : IO Unit := unless cond do failures.modify (·.push msg)
  let expectNot (cond : Bool) (msg : String) : IO Unit := expect (!cond) msg
  -- Strictest default: `Config := {}` starts in `.lean` with empty hooks (fail-closed)
  let defaultCfg : Config := {}
  expect (defaultCfg.mode == .lean) "BatchVerifier.Config default mode was not .lean"
  let memo ← IO.mkRef (#[] : Array (Nat × ByteArray × ByteArray))
  let key : ByteArray := ⟨#[1, 2, 3]⟩
  let fixed : ByteArray := ⟨#[4, 5, 6]⟩
  let mkCfg (h : Hooks) : Config := { mode := .lean, hooks := h }
  let outer (cfg : Config) (zk : Bool) (profile : String) : IO Bool :=
    passes (checkOuter "outer" zk profile key .empty .empty fixed .empty .empty
      (expectedWideEntry? := some 7) (cfg := cfg))
  let baseHooks : Hooks := {
    outerClaimWideChecker? := some fun entry _ _ _ => entry == 7
    outerChecker? := some fun _ _ _ _ _ => true
    outerKeyChecker? := some fun zk profile _ _ => !zk && profile == "balanced"
  }
  let okCfg := mkCfg baseHooks
  -- Transparent `balanced` check passes when checker accepts
  expect (← outer okCfg false "balanced") "the accepted outer check failed"
  -- No disk cache: replacing checker with rejecting one immediately rejects the next outer check
  let rejectCfg := mkCfg { baseHooks with outerKeyChecker? := some fun _ _ _ _ => false }
  expectNot (← outer rejectCfg false "balanced")
    "a repeated outer check was unexpectedly answered from a cache instead of running the checker"
  expectNot (← passes (checkOuter "outer" false "balanced" key .empty .empty fixed .empty .empty
    (cfg := okCfg)))
    "outer check succeeded without an authenticated outer entry"
  expectNot (← passes (checkOuter "outer" false "balanced" key .empty .empty fixed .empty .empty
    (expectedWideEntry? := some 8) (cfg := okCfg)))
    "outer check bypassed the outer entry check"
  expectNot (← outer okCfg false "fast") "a pass for profile balanced satisfied profile fast"
  expectNot (← outer okCfg true "balanced") "a transparent pass satisfied the hiding mode"
  -- Batch keys: caller-local in-process memoization only (`memo`), no disk fallback
  let good : ByteArray := ⟨#[7]⟩
  let other : ByteArray := ⟨#[8]⟩
  let batch (cfg : Config) (src : ByteArray) : IO Bool :=
    passes (checkFixed "batch" aggregationClaimLength key (pure src) (cfg := cfg) (memo? := some memo))
  let goodFixedCfg := mkCfg { fixedChecker? := some fun _ _ s => s == good }
  let rejectFixedCfg := mkCfg { fixedChecker? := some fun _ _ _ => false }
  expect (← batch goodFixedCfg good) "the accepted batch check failed"
  expect (← batch rejectFixedCfg good) "a repeated batch check is not answered in process"
  expectNot (← batch goodFixedCfg other) "a pass for one program source satisfied another in process"
  expectNot (← passes (checkFixed "batch" ixvmClaimLength key (pure good)
    (cfg := rejectFixedCfg) (memo? := some memo)))
    "a pass for claim length 34 satisfied claim length 18"
  -- Clearing caller-local memoization must rerun the checker (zero disk fallback)
  memo.set #[]
  expectNot (← batch rejectFixedCfg good)
    "after clearing memo, batch check was unexpectedly answered from disk"
  let fails ← failures.get
  for f in fails do IO.eprintln s!"[key-check-cache] {f}"
  IO.println s!"[key-check-cache] {if fails.isEmpty then "ok" else "FAILED"}"
  return if fails.isEmpty then 0 else 1

end Tests.Ix.KeyCheckCache
