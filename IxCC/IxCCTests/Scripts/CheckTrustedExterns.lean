import IxCC.Tools.TrustLedger

open IxCC.Tools.Check IxCC.Tools.TrustLedger

/-- `check-trusted-externs [--root DIR] [--dependency-root NAME=PATH]…
[--gmp-version V] [--repository-root DIR] [--flake-lock FILE]`: the last two
replace the ledger's repository root (`policy.repository.root`, default the
project) and the `flake.lock` in it.

`check-trusted-externs --record [--root DIR] [--repository-root DIR]
[--flake-lock FILE]` prints the ledger's mechanical pins as the tree stands
(`recordPins`) instead of auditing; `tools/RecordLedgerPins.lean` merges them
into the ledger for review (docs/trusted-extern-ledger.md, "Routine
updates").

`check-trusted-externs --linked [--nm NM] PATH…` is the link audit
(`auditLinkedFiles`): no executable among `PATH…` (each an executable, or a
directory whose ELF files are audited) links a native backend of the Blake3
package; `NM` (default `nm` on the `PATH`) reads their symbol tables.

`check-trusted-externs --hygiene [--root DIR]` is the direct source hygiene audit
(`auditHygiene`), which needs no ledger: no `sorry`, `admit`, `axiom`, `native_decide` or other
trust-breaking construct, no `@[extern]`, no unexpected `@[implemented_by]`, no import of a
Blake3 native backend. The full audit above includes the same scans against the ledger.

`check-trusted-externs --sync [--root DIR] [--dependency-root NAME=PATH]…
[--gmp-version V] [--repository-root DIR] [--flake-lock FILE] [--emit-ixon PATH]
[--hw-cases N]` updates the ledger's mechanical pins (preserving JSON key order),
syncs `lean-seed-runtime` from `lean-toolchain`, deterministically regenerates
`docs/trusted-extern-ledger.md`, optionally emits a canonical `IxON` `E9 12 01 00`
`ArtifactPin` digest to `PATH`, and re-runs the full fail-closed `audit`. -/
def main (args : List String) : IO UInt32 := cli "trusted-extern check failed" do
  if args.head? == some "--linked" then
    let (nm, paths) := match args.tail with
      | "--nm" :: tool :: paths => (tool, paths)
      | paths => ("nm", paths)
    need (!paths.isEmpty && !paths.any (·.startsWith "--"))
      "usage: check-trusted-externs --linked [--nm NM] PATH..."
    auditLinkedFiles nm (paths.map System.FilePath.mk)
    return
  if args.head? == some "--hygiene" then
    let args ← checked (parseArgs ["--root"] args.tail)
    auditHygiene (option args "--root" ".")
    return
  if args.head? == some "--record" then
    let args ← checked (parseArgs ["--root", "--repository-root", "--flake-lock"] args.tail)
    let pins ← recordPins (option args "--root" ".")
      ((optional args "--repository-root").map System.FilePath.mk)
      ((optional args "--flake-lock").map System.FilePath.mk)
    IO.println pins.pretty
    return
  if args.head? == some "--sync" then
    let args ← checked (parseArgs ["--root", "--dependency-root", "--gmp-version",
      "--repository-root", "--flake-lock", "--emit-ixon", "--hw-cases"] args.tail ["--dependency-root"])
    let mut overrides := []
    for (_, value) in args.filter (·.1 == "--dependency-root") do
      let parts := value.splitOn "="
      let name := parts.headD ""
      let path := "=".intercalate (parts.drop 1)
      need (!name.isEmpty && !path.isEmpty) s!"bad --dependency-root {value}; use NAME=PATH"
      need (!(optional overrides name).isSome) s!"duplicate dependency root for {name}"
      overrides := (name, path) :: overrides
    let hwCases? ← match optional args "--hw-cases" with
      | none => pure none
      | some s =>
        let some n := s.toNat? | throw (IO.userError s!"bad --hw-cases {s}")
        pure (some n)
    sync (option args "--root" ".") overrides (optional args "--gmp-version")
      ((optional args "--repository-root").map System.FilePath.mk)
      ((optional args "--flake-lock").map System.FilePath.mk)
      ((optional args "--emit-ixon").map System.FilePath.mk)
      hwCases?
    return
  let args ← checked (parseArgs ["--root", "--dependency-root", "--gmp-version",
    "--repository-root", "--flake-lock"] args ["--dependency-root"])
  let mut overrides := []
  for (_, value) in args.filter (·.1 == "--dependency-root") do
    let parts := value.splitOn "="
    let name := parts.headD ""
    let path := "=".intercalate (parts.drop 1)
    need (!name.isEmpty && !path.isEmpty) s!"bad --dependency-root {value}; use NAME=PATH"
    need (!(optional overrides name).isSome) s!"duplicate dependency root for {name}"
    overrides := (name, path) :: overrides
  audit (option args "--root" ".") overrides (optional args "--gmp-version")
    ((optional args "--repository-root").map System.FilePath.mk)
    ((optional args "--flake-lock").map System.FilePath.mk)
