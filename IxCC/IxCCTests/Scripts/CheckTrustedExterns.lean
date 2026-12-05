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
package; `NM` (default `nm` on the `PATH`) reads their symbol tables. -/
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
  let args ← checked (parseArgs ["--root"] args)
  auditHygiene (option args "--root" ".")
