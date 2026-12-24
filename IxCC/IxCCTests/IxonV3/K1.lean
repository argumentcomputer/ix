import IxCC.Ixon.V3.Env
import IxCC.Src.AutoHints
import IxCC.Src.KernelFront.Accept
import IxCC.Src.KernelFront.Reading
import IxCC.Tools.Check

/-! The K1 fixture packs: ordinary Lean scalar programs and the unfolding
theorems of every recursive definition in their closures, produced by
`ix compile --equations`. `k1/` holds the five programs in one closure (see
`fixtures/ixon-v4/k1/README.md`); `bench-k1/` holds one closure per K1
benchmark fixture's `entry` (see `fixtures/ixon-v4/bench-k1/README.md`). -/

namespace IxCCTests.IxonV3.K1

open IxCC.Ixon IxCC.Ixon.V3 IxCC.Tools.Check

private def require (accepted : Bool) (message : String) : IO Unit :=
  unless accepted do throw (IO.userError s!"v3 K1: {message}")

private def address (text : String) : IO IxCC.Ixon.Address := do
  match Address.ofBytes? (← IO.ofExcept (unhex text)) with
  | some address => return address
  | none => throw (IO.userError s!"v3 K1: invalid address {text}")

/-- Strict ingress, every manifest root present, auto-discovered unfolding equations at least
`expectedEquations` with every subject and theorem present, and the certified kernel's acceptance
of the complete closure (`Src.KernelFront.accept`). -/
def checkPack (closure corpus : System.FilePath) (fixtureName : String) (expectedEquations : Nat) :
    IO Nat := do
  let env ← IO.ofExcept (decodeAnonymousEnv (← IO.FS.readBinFile closure))
  let manifest ← readJson corpus
  let fixtures ← arrField manifest "fixtures"
  let some fx := fixtures.find? (fun f => (f.getObjValAs? String "name").toOption == some fixtureName)
    | throw (IO.userError s!"v3 K1: {corpus}: missing fixture {fixtureName}")
  let mut assertions := 0
  for entry in ← arrField fx "roots" do
    require (env.consts.contains (← address (← strField entry "address")))
      s!"{closure}: missing root {← strField entry "name"}"
    assertions := assertions + 1
  let acc ← match IxCC.Src.KernelFront.accept env with
    | .ok a => pure a
    | .error refusal => throw (IO.userError s!"v3 K1: the kernel refused {closure}: {refusal.render}")
  let pins := IxCC.Src.KernelFront.pinsOfTable acc.table
  let eqns := (IxCC.Src.AutoHints.discover env pins).filter (·.kind == .eqn)
  require (eqns.size ≥ expectedEquations)
    s!"{closure}: expected at least {expectedEquations} auto-discovered equations, got {eqns.size}"
  for prop in eqns do
    require (env.consts.contains prop.subject) s!"{closure}: missing subject {prop.subject}"
    let some thm := prop.theorem? | throw (IO.userError s!"{closure}: equation missing theorem")
    require (env.consts.contains thm) s!"{closure}: missing theorem {thm}"
    assertions := assertions + 2
  return assertions + 2

/-- The benchmark closures and their minimum auto-discovered equation counts. -/
def benchFixtures : List (String × Nat) :=
  [("fib", 3), ("sum-loop", 40), ("ackermann", 40), ("tak", 7), ("gcd", 10)]

def run (root : System.FilePath) : IO Nat := do
  let mut assertions ← checkPack (root / "k1/k1.ixe") (root / "k1/corpus.json") "k1" 46
  for (name, count) in benchFixtures do
    assertions := assertions +
      (← checkPack (root / "bench-k1" / s!"{name}.ixe") (root / "bench-k1/corpus.json") name count)
  return assertions

end IxCCTests.IxonV3.K1
