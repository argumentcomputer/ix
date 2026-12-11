import IxCCTests.Grounding.Pipeline

/-! # `tests-grounding strings`: string literals on the grounding routes

On `fixtures/corpus/strings05`, each root checked alone (as `tests-grounding pipeline` does):
1. on the roots whose closure holds a string literal and whose signature is first-order
   (`Nat`/`Bool` arguments and result), the array route's (`groundCheckA`) `strLits` part, which
   checks every literal's constructor form, holds (their other refusals are the recursors of
   `String`'s library, not literals), and `Strings.size` (`("é" ++ toString n).utf8ByteSize`) is
   accepted;
2. the default route (`groundCheck`) refuses them by name (`strs`: E9 is not stuck there);
3. a closure whose E9 pins are not the constructors `strPinsB` asks for (`List.cons` read as
   `List.nil`) is refused by name at `strLits`. -/

namespace IxCCTests.Grounding.Strings

open IxCC IxCC.Src IxCC.Correct IxCCTests.Grounding.Pipeline

def dir : String := "fixtures/corpus/strings05"

/-- The literal roots with a first-order signature. -/
def literalRoots : List String :=
  ["Strings.len", "Strings.size", "Strings.eq", "Strings.stringLength"]

/-- Counts a failed expectation, printing it. -/
def check (fails : IO.Ref Nat) (cond : Bool) (msg : String) : IO Unit := do
  unless cond do
    IO.println s!"FAIL: {msg}"
    fails.modify (· + 1)

def errOf : Except String Abi → String
  | .ok _ => "accept"
  | .error e => e

def run : IO Bool := do
  let a ← IO.mkRef 0
  try
    let some (_, ixe, eqs) := (← closuresOf dir).head? | throw (IO.userError "strings05: no closure")
    let ld ← load ixe eqs (sidecarRoots "strings05")
    IO.println s!"strings05: {ld.mode}"
    for (name, i) in ld.names.zipIdx do
      let some r := ld.src.roots[i]? | continue
      let srcI := { ld.src with roots := [r] }
      let lits := !(IxCC.Grounding.closureStrs srcI (closureOf srcI r.2)).isEmpty
      let rA := groundCheckA ld.kernel srcI ld.checked ld.ann (ld.view i) r.1
      let rD := groundCheck ld.kernel srcI ld.checked ld.ann (ld.view i) r.1
      IO.println s!"  {name}: literals {lits}; groundCheckA {errOf rA}; groundCheck {errOf rD}"
      if literalRoots.contains name then
        check a lits s!"{name}: its closure should hold a string literal"
        check a (((errOf rA).splitOn "strLits").length == 1)
          s!"{name}: groundCheckA's strLits part should hold, got {errOf rA}"
        check a ((errOf rD).startsWith "check: " && ((errOf rD).splitOn "strs").length > 1)
          s!"{name}: groundCheck should refuse at strs, got {errOf rD}"
        if name == "Strings.size" then
          check a rA.isOk s!"{name}: groundCheckA should accept, got {errOf rA}"
        let k := srcI.known
        let hostile := { srcI with known := { k with listCons := k.listNil } }
        let rH := groundCheckA ld.kernel hostile ld.checked ld.ann (ld.view i) r.1
        check a (((errOf rH).splitOn "strLits").length > 1)
          s!"{name}: groundCheckA should refuse mismatched E9 pins at strLits, got {errOf rH}"
  catch e =>
    IO.println s!"FAIL: {e}"
    a.modify (· + 1)
  let fails ← a.get
  IO.println s!"tests-grounding strings: {fails} failure(s)"
  return fails == 0

end IxCCTests.Grounding.Strings
