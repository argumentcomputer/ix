import IxCC.Fir.Syntax

/-! # Assertion-aware gate on cross-function code copies (`IxCC.Own.Plain.CopyGate`)

A definition's Ixon `DefAsserts` are checked on the compiled functions of that definition
(`Recheck.DefAsserts.checkFunAsserts`). A FIR pass that copies the body of a function of
constant `c` into a function of another constant puts `c`'s code where those checks do not
look for it. The passes that copy bodies across functions (`SmallInline`, `UnboxReturn`) consult
this gate: the code of a function may be copied into a caller only when the caller's
assertions are at least as strong as the callee's (`mayCopy`). With no assertions (`.leaf`)
every copy is allowed. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.CopyGate

open IxCC.Fir

/-- The originating `Src.CId` of a compiled global key `Key.GKey`, if any.
Specialisations, workers, lifted lambdas, and root entries inherit the source
constant of their origin. -/
def gkeyOrigin? : Key.GKey → Option Src.CId
  | .const c _ => some c
  | .byName c _ => some c
  | .recStar r _ => some r
  | .wrapper (.ctor c) _ | .wrapper (.quotMk c) _ | .wrapper (.quotLift c) _
  | .wrapper (.recr c) _ | .wrapper (.cases c) _ => some c
  | .wrapper _ _ => none
  | .spec g _ => gkeyOrigin? g
  | .worker g _ => gkeyOrigin? g
  | .lam g _ => gkeyOrigin? g
  | .dispatch _ => none
  | .entry g _ => gkeyOrigin? g

/-- Look up the Ixon v5 `DefAsserts` governing a compiled global key `k`. -/
def keyAsserts (asserts : Src.NatMap _root_.Ixon.DefAsserts) (k : Key.GKey) :
    _root_.Ixon.DefAsserts :=
  match gkeyOrigin? k with
  | some c => (asserts.get? c).getD {}
  | none => {}

/-- Strength order on `AllocAssert`: `unrestricted ≤ noRc ≤ noAlloc`. -/
def allocRank : _root_.Ixon.AllocAssert → Nat
  | .unrestricted => 0
  | .noRc => 1
  | .noAlloc => 2

/-- Whether `caller`'s assertions are at least as strong as `callee`'s. -/
def assertsLe (callee caller : _root_.Ixon.DefAsserts) : Bool :=
  decide (allocRank callee.alloc ≤ allocRank caller.alloc) &&
  (!callee.boundedStack || caller.boundedStack) &&
  (!callee.inPlace || caller.inPlace) &&
  (!callee.unboxed || caller.unboxed)

/-- The assertions of the source constants, by `Src.CId` (absent: none). -/
abbrev Gate := Src.NatMap _root_.Ixon.DefAsserts

/-- Whether code of a function with key `callee` may be copied into a function with key
`caller`: the caller's assertions subsume the callee's. -/
def mayCopy (A : Gate) (callee caller : Key.GKey) : Bool :=
  assertsLe (keyAsserts A callee) (keyAsserts A caller)

/-- The functions of `P` that code of a function with key `callee` may not be copied into
(empty when `callee` carries no assertions). -/
def denied (A : Gate) (P : Program) (callee : Key.GKey) : Src.NatSet :=
  if keyAsserts A callee == ({} : _root_.Ixon.DefAsserts) then .leaf
  else P.funList.foldl (fun s (f, fd) => if mayCopy A callee fd.key then s else s.insert f) .leaf

end IxCC.Own.Plain.CopyGate
