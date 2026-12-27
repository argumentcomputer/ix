/-!
# Export argument representation (`IxCC.Xv.Stacking.ArgRep`)

Shared export argument representation factored out of `Xv.Stacking.Wrapper` so
runtime-level modules (`Rt.Reps`, `Cfg.Rc.Public`) do not pull in the stacking
emitter.
-/

namespace IxCC.Xv.Stacking

/-- How an export passes an argument. -/
inductive ArgRep where
  /-- A `Nat` below 2^63, tagged `2n+1`; a larger one fails with
  status 3 (natOverflow). -/
  | nat
  /-- An untagged word, passed as is. -/
  | word
  deriving DecidableEq, Repr, Inhabited

end IxCC.Xv.Stacking
