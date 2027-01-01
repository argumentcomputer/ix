import IxCCAiur.Driver

/-! # The linked FIR body of the sixteen-byte packing intrinsic

The constructor is recovered from the result expression. Require the entire
body to match, including argument order, the four reductions per word,
every multiplier and the returned slot. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.Pack16

open IxCC.Fir (Code CtorInfo)

/-- Four byte reductions followed by a little-endian radix-256 fold. -/
def wordCode (x r : Nat) (k : Code) : Code :=
  .bind r     (.prim .natMod [.var x, .lit (.nat 256)]) <|
  .bind (r+1) (.prim .natMod [.var (x+1), .lit (.nat 256)]) <|
  .bind (r+2) (.prim .natMod [.var (x+2), .lit (.nat 256)]) <|
  .bind (r+3) (.prim .natMod [.var (x+3), .lit (.nat 256)]) <|
  .bind (r+4) (.prim .natMul [.lit (.nat 256), .var (r+3)]) <|
  .bind (r+5) (.prim .natAdd [.var (r+2), .var (r+4)]) <|
  .bind (r+6) (.prim .natMul [.lit (.nat 256), .var (r+5)]) <|
  .bind (r+7) (.prim .natAdd [.var (r+1), .var (r+6)]) <|
  .bind (r+8) (.prim .natMul [.lit (.nat 256), .var (r+7)]) <|
  .bind (r+9) (.prim .natAdd [.var r, .var (r+8)]) k

def code (out : CtorInfo) : Code :=
  wordCode 0 16 <| wordCode 4 26 <| wordCode 8 36 <| wordCode 12 46 <|
    .bind 56 (.ctor out [.var 25, .var 35, .var 45, .var 55]) (.ret (.var 56))

private def findResult : Nat → Code → Option CtorInfo
  | 0, .bind _ (.ctor out _) _ => some out
  | i+1, .bind _ _ next => findResult i next
  | _, _ => none

def checkedResult (body : Code) : Option CtorInfo :=
  match findResult 40 body with
  | none => none
  | some out =>
    if out.arity == 4 && Driver.firCodeEq body (code out) then some out else none

theorem checkedResult_sound {body : Code} {out : CtorInfo}
    (ok : checkedResult body = some out) :
    out.arity = 4 ∧ body = code out := by
  unfold checkedResult at ok
  split at ok
  · contradiction
  · split at ok
    · rename_i good
      cases ok
      exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp good).1,
        Driver.firCodeEq_eq (Bool.and_eq_true_iff.mp good).2⟩
    · contradiction

/-- info: 'IxCC.AiurBackend.StreamBindings.Pack16.checkedResult_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkedResult_sound

end IxCC.AiurBackend.StreamBindings.Pack16
