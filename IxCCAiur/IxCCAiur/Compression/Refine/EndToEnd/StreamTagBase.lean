import IxCCAiur.Compression.Refine.EndToEnd.StreamSlice
import IxCCAiur.StreamElimStageBBridge

/-! # The linked tag decoders

All three heads use the same payload test and wide reader. A failed wide
read restores the original list. A short read needs the byte bound on the
second literal to justify storing the entire result in the low limb. -/
set_option autoImplicit false
namespace IxCC.AiurBackend.StreamTagCalls

open IxCC.Fir (Program FunId Fun CtorInfo Val Code Arg Env)
open StreamElimStageB CodecBytesBoundSound CertifiedBindings23Concrete CertifiedBindingsCodecBytes
open CodecPrimSpec (tagR1 tagR2 tagR3 tagR4)
open private IxCC.AiurBackend.StreamSlice.caseNil IxCC.AiurBackend.StreamSlice.caseCons
  from IxCCAiur.Compression.Refine.EndToEnd.StreamSlice

structure Layout where
  cn : CtorInfo
  cc : CtorInfo
  cf : CtorInfo
  ct : CtorInfo
  co : CtorInfo

variable {P : Program} {d : Layout}

structure Pins (P : Program) (d : Layout) : Prop where
  hp : FirBoolPins P d.cf d.ct
  ne : d.cn.key ≠ d.cc.key
  nil : d.cn.arity = 0
  out : d.co.arity = 5

def okVal (d : Layout) (f v : Nat) (tl : Val) : Val :=
  .ctor d.co [.ctor d.ct [], .lit (.nat f), .lit (.nat (v % 4294967296)),
    .lit (.nat (v / 4294967296)), tl]

def failVal (d : Layout) (tl : Val) : Val :=
  .ctor d.co [.ctor d.cf [], .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), tl]

def Result (d : Layout) (f : Nat) (orig : Val) (res : Option (Nat × List Nat))
    (out : IxCC.Sem.Result Val) : Prop :=
  match res with
  | some (n, rest) => ∃ r, FirNatListVal d.cn.key d.cc.key rest r ∧ out = .ok (okVal d f n r)
  | none => out = .ok (failVal d orig)

def wideArgs (f c h : Nat) (tl : Val) : List Val :=
  [.lit (.nat f), .lit (.nat c), .lit (.nat (tagR2 h)), .lit (.nat (tagR3 h)),
    .lit (.nat (tagR4 h)), .lit (.nat (tagR4 h)), tl]

def WideResult (d : Layout) (f : Nat) (res : Option (Nat × List Nat))
    (out : IxCC.Sem.Result Val) : Prop :=
  match res with
  | some (n, rest) => ∃ r, FirNatListVal d.cn.key d.cc.key rest r ∧ out = .ok (okVal d f n r)
  | none => ∃ xs, out = .ok (.ctor d.co (.ctor d.cf [] :: xs))

def branch (d : Layout) (x : Nat) (no yes : Code) : Code :=
  .case x [.mk d.cf.key no, .mk d.ct.key yes] none

theorem br {x : Nat} {b : Bool} {ρ : Env} {k : Nat} {no yes : Code}
    (hp : Pins P d) (hx : ρ.get? x = some (firBoolVal d.cf d.ct b)) :
    IxCC.Fir.eval P k ρ [] (branch d x no yes) =
      IxCC.Fir.eval P k ρ [] (if b then yes else no) := by
  unfold branch
  rw [IxCC.Fir.eval, hx]
  cases b <;> simp [firBoolVal, IxCC.Fir.Val.asCtor, IxCC.Fir.evalAlts, hp.hp.keyNe]

end IxCC.AiurBackend.StreamTagCalls
