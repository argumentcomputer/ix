import IxCCAiur.Compression.Refine.EndToEnd.StreamSlice

/-! # FIR value encodings and clocks for linked BLAKE3 operations -/

set_option autoImplicit false
namespace IxCC.AiurBackend.StreamBlake

open IxCC.Fir (Program FunId CtorInfo Val)
open IxCCAiur.IxVM.Wire IxCCAiur.IxVM.Blake3Linear

def digest (c : CtorInfo) (w : DigestWords) : Val :=
  .ctor c [.lit (.nat w.w0), .lit (.nat w.w1), .lit (.nat w.w2), .lit (.nat w.w3),
    .lit (.nat w.w4), .lit (.nat w.w5), .lit (.nat w.w6), .lit (.nat w.w7)]

def block (c : CtorInfo) (b : Block16) : Val :=
  .ctor c [.lit (.nat b.m0), .lit (.nat b.m1), .lit (.nat b.m2), .lit (.nat b.m3),
    .lit (.nat b.m4), .lit (.nat b.m5), .lit (.nat b.m6), .lit (.nat b.m7),
    .lit (.nat b.m8), .lit (.nat b.m9), .lit (.nat b.m10), .lit (.nat b.m11),
    .lit (.nat b.m12), .lit (.nat b.m13), .lit (.nat b.m14), .lit (.nat b.m15)]

def Round (P : Program) (g : FunId) (cb : CtorInfo) : Prop :=
  ∀ s m, IxCC.Fir.run P 1 g [block cb s, block cb m] = .ok (block cb (roundNat s m))

def Compress (P : Program) (g : FunId) (cd cb : CtorInfo) : Prop :=
  ∀ cv m ctr len flags,
    IxCC.Fir.run P 3 g [digest cd cv, block cb m, .lit (.nat ctr), .lit (.nat len), .lit (.nat flags)] =
      .ok (digest cd (compressNat cv m ctr len flags))

end IxCC.AiurBackend.StreamBlake
