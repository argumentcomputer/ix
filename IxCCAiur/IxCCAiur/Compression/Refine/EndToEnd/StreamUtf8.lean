import IxCCAiur.Compression.Refine.EndToEnd.StreamStrings

/-! # Generated UTF-8 routines

The encoder preserves its supplied tail. The decoder reads exactly the
constructor keys, including in the truncated-sequence branches.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamStrings

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo Val Code Arg Env)
open IxCC.Fir.Shape (ShapeCert)
open CertifiedBindings23Concrete CodecBytesBoundSound StreamElimStageB
open BigNatLower (BigNatPlan BigRep)
open BigNatWholeProof (bigFast paramBigReps retBigRep)
open Lower (isPlainExpr isPlainList qualified funName)
open Backward (evalFnN_plain_inv)
open Gadgets (WorldHasFn FieldCompatible)
open BigNatChainBridge (BigBoundSoundRelative)
open KernelPrimSpec (KernelPrimIxCKContractsRaw)
open private IxCC.AiurBackend.StreamSlice.caseNil IxCC.AiurBackend.StreamSlice.caseCons
  from IxCCAiur.Compression.Refine.EndToEnd.StreamSlice

open private IxCC.AiurBackend.StreamStrings.evalWord IxCC.AiurBackend.StreamStrings.prependVal
  from IxCCAiur.Compression.Refine.EndToEnd.StreamStrings

private theorem evalBool {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x : IxCC.Fir.Var} {cFalse cTrue : CtorInfo} {b : Bool} {kTrue kFalse : Code}
    (hp : FirBoolPins P cFalse cTrue)
    (hx : ρ.get? x = some (firBoolVal cFalse cTrue b)) :
    IxCC.Fir.eval P k ρ J (.case x [.mk cFalse.key kFalse, .mk cTrue.key kTrue] none) =
      IxCC.Fir.eval P k ρ J (if b then kTrue else kFalse) := by
  rw [IxCC.Fir.eval, hx]
  cases b <;> simp [firBoolVal, IxCC.Fir.Val.asCtor, IxCC.Fir.evalAlts, hp.keyNe]

private theorem ofNat {P : Program} {ρ : Env} {a : Arg} (n : Nat)
    (ha : a.eval ρ = some (.lit (.nat n))) :
    IxCC.Fir.evalRhs P ρ (.prim (.word .w8 .ofNat) [a]) =
      .ok (.lit (.nat (UInt8.ofNat n).toNat)) := by
  simp only [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, ha, IxCC.Fir.primResult, IxCC.Fir.natArgs,
    IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, Option.map_some]
  rfl

private def encode1 (cCons : CtorInfo) : Code :=
  .bind 47 (.prim (.word .w8 .ofNat) [.var 0]) <|
  .bind 48 (.ctor cCons [.var 47, .var 1]) <|
  .ret (.var 48)

private def encode2 (cCons : CtorInfo) : Code :=
  .bind 38 (.prim .natDiv [.var 0, .lit (.nat 64)]) <|
  .bind 39 (.prim .natMod [.var 38, .lit (.nat 32)]) <|
  .bind 40 (.prim .natAdd [.var 39, .lit (.nat 192)]) <|
  .bind 41 (.prim (.word .w8 .ofNat) [.var 40]) <|
  .bind 42 (.prim .natMod [.var 0, .lit (.nat 64)]) <|
  .bind 43 (.prim .natAdd [.var 42, .lit (.nat 128)]) <|
  .bind 44 (.prim (.word .w8 .ofNat) [.var 43]) <|
  .bind 45 (.ctor cCons [.var 44, .var 1]) <|
  .bind 46 (.ctor cCons [.var 41, .var 45]) <|
  .ret (.var 46)

private def encode3 (cCons : CtorInfo) : Code :=
  .bind 24 (.prim .natDiv [.var 0, .lit (.nat 4096)]) <|
  .bind 25 (.prim .natMod [.var 24, .lit (.nat 16)]) <|
  .bind 26 (.prim .natAdd [.var 25, .lit (.nat 224)]) <|
  .bind 27 (.prim (.word .w8 .ofNat) [.var 26]) <|
  .bind 28 (.prim .natDiv [.var 0, .lit (.nat 64)]) <|
  .bind 29 (.prim .natMod [.var 28, .lit (.nat 64)]) <|
  .bind 30 (.prim .natAdd [.var 29, .lit (.nat 128)]) <|
  .bind 31 (.prim (.word .w8 .ofNat) [.var 30]) <|
  .bind 32 (.prim .natMod [.var 0, .lit (.nat 64)]) <|
  .bind 33 (.prim .natAdd [.var 32, .lit (.nat 128)]) <|
  .bind 34 (.prim (.word .w8 .ofNat) [.var 33]) <|
  .bind 35 (.ctor cCons [.var 34, .var 1]) <|
  .bind 36 (.ctor cCons [.var 31, .var 35]) <|
  .bind 37 (.ctor cCons [.var 27, .var 36]) <|
  .ret (.var 37)

private def encode4 (cCons : CtorInfo) : Code :=
  .bind 5 (.prim .natDiv [.var 0, .lit (.nat 262144)]) <|
  .bind 6 (.prim .natMod [.var 5, .lit (.nat 8)]) <|
  .bind 7 (.prim .natAdd [.var 6, .lit (.nat 240)]) <|
  .bind 8 (.prim (.word .w8 .ofNat) [.var 7]) <|
  .bind 9 (.prim .natDiv [.var 0, .lit (.nat 4096)]) <|
  .bind 10 (.prim .natMod [.var 9, .lit (.nat 64)]) <|
  .bind 11 (.prim .natAdd [.var 10, .lit (.nat 128)]) <|
  .bind 12 (.prim (.word .w8 .ofNat) [.var 11]) <|
  .bind 13 (.prim .natDiv [.var 0, .lit (.nat 64)]) <|
  .bind 14 (.prim .natMod [.var 13, .lit (.nat 64)]) <|
  .bind 15 (.prim .natAdd [.var 14, .lit (.nat 128)]) <|
  .bind 16 (.prim (.word .w8 .ofNat) [.var 15]) <|
  .bind 17 (.prim .natMod [.var 0, .lit (.nat 64)]) <|
  .bind 18 (.prim .natAdd [.var 17, .lit (.nat 128)]) <|
  .bind 19 (.prim (.word .w8 .ofNat) [.var 18]) <|
  .bind 20 (.ctor cCons [.var 19, .var 1]) <|
  .bind 21 (.ctor cCons [.var 16, .var 20]) <|
  .bind 22 (.ctor cCons [.var 12, .var 21]) <|
  .bind 23 (.ctor cCons [.var 8, .var 22]) <|
  .ret (.var 23)

def encodeCode (cCons cFalse cTrue : CtorInfo) : Code :=
  .bind 2 (.prim .natBle [.var 0, .lit (.nat 127)]) <|
  .case 2
    [.mk cFalse.key <|
       .bind 3 (.prim .natBle [.var 0, .lit (.nat 2047)]) <|
       .case 3
         [.mk cFalse.key <|
            .bind 4 (.prim .natBle [.var 0, .lit (.nat 65535)]) <|
            .case 4 [.mk cFalse.key (encode4 cCons), .mk cTrue.key (encode3 cCons)] none,
          .mk cTrue.key (encode2 cCons)] none,
     .mk cTrue.key (encode1 cCons)] none

set_option maxHeartbeats 1500000 in
theorem encode {P : Program} {g : FunId} {fd : Fun}
    {cCons cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = encodeCode cCons cFalse cTrue)
    (cp : Nat) (tail : Val) :
    IxCC.Fir.run P 1 g [.lit (.nat cp), tail] =
      .ok (firPrependBytes cCons (Ix.Kernel.primUtf8EncodePrepend cp []) tail) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, encodeCode]
  unfold Ix.Kernel.primUtf8EncodePrepend
  rw [firEval_bind_prim (evalRhs_natBle hp (m := cp) (n := 127)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [evalBool (b := Nat.ble cp 127) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
  cases Nat.ble cp 127 with
  | true =>
    simp only [↓reduceIte, encode1]
    rw [firEval_bind_prim (ofNat (cp) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
    rw [firEval_bind_ctor (vs := [.lit (.nat (UInt8.ofNat (cp)).toNat), tail])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self, firPrependBytes])
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [firEval_bind_prim (evalRhs_natBle hp (m := cp) (n := 2047)
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
    rw [evalBool (b := Nat.ble cp 2047) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
    cases Nat.ble cp 2047 with
    | true =>
      simp only [↓reduceIte, encode2]
      rw [firEval_bind_prim (evalRhs_natDiv (m := cp) (n := 64)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
      rw [firEval_bind_prim (evalRhs_natMod (m := cp / 64) (n := 32)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
      rw [firEval_bind_prim (evalRhs_natAdd (m := cp / 64 % 32) (n := 192)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
      rw [firEval_bind_prim (ofNat (cp / 64 % 32 + 192) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
      rw [firEval_bind_prim (evalRhs_natMod (m := cp) (n := 64)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
      rw [firEval_bind_prim (evalRhs_natAdd (m := cp % 64) (n := 128)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
      rw [firEval_bind_prim (ofNat (cp % 64 + 128) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
      rw [firEval_bind_ctor (vs := [.lit (.nat (UInt8.ofNat (cp % 64 + 128)).toNat), tail])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
      rw [firEval_bind_ctor (vs := [.lit (.nat (UInt8.ofNat (cp / 64 % 32 + 192)).toNat),
          .ctor cCons [.lit (.nat (UInt8.ofNat (cp % 64 + 128)).toNat), tail]])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
      exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self, firPrependBytes])
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [firEval_bind_prim (evalRhs_natBle hp (m := cp) (n := 65535)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
      rw [evalBool (b := Nat.ble cp 65535) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
      cases Nat.ble cp 65535 with
      | true =>
        simp only [↓reduceIte, encode3]
        rw [firEval_bind_prim (evalRhs_natDiv (m := cp) (n := 4096)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natMod (m := cp / 4096) (n := 16)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natAdd (m := cp / 4096 % 16) (n := 224)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (ofNat (cp / 4096 % 16 + 224) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
        rw [firEval_bind_prim (evalRhs_natDiv (m := cp) (n := 64)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natMod (m := cp / 64) (n := 64)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natAdd (m := cp / 64 % 64) (n := 128)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (ofNat (cp / 64 % 64 + 128) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
        rw [firEval_bind_prim (evalRhs_natMod (m := cp) (n := 64)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natAdd (m := cp % 64) (n := 128)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (ofNat (cp % 64 + 128) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
        rw [firEval_bind_ctor (vs := [.lit (.nat (UInt8.ofNat (cp % 64 + 128)).toNat), tail])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
        rw [firEval_bind_ctor (vs := [.lit (.nat (UInt8.ofNat (cp / 64 % 64 + 128)).toNat),
            .ctor cCons [.lit (.nat (UInt8.ofNat (cp % 64 + 128)).toNat), tail]])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
        rw [firEval_bind_ctor (vs := [.lit (.nat (UInt8.ofNat (cp / 4096 % 16 + 224)).toNat),
            .ctor cCons [.lit (.nat (UInt8.ofNat (cp / 64 % 64 + 128)).toNat),
            .ctor cCons [.lit (.nat (UInt8.ofNat (cp % 64 + 128)).toNat), tail]]])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
        exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self, firPrependBytes])
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, encode4]
        rw [firEval_bind_prim (evalRhs_natDiv (m := cp) (n := 262144)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natMod (m := cp / 262144) (n := 8)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natAdd (m := cp / 262144 % 8) (n := 240)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (ofNat (cp / 262144 % 8 + 240) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
        rw [firEval_bind_prim (evalRhs_natDiv (m := cp) (n := 4096)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natMod (m := cp / 4096) (n := 64)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natAdd (m := cp / 4096 % 64) (n := 128)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (ofNat (cp / 4096 % 64 + 128) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
        rw [firEval_bind_prim (evalRhs_natDiv (m := cp) (n := 64)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natMod (m := cp / 64) (n := 64)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natAdd (m := cp / 64 % 64) (n := 128)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (ofNat (cp / 64 % 64 + 128) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
        rw [firEval_bind_prim (evalRhs_natMod (m := cp) (n := 64)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natAdd (m := cp % 64) (n := 128)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (ofNat (cp % 64 + 128) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
        rw [firEval_bind_ctor (vs := [.lit (.nat (UInt8.ofNat (cp % 64 + 128)).toNat), tail])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
        rw [firEval_bind_ctor (vs := [.lit (.nat (UInt8.ofNat (cp / 64 % 64 + 128)).toNat),
            .ctor cCons [.lit (.nat (UInt8.ofNat (cp % 64 + 128)).toNat), tail]])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
        rw [firEval_bind_ctor (vs := [.lit (.nat (UInt8.ofNat (cp / 4096 % 64 + 128)).toNat),
            .ctor cCons [.lit (.nat (UInt8.ofNat (cp / 64 % 64 + 128)).toNat),
            .ctor cCons [.lit (.nat (UInt8.ofNat (cp % 64 + 128)).toNat), tail]]])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
        rw [firEval_bind_ctor (vs := [.lit (.nat (UInt8.ofNat (cp / 262144 % 8 + 240)).toNat),
            .ctor cCons [.lit (.nat (UInt8.ofNat (cp / 4096 % 64 + 128)).toNat),
            .ctor cCons [.lit (.nat (UInt8.ofNat (cp / 64 % 64 + 128)).toNat),
            .ctor cCons [.lit (.nat (UInt8.ofNat (cp % 64 + 128)).toNat), tail]]]])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
        exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self, firPrependBytes])

private theorem encodeAppend (cp : Nat) (bs : List UInt8) :
    Ix.Kernel.primBytesAppend (Ix.Kernel.primUtf8EncodePrepend cp []) bs =
      Ix.Kernel.primUtf8EncodePrepend cp bs := by
  unfold Ix.Kernel.primUtf8EncodePrepend
  split <;> first | rfl | split <;> first | rfl | split <;> rfl

variable {F : Type} [Field F] [DecidableEq F]

theorem encodeSound {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {cpNm tlNm : String}
    {slope slack : Nat} {rCh rStream : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (cA : CharBigInAdapter (F := F) P cert plan world rCh)
    (hcA : ∀ v ch, cA.firChar v ch → v = .lit (.nat ch.toNat))
    (sA : ByteStreamBigAdapter (F := F) P cert plan world rStream)
    {fd : Fun} {r0 r1 : IxCC.Fir.Rep} {cNil cCons cFalse cTrue : CtorInfo}
    (hmatch : Matches sA cNil cCons)
    (hct : cpNm ≠ tlNm)
    (hwf : WorldHasFn world (qualified (funName g)) [cpNm, tlNm]
      (sA.wrapExpr (.call "KernelPrim::utf8_encode_prepend" (some []) [cA.unwrapExpr cpNm, sA.unwrapExpr tlNm])))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rCh, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream)
    (hp : FirBoolPins P cFalse cTrue) (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = encodeCode cCons cFalse cTrue) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun _ vs v =>
      ∃ (vCh vTl : IxCC.Fir.Val) (ch : Char) (bs : List UInt8), vs = [vCh, vTl] ∧ cA.firChar vCh ch ∧ sA.firBytes vTl bs ∧
        v = firPrependBytes cCons (Ix.Kernel.primUtf8EncodePrepend ch.toNat []) vTl)
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨vCh, vTl, ch, bs, hvs, hc, hb, hv⟩ => by
      subst hvs
      subst hv
      rw [hcA _ _ hc]
      have hle : d' + 1 ≤ (slope + 1) * (d' + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
      exact ⟨1, by omega, encode hp hConsAr hfun hparams hbody ch.toNat vTl⟩)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  have hplain : isPlainExpr (sA.wrapExpr (.call "KernelPrim::utf8_encode_prepend"
      (some []) [cA.unwrapExpr cpNm, sA.unwrapExpr tlNm])) = true :=
    sA.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, cA.isPlain_unwrap, sA.isPlain_unwrap])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨sPtr, h1', evCall, hWrapOut⟩ := sA.eval_wrapN d' [(cpNm, _), (tlNm, _)] _ evBody
  obtain ⟨_, vCp, ptl, hCp, hTl, _, evCp, evTl, calOp⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
  obtain ⟨extCp, ch, hfc, rfl⟩ := cA.eval_unwrap cpNm [(cpNm, _), (tlNm, _)] (by simp) h1 evCp.toEvalExpr
  obtain ⟨_, bs, hfb, hsTl⟩ := sA.eval_unwrap tlNm [(cpNm, _), (tlNm, _)] (by simp [beq_false_of_ne hct])
    (h2.extend extCp) evTl.toEvalExpr
  obtain ⟨_, hsOut⟩ := kc.primUtf8EncodePrepend ch bs ptl hTl sPtr h1' hsTl calOp.toEvalFn
  obtain ⟨_, hbtvrOut⟩ := hWrapOut _ hsOut
  rw [hRet]
  have hval := IxCC.AiurBackend.StreamStrings.prependVal (cCons := cCons) (Ix.Kernel.primUtf8EncodePrepend ch.toNat []) (hmatch.1 _ _ hfb)
  rw [encodeAppend] at hval
  exact ⟨_, ⟨_, _, ch, bs, rfl, hfc, hfb, rfl⟩, representative (hmatch.2 _) hval hbtvrOut⟩

/-- info: 'IxCC.AiurBackend.StreamStrings.encodeSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encodeSound

private def decode2 (g : FunId) (cNil cCons : CtorInfo) : Code :=
  .case 3
    [.mk cNil.key (.ret (.var 0)),
     .mk cCons.key <|
       .bind 40 (.proj 3 cCons.key 0) <|
       .bind 41 (.proj 3 cCons.key 1) <|
       .bind 42 (.prim .natSub [.var 4, .lit (.nat 192)]) <|
       .bind 43 (.prim .natMul [.var 42, .lit (.nat 64)]) <|
       .bind 44 (.prim (.word .w8 .toNat) [.var 40]) <|
       .bind 45 (.prim .natSub [.var 44, .lit (.nat 128)]) <|
       .bind 46 (.prim .natAdd [.var 43, .var 45]) <|
       .tcall g [.var 46, .var 41]] none

private def decode3 (g : FunId) (cNil cCons : CtorInfo) : Code :=
  .case 3
    [.mk cNil.key (.ret (.var 0)),
     .mk cCons.key <|
       .bind 27 (.proj 3 cCons.key 0) <|
       .bind 28 (.proj 3 cCons.key 1) <|
       .case 28
         [.mk cNil.key (.ret (.var 0)),
          .mk cCons.key <|
            .bind 29 (.proj 28 cCons.key 0) <|
            .bind 30 (.proj 28 cCons.key 1) <|
            .bind 31 (.prim .natSub [.var 4, .lit (.nat 224)]) <|
            .bind 32 (.prim .natMul [.var 31, .lit (.nat 4096)]) <|
            .bind 33 (.prim (.word .w8 .toNat) [.var 27]) <|
            .bind 34 (.prim .natSub [.var 33, .lit (.nat 128)]) <|
            .bind 35 (.prim .natMul [.var 34, .lit (.nat 64)]) <|
            .bind 36 (.prim .natAdd [.var 32, .var 35]) <|
            .bind 37 (.prim (.word .w8 .toNat) [.var 29]) <|
            .bind 38 (.prim .natSub [.var 37, .lit (.nat 128)]) <|
            .bind 39 (.prim .natAdd [.var 36, .var 38]) <|
            .tcall g [.var 39, .var 30]] none] none

private def decode4 (g : FunId) (cNil cCons : CtorInfo) : Code :=
  .case 3
    [.mk cNil.key (.ret (.var 0)),
     .mk cCons.key <|
       .bind 8 (.proj 3 cCons.key 0) <|
       .bind 9 (.proj 3 cCons.key 1) <|
       .case 9
         [.mk cNil.key (.ret (.var 0)),
          .mk cCons.key <|
            .bind 10 (.proj 9 cCons.key 0) <|
            .bind 11 (.proj 9 cCons.key 1) <|
            .case 11
              [.mk cNil.key (.ret (.var 0)),
               .mk cCons.key <|
                 .bind 12 (.proj 11 cCons.key 0) <|
                 .bind 13 (.proj 11 cCons.key 1) <|
                 .bind 14 (.prim .natSub [.var 4, .lit (.nat 240)]) <|
                 .bind 15 (.prim .natMul [.var 14, .lit (.nat 262144)]) <|
                 .bind 16 (.prim (.word .w8 .toNat) [.var 8]) <|
                 .bind 17 (.prim .natSub [.var 16, .lit (.nat 128)]) <|
                 .bind 18 (.prim .natMul [.var 17, .lit (.nat 4096)]) <|
                 .bind 19 (.prim .natAdd [.var 15, .var 18]) <|
                 .bind 20 (.prim (.word .w8 .toNat) [.var 10]) <|
                 .bind 21 (.prim .natSub [.var 20, .lit (.nat 128)]) <|
                 .bind 22 (.prim .natMul [.var 21, .lit (.nat 64)]) <|
                 .bind 23 (.prim .natAdd [.var 19, .var 22]) <|
                 .bind 24 (.prim (.word .w8 .toNat) [.var 12]) <|
                 .bind 25 (.prim .natSub [.var 24, .lit (.nat 128)]) <|
                 .bind 26 (.prim .natAdd [.var 23, .var 25]) <|
                 .tcall g [.var 26, .var 13]] none] none] none

def lastCode (g : FunId) (cNil cCons cFalse cTrue : CtorInfo) : Code :=
  .case 1
    [.mk cNil.key (.ret (.var 0)),
     .mk cCons.key <|
       .bind 2 (.proj 1 cCons.key 0) <|
       .bind 3 (.proj 1 cCons.key 1) <|
       .bind 4 (.prim (.word .w8 .toNat) [.var 2]) <|
       .bind 5 (.prim .natBlt [.var 4, .lit (.nat 128)]) <|
       .case 5
         [.mk cFalse.key <|
            .bind 6 (.prim .natBlt [.var 4, .lit (.nat 224)]) <|
            .case 6
              [.mk cFalse.key <|
                 .bind 7 (.prim .natBlt [.var 4, .lit (.nat 240)]) <|
                 .case 7
                   [.mk cFalse.key (decode4 g cNil cCons), .mk cTrue.key (decode3 g cNil cCons)] none,
               .mk cTrue.key (decode2 g cNil cCons)] none,
          .mk cTrue.key (.tcall g [.var 4, .var 3])] none] none

def LastBody (P : Program) (cNil cCons cFalse cTrue : CtorInfo) (body : Code) : Prop :=
  ∃ g fd r0 r1, body = .tcall g [.lit (.nat 65), .var 0] ∧ P.fun? g = some fd ∧
    fd.params = [(0, r0), (1, r1)] ∧ fd.body = lastCode g cNil cCons cFalse cTrue

set_option maxHeartbeats 2500000 in
private theorem lastAux {P : Program} {g : FunId} {fd : Fun}
    {cNil cCons cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = lastCode g cNil cCons cFalse cTrue)
    {bs : List UInt8} {v : Val} (prev : Nat)
    (hv : FirByteListVal cNil.key cCons.key bs v) (n : Nat) (hlen : bs.length ≤ n) :
    IxCC.Fir.run P (utf8DecodeSteps bs + 1) g [.lit (.nat prev), v] =
      .ok (.lit (.nat (Ix.Kernel.primUtf8LastGo prev bs))) := by
  induction n generalizing bs v prev with
  | zero =>
    cases hv with
    | cons => simp at hlen
    | nil hk =>
      rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
      dsimp only [List.map, IxCC.Fir.bindAll, lastCode]
      rw [IxCC.AiurBackend.StreamSlice.caseNil hk (by simp [IxCC.Src.NatMap.get?_insert])]
      exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert, Ix.Kernel.primUtf8LastGo])
  | succ n ih =>
    rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, lastCode]
    cases hv with
    | nil hk0 =>
      rw [IxCC.AiurBackend.StreamSlice.caseNil hk0 (by simp [IxCC.Src.NatMap.get?_insert])]
      exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert, Ix.Kernel.primUtf8LastGo])
    | @cons c0 hk0 b0 rest0 tl0 ht0 =>
      rw [IxCC.AiurBackend.StreamSlice.caseCons hne hk0 (by simp [IxCC.Src.NatMap.get?_insert]; rfl)]
      rw [firEval_bind_proj2_0 (v0 := .lit (.nat b0.toNat)) (v1 := tl0)
        (by simp [IxCC.Src.NatMap.get?_insert]) hk0]
      rw [firEval_bind_proj2_1 (v0 := .lit (.nat b0.toNat)) (v1 := tl0)
        (by simp [IxCC.Src.NatMap.get?_insert]) hk0]
      rw [firEval_bind_prim (IxCC.AiurBackend.StreamStrings.evalWord b0
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
      unfold utf8DecodeSteps Ix.Kernel.primUtf8LastGo
      rw [firEval_bind_prim (evalRhs_natBlt hp (m := b0.toNat) (n := 128)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
      rw [evalBool (b := Nat.blt b0.toNat 128) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
      cases h128 : Nat.blt b0.toNat 128 with
      | true =>
        simp only [h128, ↓reduceIte]
        rw [firEval_tcall (vs := [.lit (.nat (b0.toNat)), tl0])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])]
        exact ih _ ht0 (by simp at hlen; omega)
      | false =>
        simp only [h128, Bool.false_eq_true, ↓reduceIte]
        rw [firEval_bind_prim (evalRhs_natBlt hp (m := b0.toNat) (n := 224)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [evalBool (b := Nat.blt b0.toNat 224) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
        cases Nat.blt b0.toNat 224 with
        | true =>
          simp only [↓reduceIte]
          unfold decode2
          cases ht0 with
          | nil hk1 =>
            rw [IxCC.AiurBackend.StreamSlice.caseNil hk1 (by simp [IxCC.Src.NatMap.get?_insert])]
            exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert])
          | @cons c1 hk1 b1 rest1 tl1 ht1 =>
            rw [IxCC.AiurBackend.StreamSlice.caseCons hne hk1 (by simp [IxCC.Src.NatMap.get?_insert]; rfl)]
            rw [firEval_bind_proj2_0 (v0 := .lit (.nat b1.toNat)) (v1 := tl1)
              (by simp [IxCC.Src.NatMap.get?_insert]) hk1]
            rw [firEval_bind_proj2_1 (v0 := .lit (.nat b1.toNat)) (v1 := tl1)
              (by simp [IxCC.Src.NatMap.get?_insert]) hk1]
            rw [firEval_bind_prim (evalRhs_natSub (m := b0.toNat) (n := 192)
              (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
            rw [firEval_bind_prim (evalRhs_natMul (m := (b0.toNat - 192)) (n := 64)
              (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
            rw [firEval_bind_prim (IxCC.AiurBackend.StreamStrings.evalWord b1
              (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
            rw [firEval_bind_prim (evalRhs_natSub (m := b1.toNat) (n := 128)
              (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
            rw [firEval_bind_prim (evalRhs_natAdd (m := (b0.toNat - 192) * 64) (n := (b1.toNat - 128))
              (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
              (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
            rw [firEval_tcall (vs := [.lit (.nat ((b0.toNat - 192) * 64 + (b1.toNat - 128))), tl1])
              (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])]
            exact ih _ ht1 (by simp at hlen; omega)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [firEval_bind_prim (evalRhs_natBlt hp (m := b0.toNat) (n := 240)
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
          rw [evalBool (b := Nat.blt b0.toNat 240) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
          cases Nat.blt b0.toNat 240 with
          | true =>
            simp only [↓reduceIte]
            unfold decode3
            cases ht0 with
            | nil hk1 =>
              rw [IxCC.AiurBackend.StreamSlice.caseNil hk1 (by simp [IxCC.Src.NatMap.get?_insert])]
              exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert])
            | @cons c1 hk1 b1 rest1 tl1 ht1 =>
              rw [IxCC.AiurBackend.StreamSlice.caseCons hne hk1 (by simp [IxCC.Src.NatMap.get?_insert]; rfl)]
              rw [firEval_bind_proj2_0 (v0 := .lit (.nat b1.toNat)) (v1 := tl1)
                (by simp [IxCC.Src.NatMap.get?_insert]) hk1]
              rw [firEval_bind_proj2_1 (v0 := .lit (.nat b1.toNat)) (v1 := tl1)
                (by simp [IxCC.Src.NatMap.get?_insert]) hk1]
              cases ht1 with
              | nil hk2 =>
                rw [IxCC.AiurBackend.StreamSlice.caseNil hk2 (by simp [IxCC.Src.NatMap.get?_insert])]
                exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert])
              | @cons c2 hk2 b2 rest2 tl2 ht2 =>
                rw [IxCC.AiurBackend.StreamSlice.caseCons hne hk2 (by simp [IxCC.Src.NatMap.get?_insert]; rfl)]
                rw [firEval_bind_proj2_0 (v0 := .lit (.nat b2.toNat)) (v1 := tl2)
                  (by simp [IxCC.Src.NatMap.get?_insert]) hk2]
                rw [firEval_bind_proj2_1 (v0 := .lit (.nat b2.toNat)) (v1 := tl2)
                  (by simp [IxCC.Src.NatMap.get?_insert]) hk2]
                rw [firEval_bind_prim (evalRhs_natSub (m := b0.toNat) (n := 224)
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                rw [firEval_bind_prim (evalRhs_natMul (m := (b0.toNat - 224)) (n := 4096)
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                rw [firEval_bind_prim (IxCC.AiurBackend.StreamStrings.evalWord b1
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
                rw [firEval_bind_prim (evalRhs_natSub (m := b1.toNat) (n := 128)
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                rw [firEval_bind_prim (evalRhs_natMul (m := (b1.toNat - 128)) (n := 64)
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                rw [firEval_bind_prim (evalRhs_natAdd (m := (b0.toNat - 224) * 4096) (n := (b1.toNat - 128) * 64)
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
                rw [firEval_bind_prim (IxCC.AiurBackend.StreamStrings.evalWord b2
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
                rw [firEval_bind_prim (evalRhs_natSub (m := b2.toNat) (n := 128)
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                rw [firEval_bind_prim (evalRhs_natAdd
                    (m := (b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64)
                    (n := (b2.toNat - 128))
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
                rw [firEval_tcall
                    (vs := [.lit (.nat ((b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64
                      + (b2.toNat - 128))), tl2])
                  (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])]
                exact ih _ ht2 (by simp at hlen; omega)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            unfold decode4
            cases ht0 with
            | nil hk1 =>
              rw [IxCC.AiurBackend.StreamSlice.caseNil hk1 (by simp [IxCC.Src.NatMap.get?_insert])]
              exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert])
            | @cons c1 hk1 b1 rest1 tl1 ht1 =>
              rw [IxCC.AiurBackend.StreamSlice.caseCons hne hk1 (by simp [IxCC.Src.NatMap.get?_insert]; rfl)]
              rw [firEval_bind_proj2_0 (v0 := .lit (.nat b1.toNat)) (v1 := tl1)
                (by simp [IxCC.Src.NatMap.get?_insert]) hk1]
              rw [firEval_bind_proj2_1 (v0 := .lit (.nat b1.toNat)) (v1 := tl1)
                (by simp [IxCC.Src.NatMap.get?_insert]) hk1]
              cases ht1 with
              | nil hk2 =>
                rw [IxCC.AiurBackend.StreamSlice.caseNil hk2 (by simp [IxCC.Src.NatMap.get?_insert])]
                exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert])
              | @cons c2 hk2 b2 rest2 tl2 ht2 =>
                rw [IxCC.AiurBackend.StreamSlice.caseCons hne hk2 (by simp [IxCC.Src.NatMap.get?_insert]; rfl)]
                rw [firEval_bind_proj2_0 (v0 := .lit (.nat b2.toNat)) (v1 := tl2)
                  (by simp [IxCC.Src.NatMap.get?_insert]) hk2]
                rw [firEval_bind_proj2_1 (v0 := .lit (.nat b2.toNat)) (v1 := tl2)
                  (by simp [IxCC.Src.NatMap.get?_insert]) hk2]
                cases ht2 with
                | nil hk3 =>
                  rw [IxCC.AiurBackend.StreamSlice.caseNil hk3 (by simp [IxCC.Src.NatMap.get?_insert])]
                  exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert])
                | @cons c3 hk3 b3 rest3 tl3 ht3 =>
                  rw [IxCC.AiurBackend.StreamSlice.caseCons hne hk3 (by simp [IxCC.Src.NatMap.get?_insert]; rfl)]
                  rw [firEval_bind_proj2_0 (v0 := .lit (.nat b3.toNat)) (v1 := tl3)
                    (by simp [IxCC.Src.NatMap.get?_insert]) hk3]
                  rw [firEval_bind_proj2_1 (v0 := .lit (.nat b3.toNat)) (v1 := tl3)
                    (by simp [IxCC.Src.NatMap.get?_insert]) hk3]
                  rw [firEval_bind_prim (evalRhs_natSub (m := b0.toNat) (n := 240)
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                  rw [firEval_bind_prim (evalRhs_natMul (m := (b0.toNat - 240)) (n := 262144)
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                  rw [firEval_bind_prim (IxCC.AiurBackend.StreamStrings.evalWord b1
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
                  rw [firEval_bind_prim (evalRhs_natSub (m := b1.toNat) (n := 128)
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                  rw [firEval_bind_prim (evalRhs_natMul (m := (b1.toNat - 128)) (n := 4096)
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                  rw [firEval_bind_prim (evalRhs_natAdd (m := (b0.toNat - 240) * 262144) (n := (b1.toNat - 128) * 4096)
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
                  rw [firEval_bind_prim (IxCC.AiurBackend.StreamStrings.evalWord b2
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
                  rw [firEval_bind_prim (evalRhs_natSub (m := b2.toNat) (n := 128)
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                  rw [firEval_bind_prim (evalRhs_natMul (m := (b2.toNat - 128)) (n := 64)
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                  rw [firEval_bind_prim (evalRhs_natAdd
                      (m := (b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096)
                      (n := (b2.toNat - 128) * 64)
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
                  rw [firEval_bind_prim (IxCC.AiurBackend.StreamStrings.evalWord b3
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
                  rw [firEval_bind_prim (evalRhs_natSub (m := b3.toNat) (n := 128)
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                  rw [firEval_bind_prim (evalRhs_natAdd
                      (m := (b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096 + (b2.toNat - 128) * 64)
                      (n := (b3.toNat - 128))
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
                  rw [firEval_tcall
                      (vs := [.lit (.nat ((b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096
                        + (b2.toNat - 128) * 64 + (b3.toNat - 128))), tl3])
                    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])]
                  exact ih _ ht3 (by simp at hlen; omega)

theorem lastChar {P : Program} {g : FunId} {fd : Fun}
    {cNil cCons cFalse cTrue : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0)])
    (hbody : LastBody P cNil cCons cFalse cTrue fd.body)
    {bs : List UInt8} {v : Val} (hv : FirByteListVal cNil.key cCons.key bs v) :
    IxCC.Fir.run P (utf8DecodeSteps bs + 2) g [v] =
      .ok (.lit (.nat (Ix.Kernel.primUtf8LastChar bs))) := by
  obtain ⟨g', fd', _, _, hbody, hf, hps, hb⟩ := hbody
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll]
  rw [firEval_tcall (vs := [.lit (.nat 65), v]) (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])]
  exact lastAux hp hne hf hps hb 65 hv bs.length (Nat.le_refl _)

/-- info: 'IxCC.AiurBackend.StreamStrings.lastChar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lastChar

end IxCC.AiurBackend.StreamStrings
