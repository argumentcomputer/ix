import IxCCAiur.StreamElimStageB
import IxCCAiur.CertifiedBindings23Concrete
import IxCCAiur.CertifiedBindingsCodecBytes

/-! # FIR simulation of the three stream writers

After stream elimination the untouched suffix is a FIR value. A proof for
a re-encoded list of UInt8 would constrain the metadata of every tail
constructor and the magnitude of every untouched element. These proofs
work for an arbitrary suffix and charge one call independent of its size.
-/
set_option autoImplicit false
namespace IxCC.AiurBackend.StreamWrites

open IxCC.Fir (Program FunId Fun CtorInfo Val Code Arg Env)
open CertifiedBindings23Concrete CertifiedBindingsCodecBytes
open StreamElimStageB CodecBytesBoundSound CodecPrimSpec

private theorem evalWord {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cCons : CtorInfo} {wVar tailVar outVar tmp : Nat} {cont : Code}
    {w : Nat} {tail : Val}
    (hConsAr : cCons.arity = 2)
    (hwLt : wVar < tmp) (htLt : tailVar < tmp)
    (hw : ρ.get? wVar = some (.lit (.nat w)))
    (ht : ρ.get? tailVar = some (tail)) :
    ∃ ρ',
      (∀ x < tmp, x ≠ outVar → ρ'.get? x = ρ.get? x) ∧
      ρ'.get? outVar = some (firPrependBytes cCons (encodeU32LE w) tail) ∧
      IxCC.Fir.eval P k ρ J (prependWordLECode cCons wVar tailVar outVar tmp cont) =
        IxCC.Fir.eval P k ρ' J cont := by
  have hb : ∀ x : Nat, (UInt8.ofNat (x % 256)).toNat = x % 256 := fun x => by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt x (by decide))]
  have hd1 : (w / 256) / 256 = w / 65536 := by rw [Nat.div_div_eq_div_mul]
  have hd2 : (w / 65536) / 256 = w / 16777216 := by rw [Nat.div_div_eq_div_mul]
  unfold prependWordLECode
  have hneW : wVar ≠ tmp := by omega
  have hneT0 : tailVar ≠ tmp := by omega
  have hneT1 : tailVar ≠ tmp + 1 := by omega
  have hneT2 : tailVar ≠ tmp + 2 := by omega
  have hneT3 : tailVar ≠ tmp + 3 := by omega
  have hneT4 : tailVar ≠ tmp + 4 := by omega
  have hneT5 : tailVar ≠ tmp + 5 := by omega
  have hneT6 : tailVar ≠ tmp + 6 := by omega
  rw [firEval_bind_prim (evalRhs_natMod (m := w) (n := 256) (by simp [Arg.eval, hw]) rfl)]
  rw [firEval_bind_prim (evalRhs_natDiv (m := w) (n := 256) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, hneW, hw]) rfl)]
  rw [firEval_bind_prim (evalRhs_natMod (m := w / 256) (n := 256) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
  rw [firEval_bind_prim (evalRhs_natDiv (m := w / 256) (n := 256) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_prim (evalRhs_natMod (m := (w / 256) / 256) (n := 256) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
  rw [firEval_bind_prim (evalRhs_natDiv (m := (w / 256) / 256) (n := 256) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_prim (evalRhs_natMod (m := ((w / 256) / 256) / 256) (n := 256) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
  rw [firEval_bind_ctor
        (vs := [.lit (.nat (((w / 256) / 256) / 256 % 256)), tail])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
              hneT0, hneT1, hneT2, hneT3, hneT4, hneT5, hneT6, ht])
        (by simp [hConsAr])]
  rw [firEval_bind_ctor
        (vs := [.lit (.nat ((w / 256) / 256 % 256)),
                .ctor cCons [.lit (.nat (((w / 256) / 256) / 256 % 256)), tail]])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
        (by simp [hConsAr])]
  rw [firEval_bind_ctor
        (vs := [.lit (.nat (w / 256 % 256)),
                .ctor cCons [.lit (.nat ((w / 256) / 256 % 256)),
                  .ctor cCons [.lit (.nat (((w / 256) / 256) / 256 % 256)), tail]]])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
        (by simp [hConsAr])]
  rw [firEval_bind_ctor
        (vs := [.lit (.nat (w % 256)),
                .ctor cCons [.lit (.nat (w / 256 % 256)),
                  .ctor cCons [.lit (.nat ((w / 256) / 256 % 256)),
                    .ctor cCons [.lit (.nat (((w / 256) / 256) / 256 % 256)), tail]]]])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
        (by simp [hConsAr])]
  refine ⟨_, ?_, ?_, rfl⟩
  · intro x hx hneOut
    simp [IxCC.Src.NatMap.get?_insert, hneOut,
      show x ≠ tmp by omega, show x ≠ tmp + 1 by omega, show x ≠ tmp + 2 by omega,
      show x ≠ tmp + 3 by omega, show x ≠ tmp + 4 by omega, show x ≠ tmp + 5 by omega,
      show x ≠ tmp + 6 by omega, show x ≠ tmp + 7 by omega, show x ≠ tmp + 8 by omega,
      show x ≠ tmp + 9 by omega]
  · simp [IxCC.Src.NatMap.get?_insert_self, encodeU32LE, firPrependBytes, hb, hd1, hd2]

theorem writeWord {P : Program} {g : FunId} {fd : Fun}
    {cCons : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeWriteU32Le cCons)
    (n : Nat) (tail : Val) :
    IxCC.Fir.run P 1 g [.lit (.nat n), tail] =
      .ok (firPrependBytes cCons (encodeU32LE n) tail) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeWriteU32Le]
  obtain ⟨ρ', _, hOut, hEv⟩ := evalWord (P := P) (k := 0)
    (ρ := (IxCC.Src.NatMap.leaf.insert 0 (.lit (.nat n))).insert 1 (tail))
    (J := []) (cCons := cCons) (wVar := 0) (tailVar := 1) (outVar := 2) (tmp := 10)
    (w := n) (tail := tail)
    (cont := .ret (.var 2)) hConsAr (by omega) (by omega)
    (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])
  rw [hEv]
  exact firEval_ret_var hOut

private theorem evalDigest {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cIn c' cCons : CtorInfo} {ws : Vector UInt32 8} {tail : Val}
    (hConsAr : cCons.arity = 2) (hck : c'.key = cIn.key)
    (h0 : ρ.get? 0 = some (firDigestWordsNat c' (ws.toList.map UInt32.toNat)))
    (h1 : ρ.get? 1 = some (tail)) :
    IxCC.Fir.eval P k ρ J (firCodePrependDigest cIn cCons) =
      .ok (firPrependBytes cCons (Blake3.Pure.cvBytes ws).toList tail) := by
  have hfs : (ws.toList.map UInt32.toNat).map (fun n => Val.lit (.nat n)) =
      [.lit (.nat ws[0].toNat), .lit (.nat ws[1].toNat), .lit (.nat ws[2].toNat),
       .lit (.nat ws[3].toNat), .lit (.nat ws[4].toNat), .lit (.nat ws[5].toNat),
       .lit (.nat ws[6].toNat), .lit (.nat ws[7].toNat)] := by
    apply List.ext_getElem (by simp)
    intro i hi _
    have hi8 : i < 8 := by simpa using hi
    interval_cases i <;> simp [Vector.getElem_toList]
  unfold firCodePrependDigest
  have h0' : ρ.get? 0 = some (.ctor c'
      [.lit (.nat ws[0].toNat), .lit (.nat ws[1].toNat), .lit (.nat ws[2].toNat),
       .lit (.nat ws[3].toNat), .lit (.nat ws[4].toNat), .lit (.nat ws[5].toNat),
       .lit (.nat ws[6].toNat), .lit (.nat ws[7].toNat)]) := by
    simpa [firDigestWordsNat, hfs] using h0
  rw [firEval_bind_proj h0' hck (v := .lit (.nat ws[0].toNat)) rfl]
  rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert, h0']; rfl) hck (v := .lit (.nat ws[1].toNat)) rfl]
  rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert, h0']; rfl) hck (v := .lit (.nat ws[2].toNat)) rfl]
  rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert, h0']; rfl) hck (v := .lit (.nat ws[3].toNat)) rfl]
  rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert, h0']; rfl) hck (v := .lit (.nat ws[4].toNat)) rfl]
  rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert, h0']; rfl) hck (v := .lit (.nat ws[5].toNat)) rfl]
  rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert, h0']; rfl) hck (v := .lit (.nat ws[6].toNat)) rfl]
  rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert, h0']; rfl) hck (v := .lit (.nat ws[7].toNat)) rfl]
  set ρ0 := ((((((((ρ.insert 2 (.lit (.nat ws[0].toNat))).insert 3 (.lit (.nat ws[1].toNat))).insert 4
    (.lit (.nat ws[2].toNat))).insert 5 (.lit (.nat ws[3].toNat))).insert 6 (.lit (.nat ws[4].toNat))).insert 7
    (.lit (.nat ws[5].toNat))).insert 8 (.lit (.nat ws[6].toNat))).insert 9 (.lit (.nat ws[7].toNat)))
  obtain ⟨ρ1, h1Keep, h10, hEv1⟩ := evalWord (ρ := ρ0) (cCons := cCons)
    (wVar := 9) (tailVar := 1) (outVar := 10) (tmp := 20) (w := ws[7].toNat) (tail := tail)
    hConsAr (by omega) (by omega)
    (by simp [ρ0, IxCC.Src.NatMap.get?_insert]) (by simp [ρ0, IxCC.Src.NatMap.get?_insert, h1])
  rw [hEv1]
  obtain ⟨ρ2, h2Keep, h11, hEv2⟩ := evalWord (ρ := ρ1) (cCons := cCons)
    (wVar := 8) (tailVar := 10) (outVar := 11) (tmp := 20) (w := ws[6].toNat)
    hConsAr (by omega) (by omega)
    (by rw [h1Keep 8 (by omega) (by omega)]; simp [ρ0, IxCC.Src.NatMap.get?_insert]) h10
  rw [hEv2]
  obtain ⟨ρ3, h3Keep, h12, hEv3⟩ := evalWord (ρ := ρ2) (cCons := cCons)
    (wVar := 7) (tailVar := 11) (outVar := 12) (tmp := 20) (w := ws[5].toNat)
    hConsAr (by omega) (by omega)
    (by rw [h2Keep 7 (by omega) (by omega), h1Keep 7 (by omega) (by omega)]; simp [ρ0, IxCC.Src.NatMap.get?_insert]) h11
  rw [hEv3]
  obtain ⟨ρ4, h4Keep, h13, hEv4⟩ := evalWord (ρ := ρ3) (cCons := cCons)
    (wVar := 6) (tailVar := 12) (outVar := 13) (tmp := 20) (w := ws[4].toNat)
    hConsAr (by omega) (by omega)
    (by rw [h3Keep 6 (by omega) (by omega), h2Keep 6 (by omega) (by omega),
            h1Keep 6 (by omega) (by omega)]; simp [ρ0, IxCC.Src.NatMap.get?_insert]) h12
  rw [hEv4]
  obtain ⟨ρ5, h5Keep, h14, hEv5⟩ := evalWord (ρ := ρ4) (cCons := cCons)
    (wVar := 5) (tailVar := 13) (outVar := 14) (tmp := 20) (w := ws[3].toNat)
    hConsAr (by omega) (by omega)
    (by rw [h4Keep 5 (by omega) (by omega), h3Keep 5 (by omega) (by omega),
            h2Keep 5 (by omega) (by omega), h1Keep 5 (by omega) (by omega)]; simp [ρ0, IxCC.Src.NatMap.get?_insert]) h13
  rw [hEv5]
  obtain ⟨ρ6, h6Keep, h15, hEv6⟩ := evalWord (ρ := ρ5) (cCons := cCons)
    (wVar := 4) (tailVar := 14) (outVar := 15) (tmp := 20) (w := ws[2].toNat)
    hConsAr (by omega) (by omega)
    (by rw [h5Keep 4 (by omega) (by omega), h4Keep 4 (by omega) (by omega),
            h3Keep 4 (by omega) (by omega), h2Keep 4 (by omega) (by omega),
            h1Keep 4 (by omega) (by omega)]; simp [ρ0, IxCC.Src.NatMap.get?_insert]) h14
  rw [hEv6]
  obtain ⟨ρ7, h7Keep, h16, hEv7⟩ := evalWord (ρ := ρ6) (cCons := cCons)
    (wVar := 3) (tailVar := 15) (outVar := 16) (tmp := 20) (w := ws[1].toNat)
    hConsAr (by omega) (by omega)
    (by rw [h6Keep 3 (by omega) (by omega), h5Keep 3 (by omega) (by omega),
            h4Keep 3 (by omega) (by omega), h3Keep 3 (by omega) (by omega),
            h2Keep 3 (by omega) (by omega), h1Keep 3 (by omega) (by omega)]; simp [ρ0, IxCC.Src.NatMap.get?_insert]) h15
  rw [hEv7]
  obtain ⟨ρ8, _, h17, hEv8⟩ := evalWord (ρ := ρ7) (cCons := cCons)
    (wVar := 2) (tailVar := 16) (outVar := 17) (tmp := 20) (w := ws[0].toNat)
    hConsAr (by omega) (by omega)
    (by rw [h7Keep 2 (by omega) (by omega), h6Keep 2 (by omega) (by omega),
            h5Keep 2 (by omega) (by omega), h4Keep 2 (by omega) (by omega),
            h3Keep 2 (by omega) (by omega), h2Keep 2 (by omega) (by omega),
            h1Keep 2 (by omega) (by omega)]; simp [ρ0, IxCC.Src.NatMap.get?_insert]) h16
  rw [hEv8, firEval_ret_var h17, cvBytes_toList_eq_encodeU32LE]
  simp only [firPrependBytes_append]

theorem prependDigest {P : Program} {g : FunId} {fd : Fun}
    {cIn c' cCons : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hConsAr : cCons.arity = 2) (hck : c'.key = cIn.key)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodePrependDigest cIn cCons)
    (ws : Vector UInt32 8) (tail : Val) :
    IxCC.Fir.run P 1 g
        [firDigestWordsNat c' (ws.toList.map UInt32.toNat), tail] =
      .ok (firPrependBytes cCons (Blake3.Pure.cvBytes ws).toList tail) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll]
  exact evalDigest hConsAr hck
    (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])

theorem digestToStream {P : Program} {g : FunId} {fd : Fun}
    {cIn c' cNil cCons : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hNilAr : cNil.arity = 0) (hConsAr : cCons.arity = 2) (hck : c'.key = cIn.key)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeDigestToStream cIn cNil cCons)
    (ws : Vector UInt32 8) :
    IxCC.Fir.run P 1 g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
      .ok (firPrependBytes cCons (Blake3.Pure.cvBytes ws).toList (.ctor cNil [])) := by
  have he := firPrependBytes_firByteList cNil cCons (Blake3.Pure.cvBytes ws).toList []
  rw [List.append_nil] at he
  exact (firRun_digestToStream hNilAr hConsAr hck hfun hparams hbody ws).trans (congrArg _ he.symm)

end IxCC.AiurBackend.StreamWrites
