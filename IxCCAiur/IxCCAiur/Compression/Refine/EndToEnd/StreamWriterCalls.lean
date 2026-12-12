import IxCCAiur.Compression.Refine.EndToEnd.StreamWrites

/-! # Stream writers that call their helper functions

The generated program keeps the word and digest routines as calls.
The three entry bodies have call depths one, two and three. Passing an
arbitrary tail to each helper preserves its actual constructor metadata.
Only the input digest's constructor key is used for the projections. -/

set_option autoImplicit false
namespace IxCC.AiurBackend.StreamWriterCalls

open IxCC.Fir (Program FunId Fun CtorInfo Val Code Arg Env)
open CertifiedBindings23Concrete CertifiedBindingsCodecBytes
open StreamElimStageB CodecBytesBoundSound CodecPrimSpec
open private IxCC.AiurBackend.StreamWrites.evalWord
  from IxCCAiur.Compression.Refine.EndToEnd.StreamWrites

def wordCode (cCons : CtorInfo) : Code :=
  prependWordLECode cCons 0 1 12 2 (.ret (.var 12))

/-- The eight projections are followed by seven calls and one tail call. -/
def prependCode (cIn : CtorInfo) (write : FunId) : Code :=
  .bind 2 (.proj 0 cIn.key 0) <|
  .bind 3 (.proj 0 cIn.key 1) <|
  .bind 4 (.proj 0 cIn.key 2) <|
  .bind 5 (.proj 0 cIn.key 3) <|
  .bind 6 (.proj 0 cIn.key 4) <|
  .bind 7 (.proj 0 cIn.key 5) <|
  .bind 8 (.proj 0 cIn.key 6) <|
  .bind 9 (.proj 0 cIn.key 7) <|
  .bind 10 (.call write [.var 9, .var 1]) <|
  .bind 11 (.call write [.var 8, .var 10]) <|
  .bind 12 (.call write [.var 7, .var 11]) <|
  .bind 13 (.call write [.var 6, .var 12]) <|
  .bind 14 (.call write [.var 5, .var 13]) <|
  .bind 15 (.call write [.var 4, .var 14]) <|
  .bind 16 (.call write [.var 3, .var 15]) <|
  .tcall write [.var 2, .var 16]

/-- Look up the word writer actually called in this body. -/
def PrependBody (P : Program) (cIn cCons : CtorInfo) (body : Code) : Prop :=
  ∃ g fd r0 r1, body = prependCode cIn g ∧ P.fun? g = some fd ∧
    fd.params = [(0, r0), (1, r1)] ∧ fd.body = wordCode cCons

/-- The stream constructor calls the same digest writer with an empty tail. -/
def StreamBody (P : Program) (cIn cNil cCons : CtorInfo) (body : Code) : Prop :=
  ∃ g fd r0 r1, body = .bind 1 (.ctor cNil []) (.tcall g [.var 0, .var 1]) ∧
    P.fun? g = some fd ∧ fd.params = [(0, r0), (1, r1)] ∧ PrependBody P cIn cCons fd.body

theorem writeWord {P : Program} {g : FunId} {fd : Fun}
    {cCons : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = wordCode cCons)
    (n : Nat) (tail : Val) :
    IxCC.Fir.run P 1 g [.lit (.nat n), tail] =
      .ok (firPrependBytes cCons (encodeU32LE n) tail) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, wordCode]
  obtain ⟨ρ', _, hOut, hEv⟩ := IxCC.AiurBackend.StreamWrites.evalWord (P := P) (k := 0)
    (ρ := (IxCC.Src.NatMap.leaf.insert 0 (.lit (.nat n))).insert 1 (tail))
    (J := []) (cCons := cCons) (wVar := 0) (tailVar := 1) (outVar := 12) (tmp := 2)
    (w := n) (tail := tail)
    (cont := .ret (.var 12)) hConsAr (by omega) (by omega)
    (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])
  rw [hEv]
  exact firEval_ret_var hOut

set_option maxHeartbeats 1200000 in
private theorem evalDigest {P : Program} {write : FunId} {fd : Fun} {r0 r1 : IxCC.Fir.Rep} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cIn c' cCons : CtorInfo} {ws : Vector UInt32 8} {tail : Val}
    (hfun : P.fun? write = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)]) (hbody : fd.body = wordCode cCons)
    (hConsAr : cCons.arity = 2) (hck : c'.key = cIn.key)
    (h0 : ρ.get? 0 = some (firDigestWordsNat c' (ws.toList.map UInt32.toNat)))
    (h1 : ρ.get? 1 = some (tail)) :
    IxCC.Fir.eval P 1 ρ J (prependCode cIn write) =
      .ok (firPrependBytes cCons (Blake3.Pure.cvBytes ws).toList tail) := by
  have hfs : (ws.toList.map UInt32.toNat).map (fun n => Val.lit (.nat n)) =
      [.lit (.nat ws[0].toNat), .lit (.nat ws[1].toNat), .lit (.nat ws[2].toNat),
       .lit (.nat ws[3].toNat), .lit (.nat ws[4].toNat), .lit (.nat ws[5].toNat),
       .lit (.nat ws[6].toNat), .lit (.nat ws[7].toNat)] := by
    apply List.ext_getElem (by simp)
    intro i hi _
    have hi8 : i < 8 := by simpa using hi
    interval_cases i <;> simp [Vector.getElem_toList]
  unfold prependCode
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
  let tail7 := firPrependBytes cCons (encodeU32LE ws[7].toNat) tail
  let tail6 := firPrependBytes cCons (encodeU32LE ws[6].toNat) tail7
  let tail5 := firPrependBytes cCons (encodeU32LE ws[5].toNat) tail6
  let tail4 := firPrependBytes cCons (encodeU32LE ws[4].toNat) tail5
  let tail3 := firPrependBytes cCons (encodeU32LE ws[3].toNat) tail4
  let tail2 := firPrependBytes cCons (encodeU32LE ws[2].toNat) tail3
  let tail1 := firPrependBytes cCons (encodeU32LE ws[1].toNat) tail2
  rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, h1])
    (writeWord hConsAr hfun hparams hbody ws[7].toNat tail)]
  rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl)
    (writeWord hConsAr hfun hparams hbody ws[6].toNat tail7)]
  rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl)
    (writeWord hConsAr hfun hparams hbody ws[5].toNat tail6)]
  rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl)
    (writeWord hConsAr hfun hparams hbody ws[4].toNat tail5)]
  rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl)
    (writeWord hConsAr hfun hparams hbody ws[3].toNat tail4)]
  rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl)
    (writeWord hConsAr hfun hparams hbody ws[2].toNat tail3)]
  rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl)
    (writeWord hConsAr hfun hparams hbody ws[1].toNat tail2)]
  rw [firEval_tcall (vs := [.lit (.nat ws[0].toNat), tail1])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl),
    writeWord hConsAr hfun hparams hbody, cvBytes_toList_eq_encodeU32LE]
  simp only [firPrependBytes_append]
  rfl

theorem prependDigest {P : Program} {g : FunId} {fd : Fun}
    {cIn c' cCons : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hConsAr : cCons.arity = 2) (hck : c'.key = cIn.key)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : PrependBody P cIn cCons fd.body)
    (ws : Vector UInt32 8) (tail : Val) :
    IxCC.Fir.run P 2 g
        [firDigestWordsNat c' (ws.toList.map UInt32.toNat), tail] =
      .ok (firPrependBytes cCons (Blake3.Pure.cvBytes ws).toList tail) := by
  obtain ⟨write, fdw, _, _, hbody, hw, hp, hb⟩ := hbody
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll]
  exact evalDigest hw hp hb hConsAr hck
    (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])

theorem digestToStream {P : Program} {g : FunId} {fd : Fun}
    {cIn c' cNil cCons : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hNilAr : cNil.arity = 0) (hConsAr : cCons.arity = 2) (hck : c'.key = cIn.key)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : StreamBody P cIn cNil cCons fd.body)
    (ws : Vector UInt32 8) :
    IxCC.Fir.run P 3 g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
      .ok (firPrependBytes cCons (Blake3.Pure.cvBytes ws).toList (.ctor cNil [])) := by
  obtain ⟨prep, fdp, _, _, hbody, hw, hp, hb⟩ := hbody
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll]
  rw [firEval_bind_ctor (vs := []) rfl (by simp [hNilAr])]
  rw [firEval_tcall (vs := [firDigestWordsNat c' (ws.toList.map UInt32.toNat), .ctor cNil []])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])]
  exact prependDigest hConsAr hck hw hp hb ws _

/-- info: 'IxCC.AiurBackend.StreamWriterCalls.writeWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms writeWord

/-- info: 'IxCC.AiurBackend.StreamWriterCalls.prependDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prependDigest

/-- info: 'IxCC.AiurBackend.StreamWriterCalls.digestToStream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digestToStream

end IxCC.AiurBackend.StreamWriterCalls
