import IxCCAiur.Compression.Refine.EndToEnd.StreamWriterCalls
import IxCCAiur.Compression.Refine.EndToEnd.StreamHashWords

/-! # The two domain-separated BLAKE3 calls

Both entry points serialize the digest arguments, prefix a domain byte
and tail-call the same Stage A hash. The fixed inputs take at most 138
ticks inside the outer call.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamHashCalls

open Aiur Aiur.Generic
open IxCC.Fir (Program FunId Fun CtorInfo Code Arg Val)
open StreamWriterCalls StreamElimStageB CodecBytesBoundSound CertifiedBindings23Concrete
open IxCCAiur.IxVM.Wire IxCCAiur.IxVM.Blake3Linear
open private CertifiedBindings23.byteListLen_ofUInt8List from IxCCAiur.CertifiedBindings23

structure Hash (P : Program) where
  id : FunId
  nil : CtorInfo
  cons : CtorInfo
  out : CtorInfo
  run : ∀ v (bytes : List UInt8), FirByteListVal nil.key cons.key bytes v →
    Blake3.Pure.NativeInput bytes → bytes.length < 64 * linearBlockFuel →
    IxCC.Fir.run P (blake3LinearByteListWordsFirDepth (byteListOfUInt8List bytes)) id [v] =
      .ok (BoundLink.firDigestWords out
        (cvOfDigestWords (blake3LinearByteListWords (byteListOfUInt8List bytes))))

variable {P : Program}

def ofBinding {cert : IxCC.Fir.Shape.ShapeCert} {plan : BigNatLower.BigNatPlan}
    {F : Type} [Field F] [DecidableEq F] {d : WitnessIO.DataByteListDesc}
    {spec : StreamElimBridge.F13StageASpec} {g : FunId}
    (B : StreamHashWords.Binding P cert plan F d spec g) : Hash P :=
  ⟨g, B.cNil, B.cCons, B.cOut, B.implementation.run⟩

private theorem short (h : Hash P) (xs : List UInt8) (len : xs.length ≤ 65) :
    IxCC.Fir.run P 138 h.id [firPrependBytes h.cons xs (.ctor h.nil [])] =
      .ok (BoundLink.firDigestWords h.out
        (cvOfDigestWords (blake3LinearByteListWords (byteListOfUInt8List xs)))) := by
  have rep : FirByteListVal h.nil.key h.cons.key xs (firPrependBytes h.cons xs (.ctor h.nil [])) := by
    clear len
    induction xs with
    | nil => exact .nil rfl
    | cons x xs ih => exact .cons rfl ih
  have bound := blake3LinearByteListWords_firDepth_below_natLimit 1 (byteListOfUInt8List xs)
    (by rw [CertifiedBindings23.byteListLen_ofUInt8List]; omega) (by decide)
  exact (IxCC.Fir.run_mono P _ _).ok bound
    (h.run _ xs rep (by show xs.length < 2 ^ 64; omega) (by unfold linearBlockFuel; omega))

def Leaf (h : Hash P) (g : FunId) (cIn : CtorInfo) : Prop :=
  ∃ fd r0 stream fs rs, P.fun? g = some fd ∧ fd.params = [(0, r0)] ∧
    fd.body = .bind 1 (.call stream [.var 0])
      (.bind 2 (.ctor h.cons [.lit (.nat 0), .var 1]) (.tcall h.id [.var 2])) ∧
    P.fun? stream = some fs ∧ fs.params = [(0, rs)] ∧
    StreamBody P cIn h.nil h.cons fs.body ∧ h.nil.arity = 0 ∧ h.cons.arity = 2

def Node (h : Hash P) (g : FunId) (cL cR : CtorInfo) : Prop :=
  ∃ fd r0 r1 stream fs rs prep fp rp rt, P.fun? g = some fd ∧ fd.params = [(0, r0), (1, r1)] ∧
    fd.body = .bind 2 (.call stream [.var 1])
      (.bind 3 (.call prep [.var 0, .var 2])
        (.bind 4 (.ctor h.cons [.lit (.nat 1), .var 3]) (.tcall h.id [.var 4]))) ∧
    P.fun? stream = some fs ∧ fs.params = [(0, rs)] ∧ StreamBody P cR h.nil h.cons fs.body ∧
    P.fun? prep = some fp ∧ fp.params = [(0, rp), (1, rt)] ∧ PrependBody P cL h.cons fp.body ∧
    h.nil.arity = 0 ∧ h.cons.arity = 2

theorem Leaf.run {h : Hash P} {g : FunId} {cIn c' : CtorInfo}
    (body : Leaf h g cIn) (ws : Vector UInt32 8) (hk : c'.key = cIn.key) :
    IxCC.Fir.run P 139 g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
      .ok (BoundLink.firDigestWords h.out (cvOfDigestWords (blake3LinearByteListWords
        (byteListOfUInt8List (0 :: (Blake3.Pure.cvBytes ws).toList))))) := by
  obtain ⟨fd, _, _, _, _, hf, hp, hb, hs, hps, hbs, hn, hc⟩ := body
  rw [firRun_unfold (k := 138) hf (by simp [hp]), hp, hb]
  dsimp only [List.map, IxCC.Fir.bindAll]
  have step := digestToStream hn hc hk hs hps hbs ws
  rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
    ((IxCC.Fir.run_mono P _ _).ok (show 3 ≤ 138 by decide) step)]
  let tl := firPrependBytes h.cons (Blake3.Pure.cvBytes ws).toList (.ctor h.nil [])
  rw [firEval_bind_ctor (vs := [.lit (.nat 0), tl])
    (by simp [tl, IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hc])]
  rw [firEval_tcall (vs := [.ctor h.cons [.lit (.nat 0), tl]])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])]
  exact short h (0 :: (Blake3.Pure.cvBytes ws).toList) (by simp)

theorem Node.run {h : Hash P} {g : FunId} {cL cR cL' cR' : CtorInfo}
    (body : Node h g cL cR) (l r : Vector UInt32 8) (hl : cL'.key = cL.key) (hr : cR'.key = cR.key) :
    IxCC.Fir.run P 139 g [firDigestWordsNat cL' (l.toList.map UInt32.toNat),
      firDigestWordsNat cR' (r.toList.map UInt32.toNat)] =
      .ok (BoundLink.firDigestWords h.out (cvOfDigestWords (blake3LinearByteListWords
        (byteListOfUInt8List (1 :: ((Blake3.Pure.cvBytes l).toList ++ (Blake3.Pure.cvBytes r).toList)))))) := by
  obtain ⟨fd, _, _, _, _, _, _, _, _, _, hf, hp, hb, hs, hps, hbs, ha, hpa, hba, hn, hc⟩ := body
  rw [firRun_unfold (k := 138) hf (by simp [hp]), hp, hb]
  dsimp only [List.map, IxCC.Fir.bindAll]
  have step := digestToStream hn hc hr hs hps hbs r
  rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
    ((IxCC.Fir.run_mono P _ _).ok (show 3 ≤ 138 by decide) step)]
  let right := firPrependBytes h.cons (Blake3.Pure.cvBytes r).toList (.ctor h.nil [])
  have step' := prependDigest hc hl ha hpa hba l right
  rw [firEval_bind_call (by simp [right, IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
    ((IxCC.Fir.run_mono P _ _).ok (show 2 ≤ 138 by decide) step')]
  let tl := firPrependBytes h.cons (Blake3.Pure.cvBytes l).toList right
  rw [firEval_bind_ctor (vs := [.lit (.nat 1), tl])
    (by simp [tl, IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hc])]
  rw [firEval_tcall (vs := [.ctor h.cons [.lit (.nat 1), tl]])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])]
  have out := short h (1 :: ((Blake3.Pure.cvBytes l).toList ++ (Blake3.Pure.cvBytes r).toList)) (by simp)
  rw [firPrependBytes, firPrependBytes_append] at out
  exact out

/-- info: 'IxCC.AiurBackend.StreamHashCalls.Leaf.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Leaf.run

/-- info: 'IxCC.AiurBackend.StreamHashCalls.Node.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Node.run

end IxCC.AiurBackend.StreamHashCalls
