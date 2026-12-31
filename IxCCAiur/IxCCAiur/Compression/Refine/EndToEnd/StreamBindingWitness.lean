import IxCCAiur.Compression.Refine.EndToEnd.StreamHashChecks
import IxCCAiur.Compression.Refine.EndToEnd.StreamScalarSound

/-! # A positive stream-binding fixture

The low-range Unicode guard dispatches to the actual UTF-8 encoder. Its output is the
nonempty FIR byte list consumed by the hash implementation in this example. The hash
uses the legacy Stage A eight-word layout internal to the stream-binding contract.
This fixture makes no assertion about the 16-word public claim or the deployed
binding roster. -/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

namespace Refine.EndToEnd.StreamBindingWitness

open IxCC.AiurBackend
open StreamBlake
open StreamHashWords (Candidate)
open IxCC.Fir (Program Fun CtorInfo)
open IxCC.Fir.Shape (ShapeCert)
open WitnessIO (DataByteListDesc)
open StreamElimBridge (F13StageASpec)

def layout : StreamBlake.Layout :=
  { StreamHashWords.pinned.layout with
    hash := 0, loop := 1, take := 2, comp := 3, merge := 4, finish := 5, fallback := 6 }

def candidate : Candidate :=
  ⟨layout, 7, 0, 1, 0, 1, 2, Lower.natLimit⟩

private def makeFun (i : Nat) (params : List IxCC.Fir.Rep) (body : IxCC.Fir.Code) : Fun :=
  { key := .const i default, params := params.zipIdx.map fun (r, j) => (j, r), body }

def encoder : Fun :=
  makeFun 9 [.word, .obj] (StreamStrings.encodeCode layout.cc layout.cf layout.ct)

/-- A real call site for the encoder. The successful branch proves the scalar is
below the surrogate range before making a tail call. -/
def caller : Fun :=
  makeFun 10 [.word, .obj] <|
    .bind 2 (.prim .natBlt [.var 0, .lit (.nat 55296)]) <|
      .case 2 [.mk layout.ct.key (.tcall 9 [.var 0, .var 1]),
               .mk layout.cf.key (.ret (.var 1))] none

def program : Program :=
  let l := layout
  let fs : IxCC.Src.NatMap Fun := IxCC.Src.NatMap.leaf
    |>.insert 0 (makeFun 0 [.obj] (hashCode l))
    |>.insert 1 (makeFun 1 [.word, .obj, .word, .word, .obj, .obj] (loopCode l))
    |>.insert 2 (makeFun 2 [.obj] (wordCode l))
    |>.insert 3 (makeFun 3 [.obj, .obj, .word, .word, .word] (compressCode l.cd l.cb 7))
    |>.insert 4 (makeFun 4 [.word, .obj, .obj] (mergeCode l))
    |>.insert 5 (makeFun 5 [.obj, .obj, .obj] (finalizeCode l))
    |>.insert 6 (makeFun 6 [.obj, .word, .word, .word, .word, .word, .obj, .obj, .obj] (.ret (.var 6)))
    |>.insert 7 (makeFun 7 [.obj, .obj] (roundCode l.cb))
    |>.insert 8 (makeFun 8 [.word] (.bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1))))
    |>.insert 9 encoder
    |>.insert 10 caller
  { funs := fs, size := 11, exports := [0, 8, 10]
    ctors := [l.cn, l.cc, l.cd, l.cf, l.ct, l.sn, l.sc, l.cb, l.cw].map fun c =>
      ⟨c.key, c.tag, c.arity⟩
    known := {
      boolFalse := some l.cf.key, boolTrue := some l.ct.key,
      listNil := some l.cn.key, listCons := some l.cc.key,
      natZero := some l.z, natSucc := some l.u } }

def cert : ShapeCert :=
  { funs := IxCC.Src.NatMap.leaf
      |>.insert 0 { params := [.data 0], ret := .data 1, vars := IxCC.Src.NatMap.leaf.insert 0 (.data 0) }
      |>.insert 8 { params := [.nat], ret := .nat, vars := (IxCC.Src.NatMap.leaf.insert 0 .nat).insert 1 .nat }
      |>.insert 9 { params := [.nat, .data 0], ret := .data 0, vars := (IxCC.Src.NatMap.leaf.insert 0 .nat).insert 1 (.data 0) }
      |>.insert 10 { params := [.nat, .data 0], ret := .data 0, vars := (IxCC.Src.NatMap.leaf.insert 0 .nat).insert 1 (.data 0) }
    datas := [
      { ind := 0, params := [], struct := false,
        ctors := [(layout.cn.key, []), (layout.cc.key, [.nat, .data 0])] },
      { ind := 1, params := [], struct := true,
        ctors := [(layout.cd.key, List.replicate 8 .nat)] }] }

def plan : BigNatLower.BigNatPlan :=
  { bigVars := {(8, 0), (8, 1)}, bigRets := {8} }

def bytes : DataByteListDesc := StreamHashWords.byteDesc candidate
def spec : F13StageASpec := ⟨Lower.funName 0, "xs", StreamHashWords.digestDesc candidate⟩

private abbrev work := StructuredEntry.functionsOnly program

private theorem zeroDigits : Lower.natDigits 0 = ['0'] := by rw [Lower.natDigits]; rfl
private theorem oneDigits : Lower.natDigits 1 = ['1'] := by rw [Lower.natDigits]; rfl

/-- The declared byte-list input passes the implementation layout check. -/
theorem checkInput :
    StreamHashWords.checkInput work cert candidate = true := by
  unfold StreamHashWords.checkInput
  simp only [candidate, layout, StreamHashWords.pinned, Lower.ctorNameOf, zeroDigits, oneDigits]
  decide +kernel

theorem checkImpl : StreamHashWords.checkImplementation work 0 layout 7 = true := by
  decide +kernel

theorem checkOutput : StreamHashWords.checkOutput work cert candidate = true := by
  decide +kernel

open CertifiedBindings23Concrete in
theorem increment :
    IxCC.Fir.run program 1 8 [.lit (.nat (2 ^ 70))] = .ok (.lit (.nat (2 ^ 70 + 1))) := by
  have lookup : program.fun? 8 =
      some (makeFun 8 [.word] (.bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1)))) := by
    simp [program, IxCC.Fir.Program.fun?, IxCC.Src.NatMap.get?_insert]
  rw [firRun_unfold lookup (by rfl)]
  dsimp only [makeFun]
  rw [firEval_bind_prim (evalRhs_natAdd (m := 2 ^ 70) (n := 1)
    (by simp [IxCC.Fir.bindAll, IxCC.Fir.Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
  exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])

theorem encoderPins :
    StreamBindings.ScalarEncoder.checkPins work layout.cf layout.ct = true := by decide +kernel

theorem encoded (cp : Nat) (tail : IxCC.Fir.Val) :
    IxCC.Fir.run work 1 9 [.lit (.nat cp), tail] =
      .ok (StreamElimStageB.firPrependBytes layout.cc (Ix.Kernel.primUtf8EncodePrepend cp []) tail) := by
  have hfun : work.fun? 9 = some encoder := by
    simp [work, StructuredEntry.functionsOnly, program, IxCC.Fir.Program.fun?, IxCC.Src.NatMap.get?_insert]
  exact StreamStrings.encode (StreamBindings.ScalarEncoder.pins_of_check encoderPins)
    (by rfl) hfun (r0 := .word) (r1 := .obj) rfl rfl cp tail

def empty : IxCC.Fir.Val := .ctor layout.cn []
def utf8A : IxCC.Fir.Val := .ctor layout.cc [.lit (.nat 65), empty]

theorem guarded : ScalarGuard.Allowed 9 9 [.lit (.nat 65), empty] := by
  exact fun _ => ⟨65, empty, rfl, by decide +kernel⟩

theorem runEncoder : IxCC.Fir.run work 1 9 [.lit (.nat 65), empty] = .ok utf8A := by
  exact encoded 65 empty

theorem encoderFits : ScalarGuard.checkProgram work 9 layout.ct.key = true := by decide +kernel

open CertifiedBindings23Concrete in
theorem runCaller :
    IxCC.Fir.run work 2 10 [.lit (.nat 65), empty] = .ok utf8A := by
  have hp := StreamBindings.ScalarEncoder.pins_of_check encoderPins
  have hfun : work.fun? 10 = some caller := by
    simp [work, StructuredEntry.functionsOnly, program, IxCC.Fir.Program.fun?, IxCC.Src.NatMap.get?_insert_self]
  rw [firRun_unfold hfun (by rfl)]
  dsimp only [caller, makeFun]
  rw [firEval_bind_prim (evalRhs_natBlt hp (m := 65) (n := 55296)
    (by simp [IxCC.Fir.bindAll, IxCC.Fir.Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_case_bool hp (b := true) (by simp [IxCC.Src.NatMap.get?_insert_self, show Nat.blt 65 55296 = true by decide])]
  simp only [↓reduceIte]
  rw [firEval_tcall (vs := [.lit (.nat 65), empty])
    (by simp [IxCC.Fir.evalArgs, IxCC.Fir.Arg.eval, IxCC.Fir.bindAll, IxCC.Src.NatMap.get?_insert])]
  exact runEncoder

open IxCCAiur.IxVM.Blake3Linear
open IxCCAiur.IxVM.Wire (byteListOfUInt8List)
open CodecBytesBoundSound (FirByteListVal)

/-- Successful evaluation of the checked implementation on a nonempty byte list. -/
theorem runOne :
    let input := byteListOfUInt8List [65]
    IxCC.Fir.run work (blake3LinearByteListWordsFirDepth input) 0
      [.ctor layout.cc [.lit (.nat 65), .ctor layout.cn []]] =
      .ok (BoundLink.firDigestWords layout.cd
        (cvOfDigestWords (blake3LinearByteListWords input))) := by
  have impl := StreamHashWords.checkImplementation_sound checkImpl
  exact impl.run _ [65] (.cons rfl (.nil rfl)) (by unfold Blake3.Pure.NativeInput; decide +kernel) (by decide +kernel)

/-- The argument passing the guard, returned byte list, and hash input are
the same FIR values throughout. -/
theorem nonempty_guarded_stream :
    Nonempty
      (ScalarGuard.checkProgram work 9 layout.ct.key = true ∧
       ScalarGuard.Allowed 9 9 [.lit (.nat 65), empty] ∧
       StreamHashWords.checkImplementation work 0 layout 7 = true ∧
       StreamHashWords.checkInput work cert candidate = true ∧
       StreamHashWords.checkOutput work cert candidate = true ∧
       ∃ v : IxCC.Fir.Val,
         IxCC.Fir.run work 2 10 [.lit (.nat 65), empty] = .ok v ∧
         FirByteListVal layout.cn.key layout.cc.key [65] v ∧
         IxCC.Fir.run work (blake3LinearByteListWordsFirDepth (byteListOfUInt8List [65])) 0 [v] =
           .ok (BoundLink.firDigestWords layout.cd
             (cvOfDigestWords (blake3LinearByteListWords (byteListOfUInt8List [65]))))) :=
  ⟨encoderFits, guarded, checkImpl, checkInput, checkOutput, utf8A, runCaller,
    .cons rfl (.nil rfl), runOne⟩

/-- info: 'Refine.EndToEnd.StreamBindingWitness.nonempty_guarded_stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_guarded_stream

end Refine.EndToEnd.StreamBindingWitness
