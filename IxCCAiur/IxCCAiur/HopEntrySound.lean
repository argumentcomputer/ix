import IxCCAiur.CertifiedPassChain
import IxCCAiur.CompiledSourceLink

/-! # Compiler soundness of a compiled fixed-hop entry

A fixed-hop entry is built as a structured recursive-verifier entry under its own public alias
(`FixedHop::verify_root`): the certified-build gate (`CertifiedEntryGate.entryChecks_implies*`)
yields `CertifiedEntryLinked (recursiveAbi entry) front i`. Its source root is a Lean function
`f` of two digests and three byte lists (`verifyFixedHopWith pinned`, or a variant with more
checks), and `RootSatOf` states that the source program evaluates the root to `f`.

`entry_eval_sound_of_rootSat` composes `CertifiedEntryLinked.fir_sound` (FIR level), the
structured source alignment of the recursive ABI, the backward lifts through
`ConstFoldStep`, `DeadJpStep`, `FirChain` and `Recheck.runFir`, and `RootSatOf`: every accepting
call of the entry on `(a, b)` is a run of `f` on the unpacked digests and three byte streams of
length below `2 ^ 32`, returning `1`.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.HopEntrySound

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCC.Translate (EvC FunQ AllR RNat run_ok_of_evC run_unique)
open RecursiveFirInput (SourceCtors PublicWords srcDigest srcBytes CtorSlot BytesLayout
  ctorMatchesStructured structuredVal_con_of_matches sourceLayoutOk)
open StarkWire (Digest32Words ByteList)
open Ix.Cert.IxVMBridge (Digest8)
open IxVM.Refinement (digestValue)
open CompiledSourceLink
open CertifiedPassChain

/-- Root satisfaction for a root function `f` of two digests and three byte lists: evaluating
constant `cid` in `P` on related arguments terminates with the literal `f sd cd vk claims proof`.
`CompiledSourceLink.RecursiveRootSat` is the instance `f = VerifierEntries.verifyRecursive`. -/
def RootSatOf (P : Src.Program) (cid : Src.CId) (ctors : SourceCtors)
    (f : Digest32Words → Digest32Words → ByteList → ByteList → ByteList → Nat) : Prop :=
  ∀ (sd cd : Digest32Words) (vk claims proof : ByteList),
    EvC P [] cid
      (FunQ P
        [relDigest ctors sd, relDigest ctors cd,
         relByteList ctors vk, relByteList ctors claims, relByteList ctors proof]
        (RNat (f sd cd vk claims proof)))

/-- `CompiledSourceLink.verifyRecursive_eq_one_of_src_run` for any root function `f`. -/
theorem eq_one_of_src_run {front : Recheck.FrontFir} {cid : Src.CId} {ctors : SourceCtors}
    {f : Digest32Words → Digest32Words → ByteList → ByteList → ByteList → Nat}
    (hsat : RootSatOf front.src cid ctors f)
    {a b : Digest8} {ns nc : List Nat} {kb cb pb : List UInt8}
    (ha : PublicWords (F := CompiledSourceLink.F) (digestValue a) ns)
    (hb : PublicWords (F := CompiledSourceLink.F) (digestValue b) nc)
    (hsrc :
      let args := [srcDigest ctors ns, srcDigest ctors nc,
        srcBytes ctors kb, srcBytes ctors cb, srcBytes ctors pb]
      ((∃ k' v, Src.run front.src k' cid args = .ok v ∧ front.srcObs v = some (.nat 1)) ∨
        ∃ k', Src.run front.src k' cid args = .stuck)) :
    f (digest32OfDigest8 a) (digest32OfDigest8 b)
      (WireBridge.ofBytes kb) (WireBridge.ofBytes cb) (WireBridge.ofBytes pb) = 1 := by
  have ⟨hns, _⟩ := publicWords_digestValue_eq ha
  have ⟨hnc, _⟩ := publicWords_digestValue_eq hb
  have hev := hsat (digest32OfDigest8 a) (digest32OfDigest8 b)
    (WireBridge.ofBytes kb) (WireBridge.ofBytes cb) (WireBridge.ofBytes pb)
  have hargs : AllR
      [relDigest ctors (digest32OfDigest8 a), relDigest ctors (digest32OfDigest8 b),
       relByteList ctors (WireBridge.ofBytes kb), relByteList ctors (WireBridge.ofBytes cb),
       relByteList ctors (WireBridge.ofBytes pb)]
      [srcDigest ctors ns, srcDigest ctors nc,
       srcBytes ctors kb, srcBytes ctors cb, srcBytes ctors pb] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
    · simp [relDigest, hns]
    · simp [relDigest, hnc]
    · simp [relByteList, srcByteList_ofBytes]
    · simp [relByteList, srcByteList_ofBytes]
    · simp [relByteList, srcByteList_ofBytes]
  obtain ⟨k0, w, hok0, hw⟩ := run_ok_of_evC hev hargs
  rcases hsrc with ⟨k', v, hrun', hobs⟩ | ⟨k', hstuck⟩
  · have heq := run_unique hok0 hrun' (by intro h; cases h)
    injection heq with hv
    rw [hv, hw] at hobs
    have hlit : front.srcObs (.lit (f (digest32OfDigest8 a) (digest32OfDigest8 b)
        (WireBridge.ofBytes kb) (WireBridge.ofBytes cb) (WireBridge.ofBytes pb))) =
      some (.nat (f (digest32OfDigest8 a) (digest32OfDigest8 b) (WireBridge.ofBytes kb)
        (WireBridge.ofBytes cb) (WireBridge.ofBytes pb))) := rfl
    rw [hlit] at hobs
    exact IxCC.Sem.Obs.nat.inj (Option.some.inj hobs)
  · have hbad := run_unique hok0 hstuck (by intro h; cases h)
    cases hbad

private theorem bytesAligned {front : Recheck.FrontFir} {P : Fir.Program} {b : BytesLayout}
    {keys : SourceCtors}
    (n : ctorMatchesStructured front P keys.nil b.list.idxNil 0 = true)
    (c : ctorMatchesStructured front P keys.cons b.list.idxCons 2 = true) (bs : List UInt8) :
    Recheck.StructuredVal front (srcBytes keys bs) (StructuredEntry.encodeBytes P b.list bs) := by
  induction bs with
  | nil => exact structuredVal_con_of_matches n [] [] (.nil front) rfl
  | cons v bs ih =>
    exact structuredVal_con_of_matches c [] [] (.cons_nat v.toNat (.cons ih (.nil front))) rfl

private theorem digestAligned {front : Recheck.FrontFir} {P : Fir.Program} {s : CtorSlot}
    {keys : SourceCtors}
    (c : ctorMatchesStructured front P keys.digest s.index 8 = true) {ns : List Nat}
    (len : ns.length = 8) :
    Recheck.StructuredVal front (srcDigest keys ns) (RecursiveFirInput.encodeDigest P s ns) :=
  structuredVal_con_of_matches c [] [] (.ofNats front ns) (by simpa using len)

private theorem publicWordsLength {pub : SourceValue CompiledSourceLink.F} {ns : List Nat}
    (h : PublicWords pub ns) : ns.length = 8 := by
  have := h.length_eq
  simpa using this.symm

/-- **Source soundness of a certified recursive-ABI entry, with the source arguments named**: an
accepting call of `entry` on `(a, b)` gives the public words of `a` and `b`, three byte streams
below `2 ^ 32`, and a source run of the root on exactly the structured source arguments that
returns observation `1` or is stuck. -/
theorem entry_source_sound {entry : String} {front : Driver.Front} {i : Nat}
    (c : CertifiedEntryLinked (recursiveAbi entry) front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (covered : c.levels.CoveredFO front.cfg front.cert i 5)
    {sys claim : SourceValue CompiledSourceLink.F} {h h' : Heap CompiledSourceLink.F}
    (ev : EvalFn c.linked.prepared.environment.source.world entry [sys, claim] h (.tuple []) h') :
    ∃ (ns nc : List Nat) (k cl p : List UInt8),
      k.length < 2 ^ 32 ∧ cl.length < 2 ^ 32 ∧ p.length < 2 ^ 32 ∧
      PublicWords sys ns ∧ PublicWords claim nc ∧
      let args := [srcDigest c.srcWit ns, srcDigest c.srcWit nc,
        srcBytes c.srcWit k, srcBytes c.srcWit cl, srcBytes c.srcWit p]
      ((∃ k' v, Src.run c.levels.src k' c.sourceId args = .ok v ∧
          c.levels.srcObs v = some (.nat 1)) ∨
        ∃ k', Src.run c.levels.src k' c.sourceId args = .stuck) := by
  obtain ⟨vals, mid, steps, obs, valsOk, hrun⟩ := c.fir_sound ev
  obtain ⟨d, slot, bl, ns, nc, k, cl, p, hlay, hres, _, hk, hc, hp, pubS, pubC, hvals⟩ := obs
  have hok := c.sourceOk
  simp only [recursiveAbi, recursiveSrcCheck, hlay, hres] at hok
  simp only [sourceLayoutOk, Bool.and_eq_true] at hok
  obtain ⟨⟨dm, nm⟩, cm⟩ := hok
  have aligned : Recheck.StructuredArgs c.levels
      [srcDigest c.srcWit ns, srcDigest c.srcWit nc, srcBytes c.srcWit k, srcBytes c.srcWit cl,
        srcBytes c.srcWit p] vals := by
    rw [hvals]
    exact .cons (digestAligned dm (publicWordsLength pubS))
      (.cons (digestAligned dm (publicWordsLength pubC))
        (.cons (bytesAligned nm cm k)
          (.cons (bytesAligned nm cm cl)
            (.cons (bytesAligned nm cm p) (.nil _)))))
  refine ⟨ns, nc, k, cl, p, hk, hc, hp, pubS, pubC, ?_⟩
  have hrunJp := c.constFoldStep.run_backward valsOk hrun
  rw [StructuredEntry.functionsOnly, StructuredEntry.run_withExports] at hrunJp
  have hrunBase := c.deadJpStep.run_backward hrunJp
  have hchainAny : FirPassCompose.FirChain c.levels.fir c.P1 c.P2 c.P3 c.PBase
      c.fplan (steps + ConstFoldProof.constFoldFuelSlack c.opts.constFold) c.isDead c.origOf :=
    ⟨Or.inl hNoFuel, c.firChain.dead, c.firChain.poly, c.firChain.split⟩
  have r0 := FirPassCompose.evalCall_firChain_lit hchainAny (Nat.le_refl _) c.retained
    (List.mem_of_getElem? c.exported) hrunBase
  have hcov : c.levels.CoveredFO front.cfg front.cert i vals.length := by
    rw [hvals]; exact covered
  exact Recheck.front_fir_structured_backward c.rechecked c.sourceRoot c.exported
    aligned hcov r0

/-- **Compiled entry to Lean root function**: for a certified build of a recursive-ABI entry
whose source root evaluates to `f` (`RootSatOf`), every accepting call of the entry on public
digests `(a, b)` is a run of `f` on `digest32OfDigest8 a`, `digest32OfDigest8 b` and three byte
streams of length below `2 ^ 32`, returning `1`. -/
theorem entry_eval_sound_of_rootSat {entry : String} {front : Driver.Front} {i : Nat}
    (c : CertifiedEntryLinked (recursiveAbi entry) front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (covered : c.levels.CoveredFO front.cfg front.cert i 5)
    {f : Digest32Words → Digest32Words → ByteList → ByteList → ByteList → Nat}
    (hsat : RootSatOf c.levels.src c.sourceId c.srcWit f)
    {a b : Digest8} {h h' : Heap CompiledSourceLink.F}
    (ev : EvalFn c.linked.prepared.environment.source.world entry
      [digestValue a, digestValue b] h (.tuple []) h') :
    ∃ (kb cb pb : List UInt8),
      kb.length < 2 ^ 32 ∧ cb.length < 2 ^ 32 ∧ pb.length < 2 ^ 32 ∧
      f (digest32OfDigest8 a) (digest32OfDigest8 b)
        (WireBridge.ofBytes kb) (WireBridge.ofBytes cb) (WireBridge.ofBytes pb) = 1 := by
  obtain ⟨ns, nc, kb, cb, pb, hk, hc, hp, pubA, pubB, hsrc⟩ :=
    entry_source_sound c hNoFuel covered ev
  exact ⟨kb, cb, pb, hk, hc, hp, eq_one_of_src_run hsat pubA pubB hsrc⟩

/-! ## Discharging the per-build premises -/

/-- `FunQ` is antitone in its argument predicates and monotone in its result predicate. -/
theorem funQ_weaken {P : Src.Program} {q q' : Src.Value → Prop} (hq : ∀ v, q v → q' v)
    {qs' qs : List (Src.Value → Prop)}
    (hs : List.Forall₂ (fun a b => ∀ v, a v → b v) qs' qs) :
    ∀ {fv : Src.Value}, FunQ P qs q fv → FunQ P qs' q' fv := by
  induction hs with
  | nil => intro fv h; exact hq fv h
  | cons ha _ ih =>
    intro fv h s hs
    obtain ⟨k, w, hap, hw⟩ := h s (IxCC.Translate.SlotQ.mono hs ha)
    exact ⟨k, w, hap, ih hw⟩

/-- `RootSatOf` from a root theorem in the form `ixcc_sat` generates: any digest relation `Rd`
and byte-list relation `Rb` that hold at the source encodings with constructors `ctors` give
root satisfaction for those constructors. -/
theorem rootSatOf_of_evC {P : Src.Program} {cid : Src.CId} {ctors : SourceCtors}
    {f : Digest32Words → Digest32Words → ByteList → ByteList → ByteList → Nat}
    (Rd : Digest32Words → Src.Value → Prop) (Rb : ByteList → Src.Value → Prop)
    (hd : ∀ d, Rd d (srcDigest ctors (digestWordsList d)))
    (hb : ∀ bs, Rb bs (srcByteList ctors bs))
    (hsat : ∀ (sd cd : Digest32Words) (vk claims proof : ByteList),
      EvC P [] cid
        (FunQ P [Rd sd, Rd cd, Rb vk, Rb claims, Rb proof] (RNat (f sd cd vk claims proof)))) :
    RootSatOf P cid ctors f := by
  intro sd cd vk claims proof
  refine IxCC.Translate.EvC.mono (hsat sd cd vk claims proof)
    (fun v hv => funQ_weaken (fun _ h => h) ?_ hv)
  have dg : ∀ d v, relDigest ctors d v → Rd d v := by
    intro d v hv; simp only [relDigest] at hv; subst hv; exact hd d
  have by' : ∀ bs v, relByteList ctors bs v → Rb bs v := by
    intro bs v hv; simp only [relByteList] at hv; subst hv; exact hb bs
  exact .cons (dg sd) (.cons (dg cd) (.cons (by' vk) (.cons (by' claims) (.cons (by' proof) .nil))))

/-- Runnable form of `Recheck.ExactDeclaredFO`: root `idx` of `src` is a constant whose declared
parameter count is `arity`. -/
def rootDeclaredArityOk (src : Src.Program) (idx arity : Nat) : Bool :=
  match src.roots[idx]? with
  | some (_, c) => Recheck.declaredParams src c == some arity
  | none => false

theorem exactDeclaredFO_of_rootDeclaredArityOk {src : Src.Program} {idx arity : Nat}
    (h : rootDeclaredArityOk src idx arity = true) : Recheck.ExactDeclaredFO src idx arity := by
  intro addr c hr n hn
  unfold rootDeclaredArityOk at h
  simp only [hr, hn, beq_iff_eq, Option.some.injEq] at h
  exact h.symm

/-- `CoveredFO` at arity `arity` from the runnable `rootDeclaredArityOk`. -/
theorem coveredFO_of_rootDeclaredArityOk {f : Recheck.FrontFir} {cfg : Recheck.Config}
    {c : Recheck.Cert} {idx arity : Nat} (h : rootDeclaredArityOk f.src idx arity = true) :
    f.CoveredFO cfg c idx arity :=
  .inl (exactDeclaredFO_of_rootDeclaredArityOk h)

/-- The rechecked front of a certified entry link is the driver's front, whenever the driver's
recheck returned it. -/
theorem levels_eq {abi : EntryAbi} {front : Driver.Front} {i : Nat}
    (c : CertifiedEntryLinked abi front i)
    (h : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels) :
    c.levels = front.levels := by
  have := c.rechecked.symm.trans h
  injection this

/-- `entry_eval_sound_of_rootSat` with coverage discharged by the runnable root-arity check on
the driver's front. -/
theorem entry_eval_sound_of_rootSat_checked {entry : String} {front : Driver.Front} {i : Nat}
    (c : CertifiedEntryLinked (recursiveAbi entry) front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (hfront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (harity : rootDeclaredArityOk front.levels.src i 5 = true)
    {f : Digest32Words → Digest32Words → ByteList → ByteList → ByteList → Nat}
    (hsat : RootSatOf c.levels.src c.sourceId c.srcWit f)
    {a b : Digest8} {h h' : Heap CompiledSourceLink.F}
    (ev : EvalFn c.linked.prepared.environment.source.world entry
      [digestValue a, digestValue b] h (.tuple []) h') :
    ∃ (kb cb pb : List UInt8),
      kb.length < 2 ^ 32 ∧ cb.length < 2 ^ 32 ∧ pb.length < 2 ^ 32 ∧
      f (digest32OfDigest8 a) (digest32OfDigest8 b)
        (WireBridge.ofBytes kb) (WireBridge.ofBytes cb) (WireBridge.ofBytes pb) = 1 := by
  have hcov : c.levels.CoveredFO front.cfg front.cert i 5 := by
    rw [levels_eq c hfront]; exact coveredFO_of_rootDeclaredArityOk harity
  exact entry_eval_sound_of_rootSat c hNoFuel hcov hsat ev

end IxCC.AiurBackend.HopEntrySound
