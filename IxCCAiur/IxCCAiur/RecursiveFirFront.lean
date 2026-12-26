import IxCCAiur.RecursiveFirInput
import IxCC.Recheck.Proof.StructuredFront
import IxCCAiur.StructuredEntryExports
import IxCCAiur.FirPassComposeDefs

/-! # Alignment of recursive verifier inputs through source erasure and FIR lowering -/
namespace IxCC.AiurBackend.RecursiveFirInput

def allKeptFrom (I : IxCC.Lam.Erase.Input) (c : IxCC.Src.CId) : Nat → Nat → Bool
  | _, 0 => true
  | i, n + 1 => I.kept c [] i && allKeptFrom I c (i + 1) n

/-- Check that source constructor `c` has `nf` fields, is not unboxed at profile `[]`, is not the
pinned `Array.mk` when the table lowers arrays natively (`Lam.Erase.Input.hasArray`: such a value
erases to a native array, not to a constructor), keeps all `nf` fields, and maps in
`front.anf.ctors` to `StructuredEntry.ctorInfoAt P4 idx` of arity `nf`. -/
def ctorMatchesStructured (front : IxCC.Recheck.FrontFir) (P4 : IxCC.Fir.Program)
    (c : IxCC.Src.CId) (idx : Nat) (nf : Nat) : Bool :=
  let I := IxCC.Lam.Erase.Input.ofProgram front.src front.checked
  match I.decl? c with
  | some (.ctor _ _ ind _ _ nf' _) =>
    decide (nf' = nf) &&
    decide (I.unbox? ind [] = none) &&
    decide (I.hasArray = true → I.known.arrayMk ≠ some c) &&
    allKeptFrom I c 0 nf &&
    match IxCC.Fir.CtorInfo.ofKey front.anf.ctors (I.ctorKey c) with
    | some info => decide (info = StructuredEntry.ctorInfoAt P4 idx ∧ info.arity = nf)
    | none => false
  | _ => false

private theorem lamForall2_length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : IxCC.Lam.Erase.Proof.Forall2 R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem semForall2_length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : IxCC.Sem.Forall2 R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Lift `Forall2 VR` into `KeptR` when `allKeptFrom` certifies every field is kept. -/
theorem keptR_of_allKeptFrom {I : IxCC.Lam.Erase.Input}
    {G : IxCC.Key.GKey → IxCC.Lam.GlobalId → Prop} {c : IxCC.Src.CId} :
    ∀ {i n : Nat} {svs : List IxCC.Src.Value} {lvs : List IxCC.Lam.Val},
      IxCC.Lam.Erase.Proof.Forall2 (IxCC.Lam.Erase.Proof.VR I G) svs lvs →
      allKeptFrom I c i n = true →
      svs.length = n →
      IxCC.Lam.Erase.Proof.KeptR I G c i svs lvs
  | _, _, _, _, .nil, _, _ => .nil
  | _, _ + 1, _, _, .cons hhd htl, h, hlen => by
    simp only [allKeptFrom, Bool.and_eq_true] at h
    exact .kept h.1 hhd (keptR_of_allKeptFrom htl h.2 (Nat.succ.inj hlen))
  | _, 0, _, _, .cons _ _, _, hlen => by cases hlen

/-- Generic constructor alignment through `Src → Lam → Anf → Fir` from `ctorMatchesStructured`. -/
theorem structuredVal_con_of_matches {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {c : IxCC.Src.CId} {idx nf : Nat}
    (hm : ctorMatchesStructured front P4 c idx nf = true)
    (ls : IxCC.Src.Levels) (ps : List IxCC.Src.Slot)
    {svs : List IxCC.Src.Value} {fvs : List IxCC.Fir.Val}
    (hargs : IxCC.Recheck.StructuredArgs front svs fvs)
    (hlen : svs.length = nf) :
    IxCC.Recheck.StructuredVal front (.con c ls ps svs)
      (.ctor (StructuredEntry.ctorInfoAt P4 idx) fvs) := by
  let I : IxCC.Lam.Erase.Input := IxCC.Lam.Erase.Input.ofProgram front.src front.checked
  change (match I.decl? c with
    | some (.ctor _ _ ind _ _ nf' _) =>
      decide (nf' = nf) &&
      decide (I.unbox? ind [] = none) &&
      decide (I.hasArray = true → I.known.arrayMk ≠ some c) &&
      allKeptFrom I c 0 nf &&
      match IxCC.Fir.CtorInfo.ofKey front.anf.ctors (I.ctorKey c) with
      | some info => decide (info = StructuredEntry.ctorInfoAt P4 idx ∧ info.arity = nf)
      | none => false
    | _ => false) = true at hm
  cases hdecl : I.decl? c with
  | none => rw [hdecl] at hm; cases hm
  | some d =>
    rw [hdecl] at hm
    cases d with
    | ctor _ _ ind _ _ nf' _ =>
      simp only [Bool.and_eq_true] at hm
      obtain ⟨⟨⟨⟨hnf, hunbox⟩, harr⟩, hkept⟩, hofk⟩ := hm
      have hnfEq : nf' = nf := of_decide_eq_true hnf
      subst hnfEq
      have hunboxEq : I.unbox? ind [] = none := of_decide_eq_true hunbox
      cases hkey : IxCC.Fir.CtorInfo.ofKey front.anf.ctors (I.ctorKey c) with
      | none => rw [hkey] at hofk; cases hofk
      | some info =>
        rw [hkey] at hofk
        obtain ⟨hInfoEq, hArity⟩ := of_decide_eq_true hofk
        subst hInfoEq
        obtain ⟨avs, hfoVs, hlamVs, hfirVs⟩ := hargs
        have hlen1 : svs.length = avs.length := by
          have hl := lamForall2_length (hlamVs (fun _ _ => False))
          rw [List.length_map] at hl
          exact hl
        have hlen2 : avs.length = fvs.length := semForall2_length hfirVs
        have hfvsLen : fvs.length = (StructuredEntry.ctorInfoAt P4 idx).arity :=
          hlen2.symm.trans (hlen1.symm.trans (hlen.trans hArity.symm))
        refine ⟨.con (I.ctorKey c) avs, ?_, ?_, ?_⟩
        · show IxCC.Anf.isFirstOrderVal (.con (.src (I.alias c)) avs) = true
          exact IxCC.Anf.isFirstOrderVal_con_src.2 hfoVs
        · intro G
          rw [IxCC.Anf.lamOfFO_con]
          exact IxCC.Lam.Erase.Proof.VR.con hdecl hlen hunboxEq (of_decide_eq_true harr)
            (keptR_of_allKeptFrom (hlamVs G) hkept hlen)
        · exact IxCC.Fir.Proof.VR.con hkey hfirVs hfvsLen
    | defn _ _ _ _ _ | induct _ _ _ _ _ _ | recr _ _ _ _ _ _ _ _ _ _
    | quot _ _ _ | axio _ _ _ | thm _ _ _ _ => cases hm


/-- Source-level constructors of the monomorphic byte list and digest exported by the verifier. -/
structure SourceCtors where
  digest : Src.CId
  nil : Src.CId
  cons : Src.CId

def sourceCtors? (env : Ixon.V3.Env) (src : Src.Program) : Option SourceCtors := do
  let names ← (Src.AutoHints.extractNamedMap env).toOption
  let lookup (name : String) : Option Src.CId := do src.lookup (← names[name]?)
  return ⟨← lookup "StarkWire.Digest32Words.mk", ← lookup "StarkWire.ByteList.nil", ← lookup "StarkWire.ByteList.cons"⟩

/-- The original and lowered programs may have different function bodies. Their three data
constructors must still denote the same retained source fields. -/
def sourceLayoutOk (front : Recheck.FrontFir) (P : Fir.Program) (s : CtorSlot) (b : BytesLayout)
    (keys : SourceCtors) : Bool :=
  ctorMatchesStructured front P keys.digest s.index 8 &&
    ctorMatchesStructured front P keys.nil b.list.idxNil 0 &&
    ctorMatchesStructured front P keys.cons b.list.idxCons 2

def srcDigest (keys : SourceCtors) (ns : List Nat) : Src.Value :=
  .con keys.digest [] [] (ns.map Src.Value.lit)

def srcBytes (keys : SourceCtors) : List UInt8 → Src.Value
  | [] => .con keys.nil [] [] []
  | b :: bs => .con keys.cons [] [] [.lit b.toNat, srcBytes keys bs]

private theorem bytes_aligned {front : Recheck.FrontFir} {P : Fir.Program} {b : BytesLayout}
    {keys : SourceCtors}
    (n : ctorMatchesStructured front P keys.nil b.list.idxNil 0 = true)
    (c : ctorMatchesStructured front P keys.cons b.list.idxCons 2 = true) (bs : List UInt8) :
    Recheck.StructuredVal front (srcBytes keys bs) (StructuredEntry.encodeBytes P b.list bs) := by
  induction bs with
  | nil => exact structuredVal_con_of_matches n [] [] (.nil front) rfl
  | cons v bs ih => exact structuredVal_con_of_matches c [] [] (.cons_nat v.toNat (.cons ih (.nil front))) rfl

private theorem digest_aligned {front : Recheck.FrontFir} {P : Fir.Program} {s : CtorSlot} {keys : SourceCtors}
    (c : ctorMatchesStructured front P keys.digest s.index 8 = true) {ns : List Nat} (len : ns.length = 8) :
    Recheck.StructuredVal front (srcDigest keys ns) (encodeDigest P s ns) :=
  structuredVal_con_of_matches c [] [] (.ofNats front ns) (by simpa using len)

/-- The front-end simulation receives the same literal words and bytes established by the entry. -/
theorem structuredArgs_of_sourceLayoutOk {front : Recheck.FrontFir} {P : Fir.Program}
    {s : CtorSlot} {b : BytesLayout} {keys : SourceCtors}
    (ok : sourceLayoutOk front P s b keys = true) {sys claims : List Nat}
    (hs : sys.length = 8) (hc : claims.length = 8) (k c p : List UInt8) :
    Recheck.StructuredArgs front
      [srcDigest keys sys, srcDigest keys claims, srcBytes keys k, srcBytes keys c, srcBytes keys p]
      (encodeArgs P s b sys claims k c p) := by
  simp only [sourceLayoutOk, Bool.and_eq_true] at ok
  obtain ⟨⟨dm,nm⟩,cm⟩ := ok
  exact .cons (digest_aligned dm hs) (.cons (digest_aligned dm hc)
    (.cons (bytes_aligned nm cm k) (.cons (bytes_aligned nm cm c) (.cons (bytes_aligned nm cm p) (.nil front)))))


/-- A successful lowered FIR call on these arguments gives the same observation at the
source root, unless the source evaluation gets stuck. The four FIR transformations and the
source recheck are checked separately; constructor agreement is executable. -/
theorem source_of_checked_fir_call {cfg : Recheck.Config} {src : Src.Program}
    {c : Recheck.Cert} {front : Recheck.FrontFir} (hf : Recheck.runFir cfg src c = .ok front)
    {P1 P2 P3 P4 : Fir.Program} {plan : FuelErase.FuelPlan} {fuel : Nat}
    {dead : Key.CtorKey → Nat → Bool} {orig : Array Fir.FunId}
    (passes : FirPassCompose.FirChain front.fir P1 P2 P3 P4 plan fuel dead orig)
    {i : Nat} {addr : Ixon.Address} {root : Src.CId} {f : Fir.FunId}
    (srcRoot : front.src.roots[i]? = some (addr,root)) (firRoot : front.fir.exports[i]? = some f)
    (retained : plan.get? f = none) (covered : front.CoveredFO cfg c i 5)
    {s : CtorSlot} {b : BytesLayout} {keys : SourceCtors}
    (ctors : sourceLayoutOk front (StructuredEntry.functionsOnly P4) s b keys = true)
    {sys claim : List Nat} (hs : sys.length = 8) (hc : claim.length = 8)
    {key claims proof : List UInt8} {k : Nat} (bounded : k ≤ fuel)
    (run : Fir.run (StructuredEntry.functionsOnly P4) k f
      (encodeArgs (StructuredEntry.functionsOnly P4) s b sys claim key claims proof) = .ok (.lit (.nat 1))) :
    let args := [srcDigest keys sys, srcDigest keys claim, srcBytes keys key, srcBytes keys claims, srcBytes keys proof]
    (∃ k' v, Src.run front.src k' root args = .ok v ∧ front.srcObs v = some (.nat 1)) ∨
    ∃ k', Src.run front.src k' root args = .stuck := by
  have rr := run
  rw [StructuredEntry.functionsOnly, StructuredEntry.run_withExports] at rr
  have r0 := FirPassCompose.evalCall_firChain_lit passes bounded retained (List.mem_of_getElem? firRoot) rr
  exact Recheck.front_fir_structured_backward hf srcRoot firRoot
    (structuredArgs_of_sourceLayoutOk ctors hs hc key claims proof) covered r0

/-- info: 'IxCC.AiurBackend.RecursiveFirInput.source_of_checked_fir_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_of_checked_fir_call

end IxCC.AiurBackend.RecursiveFirInput
