import IxCCAiur.IxVMCertChain
import IxCCAiur.CertifiedBuild
import IxCCAiur.IxVM.ConsistencyCorollary

/-! # CD3 Translator Bridge to `IxVMCertChain.CD3RootAgreement`

Bridges the proof-producing translator (`IxCC/IxCCTranslate`) for `IxCCAiur.IxVM.verify`
directly into `IxCC.AiurBackend.IxVMCertChain.CD3RootAgreement`:

1. **Canonical `IxCC.Src.Value` encoders (`PureVerifyCIds`, `encByteList`, `encDigestWords`,
   `encList`, `encProd`, `encVerifyParams`, `encVerifyArgs`)**:
   parameterized by the 7 constructor CIds of `IxCCAiur.IxVM.VerifyParams` (`ByteList.nil/cons`,
   `DigestWords.mk`, `List.nil/cons`, `Prod.mk`, `VerifyParams.mk`) from `IxccAll.cidTable`.
2. **Decidable front-half alignment checks (`ctorMatchesStructured`, `pureVerifyCtorsMatch`,
   `pureVerifyRootArityOk`, `pureVerifyFrontCtorsOk`, `pureVerifyFrontDescOk`,
   `pureVerifyFirToP4CtorsOk`):**
   computable checks verifying that every constructor keeps all fields, is never unboxed, and
   maps to the exact `Fir.CtorInfo` of `ParamsEntry.ctorInfoAt P4 idx`, and that root `idx` has
   declared arity `17`. Bridges the front-only check `pureVerifyFrontCtorsOk` (evaluated by
   `CheckAll.lean.in`) directly into `pureVerifyCtorsMatch` via `firChain_ctors_eq` (`C1-3` / `A1b-10`).
3. **Structured alignment & `CD3RootAgreement` theorems:**
   - `structuredVal_con_of_matches`: generic constructor alignment through `Lam.Erase`, `Anf`,
     and `Fir`;
   - `structuredArgs_encVerifyArgs`: aligns `encVerifyArgs cids (toPureVerifyParams p) d` with
     `ParamsEntry.firEncParams P4 desc p :: ParamsEntry.firEncDigestArgs d`;
   - `firChain_ctors_eq`, `pureVerifyCtorsMatch_of_frontCtorsOk`,
     `pureVerifyCtorsMatch_of_frontCtorsOk_firChain`: aligns `pureVerifyFrontCtorsOk` with
     `pureVerifyCtorsMatch` across `FirPassCompose.FirChain`;
   - `cd3RootAgreement_of_pureVerifyRun`, `cd3RootAgreement_of_frontCtorsOk`,
     `cd3RootAgreement_of_frontCtorsOk_firChain`: instantiates `IxVMCertChain.CD3RootAgreement`;
   - `verify_eq_one_of_pureVerifyRun`, `verify_eq_one_of_frontCtorsOk`,
     `verify_eq_one_of_frontCtorsOk_firChain`: end-to-end front-half soundness from CD3 translator
     totality + `Fir.run = .ok (.lit (.nat 1))` to `IxCCAiur.IxVM.verify = 1`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`.
Standard axioms `[propext, Classical.choice, Quot.sound]` only. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Translate

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

/-! ## Section 1: Constructor CId Table & Canonical `IxCC.Src.Value` Encoders -/

/-- Source constructor CIds for the 7 data constructors forming `IxCCAiur.IxVM.VerifyParams`. -/
structure PureVerifyCIds where
  byteListNil  : IxCC.Src.CId
  byteListCons : IxCC.Src.CId
  digestMk     : IxCC.Src.CId
  listNil      : IxCC.Src.CId
  listCons     : IxCC.Src.CId
  prodMk       : IxCC.Src.CId
  paramsMk     : IxCC.Src.CId
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Look up the 7 `VerifyParams` constructor CIds in a translator `cidTable`. -/
def PureVerifyCIds.ofCidTable? (tbl : List (String × Nat)) : Option PureVerifyCIds := do
  let byteListNil  ← (tbl.find? fun p => p.1 == "IxCCAiur.IxVM.Wire.ByteList.nil").map Prod.snd
  let byteListCons ← (tbl.find? fun p => p.1 == "IxCCAiur.IxVM.Wire.ByteList.cons").map Prod.snd
  let digestMk     ← (tbl.find? fun p => p.1 == "IxCCAiur.IxVM.Wire.DigestWords.mk").map Prod.snd
  let listNil      ← (tbl.find? fun p => p.1 == "List.nil").map Prod.snd
  let listCons     ← (tbl.find? fun p => p.1 == "List.cons").map Prod.snd
  let prodMk       ← (tbl.find? fun p => p.1 == "Prod.mk").map Prod.snd
  let paramsMk     ← (tbl.find? fun p => p.1 == "IxCCAiur.IxVM.VerifyParams.mk").map Prod.snd
  pure { byteListNil, byteListCons, digestMk, listNil, listCons, prodMk, paramsMk }

/-- Canonical erased slot for constructor type-parameter positions. -/
def encIrr : IxCC.Src.Slot := .val (.irr none [] [])

/-- Canonical `IxCC.Src.Value` encoding of `IxCCAiur.IxVM.Wire.ByteList`. -/
def encByteList (cids : PureVerifyCIds) : IxCCAiur.IxVM.Wire.ByteList → IxCC.Src.Value
  | .nil => .con cids.byteListNil [] [] []
  | .cons b rest => .con cids.byteListCons [] [] [.lit b, encByteList cids rest]

/-- Canonical `IxCC.Src.Value` encoding of `IxCCAiur.IxVM.Wire.DigestWords`. -/
def encDigestWords (cids : PureVerifyCIds) (d : IxCCAiur.IxVM.Wire.DigestWords) :
    IxCC.Src.Value :=
  .con cids.digestMk [] []
    [.lit d.w0, .lit d.w1, .lit d.w2, .lit d.w3, .lit d.w4, .lit d.w5, .lit d.w6, .lit d.w7]

/-- Canonical `IxCC.Src.Value` encoding of `List α`. -/
def encList (cids : PureVerifyCIds) {α : Type} (enc : α → IxCC.Src.Value) :
    List α → IxCC.Src.Value
  | [] => .con cids.listNil [] [encIrr] []
  | a :: l => .con cids.listCons [] [encIrr] [enc a, encList cids enc l]

/-- Canonical `IxCC.Src.Value` encoding of `α × β`. -/
def encProd (cids : PureVerifyCIds) {α β : Type}
    (ea : α → IxCC.Src.Value) (eb : β → IxCC.Src.Value) (p : α × β) : IxCC.Src.Value :=
  .con cids.prodMk [] [encIrr, encIrr] [ea p.1, eb p.2]

/-- Canonical `IxCC.Src.Value` encoding of `IxCCAiur.IxVM.VerifyParams`. -/
def encVerifyParams (cids : PureVerifyCIds) (p : IxCCAiur.IxVM.VerifyParams) : IxCC.Src.Value :=
  let encPairs := encList cids (encProd cids (encDigestWords cids) (encByteList cids))
  let encHints := encList cids (encProd cids (encDigestWords cids) IxCC.Src.Value.lit)
  .con cids.paramsMk [] []
    [encByteList cids p.claim,
     encPairs p.consts,
     encPairs p.blobs,
     encPairs p.roles,
     encPairs p.trees,
     encHints p.hints,
     encPairs p.advice]

/-- Canonical 17-argument `IxCC.Src.Value` list `(p, d0..d15)` for `IxCCAiur.IxVM.verify`. -/
def encVerifyArgs (cids : PureVerifyCIds) (p : IxCCAiur.IxVM.VerifyParams)
    (d : IxCCAiur.IxVM.Wire.Addr64) : List IxCC.Src.Value :=
  [encVerifyParams cids p,
   .lit d.lo.w0, .lit d.lo.w1, .lit d.lo.w2, .lit d.lo.w3, .lit d.lo.w4, .lit d.lo.w5, .lit d.lo.w6, .lit d.lo.w7,
   .lit d.hi.w0, .lit d.hi.w1, .lit d.hi.w2, .lit d.hi.w3, .lit d.hi.w4, .lit d.hi.w5, .lit d.hi.w6, .lit d.hi.w7]

/-! ## Section 2: Decidable Front-Half & Layout Checks -/

/-- Check that fields `i, i + 1, ..., i + n - 1` of constructor `c` are all kept at profile `[]`. -/
def allKeptFrom (I : IxCC.Lam.Erase.Input) (c : IxCC.Src.CId) : Nat → Nat → Bool
  | _, 0 => true
  | i, n + 1 => I.kept c [] i && allKeptFrom I c (i + 1) n

/-- Check that source constructor `c` has `nf` fields, is not unboxed at profile `[]`, is not the
pinned `Array.mk` when the table lowers arrays natively (`Lam.Erase.Input.hasArray`: such a value
erases to a native array, not to a constructor), keeps all `nf` fields, and maps in
`front.anf.ctors` to `ParamsEntry.ctorInfoAt P4 idx` of arity `nf`. -/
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
    | some info => decide (info = ParamsEntry.ctorInfoAt P4 idx ∧ info.arity = nf)
    | none => false
  | _ => false

/-- Check all 10 `VerifyParams` constructor slots in `desc` against `(front, P4, cids)`. -/
def pureVerifyCtorsMatch (front : IxCC.Recheck.FrontFir) (P4 : IxCC.Fir.Program)
    (desc : ParamsEntry.ParamsDesc) (cids : PureVerifyCIds) : Bool :=
  ctorMatchesStructured front P4 cids.byteListNil desc.bytes.idxNil 0 &&
  ctorMatchesStructured front P4 cids.byteListCons desc.bytes.idxCons 2 &&
  ctorMatchesStructured front P4 cids.digestMk desc.digest.idxMk 8 &&
  ctorMatchesStructured front P4 cids.prodMk desc.bytesPair.idxMk 2 &&
  ctorMatchesStructured front P4 cids.listNil desc.bytesList.idxNil 0 &&
  ctorMatchesStructured front P4 cids.listCons desc.bytesList.idxCons 2 &&
  ctorMatchesStructured front P4 cids.prodMk desc.tagsPair.idxMk 2 &&
  ctorMatchesStructured front P4 cids.listNil desc.tagsList.idxNil 0 &&
  ctorMatchesStructured front P4 cids.listCons desc.tagsList.idxCons 2 &&
  ctorMatchesStructured front P4 cids.paramsMk desc.params.idxMk 7

/-- Check that root `idx` in `src` is `srcRoot` and has declared parameter arity `17`. -/
def pureVerifyRootArityOk (src : IxCC.Src.Program) (idx : Nat) (srcRoot : IxCC.Src.CId) : Bool :=
  match src.roots[idx]? with
  | some (_, c) => decide (c = srcRoot ∧ IxCC.Recheck.declaredParams src srcRoot = some 17)
  | none => false

/-- Check a single constructor's front-half (`Src → Lam → Anf → Fir`) structured layout directly
on `front` without needing a lowered `ParamsDesc`. -/
def ctorFrontStructuredOk (front : IxCC.Recheck.FrontFir) (c : IxCC.Src.CId) (nf : Nat) : Bool :=
  let I := IxCC.Lam.Erase.Input.ofProgram front.src front.checked
  match I.decl? c with
  | some (.ctor _ _ ind _ _ nf' _) =>
    decide (nf' = nf) &&
    decide (I.unbox? ind [] = none) &&
    decide (I.hasArray = true → I.known.arrayMk ≠ some c) &&
    allKeptFrom I c 0 nf &&
    match IxCC.Fir.CtorInfo.ofKey front.anf.ctors (I.ctorKey c),
          IxCC.Fir.CtorInfo.ofKey front.fir.ctors (I.ctorKey c) with
    | some infoA, some infoF => decide (infoA = infoF ∧ infoA.arity = nf)
    | _, _ => false
  | _ => false

/-- Check all 7 `VerifyParams` source constructors directly on a `FrontFir` artifact. -/
def pureVerifyFrontCtorsOk (front : IxCC.Recheck.FrontFir) (cids : PureVerifyCIds) : Bool :=
  ctorFrontStructuredOk front cids.byteListNil 0 &&
  ctorFrontStructuredOk front cids.byteListCons 2 &&
  ctorFrontStructuredOk front cids.digestMk 8 &&
  ctorFrontStructuredOk front cids.listNil 0 &&
  ctorFrontStructuredOk front cids.listCons 2 &&
  ctorFrontStructuredOk front cids.prodMk 2 &&
  ctorFrontStructuredOk front cids.paramsMk 7

/-- Check that a single constructor's `front.fir.ctors` entry matches `ParamsEntry.ctorInfoAt P4 idx`. -/
def ctorFirToP4Ok (front : IxCC.Recheck.FrontFir) (P4 : IxCC.Fir.Program)
    (c : IxCC.Src.CId) (idx : Nat) : Bool :=
  let I := IxCC.Lam.Erase.Input.ofProgram front.src front.checked
  match IxCC.Fir.CtorInfo.ofKey front.fir.ctors (I.ctorKey c) with
  | some infoF => decide (infoF = ParamsEntry.ctorInfoAt P4 idx)
  | none => false

/-- Check all 10 `ParamsDesc` constructor indices against `front.fir.ctors` and `P4`
(connecting `pureVerifyFrontCtorsOk` directly into `pureVerifyCtorsMatch`, `C1-3` / `A1b-10`). -/
def pureVerifyFirToP4CtorsOk (front : IxCC.Recheck.FrontFir) (P4 : IxCC.Fir.Program)
    (desc : ParamsEntry.ParamsDesc) (cids : PureVerifyCIds) : Bool :=
  ctorFirToP4Ok front P4 cids.byteListNil desc.bytes.idxNil &&
  ctorFirToP4Ok front P4 cids.byteListCons desc.bytes.idxCons &&
  ctorFirToP4Ok front P4 cids.digestMk desc.digest.idxMk &&
  ctorFirToP4Ok front P4 cids.prodMk desc.bytesPair.idxMk &&
  ctorFirToP4Ok front P4 cids.listNil desc.bytesList.idxNil &&
  ctorFirToP4Ok front P4 cids.listCons desc.bytesList.idxCons &&
  ctorFirToP4Ok front P4 cids.prodMk desc.tagsPair.idxMk &&
  ctorFirToP4Ok front P4 cids.listNil desc.tagsList.idxNil &&
  ctorFirToP4Ok front P4 cids.listCons desc.tagsList.idxCons &&
  ctorFirToP4Ok front P4 cids.paramsMk desc.params.idxMk

/-- Check all 10 `ParamsDesc` constructor indices directly on `front.fir` (without requiring `P4`;
lifted to any `P4` produced by `FirPassCompose.FirChain` via `firChain_ctors_eq`, `C1-3` / `A1b-10`). -/
def pureVerifyFrontDescOk (front : IxCC.Recheck.FrontFir)
    (desc : ParamsEntry.ParamsDesc) (cids : PureVerifyCIds) : Bool :=
  pureVerifyFirToP4CtorsOk front front.fir desc cids

/-! ## Section 3: Structured Value Alignment & `CD3RootAgreement` Bridge -/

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
      (.ctor (ParamsEntry.ctorInfoAt P4 idx) fvs) := by
  let I : IxCC.Lam.Erase.Input := IxCC.Lam.Erase.Input.ofProgram front.src front.checked
  change (match I.decl? c with
    | some (.ctor _ _ ind _ _ nf' _) =>
      decide (nf' = nf) &&
      decide (I.unbox? ind [] = none) &&
      decide (I.hasArray = true → I.known.arrayMk ≠ some c) &&
      allKeptFrom I c 0 nf &&
      match IxCC.Fir.CtorInfo.ofKey front.anf.ctors (I.ctorKey c) with
      | some info => decide (info = ParamsEntry.ctorInfoAt P4 idx ∧ info.arity = nf)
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
        have hfvsLen : fvs.length = (ParamsEntry.ctorInfoAt P4 idx).arity :=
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

/-- Soundness of `pureVerifyRootArityOk`: root `idx` has exact declared arity `17`. -/
theorem exactDeclaredFO_of_rootArityOk {src : IxCC.Src.Program} {idx : Nat}
    {srcRoot : IxCC.Src.CId} (h : pureVerifyRootArityOk src idx srcRoot = true) :
    IxCC.Recheck.ExactDeclaredFO src idx 17 := by
  unfold pureVerifyRootArityOk at h
  cases hr : src.roots[idx]? with
  | none => rw [hr] at h; cases h
  | some ac =>
    rw [hr] at h
    rcases ac with ⟨_, c0⟩
    obtain ⟨rfl, hdp⟩ := of_decide_eq_true h
    intro _ c' hr' n hdp'
    rw [hr, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨_, rfl⟩ := hr'
    rw [hdp, Option.some.injEq] at hdp'
    exact hdp'

/-- Structured alignment for `ByteList` (`byteListOfUInt8List bs` ↔ `firEncBytes P4 desc bs`). -/
theorem structuredVal_byteList {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hNil : ctorMatchesStructured front P4 cids.byteListNil desc.bytes.idxNil 0 = true)
    (hCons : ctorMatchesStructured front P4 cids.byteListCons desc.bytes.idxCons 2 = true) :
    ∀ bs : List UInt8,
      IxCC.Recheck.StructuredVal front
        (encByteList cids (IxCCAiur.IxVM.Wire.byteListOfUInt8List bs))
        (ParamsEntry.firEncBytes P4 desc bs)
  | [] =>
    structuredVal_con_of_matches hNil [] [] (.nil front) rfl
  | b :: bs =>
    structuredVal_con_of_matches hCons [] []
      (.cons_nat b.toNat (.cons (structuredVal_byteList hNil hCons bs) (.nil front))) rfl

/-- Structured alignment for `DigestWords` (`encDigestWords cids d` ↔ `firEncDigestVal`). -/
theorem structuredVal_digestWords {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hMk : ctorMatchesStructured front P4 cids.digestMk desc.digest.idxMk 8 = true)
    (d : IxCCAiur.IxVM.Wire.DigestWords) :
    IxCC.Recheck.StructuredVal front
      (encDigestWords cids d)
      (ParamsEntry.firEncDigestVal P4 desc d) :=
  structuredVal_con_of_matches hMk [] []
    (IxCC.Recheck.StructuredArgs.ofNats front (ParamsEntry.digestToNats d)) rfl

/-- Structured alignment for keyed byte-list pairs (`DigestWords × ByteList`). -/
theorem structuredVal_bytesPair {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hBNil : ctorMatchesStructured front P4 cids.byteListNil desc.bytes.idxNil 0 = true)
    (hBCons : ctorMatchesStructured front P4 cids.byteListCons desc.bytes.idxCons 2 = true)
    (hDig : ctorMatchesStructured front P4 cids.digestMk desc.digest.idxMk 8 = true)
    (hPair : ctorMatchesStructured front P4 cids.prodMk desc.bytesPair.idxMk 2 = true)
    (kb : IxCCAiur.IxVM.Wire.DigestWords × List UInt8) :
    IxCC.Recheck.StructuredVal front
      (encProd cids (encDigestWords cids) (encByteList cids)
        (kb.1, IxCCAiur.IxVM.Wire.byteListOfUInt8List kb.2))
      (ParamsEntry.firEncBytesPair P4 desc kb) :=
  structuredVal_con_of_matches hPair [] [encIrr, encIrr]
    (.cons (structuredVal_digestWords hDig kb.1)
      (.cons (structuredVal_byteList hBNil hBCons kb.2) (.nil front))) rfl

/-- Structured alignment for keyed byte-list association lists (`List (DigestWords × ByteList)`). -/
theorem structuredVal_bytesList {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hBNil : ctorMatchesStructured front P4 cids.byteListNil desc.bytes.idxNil 0 = true)
    (hBCons : ctorMatchesStructured front P4 cids.byteListCons desc.bytes.idxCons 2 = true)
    (hDig : ctorMatchesStructured front P4 cids.digestMk desc.digest.idxMk 8 = true)
    (hPair : ctorMatchesStructured front P4 cids.prodMk desc.bytesPair.idxMk 2 = true)
    (hLNil : ctorMatchesStructured front P4 cids.listNil desc.bytesList.idxNil 0 = true)
    (hLCons : ctorMatchesStructured front P4 cids.listCons desc.bytesList.idxCons 2 = true) :
    ∀ l : List (IxCCAiur.IxVM.Wire.DigestWords × List UInt8),
      IxCC.Recheck.StructuredVal front
        (encList cids (encProd cids (encDigestWords cids) (encByteList cids))
          (l.map fun kv => (kv.1, IxCCAiur.IxVM.Wire.byteListOfUInt8List kv.2)))
        (ParamsEntry.firEncBytesList P4 desc l)
  | [] =>
    structuredVal_con_of_matches hLNil [] [encIrr] (.nil front) rfl
  | kb :: rest =>
    structuredVal_con_of_matches hLCons [] [encIrr]
      (.cons (structuredVal_bytesPair hBNil hBCons hDig hPair kb)
        (.cons (structuredVal_bytesList hBNil hBCons hDig hPair hLNil hLCons rest)
          (.nil front))) rfl

/-- Structured alignment for keyed hint-tag pairs (`DigestWords × Nat`). -/
theorem structuredVal_tagsPair {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hDig : ctorMatchesStructured front P4 cids.digestMk desc.digest.idxMk 8 = true)
    (hPair : ctorMatchesStructured front P4 cids.prodMk desc.tagsPair.idxMk 2 = true)
    (kt : IxCCAiur.IxVM.Wire.DigestWords × Nat) :
    IxCC.Recheck.StructuredVal front
      (encProd cids (encDigestWords cids) IxCC.Src.Value.lit kt)
      (ParamsEntry.firEncTagsPair P4 desc kt) :=
  structuredVal_con_of_matches hPair [] [encIrr, encIrr]
    (.cons (structuredVal_digestWords hDig kt.1)
      (.cons_nat kt.2 (.nil front))) rfl

/-- Structured alignment for keyed hint-tag association lists (`List (DigestWords × Nat)`). -/
theorem structuredVal_tagsList {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hDig : ctorMatchesStructured front P4 cids.digestMk desc.digest.idxMk 8 = true)
    (hPair : ctorMatchesStructured front P4 cids.prodMk desc.tagsPair.idxMk 2 = true)
    (hLNil : ctorMatchesStructured front P4 cids.listNil desc.tagsList.idxNil 0 = true)
    (hLCons : ctorMatchesStructured front P4 cids.listCons desc.tagsList.idxCons 2 = true) :
    ∀ l : List (IxCCAiur.IxVM.Wire.DigestWords × Nat),
      IxCC.Recheck.StructuredVal front
        (encList cids (encProd cids (encDigestWords cids) IxCC.Src.Value.lit) l)
        (ParamsEntry.firEncTagsList P4 desc l)
  | [] =>
    structuredVal_con_of_matches hLNil [] [encIrr] (.nil front) rfl
  | kt :: rest =>
    structuredVal_con_of_matches hLCons [] [encIrr]
      (.cons (structuredVal_tagsPair hDig hPair kt)
        (.cons (structuredVal_tagsList hDig hPair hLNil hLCons rest) (.nil front))) rfl

/-- Structured alignment for full `VerifyParams` records. -/
theorem structuredVal_verifyParams {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hm : pureVerifyCtorsMatch front P4 desc cids = true)
    (p : ParamsEntry.VerifyParams) :
    IxCC.Recheck.StructuredVal front
      (encVerifyParams cids (IxVMCertChain.toPureVerifyParams p))
      (ParamsEntry.firEncParams P4 desc p) := by
  simp only [pureVerifyCtorsMatch, Bool.and_eq_true] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hBNil, hBCons⟩, hDig⟩, hBPair⟩, hBLNil⟩, hBLCons⟩, hTPair⟩, hTLNil⟩, hTLCons⟩, hPar⟩ := hm
  exact structuredVal_con_of_matches hPar [] []
    (.cons (structuredVal_byteList hBNil hBCons p.claim)
      (.cons (structuredVal_bytesList hBNil hBCons hDig hBPair hBLNil hBLCons p.consts)
        (.cons (structuredVal_bytesList hBNil hBCons hDig hBPair hBLNil hBLCons p.blobs)
          (.cons (structuredVal_bytesList hBNil hBCons hDig hBPair hBLNil hBLCons p.roles)
            (.cons (structuredVal_bytesList hBNil hBCons hDig hBPair hBLNil hBLCons p.trees)
              (.cons (structuredVal_tagsList hDig hTPair hTLNil hTLCons p.hints)
                (.cons (structuredVal_bytesList hBNil hBCons hDig hBPair hBLNil hBLCons p.advice)
                  (.nil front)))))))) rfl

/-- Full 17-argument structured alignment for `IxCCAiur.IxVM.verify`:
`encVerifyArgs cids (toPureVerifyParams p) d` ↔ `firEncParams P4 desc p :: firEncDigestArgs d`. -/
theorem structuredArgs_encVerifyArgs {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hm : pureVerifyCtorsMatch front P4 desc cids = true)
    (p : ParamsEntry.VerifyParams) (d : IxCCAiur.IxVM.Wire.Addr64) :
    IxCC.Recheck.StructuredArgs front
      (encVerifyArgs cids (IxVMCertChain.toPureVerifyParams p) d)
      (ParamsEntry.firEncParams P4 desc p :: ParamsEntry.firEncDigestArgs d) :=
  .cons (structuredVal_verifyParams hm p)
    (IxCC.Recheck.StructuredArgs.ofNats front (ParamsEntry.claimDigestToNats d))

/-- **Headline CD3 Bridge (`cd3RootAgreement_of_pureVerifyRun`):**
Instantiates `IxVMCertChain.CD3RootAgreement` directly from:
1. `pureVerifyRootArityOk front.src idx srcRoot = true` (root `idx` is `srcRoot` of arity 17),
2. `pureVerifyCtorsMatch front P4 desc cids = true` (the 7 `VerifyParams` constructors align), and
3. the CD3 translator totality theorem `hRun` for `IxCCAiur.IxVM.verify`. -/
theorem cd3RootAgreement_of_pureVerifyRun
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {idx : Nat} {srcRoot : IxCC.Src.CId}
    {desc : ParamsEntry.ParamsDesc} {P4 : IxCC.Fir.Program} {cids : PureVerifyCIds}
    (hArity : pureVerifyRootArityOk front.src idx srcRoot = true)
    (hCtors : pureVerifyCtorsMatch front P4 desc cids = true)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run front.src k srcRoot
        [encVerifyParams cids p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    IxVMCertChain.CD3RootAgreement cfg Psrc c front idx srcRoot desc P4 where
  covered := Or.inl (exactDeclaredFO_of_rootArityOk hArity)
  agrees := fun p d _ _ _ => by
    obtain ⟨kSrc, hSrcRun⟩ := hRun (IxVMCertChain.toPureVerifyParams p)
      d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7
    exact ⟨encVerifyArgs cids (IxVMCertChain.toPureVerifyParams p) d, kSrc,
      .lit (IxCCAiur.IxVM.verify (IxVMCertChain.toPureVerifyParams p)
        d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
          d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7),
      structuredArgs_encVerifyArgs hCtors p d,
      hSrcRun,
      IxCC.Recheck.srcReadbackAll_eq_nat_iff.2 rfl⟩

/-- End-to-end front-half soundness from a CD3 translator totality theorem and a terminating
`Fir.run` returning `.lit (.nat 1)` to `IxCCAiur.IxVM.verify = 1`. -/
theorem verify_eq_one_of_pureVerifyRun
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {idx : Nat} {rootAddr : IxCC.Ixon.Address}
    {srcRoot : IxCC.Src.CId} {root : IxCC.Fir.FunId}
    {desc : ParamsEntry.ParamsDesc} {P4 : IxCC.Fir.Program} {cids : PureVerifyCIds}
    (hFront : IxCC.Recheck.runFir cfg Psrc c = .ok front)
    (hsrc : front.src.roots[idx]? = some (rootAddr, srcRoot))
    (hexp : front.fir.exports[idx]? = some root)
    (hArity : pureVerifyRootArityOk front.src idx srcRoot = true)
    (hCtors : pureVerifyCtorsMatch front P4 desc cids = true)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run front.src k srcRoot
        [encVerifyParams cids p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {p : ParamsEntry.VerifyParams} {d : IxCCAiur.IxVM.Wire.Addr64}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56) (hdLt : ParamsEntry.claimDigestAllLt32 d)
    {k : Nat}
    (hrun : IxCC.Fir.run front.fir k root
      (ParamsEntry.firEncParams P4 desc p :: ParamsEntry.firEncDigestArgs d) =
      .ok (.lit (.nat 1))) :
    IxCCAiur.IxVM.verify (IxVMCertChain.toPureVerifyParams p)
      d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 :=
  IxVMCertChain.verify_eq_one_of_fir_run_one hFront hsrc hexp
    (cd3RootAgreement_of_pureVerifyRun hArity hCtors hRun) hKeys hHints hdLt hrun

/-! ## Section 4: `pureVerifyFrontCtorsOk` → `pureVerifyCtorsMatch` Alignment (`H3` / `C1-3` / `A1b-10`) -/

/-- Every certified Fir-to-Fir pass in `FirPassCompose.FirChain` preserves `.ctors` verbatim. -/
theorem firChain_ctors_eq {P0 P1 P2 P3 P4 : IxCC.Fir.Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array IxCC.Fir.FunId}
    (hc : FirPassCompose.FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf) :
    P4.ctors = P0.ctors := by
  have h1 : P1.ctors = P0.ctors := by
    rcases hc.fuel with h | h
    · rw [h]
    · exact (FuelErase.eraseProgram?_spec h).2.1
  have h2 : P2.ctors = P1.ctors := by
    rcases hc.dead with h | h
    · rw [h]
    · exact (DeadFieldErase.eraseProgram?_spec h).2.1
  have h3 : P3.ctors = P2.ctors := by
    rcases hc.poly with h | h
    · rw [h]
    · exact (PolyFunSpecialize.checkCloneProgram_spec h).2.1
  have h4 : P4.ctors = P3.ctors := by
    rcases hc.split with h | h
    · rw [h]
    · exact (SplitFastpath.checkSplitProgram_spec h).2.1
  exact h4.trans (h3.trans (h2.trans h1))

/-- `ParamsEntry.ctorInfoAt` depends only on `P.ctors`. -/
theorem ctorInfoAt_eq_of_ctors_eq {P Q : IxCC.Fir.Program} (h : P.ctors = Q.ctors) (idx : Nat) :
    ParamsEntry.ctorInfoAt P idx = ParamsEntry.ctorInfoAt Q idx := by
  simp only [ParamsEntry.ctorInfoAt, h]

/-- Single-constructor bridge: `ctorFrontStructuredOk front c nf = true` together with
`ctorFirToP4Ok front P4 c idx = true` discharges `ctorMatchesStructured front P4 c idx nf = true`. -/
theorem ctorMatchesStructured_of_front {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {c : IxCC.Src.CId} {idx nf : Nat}
    (hFront : ctorFrontStructuredOk front c nf = true)
    (hP4 : ctorFirToP4Ok front P4 c idx = true) :
    ctorMatchesStructured front P4 c idx nf = true := by
  let I : IxCC.Lam.Erase.Input := IxCC.Lam.Erase.Input.ofProgram front.src front.checked
  change (match I.decl? c with
    | some (.ctor _ _ ind _ _ nf' _) =>
      decide (nf' = nf) &&
      decide (I.unbox? ind [] = none) &&
      decide (I.hasArray = true → I.known.arrayMk ≠ some c) &&
      allKeptFrom I c 0 nf &&
      match IxCC.Fir.CtorInfo.ofKey front.anf.ctors (I.ctorKey c),
            IxCC.Fir.CtorInfo.ofKey front.fir.ctors (I.ctorKey c) with
      | some infoA, some infoF => decide (infoA = infoF ∧ infoA.arity = nf)
      | _, _ => false
    | _ => false) = true at hFront
  change (match IxCC.Fir.CtorInfo.ofKey front.fir.ctors (I.ctorKey c) with
    | some infoF => decide (infoF = ParamsEntry.ctorInfoAt P4 idx)
    | none => false) = true at hP4
  change (match I.decl? c with
    | some (.ctor _ _ ind _ _ nf' _) =>
      decide (nf' = nf) &&
      decide (I.unbox? ind [] = none) &&
      decide (I.hasArray = true → I.known.arrayMk ≠ some c) &&
      allKeptFrom I c 0 nf &&
      match IxCC.Fir.CtorInfo.ofKey front.anf.ctors (I.ctorKey c) with
      | some info => decide (info = ParamsEntry.ctorInfoAt P4 idx ∧ info.arity = nf)
      | none => false
    | _ => false) = true
  cases hdecl : I.decl? c with
  | none => rw [hdecl] at hFront; cases hFront
  | some d =>
    rw [hdecl] at hFront
    cases d with
    | ctor _ _ ind _ _ nf' _ =>
      simp only [Bool.and_eq_true] at hFront ⊢
      obtain ⟨⟨⟨⟨hnf, hunbox⟩, harr⟩, hkept⟩, hkeys⟩ := hFront
      refine ⟨⟨⟨⟨hnf, hunbox⟩, harr⟩, hkept⟩, ?_⟩
      cases hA : IxCC.Fir.CtorInfo.ofKey front.anf.ctors (I.ctorKey c) with
      | none => rw [hA] at hkeys; cases hkeys
      | some infoA =>
        cases hF : IxCC.Fir.CtorInfo.ofKey front.fir.ctors (I.ctorKey c) with
        | none => rw [hA, hF] at hkeys; cases hkeys
        | some infoF =>
          rw [hA, hF] at hkeys
          rw [hF] at hP4
          obtain ⟨hAF, hAr⟩ := of_decide_eq_true hkeys
          have hFP4 : infoF = ParamsEntry.ctorInfoAt P4 idx := of_decide_eq_true hP4
          exact decide_eq_true ⟨hAF.trans hFP4, hAr⟩
    | defn _ _ _ _ _ | induct _ _ _ _ _ _ | recr _ _ _ _ _ _ _ _ _ _
    | quot _ _ _ | axio _ _ _ | thm _ _ _ _ => cases hFront

/-- Single-constructor bridge transferring `ctorFirToP4Ok` across `P4.ctors = front.fir.ctors`. -/
theorem ctorFirToP4Ok_of_ctors_eq {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {c : IxCC.Src.CId} {idx : Nat} (hctors : P4.ctors = front.fir.ctors)
    (h : ctorFirToP4Ok front front.fir c idx = true) :
    ctorFirToP4Ok front P4 c idx = true := by
  unfold ctorFirToP4Ok at h ⊢
  rw [ctorInfoAt_eq_of_ctors_eq hctors idx]
  exact h

/-- Whole-table bridge: `pureVerifyFrontCtorsOk front cids = true` (what `CheckAll.lean.in`
evaluates) together with `pureVerifyFirToP4CtorsOk front P4 desc cids = true` discharges
`pureVerifyCtorsMatch front P4 desc cids = true` (`C1-3` / `A1b-10`). -/
theorem pureVerifyCtorsMatch_of_frontCtorsOk {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hFront : pureVerifyFrontCtorsOk front cids = true)
    (hP4 : pureVerifyFirToP4CtorsOk front P4 desc cids = true) :
    pureVerifyCtorsMatch front P4 desc cids = true := by
  simp only [pureVerifyFrontCtorsOk, Bool.and_eq_true] at hFront
  obtain ⟨⟨⟨⟨⟨⟨hBN, hBC⟩, hDig⟩, hLN⟩, hLC⟩, hPr⟩, hPar⟩ := hFront
  simp only [pureVerifyFirToP4CtorsOk, Bool.and_eq_true] at hP4
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨pBN, pBC⟩, pDig⟩, pBP⟩, pBLN⟩, pBLC⟩, pTP⟩, pTLN⟩, pTLC⟩, pPar⟩ := hP4
  simp only [pureVerifyCtorsMatch, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨ctorMatchesStructured_of_front hBN pBN,
    ctorMatchesStructured_of_front hBC pBC⟩,
    ctorMatchesStructured_of_front hDig pDig⟩,
    ctorMatchesStructured_of_front hPr pBP⟩,
    ctorMatchesStructured_of_front hLN pBLN⟩,
    ctorMatchesStructured_of_front hLC pBLC⟩,
    ctorMatchesStructured_of_front hPr pTP⟩,
    ctorMatchesStructured_of_front hLN pTLN⟩,
    ctorMatchesStructured_of_front hLC pTLC⟩,
    ctorMatchesStructured_of_front hPar pPar⟩

/-- Whole-table `FirChain` bridge: `pureVerifyFrontCtorsOk front cids = true` +
`pureVerifyFrontDescOk front desc cids = true` + `FirChain front.fir P1 P2 P3 P4 ...`
discharges `pureVerifyCtorsMatch front P4 desc cids = true` without ever mentioning `front.anf`
in the backend (`C1-3` / `A1b-10`). -/
theorem pureVerifyCtorsMatch_of_frontCtorsOk_firChain
    {front : IxCC.Recheck.FrontFir} {P1 P2 P3 P4 : IxCC.Fir.Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array IxCC.Fir.FunId}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hc : FirPassCompose.FirChain front.fir P1 P2 P3 P4 plan minFuel isDead origOf)
    (hFront : pureVerifyFrontCtorsOk front cids = true)
    (hDesc : pureVerifyFrontDescOk front desc cids = true) :
    pureVerifyCtorsMatch front P4 desc cids = true := by
  have hctors := firChain_ctors_eq hc
  simp only [pureVerifyFrontDescOk, pureVerifyFirToP4CtorsOk, Bool.and_eq_true] at hDesc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨dBN, dBC⟩, dDig⟩, dBP⟩, dBLN⟩, dBLC⟩, dTP⟩, dTLN⟩, dTLC⟩, dPar⟩ := hDesc
  have hP4 : pureVerifyFirToP4CtorsOk front P4 desc cids = true := by
    simp only [pureVerifyFirToP4CtorsOk, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨ctorFirToP4Ok_of_ctors_eq hctors dBN,
      ctorFirToP4Ok_of_ctors_eq hctors dBC⟩,
      ctorFirToP4Ok_of_ctors_eq hctors dDig⟩,
      ctorFirToP4Ok_of_ctors_eq hctors dBP⟩,
      ctorFirToP4Ok_of_ctors_eq hctors dBLN⟩,
      ctorFirToP4Ok_of_ctors_eq hctors dBLC⟩,
      ctorFirToP4Ok_of_ctors_eq hctors dTP⟩,
      ctorFirToP4Ok_of_ctors_eq hctors dTLN⟩,
      ctorFirToP4Ok_of_ctors_eq hctors dTLC⟩,
      ctorFirToP4Ok_of_ctors_eq hctors dPar⟩
  exact pureVerifyCtorsMatch_of_frontCtorsOk hFront hP4

/-- **Aligned CD3 Bridge (`cd3RootAgreement_of_frontCtorsOk`, `H3` / `C1-3`):**
Instantiates `IxVMCertChain.CD3RootAgreement` directly from `pureVerifyFrontCtorsOk` (the
front-half constructor predicate evaluated by `CheckAll.lean.in`) + `pureVerifyFirToP4CtorsOk`. -/
theorem cd3RootAgreement_of_frontCtorsOk
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {idx : Nat} {srcRoot : IxCC.Src.CId}
    {desc : ParamsEntry.ParamsDesc} {P4 : IxCC.Fir.Program} {cids : PureVerifyCIds}
    (hArity : pureVerifyRootArityOk front.src idx srcRoot = true)
    (hFrontCtors : pureVerifyFrontCtorsOk front cids = true)
    (hFirToP4 : pureVerifyFirToP4CtorsOk front P4 desc cids = true)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run front.src k srcRoot
        [encVerifyParams cids p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    IxVMCertChain.CD3RootAgreement cfg Psrc c front idx srcRoot desc P4 :=
  cd3RootAgreement_of_pureVerifyRun hArity
    (pureVerifyCtorsMatch_of_frontCtorsOk hFrontCtors hFirToP4) hRun

/-- **Aligned `FirChain` CD3 Bridge (`cd3RootAgreement_of_frontCtorsOk_firChain`, `H3` / `C1-3`):**
Instantiates `IxVMCertChain.CD3RootAgreement` directly from `pureVerifyFrontCtorsOk` +
`pureVerifyFrontDescOk` + `FirPassCompose.FirChain front.fir P1 P2 P3 P4 ...`. -/
theorem cd3RootAgreement_of_frontCtorsOk_firChain
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {idx : Nat} {srcRoot : IxCC.Src.CId}
    {P1 P2 P3 P4 : IxCC.Fir.Program} {plan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array IxCC.Fir.FunId}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hc : FirPassCompose.FirChain front.fir P1 P2 P3 P4 plan minFuel isDead origOf)
    (hArity : pureVerifyRootArityOk front.src idx srcRoot = true)
    (hFrontCtors : pureVerifyFrontCtorsOk front cids = true)
    (hFrontDesc : pureVerifyFrontDescOk front desc cids = true)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run front.src k srcRoot
        [encVerifyParams cids p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    IxVMCertChain.CD3RootAgreement cfg Psrc c front idx srcRoot desc P4 :=
  cd3RootAgreement_of_pureVerifyRun hArity
    (pureVerifyCtorsMatch_of_frontCtorsOk_firChain hc hFrontCtors hFrontDesc) hRun

/-- End-to-end front-half soundness from `pureVerifyFrontCtorsOk` + `pureVerifyFirToP4CtorsOk`. -/
theorem verify_eq_one_of_frontCtorsOk
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {idx : Nat} {rootAddr : IxCC.Ixon.Address}
    {srcRoot : IxCC.Src.CId} {root : IxCC.Fir.FunId}
    {desc : ParamsEntry.ParamsDesc} {P4 : IxCC.Fir.Program} {cids : PureVerifyCIds}
    (hFront : IxCC.Recheck.runFir cfg Psrc c = .ok front)
    (hsrc : front.src.roots[idx]? = some (rootAddr, srcRoot))
    (hexp : front.fir.exports[idx]? = some root)
    (hArity : pureVerifyRootArityOk front.src idx srcRoot = true)
    (hFrontCtors : pureVerifyFrontCtorsOk front cids = true)
    (hFirToP4 : pureVerifyFirToP4CtorsOk front P4 desc cids = true)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run front.src k srcRoot
        [encVerifyParams cids p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {p : ParamsEntry.VerifyParams} {d : IxCCAiur.IxVM.Wire.Addr64}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56) (hdLt : ParamsEntry.claimDigestAllLt32 d)
    {k : Nat}
    (hrun : IxCC.Fir.run front.fir k root
      (ParamsEntry.firEncParams P4 desc p :: ParamsEntry.firEncDigestArgs d) =
      .ok (.lit (.nat 1))) :
    IxCCAiur.IxVM.verify (IxVMCertChain.toPureVerifyParams p)
      d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 :=
  IxVMCertChain.verify_eq_one_of_fir_run_one hFront hsrc hexp
    (cd3RootAgreement_of_frontCtorsOk hArity hFrontCtors hFirToP4 hRun) hKeys hHints hdLt hrun

/-- End-to-end front-half soundness from `pureVerifyFrontCtorsOk` + `pureVerifyFrontDescOk` +
`FirPassCompose.FirChain`. -/
theorem verify_eq_one_of_frontCtorsOk_firChain
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {idx : Nat} {rootAddr : IxCC.Ixon.Address}
    {srcRoot : IxCC.Src.CId} {root : IxCC.Fir.FunId}
    {P1 P2 P3 P4 : IxCC.Fir.Program} {plan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array IxCC.Fir.FunId}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hFront : IxCC.Recheck.runFir cfg Psrc c = .ok front)
    (hc : FirPassCompose.FirChain front.fir P1 P2 P3 P4 plan minFuel isDead origOf)
    (hsrc : front.src.roots[idx]? = some (rootAddr, srcRoot))
    (hexp : front.fir.exports[idx]? = some root)
    (hArity : pureVerifyRootArityOk front.src idx srcRoot = true)
    (hFrontCtors : pureVerifyFrontCtorsOk front cids = true)
    (hFrontDesc : pureVerifyFrontDescOk front desc cids = true)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run front.src k srcRoot
        [encVerifyParams cids p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {p : ParamsEntry.VerifyParams} {d : IxCCAiur.IxVM.Wire.Addr64}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56) (hdLt : ParamsEntry.claimDigestAllLt32 d)
    {k : Nat}
    (hrun : IxCC.Fir.run front.fir k root
      (ParamsEntry.firEncParams P4 desc p :: ParamsEntry.firEncDigestArgs d) =
      .ok (.lit (.nat 1))) :
    IxCCAiur.IxVM.verify (IxVMCertChain.toPureVerifyParams p)
      d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 :=
  IxVMCertChain.verify_eq_one_of_fir_run_one hFront hsrc hexp
    (cd3RootAgreement_of_frontCtorsOk_firChain hc hArity hFrontCtors hFrontDesc hRun)
    hKeys hHints hdLt hrun

/-! ## Section 4: `H3` Exact Bridge from `CertifiedBuild` to `CD3RootAgreement` -/

section CertifiedBuildH3Bridge

/-- Convert `CertifiedBuild.FrontPureVerifyCIds` into `Translate.PureVerifyCIds`. -/
def toPureVerifyCIds (c : CertifiedBuild.FrontPureVerifyCIds) : PureVerifyCIds :=
  { byteListNil  := c.byteListNil
    byteListCons := c.byteListCons
    digestMk     := c.digestMk
    listNil      := c.listNil
    listCons     := c.listCons
    prodMk       := c.prodMk
    paramsMk     := c.paramsMk }

theorem frontAllKeptFrom_eq_allKeptFrom (I : IxCC.Lam.Erase.Input) (c : IxCC.Src.CId) :
    ∀ i n, CertifiedBuild.frontAllKeptFrom I c i n = allKeptFrom I c i n
  | _, 0 => rfl
  | i, n + 1 => by
    simp only [CertifiedBuild.frontAllKeptFrom, allKeptFrom,
      frontAllKeptFrom_eq_allKeptFrom I c (i + 1) n]

theorem checkFrontCtorOk_eq (front : IxCC.Recheck.FrontFir) (c : IxCC.Src.CId) (nf : Nat) :
    CertifiedBuild.checkFrontCtorOk front c nf = ctorFrontStructuredOk front c nf := by
  unfold CertifiedBuild.checkFrontCtorOk ctorFrontStructuredOk
  dsimp only
  cases IxCC.Lam.Erase.Input.decl? (IxCC.Lam.Erase.Input.ofProgram front.src front.checked) c with
  | none => rfl
  | some d =>
    cases d with
    | ctor _ _ _ _ _ _ _ => rw [frontAllKeptFrom_eq_allKeptFrom]; rfl
    | defn _ _ _ _ _ | induct _ _ _ _ _ _ | recr _ _ _ _ _ _ _ _ _ _
    | quot _ _ _ | axio _ _ _ | thm _ _ _ _ => rfl

theorem checkFrontCtorMatchesP4_eq (front : IxCC.Recheck.FrontFir) (P4 : IxCC.Fir.Program)
    (c : IxCC.Src.CId) (idx nf : Nat) :
    CertifiedBuild.checkFrontCtorMatchesP4 front P4 c idx nf =
      ctorMatchesStructured front P4 c idx nf := by
  unfold CertifiedBuild.checkFrontCtorMatchesP4 ctorMatchesStructured
  dsimp only
  cases IxCC.Lam.Erase.Input.decl? (IxCC.Lam.Erase.Input.ofProgram front.src front.checked) c with
  | none => rfl
  | some d =>
    cases d with
    | ctor _ _ _ _ _ _ _ => rw [frontAllKeptFrom_eq_allKeptFrom]; rfl
    | defn _ _ _ _ _ | induct _ _ _ _ _ _ | recr _ _ _ _ _ _ _ _ _ _
    | quot _ _ _ | axio _ _ _ | thm _ _ _ _ => rfl

theorem checkFrontPureVerifyArity_eq (front : IxCC.Recheck.FrontFir)
    (rootIdx : Nat) (srcRoot : IxCC.Src.CId) :
    CertifiedBuild.checkFrontPureVerifyArity front rootIdx srcRoot =
      pureVerifyRootArityOk front.src rootIdx srcRoot := rfl

theorem checkFrontPureVerifyCtors_eq (front : IxCC.Recheck.FrontFir)
    (cids : CertifiedBuild.FrontPureVerifyCIds) :
    CertifiedBuild.checkFrontPureVerifyCtors front cids =
      pureVerifyFrontCtorsOk front (toPureVerifyCIds cids) := by
  simp only [CertifiedBuild.checkFrontPureVerifyCtors, pureVerifyFrontCtorsOk, toPureVerifyCIds,
    checkFrontCtorOk_eq]

theorem checkFrontPureVerifyDesc_eq (front : IxCC.Recheck.FrontFir)
    (desc : ParamsEntry.ParamsDesc) (cids : CertifiedBuild.FrontPureVerifyCIds) :
    CertifiedBuild.checkFrontPureVerifyDesc front desc cids =
      pureVerifyFrontDescOk front desc (toPureVerifyCIds cids) := rfl

theorem checkFrontPureVerifyP4_eq (front : IxCC.Recheck.FrontFir) (P4 : IxCC.Fir.Program)
    (desc : ParamsEntry.ParamsDesc) (cids : CertifiedBuild.FrontPureVerifyCIds) :
    CertifiedBuild.checkFrontPureVerifyP4 front P4 desc cids =
      pureVerifyCtorsMatch front P4 desc (toPureVerifyCIds cids) := by
  simp only [CertifiedBuild.checkFrontPureVerifyP4, pureVerifyCtorsMatch, toPureVerifyCIds,
    checkFrontCtorMatchesP4_eq]

/-- **In-band `H3` `CD3RootAgreement` Discharge from `CertifiedBuild.CertifiedCutoverHyps`:**
Discharges `IxVMCertChain.CD3RootAgreement` directly from the `--certified-build` boolean gate's
`CertifiedCutoverHyps` (`FirChain` + `rootArity17` + `frontCtorsOk` + `frontDescOk`) together with
the translator execution hypothesis `hRun` (supplied by the CD3 translator generated via
`ixvm-translate` / `Scripts/VerifyIxvmTranslateClosure.sh`). -/
theorem cd3RootAgreement_of_certifiedCutoverHyps
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool} {rootIdx : Nat}
    {desc : ParamsEntry.ParamsDesc} {rootAddr : IxCC.Ixon.Address}
    {srcRoot : IxCC.Src.CId} {cids : CertifiedBuild.FrontPureVerifyCIds}
    (hCut : CertifiedBuild.CertifiedCutoverHyps l fuelEraseMin inlineFuseEnabled rootIdx (some fr))
    (hDesc : l.paramsDesc? = some desc)
    (hRoot : fr.levels.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hCIds : CertifiedBuild.FrontPureVerifyCIds.ofEnvSrc? fr.input.env fr.levels.src = some cids)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k srcRoot
        [encVerifyParams (toPureVerifyCIds cids) p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    IxVMCertChain.CD3RootAgreement fr.cfg fr.input.program fr.cert fr.levels rootIdx srcRoot desc
      l.firWork := by
  obtain ⟨hFirEq, _, rA, sR, c0, hRoot', hCIds', hArity, hCtors, hDescOk, _⟩ :=
    hCut.frontHyps fr rfl desc hDesc
  rw [hRoot, Option.some.injEq, Prod.mk.injEq] at hRoot'
  obtain ⟨rfl, rfl⟩ := hRoot'
  rw [hCIds, Option.some.injEq] at hCIds'
  subst hCIds'
  have hc : FirPassCompose.FirChain fr.levels.fir l.fuelErase.program l.firDead l.firPoly l.firWork
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf := by
    rw [hFirEq, hCut.constFoldEq]
    exact hCut.firChain
  rw [checkFrontPureVerifyArity_eq] at hArity
  rw [checkFrontPureVerifyCtors_eq] at hCtors
  rw [checkFrontPureVerifyDesc_eq] at hDescOk
  exact cd3RootAgreement_of_frontCtorsOk_firChain hc hArity hCtors hDescOk hRun

/-- Decidable alignment check equating the certified gate's `.ixe` §4 constructor CIds
(`CertifiedBuild.FrontPureVerifyCIds.ofEnvSrc?`) and root CId (`front.src.roots[rootIdx]?`)
with the translator manifest's `manifestRoot` and `transCIds` (closing `C1d-2`). -/
def checkTranslatorBinding (front : IxCC.Recheck.FrontFir) (env : IxCC.Ixon.V3.Env)
    (rootIdx : Nat) (manifestRoot : IxCC.Src.CId) (transCIds : PureVerifyCIds) : Bool :=
  match front.src.roots[rootIdx]?, CertifiedBuild.FrontPureVerifyCIds.ofEnvSrc? env front.src with
  | some (_, srcRoot), some cids =>
    decide (srcRoot = manifestRoot) && decide (toPureVerifyCIds cids = transCIds)
  | _, _ => false

/-- Soundness of `checkTranslatorBinding`: identifies `front.src.roots[rootIdx]?` with
`manifestRoot` and `toPureVerifyCIds cids` with `transCIds`. -/
theorem checkTranslatorBinding_sound {front : IxCC.Recheck.FrontFir} {env : IxCC.Ixon.V3.Env}
    {rootIdx : Nat} {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (h : checkTranslatorBinding front env rootIdx manifestRoot transCIds = true) :
    (∃ rootAddr, front.src.roots[rootIdx]? = some (rootAddr, manifestRoot)) ∧
    ∃ cids, CertifiedBuild.FrontPureVerifyCIds.ofEnvSrc? env front.src = some cids ∧
      toPureVerifyCIds cids = transCIds := by
  unfold checkTranslatorBinding at h
  cases hr : front.src.roots[rootIdx]? with
  | none => rw [hr] at h; cases h
  | some rs =>
    rcases rs with ⟨rootAddr, srcRoot⟩
    rw [hr] at h
    cases hc : CertifiedBuild.FrontPureVerifyCIds.ofEnvSrc? env front.src with
    | none => rw [hc] at h; cases h
    | some cids =>
      rw [hc] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, hEqC⟩ := h
      exact ⟨⟨rootAddr, rfl⟩, cids, rfl, hEqC⟩

/-- Bridge `CertifiedCutoverHyps` + `checkTranslatorBinding = true` + a translator execution
theorem stated at `(manifestRoot, transCIds)` directly into `CD3RootAgreement` (closing `C1d-2`). -/
theorem cd3RootAgreement_of_certifiedCutoverHyps_translator
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool} {rootIdx : Nat}
    {desc : ParamsEntry.ParamsDesc} {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hCut : CertifiedBuild.CertifiedCutoverHyps l fuelEraseMin inlineFuseEnabled rootIdx (some fr))
    (hDesc : l.paramsDesc? = some desc)
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    IxVMCertChain.CD3RootAgreement fr.cfg fr.input.program fr.cert fr.levels rootIdx manifestRoot
      desc l.firWork := by
  obtain ⟨⟨_rootAddr, hRoot⟩, cids, hCIds, hEqC⟩ := checkTranslatorBinding_sound hBind
  exact cd3RootAgreement_of_certifiedCutoverHyps hCut hDesc hRoot hCIds
    (by rw [hEqC]; exact hRunTrans)

/-- **In-band `H3` `CD3RootAgreement` Discharge from `CertifiedBuild.CertifiedCutoverOptHyps`:**
supports certified `DeadJpErase` and optional certified `--const-fold` (`constFoldEnabled : Bool`),
using `hCut.frontHyps`'s direct `checkFrontPureVerifyP4 fr.levels l.firWork desc cids = true`. -/
theorem cd3RootAgreement_of_certifiedCutoverOptHyps
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool} {rootIdx : Nat}
    {constFoldEnabled : Bool} {expectedRootName : String}
    {desc : ParamsEntry.ParamsDesc} {rootAddr : IxCC.Ixon.Address}
    {srcRoot : IxCC.Src.CId} {cids : CertifiedBuild.FrontPureVerifyCIds}
    (hCut : CertifiedBuild.CertifiedCutoverOptHyps l fuelEraseMin inlineFuseEnabled rootIdx
      (some fr) constFoldEnabled expectedRootName)
    (hDesc : l.paramsDesc? = some desc)
    (hRoot : fr.levels.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hCIds : CertifiedBuild.FrontPureVerifyCIds.ofEnvSrc? fr.input.env fr.levels.src = some cids)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k srcRoot
        [encVerifyParams (toPureVerifyCIds cids) p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    IxVMCertChain.CD3RootAgreement fr.cfg fr.input.program fr.cert fr.levels rootIdx srcRoot desc
      l.firWork := by
  obtain ⟨_, _, rA, sR, c0, hRoot', hCIds', hArity, _, _, hP4Ok⟩ :=
    hCut.frontHyps fr rfl desc hDesc
  rw [hRoot, Option.some.injEq, Prod.mk.injEq] at hRoot'
  obtain ⟨rfl, rfl⟩ := hRoot'
  rw [hCIds, Option.some.injEq] at hCIds'
  subst hCIds'
  rw [checkFrontPureVerifyArity_eq] at hArity
  rw [checkFrontPureVerifyP4_eq] at hP4Ok
  exact cd3RootAgreement_of_pureVerifyRun hArity hP4Ok hRun

/-- Bridge `CertifiedCutoverOptHyps` + `checkTranslatorBinding = true` + a translator execution
theorem stated at `(manifestRoot, transCIds)` directly into `CD3RootAgreement` (supports both
`constFold = false` and `constFold = true` with certified `DeadJpErase`). -/
theorem cd3RootAgreement_of_certifiedCutoverOptHyps_translator
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool} {rootIdx : Nat}
    {constFoldEnabled : Bool} {expectedRootName : String}
    {desc : ParamsEntry.ParamsDesc} {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hCut : CertifiedBuild.CertifiedCutoverOptHyps l fuelEraseMin inlineFuseEnabled rootIdx
      (some fr) constFoldEnabled expectedRootName)
    (hDesc : l.paramsDesc? = some desc)
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    IxVMCertChain.CD3RootAgreement fr.cfg fr.input.program fr.cert fr.levels rootIdx manifestRoot
      desc l.firWork := by
  obtain ⟨⟨_rootAddr, hRoot⟩, cids, hCIds, hEqC⟩ := checkTranslatorBinding_sound hBind
  exact cd3RootAgreement_of_certifiedCutoverOptHyps hCut hDesc hRoot hCIds
    (by rw [hEqC]; exact hRunTrans)

end CertifiedBuildH3Bridge

/-! ## Section 5: `H10` Artifact Pin Manifest & Driver-Discharged Instantiation Templates -/

section H10InstantiationTemplate

universe w u

/-- Artifact-pin metadata record matching `Driver.pinJsonWithProvenance` (`<artifact>.ixa.pin.json`,
format `"ixcc-aiur-pin/1"`), including root list, optional root Ixon address, build flags
(`certifiedBuild`, `certifiedArtifact`, `constFold`, `paramsEntry`, `inlineFuse`), static
circuit metrics (`chosenMaxDegree`, `inlinedFnCount`, `maxExpandDepth`, `fuelEraseMin`), and
`S8-04` parametric row-cap fields (`rowCap?`, `bindSlope?`, `bindSlack?`, `staticHfuelOk?`). -/
structure PinnedArtifactManifest where
  entry : String
  roots : List String
  rootAddrHex : Option String
  closureDigestHex : String
  equationsDigestHex : Option String
  programDigestHex : String
  packageDigestHex : String
  chosenMaxDegree : Nat
  inlinedFnCount : Nat
  maxExpandDepth : Nat
  fuelEraseMin : Nat
  certifiedBuild : Bool
  certifiedArtifact : Bool
  constFold : Bool
  paramsEntry : Bool
  inlineFuse : Bool
  rowCap? : Option Nat := none
  bindSlope? : Option Nat := none
  bindSlack? : Option Nat := none
  staticHfuelOk? : Option Bool := none
  ptrSlope? : Option Nat := none
  ptrSlack? : Option Nat := none
  romDepth? : Option Nat := none
  romDepthPerRow? : Option Nat := none
  u32D? : Option Nat := none
  certifiedBindingsAllowlistCount? : Option Nat := none
  certifiedBindingsAllowlistDigestHex? : Option String := none
  programBytes? : Option Nat := none
  packageBytes? : Option Nat := none
  vectorized? : Option Bool := none
  vkDigestHex? : Option String := none
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Compare a parsed `<artifact>.ixa.pin.json` (`Lean.Json`) against a `PinnedArtifactManifest`
record, checking format, entry, roots, digests, provenance flags, circuit parameters, and
(when specified on the manifest) `S8-04` / Wave 18 pinned `row_cap`, `bind_slope`, `bind_slack`,
`ptr_slope`, `ptr_slack`, `rom_depth`, `rom_depth_per_row`, `u32_d`, `static_hfuel_ok`,
`certified_bindings_allowlist_count`, `certified_bindings_allowlist_blake3`, `program_bytes`,
`package_bytes`, `vectorized`, and `vk_blake3` (allowing `"vk_blake3": null` on raw pin JSONs
when `vkDigestHex? = none`). -/
def PinnedArtifactManifest.checkPinJson (m : PinnedArtifactManifest) (j : Lean.Json) : Bool :=
  let getStr (k : String) : Option String := (j.getObjValAs? String k).toOption
  let getBool (k : String) : Option Bool := (j.getObjValAs? Bool k).toOption
  let getNat (k : String) : Option Nat := (j.getObjValAs? Nat k).toOption
  let getOptStr (k : String) : Option (Option String) :=
    match j.getObjVal? k with
    | .ok .null => some none
    | .ok (.str s) => some (some s)
    | _ => none
  let getStrList (k : String) : Option (List String) :=
    (j.getObjValAs? (Array String) k).toOption.map Array.toList
  (getStr "format" == some "ixcc-aiur-pin/1") &&
  (getStr "entry" == some m.entry) &&
  (getStrList "roots" == some m.roots) &&
  (match m.rootAddrHex with
   | none => true
   | some h => getOptStr "root_address" == some (some h)) &&
  (getStr "closure_blake3" == some m.closureDigestHex) &&
  (getOptStr "equations_blake3" == some m.equationsDigestHex) &&
  (getStr "program_blake3" == some m.programDigestHex) &&
  (getStr "package_blake3" == some m.packageDigestHex) &&
  (getBool "certified_build" == some m.certifiedBuild) &&
  (getBool "certified_artifact" == some m.certifiedArtifact) &&
  (getBool "const_fold" == some m.constFold) &&
  (getBool "params_entry" == some m.paramsEntry) &&
  (getBool "inline_fuse" == some m.inlineFuse) &&
  (getNat "fuel_erase_min" == some m.fuelEraseMin) &&
  (getNat "chosen_max_degree" == some m.chosenMaxDegree) &&
  (getNat "inlined_fn_count" == some m.inlinedFnCount) &&
  (getNat "max_expand_depth" == some m.maxExpandDepth) &&
  (match m.rowCap? with
   | none => true
   | some rc => getNat "row_cap" == some rc) &&
  (match m.bindSlope? with
   | none => true
   | some bs => getNat "bind_slope" == some bs) &&
  (match m.bindSlack? with
   | none => true
   | some bsl => getNat "bind_slack" == some bsl) &&
  (match m.staticHfuelOk? with
   | none => true
   | some ok => getBool "static_hfuel_ok" == some ok) &&
  (match m.ptrSlope? with
   | none => true
   | some ps => getNat "ptr_slope" == some ps) &&
  (match m.ptrSlack? with
   | none => true
   | some psl => getNat "ptr_slack" == some psl) &&
  (match m.romDepth? with
   | none => true
   | some rd => getNat "rom_depth" == some rd) &&
  (match m.romDepthPerRow? with
   | none => true
   | some rdpr => getNat "rom_depth_per_row" == some rdpr) &&
  (match m.u32D? with
   | none => true
   | some u => getNat "u32_d" == some u) &&
  (match m.certifiedBindingsAllowlistCount? with
   | none => true
   | some cnt => getNat "certified_bindings_allowlist_count" == some cnt) &&
  (match m.certifiedBindingsAllowlistDigestHex? with
   | none => true
   | some h => getOptStr "certified_bindings_allowlist_blake3" == some (some h)) &&
  (match m.programBytes? with
   | none => true
   | some pb => getNat "program_bytes" == some pb) &&
  (match m.packageBytes? with
   | none => true
   | some pkb => getNat "package_bytes" == some pkb) &&
  (match m.vectorized? with
   | none => true
   | some v => getBool "vectorized" == some v) &&
  (match m.vkDigestHex? with
   | none =>
     match j.getObjVal? "vk_blake3" with
     | .error _ => true
     | .ok .null => true
     | .ok (.str _) => true
     | _ => false
   | some h => getOptStr "vk_blake3" == some (some h))

/-- Strict raw-pin JSON check matching `tools/ixvm-c.pin.json` where `"vk_blake3"` is `null`
when `m.vkDigestHex? = none` (and bound externally via `tools/formal-aiur.keys`), or equals
`some h` when `m.vkDigestHex? = some h`. -/
def PinnedArtifactManifest.checkRawPinJson (m : PinnedArtifactManifest) (j : Lean.Json) : Bool :=
  let getOptStr (k : String) : Option (Option String) :=
    match j.getObjVal? k with
    | .ok .null => some none
    | .ok (.str s) => some (some s)
    | _ => none
  m.checkPinJson j &&
  (getOptStr "vk_blake3" == some m.vkDigestHex?)

/-- Live rotated v0.6 (`B2M16`) reference manifest matching every field of `tools/ixvm-c.pin.json`
(`--preset ixvm --params-entry --certified-build --stream-elim`, fused `inline_fuse = true`,
`byte_list_elim = true`, `params_stream_entry = true`, `u32_d = 16`, 29 certified non-BLAKE3 bindings,
`inlined_fn_count = 1710`, `max_expand_depth = 5`, `row_cap = 2^39`,
`fuel_erase_min = 2^62 - 1 = 4611686018427387903`, `bind_slope = 63`, `bind_slack = 256`,
`ptr_slope = 1`, `ptr_slack = 54`, `rom_depth_per_row = 53288`,
`rom_depth = 29295387810463744 = 2^39 * 53288`, `vk_blake3 = null` bound via
`tools/formal-aiur.keys`). -/
def s6PureVerifyCertManifest : PinnedArtifactManifest := {
  entry := "IxVM::verify_claim"
  roots := ["IxCCAiur.IxVM.verify"]
  rootAddrHex := some "7e9f70da9ce12add0fd833a64ebd1124b8958cf101a80dd24638752005f537456589bfa1b2d29472773033fd2fa57d72a56c26c0420db9757ec203cd3359232f"
  closureDigestHex := "d3cb2b2ddbe4bd0caf7ae75659c4a7dc06eee6f8352fb739c875c11ca710930e"
  equationsDigestHex := none
  programDigestHex := "e7eca825e6eb93404d3823663f1f6778654dc4ed8e421bbee431455b97996122"
  packageDigestHex := "05a6e56e99fec9b8377c46354ef05c7db4c20cc98d01f8464d23c345984b39b1"
  chosenMaxDegree := 4
  inlinedFnCount := 1710
  maxExpandDepth := 5
  fuelEraseMin := 4611686018427387903
  certifiedBuild := true
  certifiedArtifact := true
  constFold := true
  paramsEntry := true
  inlineFuse := true
  rowCap? := some (2 ^ 39)
  bindSlope? := some 63
  bindSlack? := some 256
  staticHfuelOk? := some true
  ptrSlope? := some 1
  ptrSlack? := some 54
  romDepth? := some 29295387810463744
  romDepthPerRow? := some 53288
  u32D? := some 16
  certifiedBindingsAllowlistCount? := some 29
  certifiedBindingsAllowlistDigestHex? :=
    some "d1f4e8ce82eba4f3319554964f48d8bcb404b9a768bd26311bcfd94462fa9cc66248be5b9c5cf44308e66064f65812e6d64c122e01c59c9e689c105b21ec23bd"
  programBytes? := some 8472255
  packageBytes? := some 17957131
  vectorized? := some true
  vkDigestHex? := none
}

/-- The live reference manifest's pinned `fuelEraseMin = 2^62 - 1` and `bindSlope = 63` satisfy the
`IxVMCert` Goldilocks depth-cap headroom inequality `2^62 - 1 < (63 + 1) * 2^56 = 2^62`. -/
theorem s6PureVerifyCertManifest_fuelCap_ok :
    s6PureVerifyCertManifest.fuelEraseMin < (63 + 1) * (2 ^ 56) := by
  decide

/-- The live reference manifest's pinned parameters (`inlineFuse = true`, `rowCap = 2^39`,
`fuelEraseMin = 2^62 - 1`, `inlinedFnCount = 1710`, `maxExpandDepth = 5`, `bindSlope = 63`,
`bindSlack = 256`, `ptrSlope = 1`, `ptrSlack = 54`, `romDepth = 29295387810463744`, `u32D = 16`,
`constFold = true`) satisfy `CertifiedBuild.checkStaticHfuelParametric` (accounting for
`constFoldFuelSlack true = 1024`). -/
theorem s6PureVerifyCertManifest_staticHfuelParametric_ok :
    CertifiedBuild.checkStaticHfuelParametric
      s6PureVerifyCertManifest.inlineFuse (2 ^ 39)
      s6PureVerifyCertManifest.fuelEraseMin
      s6PureVerifyCertManifest.inlinedFnCount
      s6PureVerifyCertManifest.maxExpandDepth
      63 256 1 54 29295387810463744 16
      s6PureVerifyCertManifest.constFold = true := by
  decide

/-- The live reference manifest's `rom_depth = 29295387810463744` equals
`row_cap * rom_depth_per_row = 2^39 * 53288`. -/
theorem s6PureVerifyCertManifest_romDepthPerRow_ok :
    CertifiedBuild.checkRomDepthPerRow (2 ^ 39) 1 29295387810463744 (some 53288) = true := by
  decide

private def s6LiveRawPinJsonSample : Lean.Json :=
  Lean.Json.mkObj [
    ("vk_blake3", .null),
    ("vectorized_count", .num 40),
    ("vectorized", .bool true),
    ("u32_d", .num 16),
    ("static_hfuel_ok", .bool true),
    ("shape_ok", .bool false),
    ("shape_canon_ok", .bool false),
    ("row_cap", .num 549755813888),
    ("roots", Lean.Json.arr #[.str "IxCCAiur.IxVM.verify"]),
    ("root_address", .str "7e9f70da9ce12add0fd833a64ebd1124b8958cf101a80dd24638752005f537456589bfa1b2d29472773033fd2fa57d72a56c26c0420db9757ec203cd3359232f"),
    ("rom_depth_per_row", .num 53288),
    ("rom_depth", .num 29295387810463744),
    ("ptr_slope", .num 1),
    ("ptr_slack", .num 54),
    ("program_bytes", .num 8472255),
    ("program_blake3", .str "e7eca825e6eb93404d3823663f1f6778654dc4ed8e421bbee431455b97996122"),
    ("params_stream_entry", .bool true),
    ("params_entry", .bool true),
    ("package_bytes", .num 17957131),
    ("package_blake3", .str "05a6e56e99fec9b8377c46354ef05c7db4c20cc98d01f8464d23c345984b39b1"),
    ("max_expand_depth", .num 5),
    ("inlined_fn_count", .num 1710),
    ("inline_fuse", .bool true),
    ("fuel_erase_min", .num 4611686018427387903),
    ("format", .str "ixcc-aiur-pin/1"),
    ("export", .num 0),
    ("equations_blake3", .null),
    ("entry_index", .num 0),
    ("entry", .str "IxVM::verify_claim"),
    ("const_fold", .bool true),
    ("closure_blake3", .str "d3cb2b2ddbe4bd0caf7ae75659c4a7dc06eee6f8352fb739c875c11ca710930e"),
    ("chosen_max_degree", .num 4),
    ("certified_build", .bool true),
    ("certified_bindings_allowlist_count", .num 29),
    ("certified_bindings_allowlist_blake3",
      .str "d1f4e8ce82eba4f3319554964f48d8bcb404b9a768bd26311bcfd94462fa9cc66248be5b9c5cf44308e66064f65812e6d64c122e01c59c9e689c105b21ec23bd"),
    ("certified_artifact", .bool true),
    ("byte_list_elim", .bool true),
    ("bind_slope", .num 63),
    ("bind_slack", .num 256),
    ("artifact_format_version", .num 2),
    ("args", Lean.Json.arr #[])
  ]

#guard s6PureVerifyCertManifest.checkPinJson s6LiveRawPinJsonSample == true
#guard s6PureVerifyCertManifest.checkRawPinJson s6LiveRawPinJsonSample == true
#guard ({ s6PureVerifyCertManifest with constFold := false }).checkPinJson s6LiveRawPinJsonSample == false
#guard ({ s6PureVerifyCertManifest with inlineFuse := false }).checkPinJson s6LiveRawPinJsonSample == false
#guard ({ s6PureVerifyCertManifest with certifiedBindingsAllowlistCount? := some 22 }).checkPinJson s6LiveRawPinJsonSample == false
#guard ({ s6PureVerifyCertManifest with ptrSlope? := some 0 }).checkPinJson s6LiveRawPinJsonSample == false

/-- Definitional equality linking `CertifiedBuild.groupedClockBoundVal` to
`IxVMCertChain.ixvmGroupedClockBound` (closing `C2d-6` / `C2d-11`). -/
theorem groupedClockBoundVal_eq_ixvmGroupedClockBound
    {moduleProg : Aiur.Modules.Program IxVMCertChain.G}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (rom : Aiur.WidthROM IxVMCertChain.G)
    (numRows bindSlope bindSlack ptrSlope ptrSlack : Nat) :
    CertifiedBuild.groupedClockBoundVal
      compiled.circuit.inlined.program.functions.length
      compiled.circuit.inlined.maxExpandDepth numRows
      bindSlope bindSlack ptrSlope ptrSlack
      (BigNatChainBridge.romValDepthBound (BigNatChainBridge.decodedTraceROM compiled rom)) =
    IxVMCertChain.ixvmGroupedClockBound compiled rom numRows
      bindSlope bindSlack ptrSlope ptrSlack := rfl

/-- Discharge `IxVMCertChain.ixvmGroupedClockBound ≤ minFuel` directly from
`CertifiedBuild.checkStaticHfuel55 false minFuel ... = true` and `numRows ≤ 2^39`. -/
theorem ixvmGroupedClockBound_le_of_checkStaticHfuel55
    {moduleProg : Aiur.Modules.Program IxVMCertChain.G}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (rom : Aiur.WidthROM IxVMCertChain.G)
    {minFuel numRows bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hchk : CertifiedBuild.checkStaticHfuel55 false minFuel
      compiled.circuit.inlined.program.functions.length
      compiled.circuit.inlined.maxExpandDepth 0 bindSlope bindSlack ptrSlope ptrSlack
      (BigNatChainBridge.romValDepthBound (BigNatChainBridge.decodedTraceROM compiled rom)) = true)
    (hrows : numRows ≤ 2 ^ 39) :
    IxVMCertChain.ixvmGroupedClockBound compiled rom numRows
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel :=
  CertifiedBuild.checkStaticHfuel55_grouped_sound hchk hrows

/-- Discharge `IxVMCertChain.ixvmGroupedClockBound ≤ minFuel` directly from
`CertifiedBuild.checkStaticHfuelParametric false rowCap minFuel ... = true` and `numRows ≤ rowCap`. -/
theorem ixvmGroupedClockBound_le_of_checkStaticHfuelParametric
    {moduleProg : Aiur.Modules.Program IxVMCertChain.G}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (rom : Aiur.WidthROM IxVMCertChain.G)
    {rowCap minFuel numRows bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hchk : CertifiedBuild.checkStaticHfuelParametric false rowCap minFuel
      compiled.circuit.inlined.program.functions.length
      compiled.circuit.inlined.maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack
      (BigNatChainBridge.romValDepthBound (BigNatChainBridge.decodedTraceROM compiled rom)) 0 = true)
    (hrows : numRows ≤ rowCap) :
    IxVMCertChain.ixvmGroupedClockBound compiled rom numRows
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel :=
  CertifiedBuild.checkStaticHfuelParametric_grouped_sound hchk hrows

/-- Discharge `ixvmGroupedClockBound + constFoldFuelSlack constFold ≤ minFuel` directly from
`CertifiedBuild.checkStaticHfuelParametric false rowCap minFuel ... 0 constFold = true` and
`numRows ≤ rowCap` (supports both `constFold = false` and `constFold = true`). -/
theorem ixvmGroupedClockBound_le_of_checkStaticHfuelParametric_constFold
    {moduleProg : Aiur.Modules.Program IxVMCertChain.G}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (rom : Aiur.WidthROM IxVMCertChain.G)
    {rowCap minFuel numRows bindSlope bindSlack ptrSlope ptrSlack : Nat}
    {constFold : Bool}
    (hchk : CertifiedBuild.checkStaticHfuelParametric false rowCap minFuel
      compiled.circuit.inlined.program.functions.length
      compiled.circuit.inlined.maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack
      (BigNatChainBridge.romValDepthBound (BigNatChainBridge.decodedTraceROM compiled rom))
      0 constFold = true)
    (hrows : numRows ≤ rowCap) :
    IxVMCertChain.ixvmGroupedClockBound compiled rom numRows
      bindSlope bindSlack ptrSlope ptrSlack +
      ConstFoldProof.constFoldFuelSlack constFold ≤ minFuel :=
  CertifiedBuild.checkStaticHfuelParametric_grouped_sound_constFold hchk hrows

private theorem evalRhs_withExports (P : IxCC.Fir.Program) (es : List IxCC.Fir.FunId)
    (ρ : IxCC.Fir.Env) (r : IxCC.Fir.Rhs) :
    IxCC.Fir.evalRhs { P with exports := es } ρ r = IxCC.Fir.evalRhs P ρ r := by
  cases r <;> rfl

private theorem eval_withExports_aux (P : IxCC.Fir.Program) (es : List IxCC.Fir.FunId) :
    ∀ k : Nat,
      (∀ ρ J c, IxCC.Fir.eval { P with exports := es } k ρ J c = IxCC.Fir.eval P k ρ J c) ∧
      (∀ f vs, IxCC.Fir.evalCall { P with exports := es } k f vs = IxCC.Fir.evalCall P k f vs) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihK =>
    let P' : IxCC.Fir.Program := { P with exports := es }
    have hCall : ∀ f vs, IxCC.Fir.evalCall P' k f vs = IxCC.Fir.evalCall P k f vs := by
      intro f vs
      have hfunEq : P'.fun? f = P.fun? f := rfl
      rw [IxCC.Fir.evalCall.eq_def, IxCC.Fir.evalCall.eq_def, hfunEq]
      cases P.fun? f with
      | none => rfl
      | some fd =>
        dsimp only
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          cases k with
          | zero => rfl
          | succ k' => exact (ihK k' (Nat.lt_succ_self k')).1 _ [] fd.body
        · simp only [hlen, ↓reduceIte]
    have hEvalM : ∀ m : Nat,
        (∀ ρ J c, c.size + IxCC.Fir.jweight J ≤ m →
          IxCC.Fir.eval P' k ρ J c = IxCC.Fir.eval P k ρ J c) ∧
        (∀ ρ J key alts d,
          IxCC.Fir.Code.altsSize alts + IxCC.Fir.Code.optSize d + IxCC.Fir.jweight J + 1 ≤ m →
          IxCC.Fir.evalAlts P' k ρ J key alts d = IxCC.Fir.evalAlts P k ρ J key alts d) := by
      intro m
      induction m with
      | zero =>
        refine ⟨fun _ _ c hle => ?_, fun _ _ _ _ _ hle => by omega⟩
        have := IxCC.Fir.Code.size_pos c
        omega
      | succ m ihM =>
        refine ⟨?_, ?_⟩
        · intro ρ J c hle
          cases c with
          | bind x r c' =>
            have hsz : c'.size + IxCC.Fir.jweight J ≤ m := by
              simp only [IxCC.Fir.Code.size] at hle; omega
            cases r with
            | call f as =>
              rw [IxCC.Fir.eval.eq_def, IxCC.Fir.eval.eq_def]; dsimp only
              cases IxCC.Fir.evalArgs ρ as with
              | none => rfl
              | some vs =>
                dsimp only
                rw [hCall f vs]
                cases IxCC.Fir.evalCall P k f vs with
                | ok v => exact ihM.1 _ J c' hsz
                | timeout | resource _ | trap | stuck => rfl
            | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
              rw [IxCC.Fir.eval.eq_def, IxCC.Fir.eval.eq_def]; dsimp only
              rw [evalRhs_withExports P es]
              cases IxCC.Fir.evalRhs P ρ _ with
              | ok v => exact ihM.1 _ J c' hsz
              | timeout | resource _ | trap | stuck => rfl
          | jp j ps isRec b c' =>
            rw [IxCC.Fir.eval.eq_def, IxCC.Fir.eval.eq_def]; dsimp only
            have hsz : c'.size +
                IxCC.Fir.jweight ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec } :: J) ≤ m := by
              simp only [IxCC.Fir.Code.size, IxCC.Fir.jweight, IxCC.Fir.JEntry.weight,
                Bool.false_eq_true, ↓reduceIte] at hle ⊢
              omega
            exact ihM.1 ρ _ c' hsz
          | jmp j as =>
            cases hl : IxCC.Fir.lookupJ j J with
            | none =>
              rw [IxCC.Fir.eval.eq_def, IxCC.Fir.eval.eq_def]; dsimp only
              rw [hl]
            | some er =>
              rcases er with ⟨e, rest⟩
              rw [IxCC.Fir.eval.eq_def, IxCC.Fir.eval.eq_def]; dsimp only
              rw [hl]
              cases IxCC.Fir.evalArgs ρ as with
              | none => rfl
              | some vs =>
                dsimp only
                split
                · split
                  · cases k with
                    | zero => rfl
                    | succ k' => exact (ihK k' (Nat.lt_succ_self k')).1 _ _ e.body
                  · rename_i hnc
                    have hcf : e.charged = false := Bool.eq_false_iff.mpr hnc
                    have hw := IxCC.Fir.lookupJ_weight j hl
                    have hsz : e.body.size + IxCC.Fir.jweight (e.after rest) ≤ m := by
                      rw [IxCC.Fir.JEntry.jweight_after]
                      simp only [IxCC.Fir.JEntry.weight, hcf, Bool.false_eq_true, ↓reduceIte] at hw
                      simp only [IxCC.Fir.Code.size] at hle; omega
                    exact ihM.1 _ _ e.body hsz
                · rfl
          | case x alts d =>
            rw [IxCC.Fir.eval.eq_def, IxCC.Fir.eval.eq_def]; dsimp only [P']
            cases ρ.get? x with
            | none => rfl
            | some v =>
              dsimp only
              cases v.asCtor P.known with
              | none => rfl
              | some kc =>
                exact ihM.2 ρ J kc.1 alts d (by simp only [IxCC.Fir.Code.size] at hle; omega)
          | ret _ | trap =>
            rw [IxCC.Fir.eval.eq_def, IxCC.Fir.eval.eq_def]
          | tcall f as =>
            rw [IxCC.Fir.eval.eq_def, IxCC.Fir.eval.eq_def]; dsimp only
            cases IxCC.Fir.evalArgs ρ as with
            | none => rfl
            | some vs => exact hCall f vs
        · intro ρ J key alts d hle
          cases alts with
          | nil =>
            rw [IxCC.Fir.evalAlts.eq_def, IxCC.Fir.evalAlts.eq_def]; dsimp only
            cases d with
            | none => rfl
            | some c =>
              exact ihM.1 ρ J c (by
                simp only [IxCC.Fir.Code.altsSize, IxCC.Fir.Code.optSize] at hle; omega)
          | cons hd tl =>
            rcases hd with ⟨key', body⟩
            rw [IxCC.Fir.evalAlts.eq_def, IxCC.Fir.evalAlts.eq_def]; dsimp only
            split
            · exact ihM.1 ρ J body (by
                simp only [IxCC.Fir.Code.altsSize] at hle; omega)
            · exact ihM.2 ρ J key tl d (by
                simp only [IxCC.Fir.Code.altsSize] at hle
                have := IxCC.Fir.Code.size_pos body; omega)
    exact ⟨fun ρ J c => (hEvalM (c.size + IxCC.Fir.jweight J)).1 ρ J c (Nat.le_refl _), hCall⟩

/-- `IxCC.Fir.run` does not depend on `P.exports`. -/
theorem firRun_withExports (P : IxCC.Fir.Program) (es : List IxCC.Fir.FunId)
    (k : Nat) (f : IxCC.Fir.FunId) (args : List IxCC.Fir.Val) :
    IxCC.Fir.run { P with exports := es } k f args = IxCC.Fir.run P k f args :=
  (eval_withExports_aux P es k).2 f args

private theorem firEncBytes_withExports (P : IxCC.Fir.Program) (es : List IxCC.Fir.FunId)
    (desc : ParamsEntry.ParamsDesc) (bs : List UInt8) :
    ParamsEntry.firEncBytes { P with exports := es } desc bs =
      ParamsEntry.firEncBytes P desc bs := by
  induction bs with
  | nil => rfl
  | cons b _ ih =>
    exact congrArg
      (fun tl => IxCC.Fir.Val.ctor (ParamsEntry.ctorInfoAt P desc.bytes.idxCons)
        [.lit (.nat b.toNat), tl]) ih

private theorem firEncBytesList_withExports (P : IxCC.Fir.Program) (es : List IxCC.Fir.FunId)
    (desc : ParamsEntry.ParamsDesc) (xs : List (IxCCAiur.IxVM.Wire.DigestWords × List UInt8)) :
    ParamsEntry.firEncBytesList { P with exports := es } desc xs =
      ParamsEntry.firEncBytesList P desc xs := by
  induction xs with
  | nil => rfl
  | cons kb _ ih =>
    have hhd : ParamsEntry.firEncBytesPair { P with exports := es } desc kb =
        ParamsEntry.firEncBytesPair P desc kb :=
      congrArg
        (fun b => IxCC.Fir.Val.ctor (ParamsEntry.ctorInfoAt P desc.bytesPair.idxMk)
          [ParamsEntry.firEncDigestVal P desc kb.1, b])
        (firEncBytes_withExports P es desc kb.2)
    exact congrArg₂
      (fun hd tl => IxCC.Fir.Val.ctor (ParamsEntry.ctorInfoAt P desc.bytesList.idxCons) [hd, tl])
      hhd ih

private theorem firEncTagsList_withExports (P : IxCC.Fir.Program) (es : List IxCC.Fir.FunId)
    (desc : ParamsEntry.ParamsDesc) (xs : List (IxCCAiur.IxVM.Wire.DigestWords × Nat)) :
    ParamsEntry.firEncTagsList { P with exports := es } desc xs =
      ParamsEntry.firEncTagsList P desc xs := by
  induction xs with
  | nil => rfl
  | cons kt _ ih =>
    exact congrArg
      (fun tl => IxCC.Fir.Val.ctor (ParamsEntry.ctorInfoAt P desc.tagsList.idxCons)
        [ParamsEntry.firEncTagsPair P desc kt, tl]) ih

/-- `ParamsEntry.firEncParams` does not depend on `P.exports`. -/
theorem firEncParams_withExports (P : IxCC.Fir.Program) (es : List IxCC.Fir.FunId)
    (desc : ParamsEntry.ParamsDesc) (p : ParamsEntry.VerifyParams) :
    ParamsEntry.firEncParams { P with exports := es } desc p =
      ParamsEntry.firEncParams P desc p := by
  change IxCC.Fir.Val.ctor (ParamsEntry.ctorInfoAt P desc.params.idxMk) _ =
    IxCC.Fir.Val.ctor (ParamsEntry.ctorInfoAt P desc.params.idxMk) _
  congr 1
  simp only [firEncBytes_withExports, firEncBytesList_withExports, firEncTagsList_withExports]

/-- **Unfused Alias-Wrapper Soundness (`ixvmC_sound_alias`):**
Unfused counterpart of `IxVMCertChain.ixvmC_sound_inlineFuse_except_alias` supporting a
passthrough alias entrypoint `entry.resolved.name` (such as `"IxVM::verify_claim"`) forwarding
`paramsEntryParamNames` directly to `Prog::<entryName>` (`"Prog::params_main0"`), and supporting
`--params-entry` lowering on `{ P4 with exports := exportsLow }` (e.g. `exportsLow = []`,
omitting the `Nat`-only `main0` wrapper while preserving exact `Fir.run` semantics via
`firRun_withExports`). -/
theorem ixvmC_sound_alias (V : Type w) [Ix.Kernel.SetTheory V]
    {P0 P1 P2 P3 P4 : IxCC.Fir.Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : IxCC.Key.CtorKey → Nat → Bool}
    {origOf : Array IxCC.Fir.FunId}
    (hc : FirPassCompose.FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {exportsLow : List IxCC.Fir.FunId}
    {cert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {bigPlan : BigNatLower.BigNatPlan}
    {bindings : List (IxCC.Fir.FunId × String)}
    {moduleProg : Aiur.Modules.Program IxVMCertChain.G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigNatWholeProof.BigLoweredWorld { P4 with exports := exportsLow } cert sched lp bigPlan
      prepared.environment.source.world (bindings.map Prod.fst))
    (hbc : BigNatWholeProof.bigCoreProgram { P4 with exports := exportsLow } cert bigPlan = true)
    (hix : WitnessIO.IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hAlias : Gadgets.WorldHasFn prepared.environment.source.world entry.resolved.name
      ParamsEntry.paramsEntryParamNames
      (.call (Lower.qualified entryName) (some [])
        (ParamsEntry.paramsEntryParamNames.map (Aiur.Generic.Expr.var (α := IxVMCertChain.G)))))
    {root : IxCC.Fir.FunId} {fd : IxCC.Fir.Fun}
    (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsEntry.ParamsDesc) (hdesc : desc.matches { P4 with exports := exportsLow } cert root = true)
    (hclean : IxVMCertChain.paramsBigRepClean { P4 with exports := exportsLow } cert bigPlan desc root = true)
    (hentry : Gadgets.WorldHasFn prepared.environment.source.world (Lower.qualified entryName)
      ParamsEntry.paramsEntryParamNames
      (Lower.qualifyExprF IxVMCertChain.G (ParamsEntry.paramsEntryBody desc (Lower.funName root))))
    (hreaders : ParamsEntry.ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : IxVMCertChain.CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM IxVMCertChain.G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : IxVMCertChain.G}
    {wires : List (Aiur.WireValue IxVMCertChain.G)} {output : Aiur.WireValue IxVMCertChain.G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message IxVMCertChain.G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow IxVMCertChain.G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigNatWholeProof.BigPtrEqClockBudgetRelative { P4 with exports := exportsLow } cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative { P4 with exports := exportsLow } cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : IxVMCertChain.ixvmGroupedClockBound compiled rom rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMCertChain.IxVMKernelConclusion V p
        (IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  let P4Low : IxCC.Fir.Program := { P4 with exports := exportsLow }
  obtain ⟨value, heap, hevalBnd, hrep, hcells, hromValid⟩ :=
    BigNatChainBridge.prepared_depth_grouped_activated_heap_sound_bounded_cells prepared compiled physical
      certified bits groupPlan activated selected valid signed rooted outside hrows
      Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded
  have hvalUnit : value = .tuple [] := IxVMCertChain.represents_tuple_nil_eq hrep
  subst hvalUnit
  obtain ⟨dAlias, hltAlias, evEntry⟩ :=
    IxVMCertChain.evalFnN_alias_step (by decide : ParamsEntry.paramsEntryParamNames.Nodup) hAlias
      (Backward.EvalFnN.ofEvalFnBounded hevalBnd)
  have hcap : ∀ (dId : Nat) (v : IxCC.Fir.Val) (w : Aiur.SourceValue IxVMCertChain.G),
      (BigNatWholeProof.bigFast P4Low cert).isPtrData dId = true →
      BigNatWholeProof.BTVR P4Low cert bigPlan (BigNatWholeProof.bigFast P4Low cert) heap (.base (.data dId)) v w →
      BigNatWholeProof.firValCtorDepth v ≤
        BigNatChainBridge.romValDepthBound (BigNatChainBridge.decodedTraceROM compiled rom) :=
    fun _ _ _ hptr hbtvr =>
      BigNatChainBridge.btvr_firValCtorDepth_le_romValDepthBound hromValid hcells hptr hbtvr
  obtain ⟨p, d, _, _, dRoot, hlt, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    ParamsEntry.paramsEntry_eval_root_N hix hreaders hentry
      (Backward.EvalFnN.mono (Nat.le_of_lt hltAlias) evEntry)
  have hStep : ∃ k : Nat,
      k ≤ IxVMCertChain.ixvmGroupedClockBound compiled rom rows.length
        bindSlope bindSlack ptrSlope ptrSlack ∧
      IxCC.Fir.run P4Low k root (ParamsEntry.firEncParams P4Low desc p :: ParamsEntry.firEncDigestArgs d) =
        .ok (.lit (.nat 1)) := by
    cases hemp : bigPlan.isEmpty with
    | false =>
      obtain ⟨hbtvrs, hvalsOk, hRetEq, hRetFn⟩ :=
        IxVMCertChain.paramsAndDigest_to_btvrs_valsOk (P := P4Low) hfun hdesc hclean hKeys hHints hPRel hdLt
      obtain ⟨k, v, hk, hrun4, hbtvr⟩ :=
        BigNatChainBridge.typed_backward_sound_big_bound_nonempty_relative
          TypedGadgets.fieldCompatible64_goldilocks lw hemp hbc hbud hcap (hBound hemp)
          hfun hsz (Aiur.Heap.Extends.refl heap) hbtvrs hvalsOk evRoot
      rw [hRetEq] at hbtvr
      have hv1 : v = .lit (.nat 1) :=
        IxVMCertChain.btvr_fieldNat_eq_one TypedGadgets.fieldCompatible64_goldilocks hRetFn hbtvr
      subst hv1
      have hmul : (bindSlope + 1) * (dRoot + 1) ≤
          (bindSlope + 1) * BigNatChainBridge.groupedCircuitDepth compiled rows.length :=
        Nat.mul_le_mul_left (bindSlope + 1) hlt
      exact ⟨k, by unfold IxVMCertChain.ixvmGroupedClockBound; omega, hrun4⟩
    | true =>
      have hbindNil : bindings = [] := hEmpty hemp
      subst hbindNil
      obtain ⟨htvrs, hvalsOk, hRetFn⟩ :=
        ParamsEntry.paramsAndDigest_to_tvrs_valsOk (P := P4Low) hfun hdesc hKeys hHints hPRel hdLt
      have hcore := BigNatWholeProof.coreProgram_of_bigCoreProgram_empty (P := P4Low) hbc hemp
      obtain ⟨k, v, hk, hrun4, htvr⟩ :=
        TypedBackward.typed_backward_sound_bounded TypedGadgets.fieldCompatible64_goldilocks
          (lw.toTypedLoweredWorld hemp) hcore hfun hsz
          (BigNatChainBridge.bigPtrEqClockBudgetRelative_to_ptrEqClockBudget hbc hemp hbud hcap)
          htvrs hvalsOk evRoot
      have hv1 : v = .lit (.nat 1) :=
        IxVMCertChain.tvr_fieldNat_eq_one_cc TypedGadgets.fieldCompatible64_goldilocks hRetFn htvr
      subst hv1
      have hdLe : BigNatChainBridge.groupedCircuitDepth compiled rows.length ≤
          (bindSlope + 1) * BigNatChainBridge.groupedCircuitDepth compiled rows.length :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos bindSlope)
      have hmaxR : ptrSlope * BigNatChainBridge.romValDepthBound (BigNatChainBridge.decodedTraceROM compiled rom) + ptrSlack ≤
          Nat.max bindSlack (ptrSlope * BigNatChainBridge.romValDepthBound (BigNatChainBridge.decodedTraceROM compiled rom) + ptrSlack) :=
        Nat.le_max_right _ _
      exact ⟨k, by unfold IxVMCertChain.ixvmGroupedClockBound; omega, hrun4⟩
  obtain ⟨k, hk, hrun4Low⟩ := hStep
  have hrun4 : IxCC.Fir.run P4 k root
      (ParamsEntry.firEncParams P4 desc p :: ParamsEntry.firEncDigestArgs d) =
      .ok (.lit (.nat 1)) := by
    dsimp only [P4Low] at hrun4Low
    rw [firRun_withExports P4 exportsLow, firEncParams_withExports P4 exportsLow] at hrun4Low
    exact hrun4Low
  have hkMin : k ≤ minFuel := hk.trans hfuel
  have heval4 : IxCC.Fir.evalCall P4 k root
      (ParamsEntry.firEncParams P4 desc p :: ParamsEntry.firEncDigestArgs d) =
      .ok (.lit (.nat 1)) := by
    rwa [IxCC.Fir.run_eq] at hrun4
  obtain ⟨v0, h0, hrel⟩ := FirPassCompose.evalCall_firChain hc hkMin hplan hexp0 heval4
  have hv01 : v0 = .lit (.nat 1) := DeadFieldErase.ValRel.eq_of_lit hrel
  subst hv01
  obtain ⟨hdEq, hdLt'⟩ := IxVMCertChain.digestWords_eq_goldilocks hds hdLt
  subst hdEq
  have hrunFront : IxCC.Fir.run front.fir k root
      (ParamsEntry.firEncParams P4 desc p ::
        ParamsEntry.firEncDigestArgs (IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)) =
      .ok (.lit (.nat 1)) := by
    rw [hP0, IxCC.Fir.run_eq]
    exact h0
  have hv := IxVMCertChain.verify_eq_one_of_fir_run_one hFront hsrc hexpFront hCD3 hKeys hHints hdLt' hrunFront
  exact ⟨p, IxVMCertChain.ixvmKernelConclusion_of_verify_eq_one V hdLt' hKeys hHints hv⟩

private theorem certifiedBuild_paramsBigRepClean_eq (P : IxCC.Fir.Program)
    (cert : IxCC.Fir.Shape.ShapeCert) (plan : BigNatLower.BigNatPlan)
    (desc : ParamsEntry.ParamsDesc) (root : IxCC.Fir.FunId) :
    CertifiedBuild.paramsBigRepClean P cert plan desc root =
      IxVMCertChain.paramsBigRepClean P cert plan desc root := rfl

/-- **Consumer-Usable `VSet.{u}` `no-False` Corollary for the Certified Unfused Alias Variant
(`ixvmC_alias_check_no_False_genuine_VSet`, closing `A0d-3`):**
Composes `ixvmC_sound_alias` directly with `ixvmC_conclusion_check_no_False_genuine_VSet`
(eliminating `∀ rt` quantifiers and `ByteList` `Blake3CollisionAt`; ready to wire to `S7-1`'s
run-scoped collision refinement as a 1-line drop-in). -/
theorem ixvmC_alias_check_no_False_genuine_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {P0 P1 P2 P3 P4 : IxCC.Fir.Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : IxCC.Key.CtorKey → Nat → Bool}
    {origOf : Array IxCC.Fir.FunId}
    (hc : FirPassCompose.FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {exportsLow : List IxCC.Fir.FunId}
    {cert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {bigPlan : BigNatLower.BigNatPlan}
    {bindings : List (IxCC.Fir.FunId × String)}
    {moduleProg : Aiur.Modules.Program IxVMCertChain.G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigNatWholeProof.BigLoweredWorld { P4 with exports := exportsLow } cert sched lp bigPlan
      prepared.environment.source.world (bindings.map Prod.fst))
    (hbc : BigNatWholeProof.bigCoreProgram { P4 with exports := exportsLow } cert bigPlan = true)
    (hix : WitnessIO.IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hAlias : Gadgets.WorldHasFn prepared.environment.source.world entry.resolved.name
      ParamsEntry.paramsEntryParamNames
      (.call (Lower.qualified entryName) (some [])
        (ParamsEntry.paramsEntryParamNames.map (Aiur.Generic.Expr.var (α := IxVMCertChain.G)))))
    {root : IxCC.Fir.FunId} {fd : IxCC.Fir.Fun}
    (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsEntry.ParamsDesc) (hdesc : desc.matches { P4 with exports := exportsLow } cert root = true)
    (hclean : IxVMCertChain.paramsBigRepClean { P4 with exports := exportsLow } cert bigPlan desc root = true)
    (hentry : Gadgets.WorldHasFn prepared.environment.source.world (Lower.qualified entryName)
      ParamsEntry.paramsEntryParamNames
      (Lower.qualifyExprF IxVMCertChain.G (ParamsEntry.paramsEntryBody desc (Lower.funName root))))
    (hreaders : ParamsEntry.ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : IxVMCertChain.CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM IxVMCertChain.G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : IxVMCertChain.G}
    {wires : List (Aiur.WireValue IxVMCertChain.G)} {output : Aiur.WireValue IxVMCertChain.G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message IxVMCertChain.G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow IxVMCertChain.G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigNatWholeProof.BigPtrEqClockBudgetRelative { P4 with exports := exportsLow } cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative { P4 with exports := exportsLow } cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : IxVMCertChain.ixvmGroupedClockBound compiled rom rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.Addr64}
    (hRef : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader
            (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr) :
    ∃ p : ParamsEntry.VerifyParams,
      let p' := IxVMCertChain.toPureVerifyParams p
      let d := IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
      IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk p' ∧
      IxCCAiur.IxVM.verify p' d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
      IxCCAiur.IxVM.b2m16PureAddr64 p'.claim = d ∧
      @IxVMCertChain.IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p d ∧
      (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision p' refClaim ∨
       IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision p'
         (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
           (IxCCAiur.IxVM.Wire.parseClaimHeader
             (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
         refRoleBytes ∨
       IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision p' refConstBytes) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨p, hConc⟩ :=
    ixvmC_sound_alias.{u + 1} Ix.Kernel.VSet.{u} hc prepared lw hbc hix compiled physical certified
      bits groupPlan activated selected hAlias hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders
      hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside hrows checked arguments decoded
      hbud hBound hEmpty hfuel
  exact ⟨p, IxVMCertChain.paramsByteListOk_toPureVerifyParams p, hConc.2.2.2.2.1,
    hConc.2.2.2.2.2.1, hConc,
    IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_check_no_False_anyAdvice_VSet hΩ hRef hConc
      hKind hSC hRoleHash hRoleParse hConstHash hFalseConst⟩

/-- **Gate-Composed `H10` Instantiation Template (`h10_ixvmC_sound_of_certifiedCutover`):**
Composes `CertifiedBuild.CertifiedCutoverHyps` (which discharges `hDesc`, `hAliasSpec`, `selected`,
`hEntryEq`, `hix : IxVMIOWorld`, `FirChain`, `BigLoweredWorld`, `ParamsEntry`, and structural `H3`),
`cd3RootAgreement_of_certifiedCutoverHyps`, `Aiur.Trace.compileAndReplayParCertified` (`ArtifactValid`),
and `ixvmC_sound_alias`. See `h10_ixvmC_sound_of_driverCertified` for the full driver-discharged
variant eliminating `hFront`, `hRaw`, `hlow`, and `hCut`. -/
theorem h10_ixvmC_sound_of_certifiedCutover (V : Type w) [Ix.Kernel.SetTheory V]
    (l : Driver.TypedLinked) (fr : Driver.Front) (fuelEraseMin rootIdx : Nat)
    (hCut : CertifiedBuild.CertifiedCutoverHyps l fuelEraseMin false rootIdx (some fr))
    {lpOrig : TypedLower.LoweredProgram} (hRaw : l.loweredRaw? = some lpOrig)
    (hlow : BigNatLower.lowerProgramWithBigNat { l.firWork with exports := [] } l.lowered.cert l.resolvedSched true profileRows =
      .ok (lpOrig, l.bigNatPlan))
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    {cids : CertifiedBuild.FrontPureVerifyCIds}
    (hRoot : fr.levels.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hCIds : CertifiedBuild.FrontPureVerifyCIds.ofEnvSrc? fr.input.env fr.levels.src = some cids)
    (hFront : IxCC.Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k srcRoot
        [encVerifyParams (toPureVerifyCIds cids) p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {bindings : List (IxCC.Fir.FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    {rom : Aiur.WidthROM IxVMCertChain.G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : IxVMCertChain.G}
    {wires : List (Aiur.WireValue IxVMCertChain.G)} {output : Aiur.WireValue IxVMCertChain.G}
    (signed : Aiur.Circuit.Erasure.Signed
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message IxVMCertChain.G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow IxVMCertChain.G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    (hbud : BigNatWholeProof.BigPtrEqClockBudgetRelative { l.firWork with exports := [] } l.lowered.cert l.resolvedSched
      l.bigNatPlan ptrSlope ptrSlack)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hfuel : IxVMCertChain.ixvmGroupedClockBound
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp)
      rom rows.length bindSlope bindSlack ptrSlope ptrSlack ≤ fuelEraseMin) :
    let compiled := IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      (∃ replays maxChosenDeg,
        Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk = .ok (compiled, replays, maxChosenDeg)) ∧
      ∃ p : ParamsEntry.VerifyParams,
        IxVMCertChain.IxVMKernelConclusion V p
          (IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  obtain ⟨hValid, hEqOk⟩ := IxVMCertChain.compiledOfCertified_spec l.prepared compCfg
    perChipDegreeBudget logBlowup extDegree isZk hcomp
  obtain ⟨desc, hDesc⟩ := hCut.paramsActive
  obtain ⟨spec, hAliasSpec, hSpecEntry, entry, selected, hEntryEq⟩ := hCut.aliasSelected
  obtain ⟨hFirEq, _⟩ := hCut.frontHyps fr rfl desc hDesc
  obtain ⟨root, fd, hexp0Get, hexp0Mem, hfun, hsz, hplan⟩ := hCut.rootInfo
  obtain ⟨lpRaw, hRaw', hUnfChk⟩ := hCut.unfusedHyps
  rw [hRaw, Option.some.injEq] at hRaw'
  subst hRaw'
  have lw : BigNatWholeProof.BigLoweredWorld { l.firWork with exports := [] } l.lowered.cert l.resolvedSched lpOrig
      l.bigNatPlan l.prepared.environment.source.world (bindings.map Prod.fst) := by
    rw [hBindFids]
    exact CertifiedBuild.bigLoweredWorld_of_checkUnfused TypedGadgets.fieldCompatible64_goldilocks
      hlow l.prepared.environment.source hUnfChk
  have hc : FirPassCompose.FirChain l.firInput l.fuelErase.program l.firDead l.firPoly l.firWork
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf := by
    rw [hCut.constFoldEq]
    exact hCut.firChain
  obtain ⟨_hdescM, _hcleanB, hbcLow, hdescLow, hcleanLow, hreaders, hentry, hAliasAll⟩ :=
    hCut.paramsHyps desc hDesc root hexp0Get
  rw [certifiedBuild_paramsBigRepClean_eq] at hcleanLow
  have hAlias : Gadgets.WorldHasFn l.prepared.environment.source.world entry.resolved.name
      ParamsEntry.paramsEntryParamNames
      (.call (Lower.qualified (l.paramsEntryName?.getD (Lower.entryName 0))) (some [])
        (ParamsEntry.paramsEntryParamNames.map (Aiur.Generic.Expr.var (α := IxVMCertChain.G)))) := by
    rw [hEntryEq, ← hSpecEntry]
    exact hAliasAll spec hAliasSpec
  have hCD3 := cd3RootAgreement_of_certifiedCutoverHyps hCut hDesc hRoot hCIds hRun
  have hexpFront : fr.levels.fir.exports[rootIdx]? = some root := by
    rw [hFirEq]
    exact hexp0Get
  have hEmpty : l.bigNatPlan.isEmpty = true → bindings = [] := fun he => by
    have hNil := hCut.emptyBindings he
    rw [← hBindFids] at hNil
    cases bindings with
    | nil => rfl
    | cons _ _ => cases hNil
  rw [← hEntryEq] at signed rooted
  exact ⟨hValid, hEqOk,
    ixvmC_sound_alias V hc l.prepared lw hbcLow hCut.ixvmIOWorld
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp)
      physical certified bits groupPlan activated selected hAlias hfun hsz hplan hexp0Mem
      desc hdescLow hcleanLow hentry hreaders hFront hFirEq hRoot hexpFront hCD3 valid signed rooted
      outside hrows checked arguments decoded hbud hBound hEmpty hfuel⟩

/-- **Driver-Discharged `H10` End-to-End Soundness (`h10_ixvmC_sound_of_driverCertified`):**
Takes the actual certified `Driver.frontCertified`, `Driver.linkTypedWithEnv`, and boolean
`(CertifiedBuild.evaluateCertifiedCutoverChecks ...).mandatoryOk = true` directly — formally
discharging `hCut`, `hFront`, `hRaw`, `hlow`, `hDesc`, `hAliasSpec`, `selected`, `hEntryEq`,
and `hix : WitnessIO.IxVMIOWorld` with zero opaque driver hypotheses. -/
theorem h10_ixvmC_sound_of_driverCertified (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : Schedule.CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true)
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    {cids : CertifiedBuild.FrontPureVerifyCIds}
    (hRoot : fr.levels.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hCIds : CertifiedBuild.FrontPureVerifyCIds.ofEnvSrc? fr.input.env fr.levels.src = some cids)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k srcRoot
        [encVerifyParams (toPureVerifyCIds cids) p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {bindings : List (IxCC.Fir.FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    {rom : Aiur.WidthROM IxVMCertChain.G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : IxVMCertChain.G}
    {wires : List (Aiur.WireValue IxVMCertChain.G)} {output : Aiur.WireValue IxVMCertChain.G}
    (signed : Aiur.Circuit.Erasure.Signed
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message IxVMCertChain.G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow IxVMCertChain.G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    (hbud : BigNatWholeProof.BigPtrEqClockBudgetRelative { l.firWork with exports := [] } l.lowered.cert l.resolvedSched
      l.bigNatPlan ptrSlope ptrSlack)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hfuel : IxVMCertChain.ixvmGroupedClockBound
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp)
      rom rows.length bindSlope bindSlack ptrSlope ptrSlack ≤ fuelEraseMin) :
    let compiled := IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      (∃ replays maxChosenDeg,
        Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk = .ok (compiled, replays, maxChosenDeg)) ∧
      ∃ p : ParamsEntry.VerifyParams,
        IxVMCertChain.IxVMKernelConclusion V p
          (IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  have hCut := CertifiedBuild.certifiedCutoverChecks_implies_hyps l fuelEraseMin false rootIdx (some fr) hGate
  have hFront := Driver.frontCertified_runFir hFrontDrv
  obtain ⟨_, lpOrig, hRaw, hlow⟩ := Driver.linkTypedWithEnv_certified_low hLinkDrv
  exact h10_ixvmC_sound_of_certifiedCutover V l fr fuelEraseMin rootIdx hCut hRaw hlow
    hRoot hCIds hFront hRun hcomp physical certified bits groupPlan activated hBindFids
    valid signed rooted outside hrows checked arguments decoded hbud hBound hfuel

/-- **Translator-Aligned + Static-`2^55`-Fuel Driver-Discharged `H10` Soundness
(`h10_ixvmC_sound_of_driverCertified_translator`):**
Further discharges `hRoot` and `hCIds` via `checkTranslatorBinding` (aligning the gate's §4
CIds/root with the translator manifest's `(manifestRoot, transCIds)`) and discharges `hfuel`
directly via `CertifiedBuild.checkStaticHfuel55`. -/
theorem h10_ixvmC_sound_of_driverCertified_translator (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : Schedule.CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {bindings : List (IxCC.Fir.FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    {rom : Aiur.WidthROM IxVMCertChain.G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : IxVMCertChain.G}
    {wires : List (Aiur.WireValue IxVMCertChain.G)} {output : Aiur.WireValue IxVMCertChain.G}
    (signed : Aiur.Circuit.Erasure.Signed
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message IxVMCertChain.G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow IxVMCertChain.G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    (hbud : BigNatWholeProof.BigPtrEqClockBudgetRelative { l.firWork with exports := [] } l.lowered.cert l.resolvedSched
      l.bigNatPlan ptrSlope ptrSlack)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hStatic55 : CertifiedBuild.checkStaticHfuel55 false fuelEraseMin
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      0 bindSlope bindSlack ptrSlope ptrSlack
      (BigNatChainBridge.romValDepthBound
        (BigNatChainBridge.decodedTraceROM
          (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
            logBlowup extDegree isZk hcomp) rom)) = true) :
    let compiled := IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      (∃ replays maxChosenDeg,
        Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk = .ok (compiled, replays, maxChosenDeg)) ∧
      ∃ p : ParamsEntry.VerifyParams,
        IxVMCertChain.IxVMKernelConclusion V p
          (IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  obtain ⟨⟨_rootAddr, hRoot⟩, cids, hCIds, hEqC⟩ := checkTranslatorBinding_sound hBind
  have hfuel := ixvmGroupedClockBound_le_of_checkStaticHfuel55
    (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp) rom hStatic55 hrows
  exact h10_ixvmC_sound_of_driverCertified V hFrontDrv hLinkDrv hGate hRoot hCIds
    (by rw [hEqC]; exact hRunTrans) hcomp physical certified bits groupPlan activated hBindFids
    valid signed rooted outside hrows checked arguments decoded hbud hBound hfuel

/-- **Translator-Aligned + Parametric-`hfuel` Driver-Discharged `H10` Soundness
(`h10_ixvmC_sound_of_driverCertified_translator_parametric`):**
Parametric companion to `h10_ixvmC_sound_of_driverCertified_translator` discharging `hfuel` via
`CertifiedBuild.checkStaticHfuelParametric` at arbitrary `rowCap ≤ 2^39` and `fuelEraseMin`
(e.g. `fuelEraseMin = 2^61`, `rowCap = 2^39`, `bindSlope = 63`). -/
theorem h10_ixvmC_sound_of_driverCertified_translator_parametric (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : Schedule.CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {bindings : List (IxCC.Fir.FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    {rom : Aiur.WidthROM IxVMCertChain.G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : IxVMCertChain.G}
    {wires : List (Aiur.WireValue IxVMCertChain.G)} {output : Aiur.WireValue IxVMCertChain.G}
    (signed : Aiur.Circuit.Erasure.Signed
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message IxVMCertChain.G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow IxVMCertChain.G)}
    {rowCap bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ rowCap)
    (hRowCap : rowCap ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    (hbud : BigNatWholeProof.BigPtrEqClockBudgetRelative { l.firWork with exports := [] } l.lowered.cert l.resolvedSched
      l.bigNatPlan ptrSlope ptrSlack)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hParam : CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack
      (BigNatChainBridge.romValDepthBound
        (BigNatChainBridge.decodedTraceROM
          (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
            logBlowup extDegree isZk hcomp) rom)) 0 = true) :
    let compiled := IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      (∃ replays maxChosenDeg,
        Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk = .ok (compiled, replays, maxChosenDeg)) ∧
      ∃ p : ParamsEntry.VerifyParams,
        IxVMCertChain.IxVMKernelConclusion V p
          (IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  obtain ⟨⟨_rootAddr, hRoot⟩, cids, hCIds, hEqC⟩ := checkTranslatorBinding_sound hBind
  have hfuel := ixvmGroupedClockBound_le_of_checkStaticHfuelParametric
    (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp) rom hParam hrows
  exact h10_ixvmC_sound_of_driverCertified V hFrontDrv hLinkDrv hGate hRoot hCIds
    (by rw [hEqC]; exact hRunTrans) hcomp physical certified bits groupPlan activated hBindFids
    valid signed rooted outside (hrows.trans hRowCap) checked arguments decoded hbud hBound hfuel

/-- **Consumer-Usable `VSet.{u}` `H10` `no-False` Corollary (`h10_ixvmC_check_no_False_genuine_VSet_of_certifiedCutover`,
replacing the vacuous `∀ rt` / `ByteList` form, closing `A0d-1` / `A1d-4` / `C1d-6` / `C2d-3`):**
Eliminates `SetTheory V` via `Ix.Kernel.VSet.OmegaUniverses.{u}` and composes directly with
`IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_check_no_False_VSet` (run-hashed
`ConstBytesCollision` and run-authenticated `ModelAdviceRemapsAddr`). -/
theorem h10_ixvmC_check_no_False_genuine_VSet_of_certifiedCutover
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (l : Driver.TypedLinked) (fr : Driver.Front) (fuelEraseMin rootIdx : Nat)
    (hCut : CertifiedBuild.CertifiedCutoverHyps l fuelEraseMin false rootIdx (some fr))
    {lpOrig : TypedLower.LoweredProgram} (hRaw : l.loweredRaw? = some lpOrig)
    (hlow : BigNatLower.lowerProgramWithBigNat { l.firWork with exports := [] } l.lowered.cert l.resolvedSched true profileRows =
      .ok (lpOrig, l.bigNatPlan))
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    {cids : CertifiedBuild.FrontPureVerifyCIds}
    (hRoot : fr.levels.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hCIds : CertifiedBuild.FrontPureVerifyCIds.ofEnvSrc? fr.input.env fr.levels.src = some cids)
    (hFront : IxCC.Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k srcRoot
        [encVerifyParams (toPureVerifyCIds cids) p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {bindings : List (IxCC.Fir.FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    {rom : Aiur.WidthROM IxVMCertChain.G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : IxVMCertChain.G}
    {wires : List (Aiur.WireValue IxVMCertChain.G)} {output : Aiur.WireValue IxVMCertChain.G}
    (signed : Aiur.Circuit.Erasure.Signed
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message IxVMCertChain.G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow IxVMCertChain.G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    (hbud : BigNatWholeProof.BigPtrEqClockBudgetRelative { l.firWork with exports := [] } l.lowered.cert l.resolvedSched
      l.bigNatPlan ptrSlope ptrSlack)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hfuel : IxVMCertChain.ixvmGroupedClockBound
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp)
      rom rows.length bindSlope bindSlack ptrSlope ptrSlack ≤ fuelEraseMin)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.Addr64}
    (hRef : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader
            (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr) :
    let compiled := IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      ∃ p : ParamsEntry.VerifyParams,
        let p' := IxVMCertChain.toPureVerifyParams p
        let d := IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
        IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk p' ∧
        IxCCAiur.IxVM.verify p' d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
          d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
        IxCCAiur.IxVM.b2m16PureAddr64 p'.claim = d ∧
        @IxVMCertChain.IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p d ∧
        (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision p' refClaim ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision p'
           (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
             (IxCCAiur.IxVM.Wire.parseClaimHeader
               (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
           refRoleBytes ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision p' refConstBytes) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hValid, _, p, hConc⟩ :=
    h10_ixvmC_sound_of_certifiedCutover.{u + 1} Ix.Kernel.VSet.{u} l fr fuelEraseMin rootIdx
      hCut hRaw hlow hRoot hCIds hFront hRun hcomp physical certified bits
      groupPlan activated hBindFids valid signed rooted outside hrows checked
      arguments decoded hbud hBound hfuel
  exact ⟨hValid, p, IxVMCertChain.paramsByteListOk_toPureVerifyParams p, hConc.2.2.2.2.1,
    hConc.2.2.2.2.2.1, hConc,
    IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_check_no_False_anyAdvice_VSet hΩ hRef hConc
      hKind hSC hRoleHash hRoleParse hConstHash hFalseConst⟩

/-- **Driver-Discharged Consumer-Usable `VSet.{u}` `H10` `no-False` Corollary
(`h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified`):**
End-to-end composition from `Driver.frontCertified` + `Driver.linkTypedWithEnv` +
`CertifiedBuild.evaluateCertifiedCutoverChecks` + `checkTranslatorBinding` + `checkStaticHfuel55`
directly to `ArtifactValid` and consumer-usable `VSet.{u}` `no-False`. -/
theorem h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : Schedule.CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {bindings : List (IxCC.Fir.FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    {rom : Aiur.WidthROM IxVMCertChain.G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : IxVMCertChain.G}
    {wires : List (Aiur.WireValue IxVMCertChain.G)} {output : Aiur.WireValue IxVMCertChain.G}
    (signed : Aiur.Circuit.Erasure.Signed
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message IxVMCertChain.G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow IxVMCertChain.G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    (hbud : BigNatWholeProof.BigPtrEqClockBudgetRelative { l.firWork with exports := [] } l.lowered.cert l.resolvedSched
      l.bigNatPlan ptrSlope ptrSlack)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hStatic55 : CertifiedBuild.checkStaticHfuel55 false fuelEraseMin
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      0 bindSlope bindSlack ptrSlope ptrSlack
      (BigNatChainBridge.romValDepthBound
        (BigNatChainBridge.decodedTraceROM
          (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
            logBlowup extDegree isZk hcomp) rom)) = true)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.Addr64}
    (hRef : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader
            (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr) :
    let compiled := IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      ∃ p : ParamsEntry.VerifyParams,
        let p' := IxVMCertChain.toPureVerifyParams p
        let d := IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
        IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk p' ∧
        IxCCAiur.IxVM.verify p' d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
          d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
        IxCCAiur.IxVM.b2m16PureAddr64 p'.claim = d ∧
        @IxVMCertChain.IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p d ∧
        (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision p' refClaim ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision p'
           (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
             (IxCCAiur.IxVM.Wire.parseClaimHeader
               (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
           refRoleBytes ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision p' refConstBytes) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hValid, _, p, hConc⟩ :=
    h10_ixvmC_sound_of_driverCertified_translator.{u + 1} Ix.Kernel.VSet.{u} hFrontDrv hLinkDrv
      hGate hBind hRunTrans hcomp physical certified bits groupPlan activated hBindFids valid
      signed rooted outside hrows checked arguments decoded hbud hBound hStatic55
  exact ⟨hValid, p, IxVMCertChain.paramsByteListOk_toPureVerifyParams p, hConc.2.2.2.2.1,
    hConc.2.2.2.2.2.1, hConc,
    IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_check_no_False_anyAdvice_VSet hΩ hRef hConc
      hKind hSC hRoleHash hRoleParse hConstHash hFalseConst⟩

/-- **Parametric Driver-Discharged Consumer-Usable `VSet.{u}` `H10` `no-False` Corollary
(`h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_parametric`):**
Parametric companion to `h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified` discharging
`hfuel` via `CertifiedBuild.checkStaticHfuelParametric` at arbitrary `rowCap ≤ 2^39` and
`fuelEraseMin` (e.g. `fuelEraseMin = 2^61`, `rowCap = 2^39`, `bindSlope = 63`). -/
theorem h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_parametric
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : Schedule.CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {bindings : List (IxCC.Fir.FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    {rom : Aiur.WidthROM IxVMCertChain.G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : IxVMCertChain.G}
    {wires : List (Aiur.WireValue IxVMCertChain.G)} {output : Aiur.WireValue IxVMCertChain.G}
    (signed : Aiur.Circuit.Erasure.Signed
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message IxVMCertChain.G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow IxVMCertChain.G)}
    {rowCap bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ rowCap)
    (hRowCap : rowCap ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    (hbud : BigNatWholeProof.BigPtrEqClockBudgetRelative { l.firWork with exports := [] } l.lowered.cert l.resolvedSched
      l.bigNatPlan ptrSlope ptrSlack)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hParam : CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack
      (BigNatChainBridge.romValDepthBound
        (BigNatChainBridge.decodedTraceROM
          (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
            logBlowup extDegree isZk hcomp) rom)) 0 = true)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.Addr64}
    (hRef : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader
            (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr) :
    let compiled := IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      ∃ p : ParamsEntry.VerifyParams,
        let p' := IxVMCertChain.toPureVerifyParams p
        let d := IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
        IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk p' ∧
        IxCCAiur.IxVM.verify p' d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
          d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
        IxCCAiur.IxVM.b2m16PureAddr64 p'.claim = d ∧
        @IxVMCertChain.IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p d ∧
        (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision p' refClaim ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision p'
           (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
             (IxCCAiur.IxVM.Wire.parseClaimHeader
               (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
           refRoleBytes ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision p' refConstBytes) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hValid, _, p, hConc⟩ :=
    h10_ixvmC_sound_of_driverCertified_translator_parametric.{u + 1} Ix.Kernel.VSet.{u}
      hFrontDrv hLinkDrv hGate hBind hRunTrans hcomp physical certified bits groupPlan activated
      hBindFids valid signed rooted outside hrows hRowCap checked arguments decoded hbud hBound
      hParam
  exact ⟨hValid, p, IxVMCertChain.paramsByteListOk_toPureVerifyParams p, hConc.2.2.2.2.1,
    hConc.2.2.2.2.2.1, hConc,
    IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_check_no_False_anyAdvice_VSet hΩ hRef hConc
      hKind hSC hRoleHash hRoleParse hConstHash hFalseConst⟩

/-- **Driver-Discharged Consumer-Usable `VSet.{u}` `H10` `CheckEnv` `no-False` Corollary
(`h10_ixvmC_checkEnv_no_False_genuine_VSet_of_driverCertified`):**
End-to-end composition from `Driver.frontCertified` + `Driver.linkTypedWithEnv` +
`CertifiedBuild.evaluateCertifiedCutoverChecks` + `checkTranslatorBinding` + `checkStaticHfuel55`
directly to `ArtifactValid`, `p`-tied `verify = 1` + `IxVMKernelConclusion`, and pure 3-way
run-hashed `CheckEnv` `no-False` (arbitrary `p.advice`, zero `ModelAdviceRemapsAddr`). -/
theorem h10_ixvmC_checkEnv_no_False_genuine_VSet_of_driverCertified
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : Schedule.CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {bindings : List (IxCC.Fir.FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    {rom : Aiur.WidthROM IxVMCertChain.G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : IxVMCertChain.G}
    {wires : List (Aiur.WireValue IxVMCertChain.G)} {output : Aiur.WireValue IxVMCertChain.G}
    (signed : Aiur.Circuit.Erasure.Signed
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message IxVMCertChain.G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow IxVMCertChain.G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    (hbud : BigNatWholeProof.BigPtrEqClockBudgetRelative { l.firWork with exports := [] } l.lowered.cert l.resolvedSched
      l.bigNatPlan ptrSlope ptrSlack)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hStatic55 : CertifiedBuild.checkStaticHfuel55 false fuelEraseMin
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      0 bindSlope bindSlack ptrSlope ptrSlack
      (BigNatChainBridge.romValDepthBound
        (BigNatChainBridge.decodedTraceROM
          (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
            logBlowup extDegree isZk hcomp) rom)) = true)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.Addr64}
    (hRef : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .checkEnv)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr) :
    let compiled := IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      ∃ p : ParamsEntry.VerifyParams,
        let p' := IxVMCertChain.toPureVerifyParams p
        let d := IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
        IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk p' ∧
        IxCCAiur.IxVM.verify p' d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
          d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
        IxCCAiur.IxVM.b2m16PureAddr64 p'.claim = d ∧
        @IxVMCertChain.IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p d ∧
        ((∀ seeds,
            IxCCAiur.IxVM.VerifySemantics.AuthATreeIn p'
              (IxCCAiur.IxVM.Wire.parseAddr64
                (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
                  (IxCCAiur.IxVM.Wire.parseClaimHeader
                    (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr
              seeds →
            IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) ∈ seeds) →
         IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision p' refClaim ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision p'
           (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
             (IxCCAiur.IxVM.Wire.parseClaimHeader
               (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
           refRoleBytes ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision p' refConstBytes) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hValid, _, p, hConc⟩ :=
    h10_ixvmC_sound_of_driverCertified_translator.{u + 1} Ix.Kernel.VSet.{u} hFrontDrv hLinkDrv
      hGate hBind hRunTrans hcomp physical certified bits groupPlan activated hBindFids valid
      signed rooted outside hrows checked arguments decoded hbud hBound hStatic55
  exact ⟨hValid, p, IxVMCertChain.paramsByteListOk_toPureVerifyParams p, hConc.2.2.2.2.1,
    hConc.2.2.2.2.2.1, hConc,
    fun hSeedMem =>
      IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_checkEnv_no_False_anyAdvice_VSet hΩ hRef
        hConc hKind hSC hRoleHash hRoleParse hSeedMem hFalseConst⟩

/-- **Driver-Discharged Two-Run `Binding + Check` `VSet.{u}` `H10` `no-False` Corollary
(`h10_ixvmC_binding_and_check_no_False_genuine_VSet_of_driverCertified`):**
Composes TWO accepted traces (`Binding` run on `dB0..dB15` and self-contained `Check` run on
`dT0..dT15`) of the driver-certified compiled IxVM artifact, tying BOTH `pB` and `pT` explicitly
to their runs (`ParamsByteListOk`, `verify = 1`, `blake3PureWords`, `IxVMKernelConclusion`) and
eliminating `ModelAdviceRemapsAddr` unconditionally for arbitrary advice. -/
theorem h10_ixvmC_binding_and_check_no_False_genuine_VSet_of_driverCertified
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : Schedule.CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {bindings : List (IxCC.Fir.FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hbud : BigNatWholeProof.BigPtrEqClockBudgetRelative { l.firWork with exports := [] } l.lowered.cert l.resolvedSched
      l.bigNatPlan ptrSlope ptrSlack)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    -- Run 1 (`Binding`)
    {romB : Aiur.WidthROM IxVMCertChain.G} (validB : romB.Valid)
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 : IxVMCertChain.G}
    {wiresB : List (Aiur.WireValue IxVMCertChain.G)} {outputB : Aiur.WireValue IxVMCertChain.G}
    (signedB : Aiur.Circuit.Erasure.Signed
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wiresB, outputB⟩)
    {rootMsgB : Aiur.Circuit.Message IxVMCertChain.G}
    (rootedB : Aiur.Optimized.Depth.erase cfg rootMsgB =
      Aiur.Circuit.Erasure.message
        (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wiresB, outputB⟩)
    (outsideB : rootMsgB.channel ∉ cfg.names)
    {rowsB : List (Aiur.Circuit.WeightedRow IxVMCertChain.G)}
    (hrowsB : rowsB.length ≤ 2 ^ 39)
    (checkedB : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM romB) rootMsgB rowsB = .ok ())
    (argumentsB : Aiur.DecodesValues
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wiresB (Aiur.entryValues ([dB0, dB1, dB2, dB3, dB4, dB5, dB6, dB7, dB8, dB9, dB10, dB11, dB12, dB13, dB14, dB15].map Aiur.Value.field)))
    (decodedB : outputB.decode
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    (hStatic55B : CertifiedBuild.checkStaticHfuel55 false fuelEraseMin
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      0 bindSlope bindSlack ptrSlope ptrSlack
      (BigNatChainBridge.romValDepthBound
        (BigNatChainBridge.decodedTraceROM
          (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
            logBlowup extDegree isZk hcomp) romB)) = true)
    -- Run 2 (`Check`)
    {romT : Aiur.WidthROM IxVMCertChain.G} (validT : romT.Valid)
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 : IxVMCertChain.G}
    {wiresT : List (Aiur.WireValue IxVMCertChain.G)} {outputT : Aiur.WireValue IxVMCertChain.G}
    (signedT : Aiur.Circuit.Erasure.Signed
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wiresT, outputT⟩)
    {rootMsgT : Aiur.Circuit.Message IxVMCertChain.G}
    (rootedT : Aiur.Optimized.Depth.erase cfg rootMsgT =
      Aiur.Circuit.Erasure.message
        (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wiresT, outputT⟩)
    (outsideT : rootMsgT.channel ∉ cfg.names)
    {rowsT : List (Aiur.Circuit.WeightedRow IxVMCertChain.G)}
    (hrowsT : rowsT.length ≤ 2 ^ 39)
    (checkedT : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM romT) rootMsgT rowsT = .ok ())
    (argumentsT : Aiur.DecodesValues
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wiresT (Aiur.entryValues ([dT0, dT1, dT2, dT3, dT4, dT5, dT6, dT7, dT8, dT9, dT10, dT11, dT12, dT13, dT14, dT15].map Aiur.Value.field)))
    (decodedT : outputT.decode
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    (hStatic55T : CertifiedBuild.checkStaticHfuel55 false fuelEraseMin
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      0 bindSlope bindSlack ptrSlope ptrSlack
      (BigNatChainBridge.romValDepthBound
        (BigNatChainBridge.decodedTraceROM
          (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
            logBlowup extDegree isZk hcomp) romT)) = true)
    -- Consumer reference bytes
    {refClaimB refClaimT refRoleBytes refConstBytes : ByteArray}
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.Addr64}
    (hRefB : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaimB) =
      IxVMCertChain.goldilocksDigestWords dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15)
    (hKindB : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaimB)).kind = .binding)
    (hRefT : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaimT) =
      IxVMCertChain.goldilocksDigestWords dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15)
    (hKindT : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaimT)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaimT))
    (hBindEq :
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.Wire.parseAddr64
          (IxCCAiur.IxVM.Wire.parseClaimHeader
            (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaimB)).rest).rest).addr =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader
            (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaimT)).rest).rest).addr)
    (hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr) :
    let compiled := IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    let bindAddr :=
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaimT)).rest).bindingAddr
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      ∃ pB pT : ParamsEntry.VerifyParams,
        let pB' := IxVMCertChain.toPureVerifyParams pB
        let pT' := IxVMCertChain.toPureVerifyParams pT
        let dB := IxVMCertChain.goldilocksDigestWords dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15
        let dT := IxVMCertChain.goldilocksDigestWords dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15
        IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk pB' ∧
        IxCCAiur.IxVM.verify pB' dB.lo.w0 dB.lo.w1 dB.lo.w2 dB.lo.w3 dB.lo.w4 dB.lo.w5 dB.lo.w6 dB.lo.w7
          dB.hi.w0 dB.hi.w1 dB.hi.w2 dB.hi.w3 dB.hi.w4 dB.hi.w5 dB.hi.w6 dB.hi.w7 = 1 ∧
        IxCCAiur.IxVM.b2m16PureAddr64 pB'.claim = dB ∧
        @IxVMCertChain.IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pB dB ∧
        IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk pT' ∧
        IxCCAiur.IxVM.verify pT' dT.lo.w0 dT.lo.w1 dT.lo.w2 dT.lo.w3 dT.lo.w4 dT.lo.w5 dT.lo.w6 dT.lo.w7
          dT.hi.w0 dT.hi.w1 dT.hi.w2 dT.hi.w3 dT.hi.w4 dT.hi.w5 dT.hi.w6 dT.hi.w7 = 1 ∧
        IxCCAiur.IxVM.b2m16PureAddr64 pT'.claim = dT ∧
        @IxVMCertChain.IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pT dT ∧
        (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision pB' refClaimB ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision pB' bindAddr refRoleBytes ∨
         (IxCCAiur.IxVM.IxonWire.allRolesBoundB rt = true ∧
          IxCCAiur.IxVM.PrimEqnsBridge.AllEqnsBound rt ∧
          ∃ envB : Ix.Kernel.Env .anon,
            IxCCAiur.IxVM.PrimEqnsBridge.BindingRoleShapes envB ∧
            Ix.Kernel.Binding.PrimEqnEnv envB ∧
            Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
            (∀ pe : Ix.Kernel.PrimEnable,
              Ix.Kernel.PrimEnableValid pe envB ∧ Ix.Kernel.PrimEnableValidND pe envB) ∧
            (∀ X : Ix.Kernel.Env .anon, Ix.Kernel.EnvExt envB X →
              ∀ pe : Ix.Kernel.PrimEnable, Ix.Kernel.PrimEnableValid pe X) ∧
            (∀ X : Ix.Kernel.Env .anon, Ix.Kernel.EnvExtThmBlind envB X →
              ∀ pe : Ix.Kernel.PrimEnable,
                Ix.Kernel.PrimEnableValid pe X ∧ Ix.Kernel.PrimEnableValidND pe X) ∧
            Nonempty (@Ix.Kernel.Model .anon Ix.Kernel.VSet.{u}
              (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) envB) ∧
            Ix.Kernel.Consistent envB)) ∧
        (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision pT' refClaimT ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision pT' bindAddr refRoleBytes ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision pT' refConstBytes) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hValid, _, pB, hConcB⟩ :=
    h10_ixvmC_sound_of_driverCertified_translator.{u + 1} Ix.Kernel.VSet.{u} hFrontDrv hLinkDrv
      hGate hBind hRunTrans hcomp physical certified bits groupPlan activated hBindFids validB
      signedB rootedB outsideB hrowsB checkedB argumentsB decodedB hbud hBound hStatic55B
  obtain ⟨_, _, pT, hConcT⟩ :=
    h10_ixvmC_sound_of_driverCertified_translator.{u + 1} Ix.Kernel.VSet.{u} hFrontDrv hLinkDrv
      hGate hBind hRunTrans hcomp physical certified bits groupPlan activated hBindFids validT
      signedT rootedT outsideT hrowsT checkedT argumentsT decodedT hbud hBound hStatic55T
  obtain ⟨hBindRes, hCheckCol⟩ :=
    IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_binding_and_check_no_False_VSet hΩ
      hRefB hConcB hKindB hRefT hConcT hKindT hSC hBindEq hRoleHash hRoleParse hConstHash
      hFalseConst
  exact ⟨hValid, pB, pT,
    IxVMCertChain.paramsByteListOk_toPureVerifyParams pB, hConcB.2.2.2.2.1, hConcB.2.2.2.2.2.1, hConcB,
    IxVMCertChain.paramsByteListOk_toPureVerifyParams pT, hConcT.2.2.2.2.1, hConcT.2.2.2.2.2.1, hConcT,
    hBindRes, hCheckCol⟩

/-- **Driver-Discharged Two-Run `Binding + CheckEnv` `VSet.{u}` `H10` `no-False` Corollary
(`h10_ixvmC_binding_and_checkEnv_no_False_genuine_VSet_of_driverCertified`):**
Composes TWO accepted traces (`Binding` run on `dB0..dB15` and self-contained `CheckEnv` run on
`dT0..dT15`) of the driver-certified compiled IxVM artifact, tying BOTH `pB` and `pT` explicitly
to their runs (`ParamsByteListOk`, `verify = 1`, `blake3PureWords`, `IxVMKernelConclusion`), with
zero `∀ p` quantifier and zero `ModelAdviceRemapsAddr` for arbitrary advice. -/
theorem h10_ixvmC_binding_and_checkEnv_no_False_genuine_VSet_of_driverCertified
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : Schedule.CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {bindings : List (IxCC.Fir.FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hbud : BigNatWholeProof.BigPtrEqClockBudgetRelative { l.firWork with exports := [] } l.lowered.cert l.resolvedSched
      l.bigNatPlan ptrSlope ptrSlack)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    -- Run 1 (`Binding`)
    {romB : Aiur.WidthROM IxVMCertChain.G} (validB : romB.Valid)
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 : IxVMCertChain.G}
    {wiresB : List (Aiur.WireValue IxVMCertChain.G)} {outputB : Aiur.WireValue IxVMCertChain.G}
    (signedB : Aiur.Circuit.Erasure.Signed
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wiresB, outputB⟩)
    {rootMsgB : Aiur.Circuit.Message IxVMCertChain.G}
    (rootedB : Aiur.Optimized.Depth.erase cfg rootMsgB =
      Aiur.Circuit.Erasure.message
        (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wiresB, outputB⟩)
    (outsideB : rootMsgB.channel ∉ cfg.names)
    {rowsB : List (Aiur.Circuit.WeightedRow IxVMCertChain.G)}
    (hrowsB : rowsB.length ≤ 2 ^ 39)
    (checkedB : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM romB) rootMsgB rowsB = .ok ())
    (argumentsB : Aiur.DecodesValues
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wiresB (Aiur.entryValues ([dB0, dB1, dB2, dB3, dB4, dB5, dB6, dB7, dB8, dB9, dB10, dB11, dB12, dB13, dB14, dB15].map Aiur.Value.field)))
    (decodedB : outputB.decode
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    (hStatic55B : CertifiedBuild.checkStaticHfuel55 false fuelEraseMin
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      0 bindSlope bindSlack ptrSlope ptrSlack
      (BigNatChainBridge.romValDepthBound
        (BigNatChainBridge.decodedTraceROM
          (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
            logBlowup extDegree isZk hcomp) romB)) = true)
    -- Run 2 (`CheckEnv`)
    {romT : Aiur.WidthROM IxVMCertChain.G} (validT : romT.Valid)
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 : IxVMCertChain.G}
    {wiresT : List (Aiur.WireValue IxVMCertChain.G)} {outputT : Aiur.WireValue IxVMCertChain.G}
    (signedT : Aiur.Circuit.Erasure.Signed
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wiresT, outputT⟩)
    {rootMsgT : Aiur.Circuit.Message IxVMCertChain.G}
    (rootedT : Aiur.Optimized.Depth.erase cfg rootMsgT =
      Aiur.Circuit.Erasure.message
        (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wiresT, outputT⟩)
    (outsideT : rootMsgT.channel ∉ cfg.names)
    {rowsT : List (Aiur.Circuit.WeightedRow IxVMCertChain.G)}
    (hrowsT : rowsT.length ≤ 2 ^ 39)
    (checkedT : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM romT) rootMsgT rowsT = .ok ())
    (argumentsT : Aiur.DecodesValues
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wiresT (Aiur.entryValues ([dT0, dT1, dT2, dT3, dT4, dT5, dT6, dT7, dT8, dT9, dT10, dT11, dT12, dT13, dT14, dT15].map Aiur.Value.field)))
    (decodedT : outputT.decode
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    (hStatic55T : CertifiedBuild.checkStaticHfuel55 false fuelEraseMin
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      0 bindSlope bindSlack ptrSlope ptrSlack
      (BigNatChainBridge.romValDepthBound
        (BigNatChainBridge.decodedTraceROM
          (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
            logBlowup extDegree isZk hcomp) romT)) = true)
    -- Consumer reference bytes
    {refClaimB refClaimT refRoleBytes refConstBytes : ByteArray}
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.Addr64}
    (hRefB : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaimB) =
      IxVMCertChain.goldilocksDigestWords dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15)
    (hKindB : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaimB)).kind = .binding)
    (hRefT : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaimT) =
      IxVMCertChain.goldilocksDigestWords dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15)
    (hKindT : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaimT)).kind = .checkEnv)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaimT))
    (hBindEq :
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.Wire.parseAddr64
          (IxCCAiur.IxVM.Wire.parseClaimHeader
            (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaimB)).rest).rest).addr =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr) :
    let compiled := IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    let bindAddr :=
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaimT)).rest).bindingAddr
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      ∃ pB pT : ParamsEntry.VerifyParams,
        let pB' := IxVMCertChain.toPureVerifyParams pB
        let pT' := IxVMCertChain.toPureVerifyParams pT
        let dB := IxVMCertChain.goldilocksDigestWords dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15
        let dT := IxVMCertChain.goldilocksDigestWords dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15
        IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk pB' ∧
        IxCCAiur.IxVM.verify pB' dB.lo.w0 dB.lo.w1 dB.lo.w2 dB.lo.w3 dB.lo.w4 dB.lo.w5 dB.lo.w6 dB.lo.w7
          dB.hi.w0 dB.hi.w1 dB.hi.w2 dB.hi.w3 dB.hi.w4 dB.hi.w5 dB.hi.w6 dB.hi.w7 = 1 ∧
        IxCCAiur.IxVM.b2m16PureAddr64 pB'.claim = dB ∧
        @IxVMCertChain.IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pB dB ∧
        IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk pT' ∧
        IxCCAiur.IxVM.verify pT' dT.lo.w0 dT.lo.w1 dT.lo.w2 dT.lo.w3 dT.lo.w4 dT.lo.w5 dT.lo.w6 dT.lo.w7
          dT.hi.w0 dT.hi.w1 dT.hi.w2 dT.hi.w3 dT.hi.w4 dT.hi.w5 dT.hi.w6 dT.hi.w7 = 1 ∧
        IxCCAiur.IxVM.b2m16PureAddr64 pT'.claim = dT ∧
        @IxVMCertChain.IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pT dT ∧
        ((∀ seeds,
            IxCCAiur.IxVM.VerifySemantics.AuthATreeIn pT'
              (IxCCAiur.IxVM.Wire.parseAddr64
                (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
                  (IxCCAiur.IxVM.Wire.parseClaimHeader
                    (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaimT)).rest).rest).addr
              seeds →
            IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) ∈ seeds) →
         (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision pB' refClaimB ∨
          IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision pB' bindAddr refRoleBytes ∨
          (IxCCAiur.IxVM.IxonWire.allRolesBoundB rt = true ∧
           IxCCAiur.IxVM.PrimEqnsBridge.AllEqnsBound rt ∧
           ∃ envB : Ix.Kernel.Env .anon,
             IxCCAiur.IxVM.PrimEqnsBridge.BindingRoleShapes envB ∧
             Ix.Kernel.Binding.PrimEqnEnv envB ∧
             Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
             (∀ pe : Ix.Kernel.PrimEnable,
               Ix.Kernel.PrimEnableValid pe envB ∧ Ix.Kernel.PrimEnableValidND pe envB) ∧
             (∀ X : Ix.Kernel.Env .anon, Ix.Kernel.EnvExt envB X →
               ∀ pe : Ix.Kernel.PrimEnable, Ix.Kernel.PrimEnableValid pe X) ∧
             (∀ X : Ix.Kernel.Env .anon, Ix.Kernel.EnvExtThmBlind envB X →
               ∀ pe : Ix.Kernel.PrimEnable,
                 Ix.Kernel.PrimEnableValid pe X ∧ Ix.Kernel.PrimEnableValidND pe X) ∧
             Nonempty (@Ix.Kernel.Model .anon Ix.Kernel.VSet.{u}
               (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) envB) ∧
             Ix.Kernel.Consistent envB)) ∧
         (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision pT' refClaimT ∨
          IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision pT' bindAddr refRoleBytes ∨
          IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision pT' refConstBytes)) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hValid, _, pB, hConcB⟩ :=
    h10_ixvmC_sound_of_driverCertified_translator.{u + 1} Ix.Kernel.VSet.{u} hFrontDrv hLinkDrv
      hGate hBind hRunTrans hcomp physical certified bits groupPlan activated hBindFids validB
      signedB rootedB outsideB hrowsB checkedB argumentsB decodedB hbud hBound hStatic55B
  obtain ⟨_, _, pT, hConcT⟩ :=
    h10_ixvmC_sound_of_driverCertified_translator.{u + 1} Ix.Kernel.VSet.{u} hFrontDrv hLinkDrv
      hGate hBind hRunTrans hcomp physical certified bits groupPlan activated hBindFids validT
      signedT rootedT outsideT hrowsT checkedT argumentsT decodedT hbud hBound hStatic55T
  exact ⟨hValid, pB, pT,
    IxVMCertChain.paramsByteListOk_toPureVerifyParams pB, hConcB.2.2.2.2.1, hConcB.2.2.2.2.2.1, hConcB,
    IxVMCertChain.paramsByteListOk_toPureVerifyParams pT, hConcT.2.2.2.2.1, hConcT.2.2.2.2.2.1, hConcT,
    fun hSeedMem =>
      IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_binding_and_checkEnv_no_False_VSet hΩ
        hRefB hConcB hKindB hRefT hConcT hKindT hSC hBindEq hRoleHash hRoleParse hSeedMem
        hFalseConst⟩

end H10InstantiationTemplate

/-! ## Axiom Fences -/

/--
info: 'IxCC.AiurBackend.Translate.verify_eq_one_of_pureVerifyRun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verify_eq_one_of_pureVerifyRun

/--
info: 'IxCC.AiurBackend.Translate.firChain_ctors_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firChain_ctors_eq

/--
info: 'IxCC.AiurBackend.Translate.cd3RootAgreement_of_frontCtorsOk_firChain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cd3RootAgreement_of_frontCtorsOk_firChain

/--
info: 'IxCC.AiurBackend.Translate.verify_eq_one_of_frontCtorsOk_firChain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verify_eq_one_of_frontCtorsOk_firChain

/--
info: 'IxCC.AiurBackend.Translate.cd3RootAgreement_of_certifiedCutoverHyps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cd3RootAgreement_of_certifiedCutoverHyps

/--
info: 'IxCC.AiurBackend.Translate.cd3RootAgreement_of_certifiedCutoverHyps_translator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cd3RootAgreement_of_certifiedCutoverHyps_translator

/--
info: 'IxCC.AiurBackend.Translate.ixvmC_sound_alias' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_alias

/--
info: 'IxCC.AiurBackend.Translate.ixvmC_alias_check_no_False_genuine_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_alias_check_no_False_genuine_VSet

/--
info: 'IxCC.AiurBackend.Translate.h10_ixvmC_sound_of_certifiedCutover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_sound_of_certifiedCutover

/--
info: 'IxCC.AiurBackend.Translate.h10_ixvmC_sound_of_driverCertified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_sound_of_driverCertified

/--
info: 'IxCC.AiurBackend.Translate.h10_ixvmC_sound_of_driverCertified_translator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_sound_of_driverCertified_translator

/--
info: 'IxCC.AiurBackend.Translate.h10_ixvmC_check_no_False_genuine_VSet_of_certifiedCutover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_check_no_False_genuine_VSet_of_certifiedCutover

/--
info: 'IxCC.AiurBackend.Translate.h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified

/--
info: 'IxCC.AiurBackend.Translate.h10_ixvmC_checkEnv_no_False_genuine_VSet_of_driverCertified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_checkEnv_no_False_genuine_VSet_of_driverCertified

/--
info: 'IxCC.AiurBackend.Translate.h10_ixvmC_binding_and_check_no_False_genuine_VSet_of_driverCertified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_binding_and_check_no_False_genuine_VSet_of_driverCertified

/--
info: 'IxCC.AiurBackend.Translate.h10_ixvmC_binding_and_checkEnv_no_False_genuine_VSet_of_driverCertified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_binding_and_checkEnv_no_False_genuine_VSet_of_driverCertified

/--
info: 'IxCC.AiurBackend.Translate.h10_ixvmC_sound_of_driverCertified_translator_parametric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_sound_of_driverCertified_translator_parametric

/--
info: 'IxCC.AiurBackend.Translate.h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_parametric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_parametric

/--
info: 'IxCC.AiurBackend.Translate.cd3RootAgreement_of_certifiedCutoverOptHyps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cd3RootAgreement_of_certifiedCutoverOptHyps

/--
info: 'IxCC.AiurBackend.Translate.cd3RootAgreement_of_certifiedCutoverOptHyps_translator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cd3RootAgreement_of_certifiedCutoverOptHyps_translator

/--
info: 'IxCC.AiurBackend.Translate.ixvmGroupedClockBound_le_of_checkStaticHfuelParametric_constFold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ixvmGroupedClockBound_le_of_checkStaticHfuelParametric_constFold

/--
info: 'IxCC.AiurBackend.Translate.s6PureVerifyCertManifest_staticHfuelParametric_ok' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms s6PureVerifyCertManifest_staticHfuelParametric_ok

/--
info: 'IxCC.AiurBackend.Translate.s6PureVerifyCertManifest_romDepthPerRow_ok' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms s6PureVerifyCertManifest_romDepthPerRow_ok

end IxCC.AiurBackend.Translate
