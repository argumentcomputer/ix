import IxCCGrounding.StrLit
import IxCCGrounding.StrForm
import IxCCGrounding.ArrayFire
import IxCCGrounding.LimbFire

/-! # BigNat grounding helpers (`IxCCGrounding.BigNatRoot`)

Pieces of the `BigNat` grounding over `Ix.Kernel.Model`, read by the typed-let check
(`IxCCGrounding.LetTyped`):

1. **Decidable checks** `listCtorsB`, `okInB`, `bigNatOkB`, `caseShapeOkPB`, `caseProgOkPB` and
   what they establish (`listCtors_of_check`, `okIn_of_check`, `bigNatOk_of_check`).
2. **`limbArraySet_of_relV` / `relV_mkLimbArray`**: a `Src` value built from `xs : Array UInt64`
   (`mkLimbArrayVal?`) is related to `limbArraySet`, and a related value that reads back
   (`readLimbArrayVal?`) to `zs` is `limbArraySet … zs`.
3. **`bigNat_binop_src_sound_of_allP` / `bigNat_cmp_src_sound_of_allP`**: `IxCC.Src.run` on a
   frozen `Array UInt64` `BigNat` operation agrees with `op.eval2` on `BigNat.toNat`, from
   `AllP`, a faithful stored reading and `NatBasis`; `IxCCGrounding.BigNatL` obtains those facts
   from `groundCheckBigNatL`.

Zero `sorry`, zero custom axioms, strictly `[propext, Classical.choice, Quot.sound]`. -/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (CId Program Value Slot Levels Term Width PrimOp)

universe w

/-! ## Decidable checks (`listCtorsB`, `okInB`, `bigNatOkB`, `caseShapeOkPB`, `caseProgOkPB`) -/

/-- `List.nil` is stored as a 1-param, 0-field constructor and `List.cons` as a 1-param,
2-field constructor. -/
def listCtorsB (env : KEnv) : Bool :=
  (match env.find? listNilName with
   | some (.ctorInfo _ 1 0) => true
   | _ => false) &&
  (match env.find? listConsName with
   | some (.ctorInfo _ 1 2) => true
   | _ => false)

theorem listCtors_of_check {env : KEnv} (h : listCtorsB env = true) :
    (∃ cvN, env.find? listNilName = some (.ctorInfo cvN 1 0)) ∧
    (∃ cvK, env.find? listConsName = some (.ctorInfo cvK 1 2)) := by
  unfold listCtorsB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · split at h1
    · rename_i cvN hf; exact ⟨cvN, hf⟩
    · cases h1
  · split at h2
    · rename_i cvK hf; exact ⟨cvK, hf⟩
    · cases h2

/-- Decidable check for `OkIn p ann Inst c ls`. -/
def okInB (p : Program) (ann : IxCC.Src.Relevance.Ann) (Inst : List (CId × Levels))
    (c : CId) (ls : Levels) : Bool :=
  (ls.length == lvlsOf p c) &&
  (match constClass ann c with
   | some r => !r.irrAt ls
   | none => false) &&
  Inst.elem (c, ls)

theorem okIn_of_check {p : Program} {ann : IxCC.Src.Relevance.Ann} {Inst : List (CId × Levels)}
    {c : CId} {ls : Levels} (h : okInB p ann Inst c ls = true) :
    OkIn p ann Inst c ls := by
  unfold okInB at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hcls⟩, hmem⟩ := h
  refine ⟨⟨hlen, ?_⟩, hmem⟩
  split at hcls
  · rename_i r hr
    exact ⟨r, hr, by simpa using hcls⟩
  · cases hcls

/-- Check `okInB` for an optional known constructor pin. -/
def optOkInB (p : Program) (ann : IxCC.Src.Relevance.Ann) (Inst : List (CId × Levels))
    (oc : Option CId) (ls : Levels) : Bool :=
  match oc with
  | none => true
  | some c => okInB p ann Inst c ls

/-- Check `OkIn` for the 4 constructors materialized by F6a (`Array.mk`, `List.nil`, `List.cons`
at `[0]`) and F6l (`Prod.mk` at `[0, 0]`). -/
def bigNatOkB (p : Program) (ann : IxCC.Src.Relevance.Ann) (Inst : List (CId × Levels)) : Bool :=
  optOkInB p ann Inst p.known.arrayMk [0] &&
  optOkInB p ann Inst p.known.listNil [0] &&
  optOkInB p ann Inst p.known.listCons [0] &&
  optOkInB p ann Inst p.known.prodMk [0, 0]

theorem bigNatOk_of_check {p : Program} {ann : IxCC.Src.Relevance.Ann} {Inst : List (CId × Levels)}
    (h : bigNatOkB p ann Inst = true) :
    (∀ c, (p.known.arrayMk = some c ∨ p.known.listNil = some c ∨ p.known.listCons = some c) →
      OkIn p ann Inst c [0]) ∧
    (∀ c, p.known.prodMk = some c → OkIn p ann Inst c [0, 0]) := by
  unfold bigNatOkB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hArr, hNil⟩, hCons⟩, hProd⟩ := h
  constructor
  · intro c hc
    rcases hc with h1 | h2 | h3
    · simp only [optOkInB, h1] at hArr; exact okIn_of_check hArr
    · simp only [optOkInB, h2] at hNil; exact okIn_of_check hNil
    · simp only [optOkInB, h3] at hCons; exact okIn_of_check hCons
  · intro c hc
    simp only [optOkInB, hc] at hProd
    exact okIn_of_check hProd

/-- `caseShapePB` gated on `(constClass ann c).isSome`: an unreachable `Prop`-inductive `casesOn`
(like `Nat.le.casesOn`, with `constClass ann c = none`) is never `Ok` at any level instance. -/
def caseShapeOkPB (p : Program) (env : KEnv) (κ : CId → KKey) (ann : IxCC.Src.Relevance.Ann)
    (c : CId) : Bool :=
  (constClass ann c).isNone || caseShapePB p env κ c

/-- `caseProgOkB` gated on `(constClass ann c).isSome`. -/
def caseProgOkPB (p : Program) (env : KEnv) (κ : CId → KKey) (ann : IxCC.Src.Relevance.Ann)
    (Sl : List CId) (c : CId) : Bool :=
  (constClass ann c).isNone || caseProgOkB p env κ Sl c

/-! ## `Array UInt64` values over `Ix.Kernel.Model` -/

section BigNatSem

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}

/-! ### Direct `Array UInt64` BigNat Bridge (`limbArraySet` × `RelV`) -/

/-- Build a `Src.Value` representing `xs : Array UInt64` via `mkWord? .w64` + `mkArray?`. -/
def mkLimbArrayVal? (p : Program) (cU64 : CId) (xs : Array UInt64) : Option Value := do
  let vs ← xs.toList.mapM fun u => p.mkWord? .w64 u.toNat
  p.mkArray? (.val (.irr (some (.const cU64 [])) [] [])) vs

/-- Read a `Src.Value` back to `Array UInt64` via `asArray?` + `asWord? .w64`. -/
def readLimbArrayVal? (p : Program) (va : Value) : Option (Array UInt64) := do
  let vs ← p.asArray? va
  let ns ← vs.mapM fun v => p.asWord? .w64 v
  pure (ns.map UInt64.ofNat).toArray

private theorem relVs_mkWords {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {S : CId → Prop} {Ok : CId → Levels → Prop}
    (hacc : NatAccel M) (hN : NatBasis env) (hgr : GradedLaw M.cval env)
    {tk : TowKeys} {ta : TowAux} {kB kR kS : KKey}
    (hBr : BridgeStored env tk 64 size64 kB kR kS) (hT : TowerStored env tk ta)
    (hP : TowPins p κ .w64 tk)
    (hInS : ∀ c, (p.wordCtor? .w64 = some c ∨ p.known.bitVecOfFin = some c ∨ p.known.finMk = some c) →
      S c ∧ lpsOf c = []) :
    ∀ {us : List UInt64} {vs : List Value},
      us.mapM (fun u => p.mkWord? .w64 u.toNat) = some vs →
      RelVs M p κ lpsOf S Ok vs (us.map fun u => towV M tk 64 size64 (fun _ => 0) u.toNat)
  | [], vs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact .nil
  | u :: us, vs, h => by
    simp only [List.mapM_cons, bind] at h
    cases hu : p.mkWord? .w64 u.toNat with
    | none => simp [hu] at h
    | some v =>
      rw [hu] at h; simp only [Option.bind_some] at h
      cases hus : us.mapM (fun u => p.mkWord? .w64 u.toNat) with
      | none => simp [hus] at h
      | some vs' =>
        rw [hus] at h
        simp only [Option.bind_some, pure, Option.some.injEq] at h
        subst h
        exact .cons (relV_mkWord (Ok := Ok) hacc hN hgr hBr hT hP hInS u.toNat_lt hu (fun _ => 0))
          (relVs_mkWords hacc hN hgr hBr hT hP hInS hus)

private theorem map_asWord_eq {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {S : CId → Prop} {Ok : CId → Levels → Prop}
    (hL : LawsCore M) (hPL : ProjLaw M.cval env) (hgr : GradedLaw M.cval env)
    (hN : NatBasis env) {tk : TowKeys} {ta : TowAux} {kB kR kS : KKey}
    (hBr : BridgeStored env tk 64 size64 kB kR kS) (hT : TowerStored env tk ta)
    (hP : TowPins p κ .w64 tk) :
    ∀ {vs : List Value} {Xs : List V} {ns : List Nat},
      RelVs M p κ lpsOf S Ok vs Xs → vs.mapM (p.asWord? .w64) = some ns →
      Xs = (ns.map UInt64.ofNat).map (fun u => towV M tk 64 size64 (fun _ => 0) u.toNat)
  | [], [], ns, .nil, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | v :: vs, X :: Xs, ns, .cons hRel hRest, h => by
    simp only [List.mapM_cons, bind] at h
    cases hw : p.asWord? .w64 v with
    | none => simp [hw] at h
    | some n =>
      rw [hw] at h; simp only [Option.bind_some] at h
      cases hns : vs.mapM (p.asWord? .w64) with
      | none => simp [hns] at h
      | some ns' =>
        rw [hns] at h
        simp only [Option.bind_some, pure, Option.some.injEq] at h
        subst h
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hlt⟩ := asWord?_some hw
        have hX := tower_canon hL hPL hgr hN hBr hT hP rfl hRel hw (fun _ => 0)
        have hlt' : n < 2 ^ 64 := hlt
        have hmod : (UInt64.ofNat n).toNat = n := by
          rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hlt'
        simp only [List.map_cons, hmod]
        rw [hX, map_asWord_eq hL hPL hgr hN hBr hT hP hRest hns]

/-- `mkLimbArrayVal? p cU64 xs = some va` implies `RelV` against `limbArraySet M tk ak (fun _ => 0) xs`. -/
theorem relV_mkLimbArray {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {S : CId → Prop} {Ok : CId → Levels → Prop}
    (hL : LawsCore M) (hgr : GradedLaw M.cval env) (hN : NatBasis env) (hE : EqBasis env)
    (hLB : ListBasis env) {tk : TowKeys} {ta : TowAux} {kB kR kS : KKey} {ak : ArrayKeys}
    (hBr : BridgeStored env tk 64 size64 kB kR kS) (hT : TowerStored env tk ta)
    (hU : UInt64Basis env tk) (hAB : ArrayBasis env ak)
    (hWPins : TowPins p κ .w64 tk)
    (hWInS : ∀ c, (p.wordCtor? .w64 = some c ∨ p.known.bitVecOfFin = some c ∨ p.known.finMk = some c) →
      S c ∧ lpsOf c = [])
    (hAPins : ArrayPinsOk p env κ lpsOf S ak)
    (hOkArr : ∀ c, (p.known.arrayMk = some c ∨ p.known.listNil = some c ∨ p.known.listCons = some c) →
      Ok c [0])
    {cvN cvK : ConstantVal .anon}
    (hfN : env.find? listNilName = some (.ctorInfo cvN 1 0))
    (hfK : env.find? listConsName = some (.ctorInfo cvK 1 2))
    {cU64 : CId} (hkU64 : κ cU64 = tk.ty)
    {xs : Array UInt64} {va : Value} (hmk : mkLimbArrayVal? p cU64 xs = some va) :
    RelV M p κ lpsOf S Ok va (limbArraySet M tk ak (fun _ => 0) xs) := by
  unfold mkLimbArrayVal? at hmk
  simp only [bind] at hmk
  cases hvs : xs.toList.mapM (fun u => p.mkWord? .w64 u.toNat) with
  | none => simp [hvs] at hmk
  | some vs =>
    rw [hvs] at hmk; simp only [Option.bind_some] at hmk
    obtain ⟨ciU, hfU, hlU, htU⟩ := hU.ty
    have hA1 : M.cval tk.ty (fun _ => 0) ∈ˢ (univ 1 : V) := by
      obtain ⟨TU, hTU, hmU⟩ := mem_key M hfU (fun _ => 0) (fun _ => empty)
      rw [htU] at hTU
      rw [den_sort.mp hTU] at hmU
      exact hmU
    have hsα : RelSlot M p κ lpsOf S Ok (.val (.irr (some (.const cU64 [])) [] []))
        (M.cval tk.ty (fun _ => 0)) :=
      .val (.irr (φ := fun _ => 0) (lps := []) (σ := []) (ρk := fun _ => empty)
        (e := .const (κ cU64) [])
        (by intro i q h; simp at h) .nil
        (.const rfl (by intro _ _ _ h; simp at h))
        ((den_const0 (by rw [hkU64]; exact hfU) hlU).mpr (by rw [hkU64])))
    have hRelVs := relVs_mkWords (Ok := Ok) hL.nat_accel hN hgr hBr hT hWPins hWInS hvs
    have hElems := limbElems_mem M hL.nat_accel hN hE hBr hU (fun _ => 0) xs
    exact relV_mkArray hL.cval_params hLB hAB hAPins hOkArr hsα hA1 hfN hfK hRelVs hElems hmk

/-- Conversely, any `Array UInt64` value related to `Xa ∈ˢ Array.{0} UInt64` that reads back to
`zs : Array UInt64` equals `limbArraySet M tk ak (fun _ => 0) zs`. -/
theorem limbArraySet_of_relV {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {S : CId → Prop} {Ok : CId → Levels → Prop}
    (hL : LawsCore M) (hPL : ProjLaw M.cval env) (hgr : GradedLaw M.cval env)
    (hN : NatBasis env) (hE : EqBasis env) (hLB : ListBasis env)
    {tk : TowKeys} {ta : TowAux} {kB kR kS : KKey} {ak : ArrayKeys} {lc : ListCanonKeys}
    (hBr : BridgeStored env tk 64 size64 kB kR kS) (hT : TowerStored env tk ta)
    (hU : UInt64Basis env tk) (hAB : ArrayBasis env ak) (hLC : ListCanonStored env lc)
    (hWPins : TowPins p κ .w64 tk) (hAPins : ArrayPinsOk p env κ lpsOf S ak)
    {va : Value} {Xa : V} {zs : Array UInt64}
    (hRel : RelV M p κ lpsOf S Ok va Xa) (hrd : readLimbArrayVal? p va = some zs)
    (hXa : Xa ∈ˢ app (M.cval ak.array (fun _ => 0)) (M.cval tk.ty (fun _ => 0))) :
    Xa = limbArraySet M tk ak (fun _ => 0) zs := by
  unfold readLimbArrayVal? at hrd
  simp only [bind] at hrd
  cases has : p.asArray? va with
  | none => simp [has] at hrd
  | some vs =>
    rw [has] at hrd; simp only [Option.bind_some] at hrd
    cases hns : vs.mapM (p.asWord? .w64) with
    | none => simp [hns] at hrd
    | some ns =>
      rw [hns] at hrd
      simp only [Option.bind_some, pure, Option.some.injEq] at hrd
      subst hrd
      obtain ⟨ciU, hfU, _, htU⟩ := hU.ty
      have hA1 : M.cval tk.ty (fun _ => 0) ∈ˢ (univ 1 : V) := by
        obtain ⟨TU, hTU, hmU⟩ := mem_key M hfU (fun _ => 0) (fun _ => empty)
        rw [htU] at hTU
        rw [den_sort.mp hTU] at hmU
        exact hmU
      obtain ⟨Xs, hXaEq, hRelXs, _⟩ := array_canon hL hE hLB hAB hLC hAPins hA1 hRel has hXa
      have hXsEq := map_asWord_eq hL hPL hgr hN hBr hT hWPins hRelXs hns
      rw [hXaEq, hXsEq]
      simp [limbArraySet]

/-- **End-to-end `Src.run` → Layer-1 mathematical `Nat` soundness for binary `BigNat` operations**:
any frozen `Array UInt64 → Array UInt64 → Array UInt64` root whose closure has `AllP` at
`OkIn p ann Inst`, a faithful stored reading and `NatBasis` (the facts `groundCheckBigNatL` gives,
see `bigNat_binop_src_sound`) agrees with `op.eval2` on `BigNat.toNat`, directly over
`Ix.Kernel.Model`. -/
theorem bigNat_binop_src_sound_of_allP {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {arrAux : ArrayAuxKeys}
    {tk : TowKeys} {bn : BigNatSpecKeys}
    {kB kR kS kNe kThm : KKey} {op : PrimOp} {root cU64 : CId}
    {Inst : List (CId × Levels)} {ta : TowAux}
    {ciAdd ciMul ciPow ciToNat ciOp ciNatOp : ConstantInfo .anon} {mb1 mb2 : BinderMeta}
    {R Wd : Prop} {Kd : CId → Prop} (hfaith : FaithWithK R Wd Kd p env κ lpsOf (· ∈ Sl))
    (hN : NatBasis env) (hAllK : ∀ k, AllP M p κ lpsOf (· ∈ Sl) (OkIn p ann Inst) k)
    (hlc : listCtorsB env = true) (hld : litDefsB env = true)
    (hinst : instCheckB p env κ lpsOf [root] Inst = true)
    (hbok : bigNatOkB p ann Inst = true)
    (hSroot : root ∈ Sl) (hOkRoot : Ok p ann root [])
    (hB : BoolBasis env) (hE : EqBasis env) (hLB : ListBasis env) (hBeq : NatBeqStored env)
    (hNe : BoolTrueNeFalseStored env kNe) (hBr : BridgeStored env tk 64 size64 kB kR kS)
    (hT : TowerStored env tk ta) (hU : UInt64Basis env tk) (hAB : ArrayBasis env arrAux.ak)
    (hLC : ListCanonStored env arrAux.lc)
    (hWPins : TowPins p κ .w64 tk)
    (hWInS : ∀ c, (p.wordCtor? .w64 = some c ∨ p.known.bitVecOfFin = some c ∨
      p.known.finMk = some c) →
      c ∈ Sl ∧ lpsOf c = [])
    (hAPins : ArrayPinsOk p env κ lpsOf (· ∈ Sl) arrAux.ak)
    (hkU64 : κ cU64 = tk.ty) (har : op.arity = 2)
    (hfAdd : env.find? natAddName = some ciAdd) (hlAdd : ciAdd.toConstantVal.levelParams = [])
    (hfMul : env.find? natMulName = some ciMul) (hlMul : ciMul.toConstantVal.levelParams = [])
    (hfPow : env.find? natPowName = some ciPow) (hlPow : ciPow.toConstantVal.levelParams = [])
    (hfTN : env.find? bn.toNat = some ciToNat) (hlTN : ciToNat.toConstantVal.levelParams = [])
    (hfOp : env.find? (κ root) = some ciOp) (hlOp : ciOp.toConstantVal.levelParams = [])
    (htOp : ciOp.toConstantVal.type =
      .forallE (.app (.const arrAux.ak.array [.zero]) (.const tk.ty []))
        (.forallE (.app (.const arrAux.ak.array [.zero]) (.const tk.ty []))
          (.app (.const arrAux.ak.array [.zero]) (.const tk.ty [])) mb2) mb1)
    (hmb1 : mb1.pw = .never) (hmb2 : mb2.pw = .never)
    (hfNO : env.find? (primKey op) = some ciNatOp) (hlNO : ciNatOp.toConstantVal.levelParams = [])
    (hThm : BigNatBinThmStored env tk arrAux.ak bn (κ root) (primKey op) kThm)
    (hTN : ToNatModel M tk arrAux.ak bn (fun _ => 0))
    {k : Nat} {xs ys zs : Array UInt64} {va vb vr : Value} {r : Nat}
    (hmkA : mkLimbArrayVal? p cU64 xs = some va)
    (hmkB : mkLimbArrayVal? p cU64 ys = some vb)
    (hrun : IxCC.Src.run p k root [va, vb] = .ok vr)
    (hrd : readLimbArrayVal? p vr = some zs)
    (hev : op.eval2 (IxCC.BigNat.toNat xs) (IxCC.BigNat.toNat ys) = .nat r) :
    IxCC.BigNat.toNat zs = r := by
  let φ0 : LevelParam → Nat := fun _ => 0
  let ρ0 : BVarIdx → V := fun _ => empty
  obtain ⟨hseeds, _, _⟩ := instFacts_of_check hinst
  obtain ⟨hOkArr, _⟩ := bigNatOk_of_check hbok
  obtain ⟨⟨cvN, hfN⟩, ⟨cvK, hfK⟩⟩ := listCtors_of_check hlc
  have hLN := lawsNoCanon_of_model M (litDefs_of_check hld)
  have hAll := hAllK k
  rw [IxCC.Src.run_eq] at hrun
  obtain ⟨f, hf, happ⟩ := IxCC.Sem.Result.bind_eq_ok_iff.mp hrun
  obtain ⟨ci2, hf2, hlps⟩ := hfaith.stored root hSroot
  rw [hfOp] at hf2; cases hf2
  have hlv : LvAt φ0 (lpsOf root) [] := by rw [← hlps, hlOp]; intro i q h; simp at h
  have hrelf := hAll.evalConst [] root f φ0 hf hSroot
    ⟨hOkRoot, hseeds root (List.mem_singleton_self _)⟩ hlv
  have hRelA := relV_mkLimbArray (M := M) (Ok := OkIn p ann Inst) hLN.core M.graded hN
    hE hLB hBr hT hU hAB hWPins hWInS hAPins hOkArr hfN hfK hkU64 hmkA
  have hRelB := relV_mkLimbArray (M := M) (Ok := OkIn p ann Inst) hLN.core M.graded hN
    hE hLB hBr hT hU hAB hWPins hWInS hAPins hOkArr hfN hfK hkU64 hmkB
  obtain ⟨cvA, caps, _, hfA, hlpA, _⟩ := hAB.array
  obtain ⟨ciT, hfT, hlpT, _⟩ := hU.ty
  have hDom : ∀ ρ' : BVarIdx → V,
      Denotes M.cval env φ0 ρ' (.app (.const arrAux.ak.array [.zero]) (.const tk.ty []))
        (app (M.cval arrAux.ak.array φ0) (M.cval tk.ty φ0)) := fun _ =>
    .app ((den_const_zero1 hLN.core.cval_params hfA hlpA).mpr rfl) ((den_const0 hfT hlpT).mpr rfl)
  have hxsM := limbArraySet_mem M hLN.core.nat_accel hLN.core.cval_params hN hE hLB hBr hU hAB φ0 xs
  have hysM := limbArraySet_mem M hLN.core.nat_accel hLN.core.cval_params hN hE hLB hBr hU hAB φ0 ys
  obtain ⟨TT, hTT, hmT⟩ := mem_key M hfOp φ0 ρ0
  rw [htOp] at hTT
  have hFit : Fits M.cval env φ0 ρ0
      (piTele [(.app (.const arrAux.ak.array [.zero]) (.const tk.ty []), mb1),
               (.app (.const arrAux.ak.array [.zero]) (.const tk.ty []), mb2)]
        (.app (.const arrAux.ak.array [.zero]) (.const tk.ty [])))
      [limbArraySet M tk arrAux.ak φ0 xs, limbArraySet M tk arrAux.ak φ0 ys]
      (push (limbArraySet M tk arrAux.ak φ0 ys) (push (limbArraySet M tk arrAux.ak φ0 xs) ρ0))
      (.app (.const arrAux.ak.array [.zero]) (.const tk.ty [])) :=
    .cons (hDom _) hxsM (.cons (hDom _) hysM .nil)
  have hchain : AppChain (M.cval (κ root) φ0)
      [limbArraySet M tk arrAux.ak φ0 xs, limbArraySet M tk arrAux.ak φ0 ys] :=
    appChain_of_fits
      [(.app (.const arrAux.ak.array [.zero]) (.const tk.ty []), mb1),
       (.app (.const arrAux.ak.array [.zero]) (.const tk.ty []), mb2)]
      (.app (.const arrAux.ak.array [.zero]) (.const tk.ty []))
      hTT hmT hFit (by simp) (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> simp [regime, hmb1, hmb2])
  have hrelr := hAll.applyAll f [.val va, .val vb] vr (M.cval (κ root) φ0)
    [limbArraySet M tk arrAux.ak φ0 xs, limbArraySet M tk arrAux.ak φ0 ys]
    happ hrelf (.cons (.val hRelA) (.cons (.val hRelB) .nil)) hchain
  obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTT (hDom _) hmT hxsM
  obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 (hDom _) hm1 hysM
  have hResMem : app (app (M.cval (κ root) φ0) (limbArraySet M tk arrAux.ak φ0 xs))
      (limbArraySet M tk arrAux.ak φ0 ys) ∈ˢ
      app (M.cval arrAux.ak.array (fun _ => 0)) (M.cval tk.ty (fun _ => 0)) := by
    rwa [Denotes_functional hB2 (hDom _)] at hm2
  have hModelEq := limbArraySet_of_relV hLN.core M.proj_law M.graded hN hE hLB
    hBr hT hU hAB hLC hWPins hAPins (by simpa using hrelr) hrd hResMem
  exact bigNat_binop_layer3_sound M hLN.core.nat_accel hN hB hE hLB hBeq hNe hBr hU hAB
    har hfAdd hlAdd hfMul hlMul hfPow hlPow hfTN hlTN hfOp hlOp hfNO hlNO hThm (fun _ => 0) hTN
    hev hModelEq

/-- **End-to-end `Src.run` → Layer-1 mathematical `Bool` soundness for binary `BigNat`
comparisons (`beq`, `ble`)** directly over `Ix.Kernel.Model`. -/
theorem bigNat_cmp_src_sound_of_allP {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {arrAux : ArrayAuxKeys}
    {tk : TowKeys} {bn : BigNatSpecKeys}
    {kB kR kS kNe kThm : KKey} {op : PrimOp} {root cU64 : CId}
    {Inst : List (CId × Levels)} {ta : TowAux}
    {ciAdd ciMul ciPow ciToNat ciCmp ciNatCmp : ConstantInfo .anon} {mb1 mb2 : BinderMeta}
    {R Wd : Prop} {Kd : CId → Prop} (hfaith : FaithWithK R Wd Kd p env κ lpsOf (· ∈ Sl))
    (hN : NatBasis env) (hAllK : ∀ k, AllP M p κ lpsOf (· ∈ Sl) (OkIn p ann Inst) k)
    (hlc : listCtorsB env = true) (hld : litDefsB env = true)
    (hinst : instCheckB p env κ lpsOf [root] Inst = true)
    (hbok : bigNatOkB p ann Inst = true)
    (hSroot : root ∈ Sl) (hOkRoot : Ok p ann root [])
    (hB : BoolBasis env) (hE : EqBasis env) (hLB : ListBasis env)
    (hNe : BoolTrueNeFalseStored env kNe) (hBr : BridgeStored env tk 64 size64 kB kR kS)
    (hT : TowerStored env tk ta) (hU : UInt64Basis env tk) (hAB : ArrayBasis env arrAux.ak)
    (hWPins : TowPins p κ .w64 tk)
    (hWInS : ∀ c, (p.wordCtor? .w64 = some c ∨ p.known.bitVecOfFin = some c ∨
      p.known.finMk = some c) →
      c ∈ Sl ∧ lpsOf c = [])
    (hAPins : ArrayPinsOk p env κ lpsOf (· ∈ Sl) arrAux.ak)
    (hTruePin : ∀ c, p.known.boolTrue = some c → κ c = boolTrueName)
    (hFalsePin : ∀ c, p.known.boolFalse = some c → κ c = boolFalseName)
    (hkU64 : κ cU64 = tk.ty) (har : op.arity = 2)
    (hfAdd : env.find? natAddName = some ciAdd) (hlAdd : ciAdd.toConstantVal.levelParams = [])
    (hfMul : env.find? natMulName = some ciMul) (hlMul : ciMul.toConstantVal.levelParams = [])
    (hfPow : env.find? natPowName = some ciPow) (hlPow : ciPow.toConstantVal.levelParams = [])
    (hfTN : env.find? bn.toNat = some ciToNat) (hlTN : ciToNat.toConstantVal.levelParams = [])
    (hfCmp : env.find? (κ root) = some ciCmp) (hlCmp : ciCmp.toConstantVal.levelParams = [])
    (htCmp : ciCmp.toConstantVal.type =
      .forallE (.app (.const arrAux.ak.array [.zero]) (.const tk.ty []))
        (.forallE (.app (.const arrAux.ak.array [.zero]) (.const tk.ty []))
          (.const boolKey []) mb2) mb1)
    (hmb1 : mb1.pw = .never) (hmb2 : mb2.pw = .never)
    (hfNC : env.find? (primKey op) = some ciNatCmp) (hlNC : ciNatCmp.toConstantVal.levelParams = [])
    (hThm : BigNatCmpThmStored env tk arrAux.ak bn (κ root) (primKey op) kThm)
    (hTN : ToNatModel M tk arrAux.ak bn (fun _ => 0))
    {k : Nat} {xs ys : Array UInt64} {va vb vr : Value} {b res : Bool}
    (hmkA : mkLimbArrayVal? p cU64 xs = some va)
    (hmkB : mkLimbArrayVal? p cU64 ys = some vb)
    (hrun : IxCC.Src.run p k root [va, vb] = .ok vr)
    (hb : p.asBool? vr = some b)
    (hev : op.eval2 (IxCC.BigNat.toNat xs) (IxCC.BigNat.toNat ys) = .bool res) :
    b = res := by
  let φ0 : LevelParam → Nat := fun _ => 0
  let ρ0 : BVarIdx → V := fun _ => empty
  obtain ⟨hseeds, _, _⟩ := instFacts_of_check hinst
  obtain ⟨hOkArr, _⟩ := bigNatOk_of_check hbok
  obtain ⟨⟨cvN, hfN⟩, ⟨cvK, hfK⟩⟩ := listCtors_of_check hlc
  have hLN := lawsNoCanon_of_model M (litDefs_of_check hld)
  have hAll := hAllK k
  rw [IxCC.Src.run_eq] at hrun
  obtain ⟨f, hf, happ⟩ := IxCC.Sem.Result.bind_eq_ok_iff.mp hrun
  obtain ⟨ci2, hf2, hlps⟩ := hfaith.stored root hSroot
  rw [hfCmp] at hf2; cases hf2
  have hlv : LvAt φ0 (lpsOf root) [] := by rw [← hlps, hlCmp]; intro i q h; simp at h
  have hrelf := hAll.evalConst [] root f φ0 hf hSroot
    ⟨hOkRoot, hseeds root (List.mem_singleton_self _)⟩ hlv
  have hRelA := relV_mkLimbArray (M := M) (Ok := OkIn p ann Inst) hLN.core M.graded hN
    hE hLB hBr hT hU hAB hWPins hWInS hAPins hOkArr hfN hfK hkU64 hmkA
  have hRelB := relV_mkLimbArray (M := M) (Ok := OkIn p ann Inst) hLN.core M.graded hN
    hE hLB hBr hT hU hAB hWPins hWInS hAPins hOkArr hfN hfK hkU64 hmkB
  obtain ⟨cvA, caps, _, hfA, hlpA, _⟩ := hAB.array
  obtain ⟨ciT, hfT, hlpT, _⟩ := hU.ty
  have hDom : ∀ ρ' : BVarIdx → V,
      Denotes M.cval env φ0 ρ' (.app (.const arrAux.ak.array [.zero]) (.const tk.ty []))
        (app (M.cval arrAux.ak.array φ0) (M.cval tk.ty φ0)) := fun _ =>
    .app ((den_const_zero1 hLN.core.cval_params hfA hlpA).mpr rfl) ((den_const0 hfT hlpT).mpr rfl)
  have hxsM := limbArraySet_mem M hLN.core.nat_accel hLN.core.cval_params hN hE hLB hBr hU hAB φ0 xs
  have hysM := limbArraySet_mem M hLN.core.nat_accel hLN.core.cval_params hN hE hLB hBr hU hAB φ0 ys
  obtain ⟨TT, hTT, hmT⟩ := mem_key M hfCmp φ0 ρ0
  rw [htCmp] at hTT
  have hFit : Fits M.cval env φ0 ρ0
      (piTele [(.app (.const arrAux.ak.array [.zero]) (.const tk.ty []), mb1),
               (.app (.const arrAux.ak.array [.zero]) (.const tk.ty []), mb2)]
        (.const boolKey []))
      [limbArraySet M tk arrAux.ak φ0 xs, limbArraySet M tk arrAux.ak φ0 ys]
      (push (limbArraySet M tk arrAux.ak φ0 ys) (push (limbArraySet M tk arrAux.ak φ0 xs) ρ0))
      (.const boolKey []) :=
    .cons (hDom _) hxsM (.cons (hDom _) hysM .nil)
  have hchain : AppChain (M.cval (κ root) φ0)
      [limbArraySet M tk arrAux.ak φ0 xs, limbArraySet M tk arrAux.ak φ0 ys] :=
    appChain_of_fits
      [(.app (.const arrAux.ak.array [.zero]) (.const tk.ty []), mb1),
       (.app (.const arrAux.ak.array [.zero]) (.const tk.ty []), mb2)]
      (.const boolKey [])
      hTT hmT hFit (by simp) (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> simp [regime, hmb1, hmb2])
  have hrelr := hAll.applyAll f [.val va, .val vb] vr (M.cval (κ root) φ0)
    [limbArraySet M tk arrAux.ak φ0 xs, limbArraySet M tk arrAux.ak φ0 ys]
    happ hrelf (.cons (.val hRelA) (.cons (.val hRelB) .nil)) hchain
  have hModelEq : app (app (M.cval (κ root) (fun _ => 0))
      (limbArraySet M tk arrAux.ak (fun _ => 0) xs))
      (limbArraySet M tk arrAux.ak (fun _ => 0) ys) = boolSet M (fun _ => 0) b :=
    relV_asBool hLN.core.cval_params hB hTruePin hFalsePin (by simpa using hrelr) hb (fun _ => 0)
  exact bigNat_cmp_layer3_sound M hLN.core.nat_accel hN hB hE hLB hNe hBr hU hAB
    har hfAdd hlAdd hfMul hlMul hfPow hlPow hfTN hlTN hfCmp hlCmp hfNC hlNC hThm (fun _ => 0) hTN
    hev hModelEq

end BigNatSem

end IxCC.Grounding
