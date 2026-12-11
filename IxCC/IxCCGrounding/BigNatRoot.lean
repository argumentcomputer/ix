import IxCCGrounding.StrLit
import IxCCGrounding.StrForm
import IxCCGrounding.ArrayFire
import IxCCGrounding.LimbFire

/-! # End-to-End BigNat Grounding Root Soundness (`IxCCGrounding.BigNatRoot`)

Composes the F6w (`WordFire`), F6a (`ArrayFire`), and F6l (`LimbFire`) grounding proofs with
`StrLit` and `BigNatBridge` directly over `Ix.Kernel.Model`:

1. **`checkPartsBigNat` / `groundCheckBigNat`**: widens `groundCheckStrWPP` by replacing
   `"word"` with `wordBOnly` and adding `arrayB` (all 7 `ArrayOp`s including `Array.set`),
   `limbB` (all 5 `LimbOp`s), and `listCtorsB`.
2. **`allPK_of_checkBigNat`**: produces `∀ k, AllP M p κ lpsOf (· ∈ Sl) (OkIn p ann Inst) k`
   from decidable checks over `M : Ix.Kernel.Model V env`.
3. **`rootSound_678AGBigNat_of_check` / `rootSound_678AGpBigNat_of_check`**: first-order
   `Nat`/`String`/`Enum` root soundness with F6a + F6l firing (both on `env` and via
   `selRetype_selEnv` on `selEnv`).
4. **`limbArraySet_of_relV` / `relV_mkLimbArray` / `bigNat_binop_src_sound` /
   `bigNat_cmp_src_sound`**: direct Layer-1 × Layer-3 soundness for `IxCC.Src.run` on frozen
   `Array UInt64` `BigNat` operations — retiring `bignat-layer3-src-array-fire`.

Zero `sorry`, zero custom axioms, strictly `[propext, Classical.choice, Quot.sound]`. -/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (CId Program Value Slot Levels Term Width PrimOp)

universe w

/-! ## Decidable checks (`listCtorsB`, `bigNatOkB`, `checkPartsBigNat`, `groundCheckBigNat`) -/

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

/-- **BigNat grounding conjuncts**: `checkPartsStrWP` with `"word"` narrowed to `wordBOnly`
(allowing `.array` and `.limb` entries), `"caseShapeP"`/`"caseProg"` gated on reachable
(`constClass.isSome`) constants, plus `arrayB`, `limbB`, and `listCtorsB`. -/
def checkPartsBigNat (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) (arrAux : ArrayAuxKeys)
    (limbAux : LimbAuxKeys) : List (String × Bool) :=
  ((checkPartsStrWP p env κ lpsOf ann Sl).map fun nb =>
    if nb.1 = "word" then ("wordOnly", wordBOnly p env κ lpsOf Sl)
    else if nb.1 = "caseShapeP" then ("caseShapeOkP", Sl.all (caseShapeOkPB p env κ ann))
    else if nb.1 = "caseProg" then ("caseProgOkP", Sl.all (caseProgOkPB p env κ ann Sl))
    else if nb.1 = "strs" then ("strLits", strLitsB p env κ lpsOf Sl)
    else nb) ++
  [ ("array", arrayB p env κ lpsOf Sl arrAux),
    ("limb", limbB p env κ lpsOf Sl limbAux),
    ("listCtors", listCtorsB env) ]

/-- **Full BigNat grounding check** (words + arrays + 64-bit limb ops + strings + `PUnit` at `Prop`). -/
def groundCheckBigNat (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) (arrAux : ArrayAuxKeys)
    (limbAux : LimbAuxKeys) : Bool :=
  (checkPartsBigNat p env κ lpsOf ann Sl arrAux limbAux).all (·.2) &&
    Sl.all (punitSortB p env κ)

/-! ## Extracting semantic facts from `groundCheckBigNat` -/

section BigNatCheck

variable {p : Program} {env : KEnv} {κ : CId → KKey} {lpsOf : CId → List Nat}
  {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {arrAux : ArrayAuxKeys} {limbAux : LimbAuxKeys}

theorem mem_checkPartsBigNat {name : String} {b : Bool}
    (hm : (name, b) ∈ checkParts p env κ lpsOf ann Sl)
    (hn : name ≠ "noWord" ∧ name ≠ "caseRec" ∧ name ≠ "caseShape" ∧ name ≠ "caseProg" ∧
      name ≠ "eqnCorr" ∧ name ≠ "valueCorr" ∧ name ≠ "strs") :
    (name, b) ∈ checkPartsBigNat p env κ lpsOf ann Sl arrAux limbAux := by
  have hneW : name ≠ "word" := by
    intro heq; subst heq; simp [checkParts, checkPartsWith] at hm
  have hneCS : name ≠ "caseShapeP" := by
    intro heq; subst heq; simp [checkParts, checkPartsWith] at hm
  have hneCP : name ≠ "caseProg" := hn.2.2.2.1
  exact List.mem_append_left _ (List.mem_map.mpr
    ⟨(name, b), mem_checkPartsStrWP hm
      ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1, hn.2.2.2.2.2.2⟩,
      by simp [hneW, hneCS, hneCP, hn.2.2.2.2.2.2]⟩)

theorem sansKS_of_checkBigNat (h : groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true) :
    CheckSansKS p env κ lpsOf ann Sl := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  exact fun _ _ hm hn => List.all_eq_true.mp h1 _ (mem_checkPartsBigNat hm hn)

theorem strLits_of_checkBigNat (h : groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true) :
    strLitsB p env κ lpsOf Sl = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  have hmStr : ("strs", p.known.stringOfByteArray.isNone) ∈ checkPartsStrWP p env κ lpsOf ann Sl :=
    List.mem_map.mpr ⟨("strs", noE9StrsB p Sl),
      mem_checkPartsWP (by simp [checkParts, checkPartsWith]) (by decide), by simp⟩
  have hm : ("strLits", strLitsB p env κ lpsOf Sl) ∈
      checkPartsBigNat p env κ lpsOf ann Sl arrAux limbAux :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_, hmStr, by simp⟩)
  exact List.all_eq_true.mp h1 _ hm

theorem wordOnly_of_checkBigNat (h : groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true) :
    wordBOnly p env κ lpsOf Sl = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  have hmWP : ("word", wordB p env κ lpsOf Sl) ∈ checkPartsWP p env κ lpsOf ann Sl :=
    List.mem_map.mpr ⟨("word", wordB p env κ lpsOf Sl),
      List.mem_map.mpr ⟨("noWord", Sl.all (noWordB p)), by simp [checkParts, checkPartsWith],
        by simp⟩, by simp⟩
  have hmStr : ("word", wordB p env κ lpsOf Sl) ∈ checkPartsStrWP p env κ lpsOf ann Sl :=
    List.mem_map.mpr ⟨("word", wordB p env κ lpsOf Sl), hmWP, by simp⟩
  have hm : ("wordOnly", wordBOnly p env κ lpsOf Sl) ∈
      checkPartsBigNat p env κ lpsOf ann Sl arrAux limbAux :=
    List.mem_append_left _ (List.mem_map.mpr ⟨("word", wordB p env κ lpsOf Sl), hmStr, by simp⟩)
  exact List.all_eq_true.mp h1 _ hm

theorem array_of_checkBigNat (h : groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true) :
    arrayB p env κ lpsOf Sl arrAux = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  exact List.all_eq_true.mp h1 ("array", arrayB p env κ lpsOf Sl arrAux)
    (List.mem_append_right _ (by simp))

theorem limb_of_checkBigNat (h : groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true) :
    limbB p env κ lpsOf Sl limbAux = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  exact List.all_eq_true.mp h1 ("limb", limbB p env κ lpsOf Sl limbAux)
    (List.mem_append_right _ (by simp))

theorem listCtors_of_checkBigNat (h : groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true) :
    listCtorsB env = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  exact List.all_eq_true.mp h1 ("listCtors", listCtorsB env)
    (List.mem_append_right _ (by simp))

theorem caseRecP_of_checkBigNat (h : groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true) :
    ∀ c, c ∈ Sl → caseRecPB p env κ ann Sl c = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  have hmWP : ("caseRecP", Sl.all (caseRecPB p env κ ann Sl)) ∈ checkPartsWP p env κ lpsOf ann Sl :=
    List.mem_map.mpr ⟨("caseRec", Sl.all (caseRecB p env κ)),
      List.mem_map.mpr ⟨("caseRec", Sl.all (caseRecB p env κ)), by simp [checkParts, checkPartsWith],
        by simp⟩, by simp⟩
  have hmStr : ("caseRecP", Sl.all (caseRecPB p env κ ann Sl)) ∈
      checkPartsStrWP p env κ lpsOf ann Sl :=
    List.mem_map.mpr ⟨("caseRecP", Sl.all (caseRecPB p env κ ann Sl)), hmWP, by simp⟩
  have hm : ("caseRecP", Sl.all (caseRecPB p env κ ann Sl)) ∈
      checkPartsBigNat p env κ lpsOf ann Sl arrAux limbAux :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_, hmStr, by simp⟩)
  exact List.all_eq_true.mp (List.all_eq_true.mp h1 _ hm)

theorem caseShapeOkP_of_checkBigNat
    (h : groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true) :
    ∀ c, c ∈ Sl → caseShapeOkPB p env κ ann c = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  have hmWP : ("caseShapeP", Sl.all (caseShapePB p env κ)) ∈ checkPartsWP p env κ lpsOf ann Sl :=
    List.mem_map.mpr ⟨("caseShape", Sl.all (caseShapeB p env κ)),
      List.mem_map.mpr ⟨("caseShape", Sl.all (caseShapeB p env κ)),
        by simp [checkParts, checkPartsWith], by simp⟩, by simp⟩
  have hmStr : ("caseShapeP", Sl.all (caseShapePB p env κ)) ∈
      checkPartsStrWP p env κ lpsOf ann Sl :=
    List.mem_map.mpr ⟨("caseShapeP", Sl.all (caseShapePB p env κ)), hmWP, by simp⟩
  have hm : ("caseShapeOkP", Sl.all (caseShapeOkPB p env κ ann)) ∈
      checkPartsBigNat p env κ lpsOf ann Sl arrAux limbAux :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_, hmStr, by simp⟩)
  exact List.all_eq_true.mp (List.all_eq_true.mp h1 _ hm)

theorem caseProgOkP_of_checkBigNat
    (h : groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true) :
    ∀ c, c ∈ Sl → caseProgOkPB p env κ ann Sl c = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  have hmStr : ("caseProg", Sl.all (caseProgOkB p env κ Sl)) ∈
      checkPartsStrWP p env κ lpsOf ann Sl :=
    mem_checkPartsStrWP (by simp [checkParts, checkPartsWith]) (by decide)
  have hm : ("caseProgOkP", Sl.all (caseProgOkPB p env κ ann Sl)) ∈
      checkPartsBigNat p env κ lpsOf ann Sl arrAux limbAux :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_, hmStr, by simp⟩)
  exact List.all_eq_true.mp (List.all_eq_true.mp h1 _ hm)

theorem eqnCorrStr_of_checkBigNat
    (h : groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true) :
    ∀ c, c ∈ Sl → eqnCorrStrB p env κ lpsOf c = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  have hmWP : ("eqnCorr", Sl.all (eqnCorrB p env κ lpsOf)) ∈ checkPartsWP p env κ lpsOf ann Sl :=
    mem_checkPartsWP (by simp [checkParts, checkPartsWith]) (by decide)
  have hmStr : ("eqnCorrStr", Sl.all (eqnCorrStrB p env κ lpsOf)) ∈
      checkPartsStrWP p env κ lpsOf ann Sl :=
    List.mem_map.mpr ⟨("eqnCorr", Sl.all (eqnCorrB p env κ lpsOf)), hmWP, by simp⟩
  have hm : ("eqnCorrStr", Sl.all (eqnCorrStrB p env κ lpsOf)) ∈
      checkPartsBigNat p env κ lpsOf ann Sl arrAux limbAux :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_, hmStr, by simp⟩)
  exact List.all_eq_true.mp (List.all_eq_true.mp h1 _ hm)

theorem valueCorrStr_of_checkBigNat
    (h : groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true) :
    ∀ c, c ∈ Sl → valueCorrStrB p env κ lpsOf c = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  have hmWP : ("valueCorr", Sl.all (valueCorrB p env κ lpsOf)) ∈ checkPartsWP p env κ lpsOf ann Sl :=
    mem_checkPartsWP (by simp [checkParts, checkPartsWith]) (by decide)
  have hmStr : ("valueCorrStr", Sl.all (valueCorrStrB p env κ lpsOf)) ∈
      checkPartsStrWP p env κ lpsOf ann Sl :=
    List.mem_map.mpr ⟨("valueCorr", Sl.all (valueCorrB p env κ lpsOf)), hmWP, by simp⟩
  have hm : ("valueCorrStr", Sl.all (valueCorrStrB p env κ lpsOf)) ∈
      checkPartsBigNat p env κ lpsOf ann Sl arrAux limbAux :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_, hmStr, by simp⟩)
  exact List.all_eq_true.mp (List.all_eq_true.mp h1 _ hm)

theorem caseRecK_of_checkBigNat
    (h : groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true) :
    CaseRecK (KindsP p) p env κ (· ∈ Sl) := by
  intro c r hc hr
  have h0 := caseRecP_of_checkBigNat h c hc
  simp only [caseRecPB, hr, Bool.and_eq_true] at h0
  obtain ⟨h1, h2⟩ := h0
  refine ⟨?_, ?_⟩
  · split at h1
    · rename_i hk; exact .inl hk
    · rename_i hk; exact .inr (.inl hk)
    · rename_i w srcs hk
      exact .inr (.inr ⟨w, by rw [hk, srcs_nil_of_punit h1]⟩)
    · cases h1
  · split at h2
    · rename_i ci hf; exact ⟨ci, hf, of_decide_eq_true h2⟩
    · cases h2

theorem caseFactsReadOkP_of_checkBigNat
    (h : groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true) :
    ∀ c r, c ∈ Sl → (constClass ann c).isSome = true → p.table.resolveOf c = some (.case r) →
      p.table.recKindOf r ≠ some .empty →
      ∃ sh, caseShape? env (κ c) (κ r) = some sh ∧
        CaseStoredWith (fun _ _ => True) env (κ c) (κ r) sh ∧
        CaseProg p κ (· ∈ Sl) r sh := by
  intro c r hc hcls hr hk
  have hnone : (constClass ann c).isNone = false := by
    cases hcc : constClass ann c with
    | none => simp [hcc] at hcls
    | some _ => rfl
  have h1 := caseShapeOkP_of_checkBigNat h c hc
  simp only [caseShapeOkPB, hnone, Bool.false_or] at h1
  have h2 := caseProgOkP_of_checkBigNat h c hc
  simp only [caseProgOkPB, hnone, Bool.false_or] at h2
  obtain ⟨sh, hsh, hst⟩ : ∃ sh, caseShape? env (κ c) (κ r) = some sh ∧
      CaseStoredWith (fun _ _ => True) env (κ c) (κ r) sh := by
    simp only [caseShapePB, hr] at h1
    split at h1
    · rename_i he; exact absurd he hk
    · split at h1
      · rename_i sh hsh
        exact ⟨sh, hsh, caseStoredWith_of_check (fun _ => trivial) h1⟩
      · cases h1
    · split at h1
      · rename_i sh hsh
        exact ⟨sh, hsh, CaseStoredWith.mono (fun _ _ _ => trivial) (caseStored_of_check h1)⟩
      · cases h1
  refine ⟨sh, hsh, hst, ?_⟩
  simp only [caseProgOkB, hr, hsh] at h2
  exact caseProg_of_check h2

theorem punitPropFacts_of_checkBigNat
    (h : groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true) :
    PUnitPropFacts p env κ (· ∈ Sl) := by
  intro c r w srcs hc hr hk
  have hrec := caseRecP_of_checkBigNat h c hc
  simp only [caseRecPB, hr, hk, Bool.and_eq_true] at hrec
  have hpu : punitShapeB p env κ ann Sl c r w srcs = true := hrec.1
  have hps := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ h).2 c hc
  simp only [punitSortB, hr, hk] at hps
  cases hsh : caseShape? env (κ c) (κ r) with
  | none => rw [hsh] at hps; cases hps
  | some sh =>
    simp only [hsh] at hps
    cases hfd : env.find? sh.ind with
    | none => rw [hfd] at hps; cases hps
    | some ciD =>
      simp only [hfd] at hps
      cases ciD with
      | indInfo cvD caps =>
        simp only at hps
        cases htyD : cvD.type with
        | sort s =>
          have hcl := List.all_eq_true.mp hpu
          cases hdr : p.decl? r with
          | none =>
            have hf := hcl ("recrDecl", false) (by simp [punitClauses, hsh, hdr])
            cases hf
          | some dr =>
            cases dr with
            | recr sf kk lvls np nmot nmin ni ind rules ty =>
              have hnp : (np == 0 && sh.nP == 0) = true :=
                hcl ("np", np == 0 && sh.nP == 0) (by simp [punitClauses, hsh, hdr])
              have hnP0 : sh.nP = 0 := by
                simp only [Bool.and_eq_true, beq_iff_eq] at hnp
                exact hnp.2
              have hct : (sh.ctors.map (·.nF) == [0]) = true :=
                hcl ("oneCtorNoField", sh.ctors.map (·.nF) == [0]) (by simp [punitClauses, hsh, hdr])
              have hct' : sh.ctors.map (·.nF) = [0] := beq_iff_eq.mp hct
              have hctors : ∃ cs, sh.ctors = [cs] ∧ cs.nF = 0 := by
                cases hcs : sh.ctors with
                | nil => rw [hcs] at hct'; cases hct'
                | cons cs rest =>
                  rw [hcs] at hct'
                  cases rest with
                  | nil =>
                    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hct'
                    exact ⟨cs, rfl, hct'⟩
                  | cons _ _ => simp at hct'
              have hfam : famSort? env sh.ind = some (cvD.levelParams, s) := by
                simp [famSort?, hfd, htyD, finalSort]
              have hw := hcl ("w", pwNamed sh.lps w ==
                  some (Level.zeronessOf (Level.subst cvD.levelParams sh.indLevels s))) (by
                simp [punitClauses, hsh, hdr, hfam])
              exact ⟨sh, rfl, ⟨hnP0, hctors, ⟨cvD, caps, s, hfd, htyD, beq_iff_eq.mp hw⟩⟩⟩
            | _ =>
              have hf := hcl ("recrDecl", false) (by simp [punitClauses, hsh, hdr])
              cases hf
        | _ => rw [htyD] at hps; cases hps
      | _ => cases hps

theorem groundFactsBigNat_of_check
    (h : groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true) :
    GroundFactsWithK (RecFacts p env κ lpsOf (· ∈ Sl)) (WordFactsOnly p env κ lpsOf (· ∈ Sl))
      (KindsP p) p env κ lpsOf ann (· ∈ Sl) :=
  groundFactsWKS_of_sansKS (sansKS_of_checkBigNat h)
    (wordFactsOnly_of_check (wordOnly_of_checkBigNat h))
    (caseRecK_of_checkBigNat h)
    (fun c thm body d hc hr hd => by
      have h2 := eqnCorrStr_of_checkBigNat h c hc
      simp only [eqnCorrStrB, hr, hd] at h2
      exact termCorrS_of_corrStrSB _ _ _ h2)
    (fun c lvls ty v cv val hint hc hr hd hf => by
      have h1 := valueCorrStr_of_checkBigNat h c hc
      simp only [valueCorrStrB, hr, hd, hf] at h1
      exact termCorrS_of_corrStrSB _ _ _ h1)

end BigNatCheck

/-! ## Core `AllP`, First-Order Root Soundness, and Direct `Array UInt64` BigNat Soundness -/

section BigNatSem

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}

/-- **Full `AllP` over `Ix.Kernel.Model` with F6w + F6a (`Array`) + F6l (`LimbOps`) firing.** -/
theorem allPK_of_checkBigNat {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {arrAux : ArrayAuxKeys}
    {limbAux : LimbAuxKeys} {seeds : List CId} {Inst : List (CId × Levels)}
    (hchk : groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true)
    (hnc : noCanonAB p env κ Sl = true) (hld : litDefsB env = true)
    (hinst : instCheckB p env κ lpsOf seeds Inst = true)
    (hhr : headRegimeSB p env κ lpsOf ann Sl = true)
    (hbok : bigNatOkB p ann Inst = true) :
    ∀ k, AllP M p κ lpsOf (· ∈ Sl) (OkIn p ann Inst) k := by
  obtain ⟨_, hI, hU⟩ := instFacts_of_check hinst
  obtain ⟨hOkArr, hOkPM⟩ := bigNatOk_of_check hbok
  have hLN := lawsNoCanon_of_model M (litDefs_of_check hld)
  have hG := groundFactsBigNat_of_check hchk
  have hC := caseFactsReadOkP_of_checkBigNat hchk
  have hPU := punitPropFacts_of_checkBigNat hchk
  have hNC := noCanonA_of_check hnc
  have hT := sitesOk_of_headRegime M.defn_value M.graded
    (headRegimeS_of_sansKS (sansKS_of_checkBigNat hchk) hhr)
  have hAF := arrayFacts_of_check (array_of_checkBigNat hchk)
  have hLF := limbFacts_of_check (limb_of_checkBigNat hchk)
  exact allPK (fundHypsK_of_instBigNat hLN.core (.inr hNC.recs) hG hT hI hU
    (fun c r hc hcls hr hk => by
      obtain ⟨sh, hsh, hst, hpr⟩ := hC c r hc hcls hr hk
      exact caseFires_of_agreeWK hLN.defn_value hLN.iota_rule hLN.cval_params hG.faith hG.natBasis
        hc hr hst hpr (hNC.cases c r hc hr)
        (fun _ _ _ _ _ _ _ _ _ _ hd => caseLevelAgree_of_inst hU hr hsh hd))
    (fun c r w hc hcls hr hk => by
      obtain ⟨sh, hsh, hst, hpr⟩ := hC c r hc hcls hr (by rw [hk]; simp)
      obtain ⟨sh', hsh', hps⟩ := hPU c r w [] hc hr hk
      rw [hsh] at hsh'; cases hsh'
      exact caseSubFires_of_punit hLN.defn_value hLN.iota_rule hLN.cval_params hG.faith hc hr hk
        hst hpr (hNC.cases c r hc hr) hps)
    (wordFires_of_factsOnly hLN.core M.proj_law M.graded hG.natBasis hG.faith.words)
    (arrayFires_of_facts hLN.core hG.natBasis hAF
      (listCtors_of_check (listCtors_of_checkBigNat hchk)) hOkArr)
    (limbFires_of_facts hLN.core M.proj_law M.graded hG.natBasis hLF hOkPM)
    (strLitsB_sound (strLits_of_checkBigNat hchk) fun _ => hOkArr))

/-- **First-order `Nat`/`String`/`Enum` root soundness with F6a (`Array`) + F6l (`LimbOps`)**,
directly over `Ix.Kernel.Model`. -/
theorem rootSound_678AGBigNat_of_check {p : Program}
    {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {arrAux : ArrayAuxKeys} {limbAux : LimbAuxKeys}
    {root : CId} {args : List FoTyStr} {res : FoTyStr} {Inst : List (CId × Levels)}
    (hchk : groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true)
    (hnc : noCanonAB p env κ Sl = true) (hld : litDefsB env = true) (hsb : strBasisB env = true)
    (hinst : instCheckB p env κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p env κ lpsOf ann Sl = true)
    (hbok : bigNatOkB p ann Inst = true)
    (hR : RootFactsStr p env κ ann (· ∈ Sl) root args res)
    (hSA : FoTyStr.str ∈ args → p.known.stringOfByteArray = none)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hA : FoArgsStr p κ args xs es) (hrun : IxCC.Src.run p k root xs = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o) (hRT : ResultTagStr p env κ (· ∈ Sl) res o)
    (hO : FoObsStr p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X := by
  obtain ⟨hseeds, _, _⟩ := instFacts_of_check hinst
  have hLN := lawsNoCanon_of_model M (litDefs_of_check hld)
  have hG := groundFactsBigNat_of_check hchk
  exact rootSound_str_coreWK hLN.core (strBasis_of_check hsb) hG hR hSA
    (allPK_of_checkBigNat hchk hnc hld hinst hhr hbok)
    ⟨hR.ok, hseeds root (List.mem_singleton_self _)⟩ hA hrun hrb hRT hO φ ρ X hX

/-- **First-order BigNat root soundness on `selEnv`**, concluding for `env` via `model_selRetype`. -/
theorem rootSound_678AGpBigNat_of_check {p : Program}
    {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {arrAux : ArrayAuxKeys} {limbAux : LimbAuxKeys}
    {root : CId} {args : List FoTyStr} {res : FoTyStr} {Inst : List (CId × Levels)}
    (hchk : groundCheckBigNat p (selEnv p env κ Sl) κ lpsOf ann Sl arrAux limbAux = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hsb : strBasisB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hbok : bigNatOkB p ann Inst = true)
    (hR : RootFactsStr p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args res)
    (hSA : FoTyStr.str ∈ args → p.known.stringOfByteArray = none)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hA : FoArgsStr p κ args xs es) (hrun : IxCC.Src.run p k root xs = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o)
    (hRT : ResultTagStr p (selEnv p env κ Sl) κ (· ∈ Sl) res o)
    (hO : FoObsStr p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X := by
  have hS := selRetype_selEnv p env κ Sl
  obtain ⟨M', hc⟩ := model_selRetype M hS
  have hden := denotes_selRetype hS M.cval φ
  have h := rootSound_678AGBigNat_of_check (M := M') hchk hnc hld hsb hinst hhr hbok hR hSA hA hrun
    hrb hRT hO φ ρ X (by rw [hc, hden]; exact hX)
  rw [hc, hden] at h
  exact h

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
any frozen `Array UInt64 → Array UInt64 → Array UInt64` root checked by `groundCheckBigNat` and
running with F6a (`Array`) + F6l (`LimbOps`) firing agrees with `op.eval2` on `BigNat.toNat`,
directly over `Ix.Kernel.Model` — **retiring `bignat-layer3-src-array-fire`**. -/
theorem bigNat_binop_src_sound {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {arrAux : ArrayAuxKeys}
    {limbAux : LimbAuxKeys} {tk : TowKeys} {bn : BigNatSpecKeys}
    {kB kR kS kNe kThm : KKey} {op : PrimOp} {root cU64 : CId}
    {Inst : List (CId × Levels)} {ta : TowAux}
    {ciAdd ciMul ciPow ciToNat ciOp ciNatOp : ConstantInfo .anon} {mb1 mb2 : BinderMeta}
    (hchk : groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true)
    (hnc : noCanonAB p env κ Sl = true) (hld : litDefsB env = true)
    (hinst : instCheckB p env κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p env κ lpsOf ann Sl = true)
    (hbok : bigNatOkB p ann Inst = true)
    (hSroot : root ∈ Sl) (hOkRoot : Ok p ann root [])
    (hB : BoolBasis env) (hE : EqBasis env) (hLB : ListBasis env) (hBeq : NatBeqStored env)
    (hNe : BoolTrueNeFalseStored env kNe) (hBr : BridgeStored env tk 64 size64 kB kR kS)
    (hT : TowerStored env tk ta) (hU : UInt64Basis env tk) (hAB : ArrayBasis env arrAux.ak)
    (hLC : ListCanonStored env arrAux.lc)
    (hWPins : TowPins p κ .w64 tk)
    (hWInS : ∀ c, (p.wordCtor? .w64 = some c ∨ p.known.bitVecOfFin = some c ∨ p.known.finMk = some c) →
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
  obtain ⟨⟨cvN, hfN⟩, ⟨cvK, hfK⟩⟩ := listCtors_of_check (listCtors_of_checkBigNat hchk)
  have hLN := lawsNoCanon_of_model M (litDefs_of_check hld)
  have hG := groundFactsBigNat_of_check hchk
  have hAll := allPK_of_checkBigNat (M := M) hchk hnc hld hinst hhr hbok k
  rw [IxCC.Src.run_eq] at hrun
  obtain ⟨f, hf, happ⟩ := IxCC.Sem.Result.bind_eq_ok_iff.mp hrun
  obtain ⟨ci2, hf2, hlps⟩ := hG.faith.stored root hSroot
  rw [hfOp] at hf2; cases hf2
  have hlv : LvAt φ0 (lpsOf root) [] := by rw [← hlps, hlOp]; intro i q h; simp at h
  have hrelf := hAll.evalConst [] root f φ0 hf hSroot ⟨hOkRoot, hseeds root (List.mem_singleton_self _)⟩ hlv
  have hRelA := relV_mkLimbArray (M := M) (Ok := OkIn p ann Inst) hLN.core M.graded hG.natBasis
    hE hLB hBr hT hU hAB hWPins hWInS hAPins hOkArr hfN hfK hkU64 hmkA
  have hRelB := relV_mkLimbArray (M := M) (Ok := OkIn p ann Inst) hLN.core M.graded hG.natBasis
    hE hLB hBr hT hU hAB hWPins hWInS hAPins hOkArr hfN hfK hkU64 hmkB
  obtain ⟨cvA, caps, _, hfA, hlpA, _⟩ := hAB.array
  obtain ⟨ciT, hfT, hlpT, _⟩ := hU.ty
  have hDom : ∀ ρ' : BVarIdx → V,
      Denotes M.cval env φ0 ρ' (.app (.const arrAux.ak.array [.zero]) (.const tk.ty []))
        (app (M.cval arrAux.ak.array φ0) (M.cval tk.ty φ0)) := fun _ =>
    .app ((den_const_zero1 hLN.core.cval_params hfA hlpA).mpr rfl) ((den_const0 hfT hlpT).mpr rfl)
  have hxsM := limbArraySet_mem M hLN.core.nat_accel hLN.core.cval_params hG.natBasis hE hLB hBr hU hAB φ0 xs
  have hysM := limbArraySet_mem M hLN.core.nat_accel hLN.core.cval_params hG.natBasis hE hLB hBr hU hAB φ0 ys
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
  have hModelEq := limbArraySet_of_relV hLN.core M.proj_law M.graded hG.natBasis hE hLB
    hBr hT hU hAB hLC hWPins hAPins (by simpa using hrelr) hrd hResMem
  exact bigNat_binop_layer3_sound M hLN.core.nat_accel hG.natBasis hB hE hLB hBeq hNe hBr hU hAB
    har hfAdd hlAdd hfMul hlMul hfPow hlPow hfTN hlTN hfOp hlOp hfNO hlNO hThm (fun _ => 0) hTN
    hev hModelEq

/-- **End-to-end `Src.run` → Layer-1 mathematical `Bool` soundness for binary `BigNat`
comparisons (`beq`, `ble`)** directly over `Ix.Kernel.Model`. -/
theorem bigNat_cmp_src_sound {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {arrAux : ArrayAuxKeys}
    {limbAux : LimbAuxKeys} {tk : TowKeys} {bn : BigNatSpecKeys}
    {kB kR kS kNe kThm : KKey} {op : PrimOp} {root cU64 : CId}
    {Inst : List (CId × Levels)} {ta : TowAux}
    {ciAdd ciMul ciPow ciToNat ciCmp ciNatCmp : ConstantInfo .anon} {mb1 mb2 : BinderMeta}
    (hchk : groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true)
    (hnc : noCanonAB p env κ Sl = true) (hld : litDefsB env = true)
    (hinst : instCheckB p env κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p env κ lpsOf ann Sl = true)
    (hbok : bigNatOkB p ann Inst = true)
    (hSroot : root ∈ Sl) (hOkRoot : Ok p ann root [])
    (hB : BoolBasis env) (hE : EqBasis env) (hLB : ListBasis env)
    (hNe : BoolTrueNeFalseStored env kNe) (hBr : BridgeStored env tk 64 size64 kB kR kS)
    (hT : TowerStored env tk ta) (hU : UInt64Basis env tk) (hAB : ArrayBasis env arrAux.ak)
    (hWPins : TowPins p κ .w64 tk)
    (hWInS : ∀ c, (p.wordCtor? .w64 = some c ∨ p.known.bitVecOfFin = some c ∨ p.known.finMk = some c) →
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
  obtain ⟨⟨cvN, hfN⟩, ⟨cvK, hfK⟩⟩ := listCtors_of_check (listCtors_of_checkBigNat hchk)
  have hLN := lawsNoCanon_of_model M (litDefs_of_check hld)
  have hG := groundFactsBigNat_of_check hchk
  have hAll := allPK_of_checkBigNat (M := M) hchk hnc hld hinst hhr hbok k
  rw [IxCC.Src.run_eq] at hrun
  obtain ⟨f, hf, happ⟩ := IxCC.Sem.Result.bind_eq_ok_iff.mp hrun
  obtain ⟨ci2, hf2, hlps⟩ := hG.faith.stored root hSroot
  rw [hfCmp] at hf2; cases hf2
  have hlv : LvAt φ0 (lpsOf root) [] := by rw [← hlps, hlCmp]; intro i q h; simp at h
  have hrelf := hAll.evalConst [] root f φ0 hf hSroot ⟨hOkRoot, hseeds root (List.mem_singleton_self _)⟩ hlv
  have hRelA := relV_mkLimbArray (M := M) (Ok := OkIn p ann Inst) hLN.core M.graded hG.natBasis
    hE hLB hBr hT hU hAB hWPins hWInS hAPins hOkArr hfN hfK hkU64 hmkA
  have hRelB := relV_mkLimbArray (M := M) (Ok := OkIn p ann Inst) hLN.core M.graded hG.natBasis
    hE hLB hBr hT hU hAB hWPins hWInS hAPins hOkArr hfN hfK hkU64 hmkB
  obtain ⟨cvA, caps, _, hfA, hlpA, _⟩ := hAB.array
  obtain ⟨ciT, hfT, hlpT, _⟩ := hU.ty
  have hDom : ∀ ρ' : BVarIdx → V,
      Denotes M.cval env φ0 ρ' (.app (.const arrAux.ak.array [.zero]) (.const tk.ty []))
        (app (M.cval arrAux.ak.array φ0) (M.cval tk.ty φ0)) := fun _ =>
    .app ((den_const_zero1 hLN.core.cval_params hfA hlpA).mpr rfl) ((den_const0 hfT hlpT).mpr rfl)
  have hxsM := limbArraySet_mem M hLN.core.nat_accel hLN.core.cval_params hG.natBasis hE hLB hBr hU hAB φ0 xs
  have hysM := limbArraySet_mem M hLN.core.nat_accel hLN.core.cval_params hG.natBasis hE hLB hBr hU hAB φ0 ys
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
  have hModelEq : app (app (M.cval (κ root) (fun _ => 0)) (limbArraySet M tk arrAux.ak (fun _ => 0) xs))
      (limbArraySet M tk arrAux.ak (fun _ => 0) ys) = boolSet M (fun _ => 0) b :=
    relV_asBool hLN.core.cval_params hB hTruePin hFalsePin (by simpa using hrelr) hb (fun _ => 0)
  exact bigNat_cmp_layer3_sound M hLN.core.nat_accel hG.natBasis hB hE hLB hNe hBr hU hAB
    har hfAdd hlAdd hfMul hlMul hfPow hlPow hfTN hlTN hfCmp hlCmp hfNC hlNC hThm (fun _ => 0) hTN
    hev hModelEq

end BigNatSem

end IxCC.Grounding
