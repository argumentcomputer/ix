import IxCCGrounding.LetTyped
import IxCCGrounding.PcProp

/-!
# The Pc family with the typed-let correspondence (`IxCCGrounding.PcLet`)

`groundCheckWPL` (`IxCC.Ground.LetTyped`) is the Pc family's check with its `let`
correspondence read by `corrLetSB`: a `let` whose copy is at none of the three syntactic
placements is related in the `let`'s own context, where `letTypedCheckB` has decided that the copy
denotes. This module proves the family's all-programs fundamental theorem (`allPK_of_checkWPL`):
the conjuncts it shares with the Pc family are read as there, the correspondence and the sites
as in the Route M families (`runs_of_corrL`, `sitesOkL_of_headRegimeL`).
-/

set_option autoImplicit false

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels)

universe w

section WPLCheck

variable {p : Program} {env : KEnv} {κ : CId → KKey} {lpsOf : CId → List Nat}
  {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}

/-- A conjunct of the Pc family other than the three correspondence ones is the typed-let
family's. -/
theorem mem_checkPartsWPL {name : String} {b : Bool}
    (hm : (name, b) ∈ checkPartsWP p env κ lpsOf ann Sl)
    (hn : name ≠ "eqnCorr" ∧ name ≠ "valueCorr" ∧ name ≠ "letWit") :
    (name, b) ∈ checkPartsWPL p env κ lpsOf ann Sl :=
  List.mem_append_left _ (List.mem_map.mpr ⟨(name, b), hm, by simp [hn.1, hn.2.1, hn.2.2]⟩)

theorem wpPart_of_checkWPL (h : groundCheckWPL p env κ lpsOf ann Sl = true) {name : String}
    {b : Bool} (hm : (name, b) ∈ checkPartsWP p env κ lpsOf ann Sl)
    (hn : name ≠ "eqnCorr" ∧ name ≠ "valueCorr" ∧ name ≠ "letWit") : b = true :=
  List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ h).1 _ (mem_checkPartsWPL hm hn)

theorem letWitL_of_checkWPL (h : groundCheckWPL p env κ lpsOf ann Sl = true) :
    ∀ c, c ∈ Sl → letWitLB p env κ c = true := by
  have hmWP : ("letWit", Sl.all (letWitB p env κ)) ∈ checkPartsWP p env κ lpsOf ann Sl :=
    mem_checkPartsWP (by simp [checkParts, checkPartsWith]) (by decide)
  have hm : ("letWitL", Sl.all (letWitLB p env κ)) ∈ checkPartsWPL p env κ lpsOf ann Sl :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_, hmWP, by simp⟩)
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  exact List.all_eq_true.mp (List.all_eq_true.mp h1 _ hm)

theorem eqnCorrLet_of_checkWPL (h : groundCheckWPL p env κ lpsOf ann Sl = true) :
    ∀ c, c ∈ Sl → eqnCorrLetB p env κ lpsOf c = true := by
  have hmWP : ("eqnCorr", Sl.all (eqnCorrB p env κ lpsOf)) ∈ checkPartsWP p env κ lpsOf ann Sl :=
    mem_checkPartsWP (by simp [checkParts, checkPartsWith]) (by decide)
  have hm : ("eqnCorrLet", Sl.all (eqnCorrLetB p env κ lpsOf)) ∈
      checkPartsWPL p env κ lpsOf ann Sl :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_, hmWP, by simp⟩)
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  exact List.all_eq_true.mp (List.all_eq_true.mp h1 _ hm)

theorem valueCorrLet_of_checkWPL (h : groundCheckWPL p env κ lpsOf ann Sl = true) :
    ∀ c, c ∈ Sl → valueCorrLetB p env κ lpsOf c = true := by
  have hmWP : ("valueCorr", Sl.all (valueCorrB p env κ lpsOf)) ∈
      checkPartsWP p env κ lpsOf ann Sl :=
    mem_checkPartsWP (by simp [checkParts, checkPartsWith]) (by decide)
  have hm : ("valueCorrLet", Sl.all (valueCorrLetB p env κ lpsOf)) ∈
      checkPartsWPL p env κ lpsOf ann Sl :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_, hmWP, by simp⟩)
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  exact List.all_eq_true.mp (List.all_eq_true.mp h1 _ hm)

theorem letTyped_of_checkWPL (h : groundCheckWPL p env κ lpsOf ann Sl = true) :
    letTypedCheckB p env κ lpsOf ann Sl = true :=
  List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ h).1 ("letTyped", letTypedCheckB p env κ lpsOf ann Sl)
    (List.mem_append_right _ (by simp))

theorem punitSort_of_checkWPL (h : groundCheckWPL p env κ lpsOf ann Sl = true) :
    ∀ c, c ∈ Sl → punitSortB p env κ c = true :=
  List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ h).2

theorem word_of_checkWPL (h : groundCheckWPL p env κ lpsOf ann Sl = true) :
    wordB p env κ lpsOf Sl = true := by
  have hm : ("word", wordB p env κ lpsOf Sl) ∈ checkPartsWP p env κ lpsOf ann Sl :=
    List.mem_map.mpr ⟨("word", wordB p env κ lpsOf Sl),
      List.mem_map.mpr ⟨("noWord", Sl.all (noWordB p)), by simp [checkParts, checkPartsWith],
        by simp⟩, by simp⟩
  exact wpPart_of_checkWPL h hm (by decide)

theorem caseRecP_of_checkWPL (h : groundCheckWPL p env κ lpsOf ann Sl = true) :
    ∀ c, c ∈ Sl → caseRecPB p env κ ann Sl c = true := by
  have hm : ("caseRecP", Sl.all (caseRecPB p env κ ann Sl)) ∈ checkPartsWP p env κ lpsOf ann Sl :=
    List.mem_map.mpr ⟨("caseRec", Sl.all (caseRecB p env κ)),
      List.mem_map.mpr ⟨("caseRec", Sl.all (caseRecB p env κ)), by simp [checkParts, checkPartsWith],
        by simp⟩, by simp⟩
  exact List.all_eq_true.mp (wpPart_of_checkWPL h hm (by decide))

theorem caseShapeP_of_checkWPL (h : groundCheckWPL p env κ lpsOf ann Sl = true) :
    ∀ c, c ∈ Sl → caseShapePB p env κ c = true := by
  have hm : ("caseShapeP", Sl.all (caseShapePB p env κ)) ∈ checkPartsWP p env κ lpsOf ann Sl :=
    List.mem_map.mpr ⟨("caseShape", Sl.all (caseShapeB p env κ)),
      List.mem_map.mpr ⟨("caseShape", Sl.all (caseShapeB p env κ)),
        by simp [checkParts, checkPartsWith], by simp⟩, by simp⟩
  exact List.all_eq_true.mp (wpPart_of_checkWPL h hm (by decide))

theorem caseProg_of_checkWPL (h : groundCheckWPL p env κ lpsOf ann Sl = true) :
    ∀ c, c ∈ Sl → caseProgOkB p env κ Sl c = true :=
  List.all_eq_true.mp (wpPart_of_checkWPL h (mem_checkPartsWP (name := "caseProg")
    (by simp [checkParts, checkPartsWith]) (by decide)) (by decide))

theorem noE9_of_checkWPL (h : groundCheckWPL p env κ lpsOf ann Sl = true) :
    noE9StrsB p Sl = true :=
  wpPart_of_checkWPL h (mem_checkPartsWP (name := "strs")
    (by simp [checkParts, checkPartsWith]) (by decide)) (by decide)

/-- The syntactic witness conjunct holds where the typed-let one does (`witDomsL` contains
`witDoms`). -/
theorem letWitB_of_letWitLB {c : CId} (h : letWitLB p env κ c = true) :
    letWitB p env κ c = true := by
  unfold letWitLB at h
  unfold letWitB
  cases hr : p.table.resolveOf c with
  | some r =>
    rw [hr] at h
    cases r with
    | eqn thm body =>
      dsimp only at h ⊢
      cases hd : eqnData? env (κ c) (κ thm) with
      | none => simp [hd] at h
      | some d =>
        simp only [hd, List.all_eq_true] at h ⊢
        exact fun A hA => h A (witDoms_sub_witDomsL body d.body hA)
    | _ => rfl
  | none =>
    rw [hr] at h
    cases hdecl : p.decl? c with
    | none => rfl
    | some d =>
      rw [hdecl] at h
      cases d with
      | defn k s lvls ty v =>
        cases k <;> cases s <;> try rfl
        cases hf : env.find? (κ c) with
        | none => rfl
        | some ci =>
          rw [hf] at h
          cases ci with
          | defnInfo cv val hint =>
            simp only [List.all_eq_true] at h ⊢
            exact fun A hA => h A (witDoms_sub_witDomsL v val hA)
          | _ => rfl
      | _ => rfl

/-- Every conjunct of the check but `noWord`, `caseRec`, `caseShape`, `caseProg`, `eqnCorr`,
`valueCorr` and `strs` holds where the typed-let family's check does. -/
theorem sansKS_of_checkWPL (h : groundCheckWPL p env κ lpsOf ann Sl = true) :
    CheckSansKS p env κ lpsOf ann Sl := by
  intro name b hm hn
  by_cases hlw : name = "letWit"
  · subst hlw
    have hb : b = Sl.all (letWitB p env κ) := by
      simp [checkParts, checkPartsWith] at hm
      exact hm
    subst hb
    exact List.all_eq_true.mpr fun c hc => letWitB_of_letWitLB (letWitL_of_checkWPL h c hc)
  · exact wpPart_of_checkWPL h (mem_checkPartsWP hm ⟨hn.1, hn.2.1, hn.2.2.1⟩)
      ⟨hn.2.2.2.2.1, hn.2.2.2.2.2.1, hlw⟩

/-- **The facts the typed-let family's check gives outside its correspondence**: faithfulness at
the kinds `KindsP` with the word clause `WordFacts`, `NatBasis`, the equations' shapes, `OkClosed`. -/
theorem coreFacts_of_checkWPL (h : groundCheckWPL p env κ lpsOf ann Sl = true) :
    FaithWithK (RecFacts p env κ lpsOf (· ∈ Sl)) (WordFacts p env κ lpsOf (· ∈ Sl)) (KindsP p)
      p env κ lpsOf (· ∈ Sl) ∧
    NatBasis env ∧
    (∀ c thm body, c ∈ Sl → p.table.resolveOf c = some (.eqn thm body) →
      ∃ d, eqnData? env (κ c) (κ thm) = some d ∧ EqnShape env κ c thm d ∧
        bvarsLt 0 d.body = true) ∧
    OkClosed p ann (· ∈ Sl) :=
  coreFacts_of_sansKS (sansKS_of_checkWPL h) (wordFacts_of_check (word_of_checkWPL h))
    (caseRecK_of_caseRecP (caseRecP_of_checkWPL h))

end WPLCheck

section AllPWPL

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}

/-- **A run pair of a constant of the typed-let family runs** at every `OkIn` instance:
`runs_of_corrL` on the checked `TermCorrL`, the sites typed by `SitesOkL`, the `letTyped` copies'
denotations from `letTypedSitesP_sound`. -/
theorem runs_of_checkWPL (hL : LawsCore M) {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {Inst : List (CId × Levels)}
    (hchk : groundCheckWPL p env κ lpsOf ann Sl = true)
    (hT : SitesOkL M p κ lpsOf ann (· ∈ Sl)) (hI : InstClosed p Inst)
    {c : CId} {ls : Levels} {t : Term} {e : KExpr} {φ : LevelParam → Nat}
    (hc : c ∈ Sl) (hOk : OkIn p ann Inst c ls) (hrp : RunPair p env κ c t e)
    (hlv : LvAt φ (lpsOf c) ls) :
    Runs M κ (OkIn p ann Inst) (lpsOf c) ls φ [] [] t e := by
  have hsans := sansKS_of_checkWPL hchk
  obtain ⟨hfaith, hN, heqnSh, hokCl⟩ := coreFacts_of_checkWPL hchk
  have hpair := runPair_mem_of_sansKS hsans hc hrp
  have hlen : ls.length = (lpsOf c).length := hOk.1.1.trans (hfaith.lvls c hc)
  have hP := profileOf_mem_okProfiles hOk.1
  have hPne : (okProfiles p ann c).isEmpty = false := by
    cases hq : okProfiles p ann c with
    | nil => rw [hq] at hP; simp at hP
    | cons _ _ => rfl
  have hlt1 := List.all_eq_true.mp (letTyped_of_checkWPL hchk) c hc
  simp only [letTypedCheck1, hPne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hlt1
  have hltS := letTypedSitesP_sound hL hN (KTab.get_of env) (profAt_of_lvAt hlv hlen)
    strBasis_of_check (List.all_eq_true.mp hlt1.2 (t, e) hpair)
  have hcorr : TermCorrL κ (lpsOf c) [] t e := by
    cases hrp with
    | value hr hd hf =>
      have h1 := valueCorrLet_of_checkWPL hchk c hc
      simp only [valueCorrLetB, hr, hd, hf] at h1
      exact termCorrL_of_check _ _ _ h1
    | eqn hr hsh =>
      obtain ⟨d, hd, hsh', _⟩ := heqnSh c _ _ hc hr
      have h1 := eqnCorrLet_of_checkWPL hchk c hc
      simp only [eqnCorrLetB, hr, hd] at h1
      rw [eqnShape_body hsh hsh']
      exact termCorrL_of_check _ _ _ h1
  have hden : DenotesIn M φ [] e := by
    intro ρ _
    cases hrp with
    | value _ _ hf => exact ⟨_, hL.defn_value _ _ _ (find_mem hf) φ ρ⟩
    | eqn _ hsh => exact ⟨_, eqn_den M hsh φ ρ⟩
  have hrt : t ∈ runTerms p c := by
    cases hrp with
    | value hr hd _ => simp [runTerms, hr, hd]
    | eqn hr _ => simp [runTerms, hr]
  have hwit : ∀ A ∈ witDomsL t e, ∃ ci ∈ env.consts, ci.toConstantVal.type = A := by
    intro A hA
    have h1 := letWitL_of_checkWPL hchk c hc
    cases hrp with
    | value hr hd hf =>
      simp only [letWitLB, hr, hd, hf] at h1
      exact witness_of_check (List.all_eq_true.mp h1 A hA)
    | eqn hr hsh =>
      obtain ⟨d, hd, hsh', _⟩ := heqnSh c _ _ hc hr
      simp only [letWitLB, hr, hd] at h1
      rw [eqnShape_body hsh hsh'] at hA
      exact witness_of_check (List.all_eq_true.mp h1 A hA)
  exact runs_of_corrL hcorr hP hden
    (fun s hs => hT c ls t e hc hOk.1 hrp φ hlv s hs)
    (fun d us hmem => ⟨hokCl c ls hc hOk.1 t hrt d us hmem, hI c ls hOk.2 t (by simp [hrt]) d us hmem⟩)
    hwit (fun site hsm hpr => (hltS site hsm hpr).1)

/-- **`AllP` over `Ix.Kernel.Model` for the typed-let family** (`groundCheckWPL`): the Pc
family's word, `case` and `PUnit` facts, its `let`s related by `TermCorrL`, the `letTyped` copies'
denotations decided by `letTypedCheckB`, the sites typed per spine (`headRegimeSBL`). -/
theorem allPK_of_checkWPL {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {seeds : List CId}
    {Inst : List (CId × Levels)}
    (hchk : groundCheckWPL p env κ lpsOf ann Sl = true)
    (hnc : noCanonAB p env κ Sl = true) (hld : litDefsB env = true)
    (hinst : instCheckB p env κ lpsOf seeds Inst = true)
    (hhr : headRegimeSBL p env κ lpsOf ann Sl = true) :
    ∀ k, AllP M p κ lpsOf (· ∈ Sl) (OkIn p ann Inst) k := by
  obtain ⟨_, hI, hU⟩ := instFacts_of_check hinst
  have hLN := lawsNoCanon_of_model M (litDefs_of_check hld)
  have hsans := sansKS_of_checkWPL hchk
  obtain ⟨hfaith, hN, heqnSh, _⟩ := coreFacts_of_checkWPL hchk
  have hC := caseFactsReadP_of_parts (caseShapeP_of_checkWPL hchk) (caseProg_of_checkWPL hchk)
  have hPU := punitPropFacts_of_parts (caseRecP_of_checkWPL hchk) (punitSort_of_checkWPL hchk)
  have hNC := noCanonA_of_check hnc
  have hT := sitesOkL_of_headRegimeL (M := M) hLN.core hN hsans
    (headRegimeSL_of_sansKS hsans hhr) (letTyped_of_checkWPL hchk)
  have hcases := caseFires_of_instWP (ann := ann) hLN.defn_value hLN.iota_rule hLN.cval_params
    hfaith hN hC hNC hU
  have hsub := caseSubFires_of_instWPP (M := M) (Ok := OkIn p ann Inst) hLN.defn_value
    hLN.iota_rule hLN.cval_params hfaith hC hNC hPU
  refine allPK {
    laws := hLN.core
    canon := .inr hNC.recs
    ordinary := fun r hr hk => ⟨fun _ hOk => hOk.1.1.trans (hfaith.lvls r hr),
      .inr (.inr (recLevelAgree_of_mem hU.2 (fun _ _ h => h.2) hk))⟩
    noParamsRec := fun r hr _ _ hOk => hOk.1.1.trans (hfaith.lvls r hr)
    natBasis := hN
    faith := (hfaith.monoW fun _ => trivial).monoK fun _ _ => trivial
    words := wordFires_of_facts hLN.core M.proj_law M.graded hN hfaith.words
    arrays := arrayFires_of_noArray hfaith.words.2.1
    limbs := limbFires_of_noLimb hfaith.words.2.2
    strs := strFacts_of_noE9B (noE9_of_checkWPL hchk)
    kindAt := fun c r ls hS hr _ => by
      rcases (hfaith.caseRec c r hS hr).1 with hk | hk | ⟨w, hk⟩
      · exact .inl (by rw [hk]; rfl)
      · exact .inr (.inl hk)
      · rw [hk]
        simp only [Option.map_some, IxCC.Src.RecKind.atLevels]
        cases hwh : w.holds ls with
        | true => exact .inr (.inr ⟨w, rfl⟩)
        | false => exact .inl rfl
    cases := fun c r hS hr ⟨ls, hOk, hk⟩ => hcases c r hS hr fun he => by
      rw [he] at hk
      simp [IxCC.Src.RecKind.atLevels] at hk
    subCases := fun c r hS hr ⟨ls, w, hOk, hk⟩ => by
      rcases (hfaith.caseRec c r hS hr).1 with hk' | hk' | ⟨w', hk'⟩
      · simp [hk', IxCC.Src.RecKind.atLevels] at hk
      · simp [hk', IxCC.Src.RecKind.atLevels] at hk
      · exact hsub c r w' hS hr hk'
    eqn := fun c thm body hS hr => by
      obtain ⟨d, _, hsh, _⟩ := heqnSh c thm body hS hr
      exact ⟨d.body, fun φ ρ X hX => Denotes_functional (eqn_den M hsh φ ρ) hX,
        fun ls φ hOk hlv => runs_of_checkWPL hLN.core hchk hT hI hS hOk (.eqn hr hsh) hlv⟩
    value := fun c ls _ _ _ _ _ _ hS hOk hr hd hf φ hlv =>
      runs_of_checkWPL hLN.core hchk hT hI hS hOk (.value hr hd hf) hlv
  }


/-- **The typed-let family's root theorem**, directly over `Ix.Kernel.Model`: the checks on
`selEnv p env κ Sl` (`groundCheckWPL`, `noCanonAB`, `litDefsB`, `instCheckB` seeded at the root,
`headRegimeSBL`) and the root's facts give, in every model of `env`, that the observation's term
denotes what the root applied to the arguments denotes. -/
theorem rootSound_678AGpWPL_of_check {p : Program}
    {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {root : CId} {args : List FoTy} {res : FoTy} {Inst : List (CId × Levels)}
    (hchk : groundCheckWPL p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSBL p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hR : RootFacts p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args res)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hA : FoArgs p κ args xs es) (hrun : IxCC.Src.run p k root xs = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o)
    (hRT : ResultTag p (selEnv p env κ Sl) κ (· ∈ Sl) res o)
    (hO : FoObs p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X := by
  have hS := selRetype_selEnv p env κ Sl
  obtain ⟨M', hc⟩ := model_selRetype M hS
  have hden := denotes_selRetype hS M.cval φ
  obtain ⟨hseeds, -, -⟩ := instFacts_of_check hinst
  obtain ⟨hfaith, hN, -, -⟩ := coreFacts_of_checkWPL hchk
  have hLN := lawsNoCanon_of_model M' (litDefs_of_check hld)
  have h := rootSound_faithWK hLN.core hfaith hN hR
    (allPK_of_checkWPL (M := M') hchk hnc hld hinst hhr)
    ⟨hR.ok, hseeds root (List.mem_singleton_self _)⟩ hA hrun hrb hRT hO φ ρ X
    (by rw [hc, hden]; exact hX)
  rw [hc, hden] at h
  exact h

end AllPWPL

end IxCC.Grounding
