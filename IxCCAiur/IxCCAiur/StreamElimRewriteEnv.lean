import IxCCAiur.StreamElimRewriteCore
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.unusedTactic false

namespace IxCC.AiurBackend.StreamElimBridge

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon isPlainExpr isPlainList isPlainArms
   isPlainExpr_qualifyExprF vE litE letE matchE callE funName ctorNameOf)
open IxCC.AiurBackend.Gadgets (WorldHasFn FieldCompatible)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv
   evalExprN_literal_inv evalExprN_var_inv evalExprN_binary_inv
   evalExprN_call_inv evalExprN_let_bind_inv evalExprN_let_wildcard_inv
   evalExprN_store_inv evalExprN_load_inv evalExprN_construct_inv)
open IxCC.AiurBackend.TypedRep (Rep dataName dataQName scanFeatures dataIsPtr)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedBackward (TVR)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64)
open IxCC.AiurBackend.BigNatLower (BigNatPlan FastRepEnv BigRep)
open IxCC.AiurBackend.BigNatWholeProof
  (BVR BTVR BTVRDataFields firValCtorDepth firValCtorDepthList isUnboundFnName BigLoweredWorld)
open IxCC.AiurBackend.BigNatChainBridge
  (aiurValInlineDepth aiurValListInlineDepth romMaxInlineDepth romValDepthBound
   aiurValInlineDepth_le_romMaxInlineDepth)
open IxCC.AiurBackend.WitnessIO (ByteStreamRel DataByteListRel DataByteListDesc IxVMIOWorld)
open IxCC.AiurBackend.CompressionIntrinsics
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (rewriteCoreTy coreTyNoByteStream rewriteCoreTy_inj StreamValRel ConstantSafeForByteList
   consArmBinds)
open IxCC.AiurBackend.SourceForward (HeapValRel EnvRel)
open IxCC.AiurBackend.ParamsEntry
open IxCC.AiurBackend.BoundLink (DigestWordsLayout firDigestWords)
open IxCC.AiurBackend.CodecBytesBoundSound
  (StreamInBridge DataByteListLayout FirByteListVal
   BigSlotBridge BigBoundSoundRelativeBelow)


open private qualified_ne_byteStreamEnum_se from IxCCAiur.StreamElimCore
open private lookup_mem_se from IxCCAiur.StreamElimTransport
open private isZbsName_zbsByteVar_se isZbsName_zbsRestVar_se ne_zbsHasVar_of_not_zbs_se ne_zbsByteVar_of_not_zbs_se ne_zbsRestVar_of_not_zbs_se zbsHasVar_ne_zbsByteVar_se zbsHasVar_ne_zbsRestVar_se zbsByteVar_ne_zbsRestVar_se zbsByteVar_inj_se zbsRestVar_inj_se byteStreamRel_type_se dataByteListRel_type_se lookup_dropBoundStepped_se lookup_dropBoundLoadMap_se find?_append_left_of_not_mem_se lookup_append_left_of_not_mem_se simpleByteListPatsNe_se consAbsEnvPrefix_se consOptLocals_se consOptHeap_se consArmBinds_names_se from IxCCAiur.StreamElimRewriteCore

/-! ## Section 5: Depth-Preserving `StreamWorldBridgeN` & `rewriteByteListProgram_backward_N` -/

section DepthPreservingBackward

variable {F : Type} [Field F] [DecidableEq F]


/-! ### 5.2 `StreamEnvRel2` Extension Lemmas -/

omit [DecidableEq F] in
private theorem StreamEnvRel2.bind_zbs3 {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {c : Nat}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {vH vB vR : SourceValue F}
    (h : StreamEnvRel2 d enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel2 d enums closed (c + 1) stepped loadMap env hOpt hOrig
      ((zbsHasVar c, vH) :: (zbsByteVar c, vB) :: (zbsRestVar c, vR) :: localsOpt) localsOrig where
  stepped_fresh sVar bNm rNm hmem := by
    obtain ⟨hz, k, hk, hb, hr⟩ := h.stepped_fresh sVar bNm rNm hmem
    exact ⟨hz, k, by omega, hb, hr⟩
  loadMap_fresh q rNm hmem := by
    obtain ⟨hz, k, hk, hr⟩ := h.loadMap_fresh q rNm hmem
    exact ⟨hz, k, by omega, hr⟩
  regular x t vOpt hz hlm henv hopt := by
    have h1 : zbsHasVar c ≠ x := (ne_zbsHasVar_of_not_zbs_se hz c).symm
    have h2 : zbsByteVar c ≠ x := (ne_zbsByteVar_of_not_zbs_se hz c).symm
    have h3 : zbsRestVar c ≠ x := (ne_zbsRestVar_of_not_zbs_se hz c).symm
    simp only [List.find?, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2,
      beq_eq_false_iff_ne.mpr h3] at hopt
    exact h.regular x t vOpt hz hlm henv hopt
  stepped_ok sVar bNm rNm hst := by
    obtain ⟨_, k, hk, rfl, rfl⟩ := h.stepped_fresh sVar bNm rNm (lookup_mem_se hst)
    obtain ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs, hs, hget, hdl⟩ :=
      h.stepped_ok sVar (zbsByteVar k) (zbsRestVar k) hst
    have hB1 : zbsHasVar c ≠ zbsByteVar k := zbsHasVar_ne_zbsByteVar_se c k
    have hB2 : zbsByteVar c ≠ zbsByteVar k := fun he => absurd (zbsByteVar_inj_se he) (by omega)
    have hB3 : zbsRestVar c ≠ zbsByteVar k := (zbsByteVar_ne_zbsRestVar_se k c).symm
    have hR1 : zbsHasVar c ≠ zbsRestVar k := zbsHasVar_ne_zbsRestVar_se c k
    have hR2 : zbsByteVar c ≠ zbsRestVar k := zbsByteVar_ne_zbsRestVar_se c k
    have hR3 : zbsRestVar c ≠ zbsRestVar k := fun he => absurd (zbsRestVar_inj_se he) (by omega)
    refine ⟨b, rest, rVal, tailAddr, vTailOrig, ?_, ?_, hbs, hs, hget, hdl⟩
    · simp [List.find?, beq_eq_false_iff_ne.mpr hB1, beq_eq_false_iff_ne.mpr hB2,
        beq_eq_false_iff_ne.mpr hB3, hb]
    · simp [List.find?, beq_eq_false_iff_ne.mpr hR1, beq_eq_false_iff_ne.mpr hR2,
        beq_eq_false_iff_ne.mpr hR3, hr]
  loadMap_ok q rNm hlm := by
    obtain ⟨_, k, hk, rfl⟩ := h.loadMap_fresh q rNm (lookup_mem_se hlm)
    obtain ⟨henv, rest, rVal, tailAddr, vTailOrig, hr, hbs, hq, hget, hdl⟩ :=
      h.loadMap_ok q (zbsRestVar k) hlm
    have hR1 : zbsHasVar c ≠ zbsRestVar k := zbsHasVar_ne_zbsRestVar_se c k
    have hR2 : zbsByteVar c ≠ zbsRestVar k := zbsByteVar_ne_zbsRestVar_se c k
    have hR3 : zbsRestVar c ≠ zbsRestVar k := fun he => absurd (zbsRestVar_inj_se he) (by omega)
    refine ⟨henv, rest, rVal, tailAddr, vTailOrig, ?_, hbs, hq, hget, hdl⟩
    simp [List.find?, beq_eq_false_iff_ne.mpr hR1, beq_eq_false_iff_ne.mpr hR2,
      beq_eq_false_iff_ne.mpr hR3, hr]

omit [DecidableEq F] in
private theorem StreamEnvRel2.add_stepped {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {c k : Nat} (hk : k < c)
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {sVar : String} {b : UInt8} {rest : List UInt8} {rVal : SourceValue F}
    {tailAddr : Nat} {vTailOrig : SourceValue F}
    (hsZbs : !isZbsName sVar = true)
    (hb : localsOpt.find? (·.1 == zbsByteVar k) = some (zbsByteVar k, .field (b.toNat : F)))
    (hr : localsOpt.find? (·.1 == zbsRestVar k) = some (zbsRestVar k, rVal))
    (hbs : ByteStreamRel hOpt rest rVal)
    (hs : localsOrig.find? (·.1 == sVar) = some (sVar,
      .construct (qualified d.enumName) d.consCtor
        [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) tailAddr]))
    (hget : hOrig[tailAddr]? = some vTailOrig)
    (hdl : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest vTailOrig)
    (h : StreamEnvRel2 d enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel2 d enums closed c ((sVar, zbsByteVar k, zbsRestVar k) :: stepped) loadMap env
      hOpt hOrig localsOpt localsOrig where
  stepped_fresh sv bn rn hmem := by
    rcases List.mem_cons.mp hmem with heq | hrest
    · injection heq with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
      exact ⟨hsZbs, k, hk, rfl, rfl⟩
    · exact h.stepped_fresh sv bn rn hrest
  loadMap_fresh := h.loadMap_fresh
  regular := h.regular
  stepped_ok sv bn rn hst := by
    simp only [List.lookup] at hst
    cases hEq : (sv == sVar) with
    | true =>
      rw [hEq] at hst; injection hst with hp; injection hp with hbn hrn; subst hbn hrn
      have hsv : sv = sVar := beq_iff_eq.mp hEq
      subst hsv
      exact ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs, hs, hget, hdl⟩
    | false =>
      rw [hEq] at hst
      exact h.stepped_ok sv bn rn hst
  loadMap_ok := h.loadMap_ok

omit [DecidableEq F] in
private theorem StreamEnvRel2.extend_pat {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {c : Nat}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {bindsOpt bindsOrig : Environment F Nat} {bindsAbs : List (String × ByteListAbsTy)}
    {bound : List String}
    (hRelO : List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bindsOpt bindsOrig)
    (hRelA : List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d enums closed hOpt a.2 b.2) bindsOpt bindsAbs)
    (hZbs : ∀ b ∈ bindsOpt, !isZbsName b.1 = true)
    (hNames : bindsOpt.map Prod.fst = bound)
    (h : StreamEnvRel2 d enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel2 d enums closed c (dropBoundStepped bound stepped) (dropBoundLoadMap bound loadMap)
      (bindsAbs ++ env) hOpt hOrig (bindsOpt ++ localsOpt) (bindsOrig ++ localsOrig) := by
  have hOrigNames : bindsOrig.map Prod.fst = bound := by
    rw [← hNames]
    clear hRelA hZbs hNames h
    induction hRelO with
    | nil => rfl
    | cons h1 _ ih => simp [h1.1, ih]
  have hAbsNames : bindsAbs.map Prod.fst = bound := by
    rw [← hNames]
    clear hRelO hZbs hNames h
    induction hRelA with
    | nil => rfl
    | cons h1 _ ih => simp [h1.1, ih]
  have hNotZbsOpt : ∀ z, isZbsName z = true → ∀ b ∈ bindsOpt, b.1 ≠ z := by
    intro z hz b hb heq
    have hnb := hZbs b hb
    rw [heq, hz] at hnb; cases hnb
  have hSkipOrig : ∀ x, bound.contains x = false → ∀ b ∈ bindsOrig, b.1 ≠ x := by
    intro x hnc b hb heq
    have hmem : x ∈ bound := by
      rw [← hOrigNames]
      exact List.mem_map.mpr ⟨b, hb, heq⟩
    have hct : bound.contains x = true := List.contains_iff_mem.mpr hmem
    rw [hct] at hnc; cases hnc
  have hSkipAbs : ∀ x, bound.contains x = false → ∀ b ∈ bindsAbs, b.1 ≠ x := by
    intro x hnc b hb heq
    have hmem : x ∈ bound := by
      rw [← hAbsNames]
      exact List.mem_map.mpr ⟨b, hb, heq⟩
    have hct : bound.contains x = true := List.contains_iff_mem.mpr hmem
    rw [hct] at hnc; cases hnc
  refine
    { stepped_fresh := fun sv bn rn hm => h.stepped_fresh sv bn rn (List.mem_of_mem_filter hm)
      loadMap_fresh := fun q rn hm => h.loadMap_fresh q rn (List.mem_of_mem_filter hm)
      regular := ?_
      stepped_ok := ?_
      loadMap_ok := ?_ }
  · intro x t vOpt hxZbs hlm henv hopt
    have hgo : ∀ {bo bi : Environment F Nat} {ba : List (String × ByteListAbsTy)},
        List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bo bi →
        List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d enums closed hOpt a.2 b.2) bo ba →
        (bo.map Prod.fst).contains x = false →
        (bo ++ localsOpt).find? (·.1 == x) = localsOpt.find? (·.1 == x) ∧
        (bi ++ localsOrig).find? (·.1 == x) = localsOrig.find? (·.1 == x) ∧
        (ba ++ env).lookup x = env.lookup x := by
      intro bo bi ba h1 h2 hnc
      induction h1 generalizing ba with
      | nil => cases h2; exact ⟨rfl, rfl, rfl⟩
      | @cons a1 a2 _ _ hd _ ih =>
        cases h2 with | @cons _ a3 _ _ hd2 tl2 =>
        simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnc
        have hne1 : a1.1 ≠ x := Ne.symm hnc.1
        have hne2 : a2.1 ≠ x := by rw [← hd.1]; exact hne1
        have hne3 : x ≠ a3.1 := by rw [← hd2.1]; exact hnc.1
        obtain ⟨r1, r2, r3⟩ := ih tl2 hnc.2
        refine ⟨by simp [beq_eq_false_iff_ne.mpr hne1, r1],
                by simp [beq_eq_false_iff_ne.mpr hne2, r2],
                by simp [List.lookup, beq_eq_false_iff_ne.mpr hne3, r3]⟩
    have hhit : ∀ {bo bi : Environment F Nat} {ba : List (String × ByteListAbsTy)},
        List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bo bi →
        List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d enums closed hOpt a.2 b.2) bo ba →
        (bo.map Prod.fst).contains x = true →
        (ba ++ env).lookup x = some t →
        (bo ++ localsOpt).find? (·.1 == x) = some (x, vOpt) →
        ∃ vOrig, (bi ++ localsOrig).find? (·.1 == x) = some (x, vOrig) ∧
          StreamValRel d hOpt hOrig vOpt vOrig ∧ ValHasAbsTy2 d enums closed hOpt t vOpt := by
      intro bo bi ba h1 h2 hc ha ho
      induction h1 generalizing ba with
      | nil => simp at hc
      | @cons a1 a2 _ _ hd _ ih =>
        cases h2 with | @cons _ a3 _ _ hd2 tl2 =>
        rcases a1 with ⟨k1, v1⟩; rcases a2 with ⟨k2, v2⟩; rcases a3 with ⟨k3, t3⟩
        dsimp only at hd hd2
        rcases hd with ⟨rfl, hrv⟩; rcases hd2 with ⟨rfl, htv⟩
        by_cases hkx : k1 = x
        · subst hkx
          simp only [List.cons_append, List.find?, beq_self_eq_true, Option.some.injEq,
            Prod.mk.injEq, true_and] at ho
          simp only [List.cons_append, List.lookup, beq_self_eq_true, Option.some.injEq] at ha
          subst ho ha
          exact ⟨v2, by simp, hrv, htv⟩
        · have hne' : x ≠ k1 := Ne.symm hkx
          simp only [List.map_cons, List.contains_cons, beq_eq_false_iff_ne.mpr hne',
            Bool.false_or] at hc
          simp only [List.cons_append, List.find?, beq_eq_false_iff_ne.mpr hkx] at ho ⊢
          simp only [List.cons_append, List.lookup, beq_eq_false_iff_ne.mpr hne'] at ha
          exact ih tl2 hc ha ho
    cases hbx : bound.contains x with
    | true =>
      rw [← hNames] at hbx
      exact hhit hRelO hRelA hbx henv hopt
    | false =>
      have hbx' : (bindsOpt.map Prod.fst).contains x = false := by rw [hNames]; exact hbx
      obtain ⟨r1, r2, r3⟩ := hgo hRelO hRelA hbx'
      rw [r1] at hopt; rw [r3] at henv; rw [r2]
      rw [lookup_dropBoundLoadMap_se] at hlm
      simp only [hbx, Bool.not_false, ↓reduceIte] at hlm
      exact h.regular x t vOpt hxZbs hlm henv hopt
  · intro sv bn rn hst
    rw [lookup_dropBoundStepped_se] at hst
    cases hbc : bound.contains sv with
    | true => rw [hbc] at hst; simp at hst
    | false =>
      simp only [hbc, Bool.not_false, ↓reduceIte] at hst
      obtain ⟨_, k, _, rfl, rfl⟩ := h.stepped_fresh sv bn rn (lookup_mem_se hst)
      obtain ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs, hs, hget, hdl⟩ :=
        h.stepped_ok sv (zbsByteVar k) (zbsRestVar k) hst
      refine ⟨b, rest, rVal, tailAddr, vTailOrig, ?_, ?_, hbs, ?_, hget, hdl⟩
      · rw [find?_append_left_of_not_mem_se (hNotZbsOpt _ (isZbsName_zbsByteVar_se k))]; exact hb
      · rw [find?_append_left_of_not_mem_se (hNotZbsOpt _ (isZbsName_zbsRestVar_se k))]; exact hr
      · rw [find?_append_left_of_not_mem_se (hSkipOrig sv hbc)]; exact hs
  · intro q rn hlm
    rw [lookup_dropBoundLoadMap_se] at hlm
    cases hbc : bound.contains q with
    | true => rw [hbc] at hlm; simp at hlm
    | false =>
      simp only [hbc, Bool.not_false, ↓reduceIte] at hlm
      obtain ⟨_, k, _, rfl⟩ := h.loadMap_fresh q rn (lookup_mem_se hlm)
      obtain ⟨henv, rest, rVal, tailAddr, vTailOrig, hr, hbs, hq, hget, hdl⟩ :=
        h.loadMap_ok q (zbsRestVar k) hlm
      refine ⟨?_, rest, rVal, tailAddr, vTailOrig, ?_, hbs, ?_, hget, hdl⟩
      · rw [lookup_append_left_of_not_mem_se (hSkipAbs q hbc)]; exact henv
      · rw [find?_append_left_of_not_mem_se (hNotZbsOpt _ (isZbsName_zbsRestVar_se k))]; exact hr
      · rw [find?_append_left_of_not_mem_se (hSkipOrig q hbc)]; exact hq

omit [DecidableEq F] in
private theorem StreamEnvRel2.extend_cons {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {c k : Nat} (hk : k < c)
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {p0 p1 : Pat} {useLM : Bool}
    {b : UInt8} {rest : List UInt8} {rVal : SourceValue F}
    {tailAddr : Nat} {vTailOrig : SourceValue F}
    (h0 : isSimpleByteListPat p0 = true) (h1 : isSimpleByteListPat p1 = true)
    (hNe01 : simpleByteListPatsNe_se p0 p1)
    (hrOpt : localsOpt.find? (·.1 == zbsRestVar k) = some (zbsRestVar k, rVal))
    (hbs : ByteStreamRel hOpt rest rVal)
    (hgetOrig : hOrig[tailAddr]? = some vTailOrig)
    (hdl : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest vTailOrig)
    (h : StreamEnvRel2 d enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    let bound := p0.bindingNames ++ p1.bindingNames
    let stepped1 := dropBoundStepped bound stepped
    let loadMap0 := dropBoundLoadMap bound loadMap
    let loadMap1 := match p1 with
      | .bind q1 => if useLM then (q1, zbsRestVar k) :: loadMap0 else loadMap0
      | _ => loadMap0
    StreamEnvRel2 d enums closed c stepped1 loadMap1
      (consAbsEnvPrefix_se d p0 p1 ++ env)
      (consOptHeap_se p1 useLM hOpt rVal) hOrig
      (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt)
      (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++
        localsOrig) := by
  dsimp only
  have hExtOpt : Heap.Extends hOpt (consOptHeap_se p1 useLM hOpt rVal) := by
    cases p1 <;> cases useLM <;> first | exact Heap.Extends.refl _ | exact Heap.Extends.snoc _ _
  have hM := h.mono hExtOpt (Heap.Extends.refl _)
  have hbs1 : ByteStreamRel (consOptHeap_se p1 useLM hOpt rVal) rest rVal := hbs.mono hExtOpt
  have hNotZbsP1 : ∀ q1, p1 = .bind q1 → !isZbsName q1 = true := by
    intro q1 heq; subst heq; simpa [isSimpleByteListPat] using h1
  have hFindZbs : ∀ z, isZbsName z = true →
      (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt).find? (·.1 == z) =
      localsOpt.find? (·.1 == z) := by
    intro z hz
    cases p0 with
    | wildcard =>
      cases p1 with
      | wildcard => cases useLM <;> rfl
      | bind q1 =>
        cases useLM with
        | true => rfl
        | false =>
          have hne1 : q1 ≠ z := fun he => by simp only [isSimpleByteListPat] at h1; rw [he, hz] at h1; cases h1
          simp [consOptLocals_se, beq_eq_false_iff_ne.mpr hne1]
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | bind q0 =>
      have hne0 : q0 ≠ z := fun he => by simp only [isSimpleByteListPat] at h0; rw [he, hz] at h0; cases h0
      cases p1 with
      | wildcard =>
        cases useLM <;> simp [consOptLocals_se, beq_eq_false_iff_ne.mpr hne0]
      | bind q1 =>
        have hne1 : q1 ≠ z := fun he => by simp only [isSimpleByteListPat] at h1; rw [he, hz] at h1; cases h1
        cases useLM with
        | true => simp [consOptLocals_se, beq_eq_false_iff_ne.mpr hne0]
        | false => simp [consOptLocals_se, List.find?, beq_eq_false_iff_ne.mpr hne1, beq_eq_false_iff_ne.mpr hne0]
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
  have hSkipOrig : ∀ x, (p0.bindingNames ++ p1.bindingNames).contains x = false →
      (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++ localsOrig).find? (·.1 == x) =
      localsOrig.find? (·.1 == x) := by
    intro x hnc
    apply find?_append_left_of_not_mem_se
    intro pair hmem heq
    have hm : x ∈ p0.bindingNames ++ p1.bindingNames := by
      rw [← consArmBinds_names_se p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) h0 h1]
      exact List.mem_map.mpr ⟨pair, hmem, heq⟩
    have hc : (p0.bindingNames ++ p1.bindingNames).contains x = true := List.contains_iff_mem.mpr hm
    rw [hc] at hnc; cases hnc
  have hSkipEnv : ∀ x, (p0.bindingNames ++ p1.bindingNames).contains x = false →
      (consAbsEnvPrefix_se d p0 p1 ++ env).lookup x = env.lookup x := by
    intro x hnc
    apply lookup_append_left_of_not_mem_se
    intro pair hmem heq
    have hm : x ∈ p0.bindingNames ++ p1.bindingNames := by
      cases p0 with
      | wildcard =>
        cases p1 with
        | wildcard => simp [consAbsEnvPrefix_se] at hmem
        | bind q1 =>
          simp [consAbsEnvPrefix_se, Aiur.Generic.Pattern.bindingNames] at hmem ⊢
          subst hmem; exact heq.symm
        | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
        | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
      | bind q0 =>
        cases p1 with
        | wildcard =>
          simp [consAbsEnvPrefix_se, Aiur.Generic.Pattern.bindingNames] at hmem ⊢
          subst hmem; exact heq.symm
        | bind q1 =>
          simp [consAbsEnvPrefix_se, Aiur.Generic.Pattern.bindingNames] at hmem ⊢
          rcases hmem with rfl | rfl
          · exact Or.inl heq.symm
          · exact Or.inr heq.symm
        | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
        | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
    have hc : (p0.bindingNames ++ p1.bindingNames).contains x = true := List.contains_iff_mem.mpr hm
    rw [hc] at hnc; cases hnc
  refine
    { stepped_fresh := fun sv bn rn hm => hM.stepped_fresh sv bn rn (List.mem_of_mem_filter hm)
      loadMap_fresh := ?_
      regular := ?_
      stepped_ok := ?_
      loadMap_ok := ?_ }
  · intro q rn hm
    cases p1 with
    | bind q1 =>
      cases useLM with
      | true =>
        simp only [↓reduceIte, List.mem_cons] at hm
        rcases hm with heq | hrest
        · injection heq with hq hr; subst hq hr
          exact ⟨hNotZbsP1 q rfl, k, hk, rfl⟩
        · exact hM.loadMap_fresh q rn (List.mem_of_mem_filter hrest)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hm
        exact hM.loadMap_fresh q rn (List.mem_of_mem_filter hm)
    | wildcard => exact hM.loadMap_fresh q rn (List.mem_of_mem_filter hm)
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
  · intro x t vOpt hxZbs hlm henv hopt
    cases p0 with
    | wildcard =>
      cases p1 with
      | wildcard =>
        dsimp only [consOptLocals_se] at hopt
        dsimp only [consAbsEnvPrefix_se] at henv
        dsimp only [consOptHeap_se] at hM ⊢
        simp only [Aiur.Generic.Pattern.bindingNames, List.append_nil] at hlm
        rw [lookup_dropBoundLoadMap_se] at hlm
        simp only [List.contains_nil, Bool.not_false, ↓reduceIte] at hlm
        simp only [List.nil_append] at henv
        simpa [consArmBinds] using hM.regular x t vOpt hxZbs hlm henv hopt
      | bind q1 =>
        cases useLM with
        | true =>
          dsimp only [consOptLocals_se] at hopt
          dsimp only [consOptHeap_se] at hM ⊢
          simp only [↓reduceIte, List.lookup] at hlm
          cases hxq1 : (x == q1) with
          | true => rw [hxq1] at hlm; simp at hlm
          | false =>
            rw [hxq1] at hlm; dsimp only at hlm
            have hne1 : x ≠ q1 := beq_eq_false_iff_ne.mp hxq1
            rw [lookup_dropBoundLoadMap_se] at hlm
            have hnc : ((@Aiur.Generic.Pattern.wildcard Nat).bindingNames ++ (@Aiur.Generic.Pattern.bind Nat q1).bindingNames).contains x = false := by
              simp [Aiur.Generic.Pattern.bindingNames, hne1]
            simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
            rw [hSkipEnv x hnc] at henv
            rw [hSkipOrig x hnc]
            exact hM.regular x t vOpt hxZbs hlm henv hopt
        | false =>
          dsimp only [consOptLocals_se] at hopt
          dsimp only [consOptHeap_se] at hM hbs1 ⊢
          by_cases hxq1 : x = q1
          · subst hxq1
            dsimp only [consAbsEnvPrefix_se] at henv
            simp only [List.nil_append, List.cons_append, List.lookup, beq_self_eq_true,
              Option.some.injEq] at henv
            subst henv
            simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
              true_and] at hopt
            subst hopt
            refine ⟨.ptr (.enum (qualified d.enumName)) tailAddr, ?_, ?_, ?_⟩
            · simp [consArmBinds]
            · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
              have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type_se hbs
              have hTyO : vTailOrig.type = .enum (qualified d.enumName) := dataByteListRel_type_se hdl
              refine StreamValRel.ptr (by simp [coreTyNoByteStream, qualified_ne_byteStreamEnum_se]) ?_
                hAtOpt hgetOrig rfl hTyO (.byteList hbs1 hdl)
              simp [rewriteCoreTy, hTyR]
            · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
              have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type_se hbs
              exact ValHasAbsTy2.ptr (by rw [hTyR]; intro h; cases h) hAtOpt rfl (.byteList hbs1)
          · have hne1' : q1 ≠ x := Ne.symm hxq1
            have hnc : ((@Aiur.Generic.Pattern.wildcard Nat).bindingNames ++ (@Aiur.Generic.Pattern.bind Nat q1).bindingNames).contains x = false := by
              simp [Aiur.Generic.Pattern.bindingNames, hxq1]
            simp only [List.find?, beq_eq_false_iff_ne.mpr hne1'] at hopt
            rw [hSkipEnv x hnc] at henv
            rw [hSkipOrig x hnc]
            simp only [Bool.false_eq_true, ↓reduceIte] at hlm
            rw [lookup_dropBoundLoadMap_se] at hlm
            simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
            exact hM.regular x t vOpt hxZbs hlm henv hopt
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | bind q0 =>
      cases p1 with
      | wildcard =>
        dsimp only [consOptLocals_se] at hopt
        dsimp only [consOptHeap_se] at hM ⊢
        by_cases hxq0 : x = q0
        · subst hxq0
          dsimp only [consAbsEnvPrefix_se] at henv
          simp only [List.append_nil, List.cons_append, List.lookup, beq_self_eq_true,
            Option.some.injEq] at henv
          subst henv
          simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
            true_and] at hopt
          subst hopt
          exact ⟨.field (b.toNat : F), by simp [consArmBinds], .field _, .noD rfl (.field _)⟩
        · have hne0' : q0 ≠ x := Ne.symm hxq0
          have hnc : ((@Aiur.Generic.Pattern.bind Nat q0).bindingNames ++ (@Aiur.Generic.Pattern.wildcard Nat).bindingNames).contains x = false := by
            simp [Aiur.Generic.Pattern.bindingNames, hxq0]
          simp only [List.find?, beq_eq_false_iff_ne.mpr hne0'] at hopt
          rw [hSkipEnv x hnc] at henv
          rw [hSkipOrig x hnc]
          rw [lookup_dropBoundLoadMap_se] at hlm
          simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
          exact hM.regular x t vOpt hxZbs hlm henv hopt
      | bind q1 =>
        dsimp only [simpleByteListPatsNe_se] at hNe01
        by_cases hxq0 : x = q0
        · subst hxq0
          dsimp only [consAbsEnvPrefix_se] at henv
          simp only [List.cons_append, List.lookup, beq_self_eq_true, Option.some.injEq] at henv
          subst henv
          have hne10 : q1 ≠ x := Ne.symm hNe01
          cases useLM with
          | true =>
            dsimp only [consOptLocals_se] at hopt
            simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
              true_and] at hopt
            subst hopt
            exact ⟨.field (b.toNat : F), by simp [consArmBinds], .field _, .noD rfl (.field _)⟩
          | false =>
            dsimp only [consOptLocals_se] at hopt
            simp only [List.find?, beq_eq_false_iff_ne.mpr hne10, beq_self_eq_true,
              Option.some.injEq, Prod.mk.injEq, true_and] at hopt
            subst hopt
            exact ⟨.field (b.toNat : F), by simp [consArmBinds], .field _, .noD rfl (.field _)⟩
        · by_cases hxq1 : x = q1
          · subst hxq1
            cases useLM with
            | true =>
              simp only [↓reduceIte, List.lookup, beq_self_eq_true] at hlm
              cases hlm
            | false =>
              dsimp only [consOptLocals_se] at hopt
              dsimp only [consAbsEnvPrefix_se] at henv
              dsimp only [consOptHeap_se] at hbs1 ⊢
              have hne01' : q0 ≠ x := hNe01
              simp only [List.cons_append, List.nil_append, List.lookup,
                beq_eq_false_iff_ne.mpr hxq0, beq_self_eq_true, Option.some.injEq] at henv
              subst henv
              simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                true_and] at hopt
              subst hopt
              refine ⟨.ptr (.enum (qualified d.enumName)) tailAddr, ?_, ?_, ?_⟩
              · simp [consArmBinds, List.find?, beq_eq_false_iff_ne.mpr hne01']
              · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
                have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type_se hbs
                have hTyO : vTailOrig.type = .enum (qualified d.enumName) := dataByteListRel_type_se hdl
                refine StreamValRel.ptr (by simp [coreTyNoByteStream, qualified_ne_byteStreamEnum_se]) ?_
                  hAtOpt hgetOrig rfl hTyO (.byteList hbs1 hdl)
                simp [rewriteCoreTy, hTyR]
              · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
                have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type_se hbs
                exact ValHasAbsTy2.ptr (by rw [hTyR]; intro h; cases h) hAtOpt rfl (.byteList hbs1)
          · have hne0' : q0 ≠ x := Ne.symm hxq0
            have hne1' : q1 ≠ x := Ne.symm hxq1
            have hnc : ((@Aiur.Generic.Pattern.bind Nat q0).bindingNames ++ (@Aiur.Generic.Pattern.bind Nat q1).bindingNames).contains x = false := by
              simp [Aiur.Generic.Pattern.bindingNames, hxq0, hxq1]
            rw [hSkipEnv x hnc] at henv
            rw [hSkipOrig x hnc]
            cases useLM with
            | true =>
              dsimp only [consOptLocals_se] at hopt
              dsimp only [consOptHeap_se] at hM ⊢
              simp only [List.find?, beq_eq_false_iff_ne.mpr hne0'] at hopt
              simp only [↓reduceIte, List.lookup, beq_eq_false_iff_ne.mpr hxq1] at hlm
              rw [lookup_dropBoundLoadMap_se] at hlm
              simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
              exact hM.regular x t vOpt hxZbs hlm henv hopt
            | false =>
              dsimp only [consOptLocals_se] at hopt
              dsimp only [consOptHeap_se] at hM ⊢
              simp only [List.find?, beq_eq_false_iff_ne.mpr hne1',
                beq_eq_false_iff_ne.mpr hne0'] at hopt
              simp only [Bool.false_eq_true, ↓reduceIte] at hlm
              rw [lookup_dropBoundLoadMap_se] at hlm
              simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
              exact hM.regular x t vOpt hxZbs hlm henv hopt
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
  · intro sv bn rn hst
    rw [lookup_dropBoundStepped_se] at hst
    cases hbc : (p0.bindingNames ++ p1.bindingNames).contains sv with
    | true => rw [hbc] at hst; simp at hst
    | false =>
      simp only [hbc, Bool.not_false, ↓reduceIte] at hst
      obtain ⟨_, k', _, rfl, rfl⟩ := hM.stepped_fresh sv bn rn (lookup_mem_se hst)
      obtain ⟨b', rest', rVal', tailAddr', vTailOrig', hb', hr', hbs', hs', hget', hdl'⟩ :=
        hM.stepped_ok sv (zbsByteVar k') (zbsRestVar k') hst
      refine ⟨b', rest', rVal', tailAddr', vTailOrig', ?_, ?_, hbs', ?_, hget', hdl'⟩
      · rw [hFindZbs _ (isZbsName_zbsByteVar_se k')]; exact hb'
      · rw [hFindZbs _ (isZbsName_zbsRestVar_se k')]; exact hr'
      · rw [hSkipOrig sv hbc]; exact hs'
  · intro q rn hlm
    have hOld : ∀ hlm0 : (dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap).lookup q = some rn,
        (consAbsEnvPrefix_se d p0 p1 ++ env).lookup q = some (.ptr (.enum d.enumName)) ∧
        ∃ rest' rVal' tailAddr' vTailOrig',
          (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt).find? (·.1 == rn) =
            some (rn, rVal') ∧
          ByteStreamRel (consOptHeap_se p1 useLM hOpt rVal) rest' rVal' ∧
          (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++ localsOrig).find? (·.1 == q) =
            some (q, .ptr (.enum (qualified d.enumName)) tailAddr') ∧
          hOrig[tailAddr']? = some vTailOrig' ∧
          DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest' vTailOrig' := by
      intro hlm0
      rw [lookup_dropBoundLoadMap_se] at hlm0
      cases hbc : (p0.bindingNames ++ p1.bindingNames).contains q with
      | true => rw [hbc] at hlm0; simp at hlm0
      | false =>
        simp only [hbc, Bool.not_false, ↓reduceIte] at hlm0
        obtain ⟨_, k', _, rfl⟩ := hM.loadMap_fresh q rn (lookup_mem_se hlm0)
        obtain ⟨henv', rest', rVal', tailAddr', vTailOrig', hr', hbs', hq', hget', hdl'⟩ :=
          hM.loadMap_ok q (zbsRestVar k') hlm0
        refine ⟨by rw [hSkipEnv q hbc]; exact henv', rest', rVal', tailAddr', vTailOrig',
          by rw [hFindZbs _ (isZbsName_zbsRestVar_se k')]; exact hr', hbs',
          by rw [hSkipOrig q hbc]; exact hq', hget', hdl'⟩
    cases p1 with
    | wildcard => exact hOld hlm
    | bind q1 =>
      cases useLM with
      | false => exact hOld hlm
      | true =>
        simp only [↓reduceIte, List.lookup] at hlm
        cases hqq1 : (q == q1) with
        | true =>
          rw [hqq1] at hlm; injection hlm with hrEq; subst hrEq
          have hqEq : q = q1 := beq_iff_eq.mp hqq1
          subst hqEq
          refine ⟨?_, rest, rVal, tailAddr, vTailOrig,
            by rw [hFindZbs _ (isZbsName_zbsRestVar_se k)]; exact hrOpt, hbs1, ?_, hgetOrig, hdl⟩
          · cases p0 with
            | wildcard => simp [consAbsEnvPrefix_se]
            | bind q0 =>
              dsimp only [simpleByteListPatsNe_se] at hNe01
              simp [consAbsEnvPrefix_se, List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm hNe01)]
            | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
            | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
          · cases p0 with
            | wildcard => simp [consArmBinds]
            | bind q0 =>
              dsimp only [simpleByteListPatsNe_se] at hNe01
              simp [consArmBinds, List.find?, beq_eq_false_iff_ne.mpr hNe01]
            | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
            | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
        | false =>
          rw [hqq1] at hlm; exact hOld hlm
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1

omit [DecidableEq F] in
private theorem streamEnvRel2_init_params {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String}
    {hOpt hOrig : Heap F} :
    ∀ {params : List (String × Lower.Ty)} {argsOpt argsOrig : List (SourceValue F)},
      (params.map Prod.fst).Nodup →
      List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig →
      List.Forall₂ (ValHasAbsTy2 d enums closed hOpt) (absTyOfLowerList enums (params.map Prod.snd)) argsOpt →
      StreamEnvRel2 d enums closed 0 [] []
        (params.map fun (nm, ty) => (nm, absTyOfLower enums ty))
        hOpt hOrig
        ((params.map Prod.fst).zip argsOpt)
        ((params.map Prod.fst).zip argsOrig) := by
  intro params argsOpt argsOrig hnd hRel hTy
  clear hnd
  refine
    { stepped_fresh := fun _ _ _ h => by cases h
      loadMap_fresh := fun _ _ h => by cases h
      regular := ?_
      stepped_ok := fun _ _ _ h => by simp [List.lookup] at h
      loadMap_ok := fun _ _ h => by simp [List.lookup] at h }
  intro x t vOpt _ _ henv hopt
  induction params generalizing argsOpt argsOrig with
  | nil => simp at henv
  | cons p rest ih =>
    rcases p with ⟨nm, pty⟩
    cases hTy with | cons ht1 htRest =>
    cases hRel with | cons hr1 hrRest =>
    simp only [List.map_cons, List.zip_cons_cons, List.find?] at hopt ⊢
    simp only [List.map_cons, List.lookup] at henv
    by_cases hEq : nm = x
    · subst hEq
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at hopt henv
      subst hopt henv
      exact ⟨_, by simp, hr1, ht1⟩
    · have hne1 : (nm == x) = false := beq_eq_false_iff_ne.mpr hEq
      have hne2 : (x == nm) = false := beq_eq_false_iff_ne.mpr (Ne.symm hEq)
      rw [hne1] at hopt ⊢
      rw [hne2] at henv
      exact ih hrRest htRest henv hopt


end DepthPreservingBackward

end IxCC.AiurBackend.StreamElimBridge
