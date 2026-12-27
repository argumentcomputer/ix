import IxCCAiur.StreamElimStageBFwdPrep
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamElimStageBBridge

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open IxCC.AiurBackend
open IxCC.AiurBackend.StreamElimBridge
open IxCC.AiurBackend.StreamElimStageB
open IxCC.AiurBackend.CompressionIntrinsics
open IxCC.AiurBackend.WitnessIO
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedBackward
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64)
open IxCC.AiurBackend.BigNatLower (BigNatPlan)
open IxCC.AiurBackend.BigNatWholeProof
open IxCC.AiurBackend.CodecBytesBoundSound
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (rewriteCoreTy coreTyNoByteStream rewriteCoreTy_inj StreamValRel ConstantSafeForByteList)
open IxCC.AiurBackend.SourceForward (HeapValRel EnvRel)
open IxCC.AiurBackend.Lower
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.Backward
open IxCC.Fir
open IxCC.Fir.Shape
open Aiur
open Aiur.Generic
open Aiur.Generic.SourceSemantics
open Blake3Spec


open private absTyOfLower_named_of_any_ab qualifyName_eq_qualified_of_noColon_ab safeStageBEnumName_parts_ab from IxCCAiur.StreamElimStageBSub
open private qualifyExprF_stageBWrapBool qualifyExprF_letValue_ab qualifyExprF_letE_ab qualifyExprF_callE_ab qualifyExprF_construct_ab qualifyExprF_vE_ab evalExprN_var_eq_ab evalExprN_let_bind_mk_ab evalExprN_let_inv_ab evalExprN_construct_inv_ab evalExprN_construct_mk_ab streamValRel_byteList_inv_ab streamValRel_field_inv_ab valHasAbsTy2_field_ab evalExprN_stageBWrapBool_fwd from IxCCAiur.StreamElimStageBFwdPrep

/-! ### 4.5 Forward Stage B Wrappers, `bound_call_stageB_spec`, & `streamWorldBridgeN_of_virtualOrigWorldAB` -/

section StageBForwardBridge

variable {F : Type} [Field F] [DecidableEq F]


private theorem skip_bytes_n_shape_ab {wS : World F}
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS) :
    ∀ (dSub : Nat) {x : F} {bs : List UInt8} {sPtr rS : SourceValue F} {hS hS' : Heap F},
      ByteStreamRel hS bs sPtr →
      EvalFnN wS dSub "IxCodec::skip_bytes_n" [.field x, sPtr] hS rS hS' →
      hS' = hS ∧ ∃ (okF : F) (bsRes : List UInt8) (sRes : SourceValue F),
        ByteStreamRel hS bsRes sRes ∧ rS = .tuple [.field okF, sRes] := by
  intro dSub
  induction dSub using Nat.strongRecOn with
  | ind dSub ih =>
    intro x bs sPtr rS hS hS' hs ev
    have hfn : WorldHasFn wS "IxCodec::skip_bytes_n" ["n", "s"]
        (elabNatExpr (CodecPrimSpec.codecSkipBytesNBody (fun nm => "IxCodec::" ++ nm) .field)) :=
      hCodecS.hasFn _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    have hplain : isPlainExpr (elabNatExpr (F := F)
        (CodecPrimSpec.codecSkipBytesNBody (fun nm => "IxCodec::" ++ nm) .field)) = true := by
      rw [elabNatExpr, isPlainExpr_map]; rfl
    obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn hplain ev
    simp only [CodecPrimSpec.codecSkipBytesNBody, matchE, vE, litE, subE, callE, elabNatExpr,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
    obtain ⟨vn, _, bs_b, armBody_b, evN, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv body
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN
    have popKShape : ∀ (k : Nat) (bVars : List String) (loc : Environment F Nat)
        {bs0 : List UInt8} {s0 r0 : SourceValue F} {h1 : Heap F}
        (failE contE : Aiur.Generic.Expr Nat),
        bVars.length = k →
        loc.find? (·.1 == "s") = some ("s", sPtr) →
        ByteStreamRel hS bs0 s0 →
        (∀ l1, l1.find? (·.1 == "s") = some ("s", sPtr) →
          EvalExprN wS dSub [] l1 (elabNatExpr failE) hS r0 h1 →
          h1 = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ r0 = .tuple [.field okF, sRes]) →
        (∀ l1 bs1 s1, l1.find? (·.1 == "s") = some ("s", sPtr) →
          l1.find? (·.1 == "rest") = some ("rest", s1) → ByteStreamRel hS bs1 s1 →
          EvalExprN wS dSub [] l1 (elabNatExpr contE) hS r0 h1 →
          h1 = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ r0 = .tuple [.field okF, sRes]) →
        ∀ curVar, loc.find? (·.1 == curVar) = some (curVar, s0) →
        curVar ≠ "s" ∨ s0 = sPtr →
        ("s" ∉ bVars ∧ "s" ≠ "rest" ∧ ∀ b ∈ bVars.dropLast, "s" ≠ b ++ "_r") →
        ("rest" ∉ bVars ∧ ∀ b ∈ bVars.dropLast, "rest" ≠ b ++ "_r") →
        EvalExprN wS dSub [] loc
          (elabNatExpr (CodecPrimSpec.popBytesE .field failE bVars (vE curVar) "rest" contE)) hS r0 h1 →
        h1 = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ r0 = .tuple [.field okF, sRes] := by
      intro k bVars
      induction bVars generalizing k with
      | nil =>
        intro loc bs0 s0 r0 h1 failE contE _ hSlk hBS0 _ hCont curVar hCur _ hSFr _ evP
        simp only [CodecPrimSpec.popBytesE, letE, vE, elabNatExpr, Aiur.Generic.Expr.map,
          Aiur.Generic.Pattern.map] at evP
        obtain ⟨vr, _, evV, evC⟩ := Backward.evalExprN_let_bind_inv evP
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evV
        exact hCont (("rest", s0) :: loc) bs0 s0
          (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hSFr.2.1), hSlk]) (by simp) hBS0 evC
      | cons b rest ihB =>
        intro loc bs0 s0 r0 h1 failE contE _ hSlk hBS0 hFail hCont curVar hCur _ hSFr hRFr evP
        cases rest with
        | nil =>
          simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
            Aiur.Generic.Expr.map, List.map] at evP
          obtain ⟨vL, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evP
          cases evL with
          | load evC hget =>
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
            cases hBS0 with
            | nil hgetN =>
              simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
              rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
              · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                  matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                  Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                subst hmN; rw [List.nil_append] at evArmP
                exact hFail loc hSlk evArmP
              · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                  matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                  Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoN
            | cons hgetC _ htl =>
              simp [loadValue, hgetC, bind, Except.bind, pure, Except.pure] at hget; subst hget
              rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, _⟩ | ⟨_, hselC⟩
              · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                  matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                  Blake3Spec.byteStreamEnum, pure, Except.pure] at hmN
              · rcases Blake3Spec.selectArm_cons_inv hselC with ⟨hmC, rfl⟩ | ⟨hnoC, _⟩
                · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                    matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                    Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmC
                  subst hmC
                  have hneBS : "s" ≠ b := fun h => hSFr.1 (h ▸ List.mem_cons_self)
                  have hneBR : "rest" ≠ b := fun h => hRFr.1 (h ▸ List.mem_cons_self)
                  exact hCont _ _ _
                    (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBS), hSlk])
                    (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBR)]) htl evArmP
                · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                    matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                    Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
        | cons b2 rest2 =>
          simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
            Aiur.Generic.Expr.map, List.map] at evP
          obtain ⟨vL, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evP
          cases evL with
          | load evC hget =>
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
            cases hBS0 with
            | nil hgetN =>
              simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
              rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
              · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                  matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                  Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                subst hmN; rw [List.nil_append] at evArmP
                exact hFail loc hSlk evArmP
              · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                  matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                  Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoN
            | cons hgetC _ htl =>
              simp [loadValue, hgetC, bind, Except.bind, pure, Except.pure] at hget; subst hget
              rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, _⟩ | ⟨_, hselC⟩
              · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                  matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                  Blake3Spec.byteStreamEnum, pure, Except.pure] at hmN
              · rcases Blake3Spec.selectArm_cons_inv hselC with ⟨hmC, rfl⟩ | ⟨hnoC, _⟩
                · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                    matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                    Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmC
                  subst hmC
                  have hneBS : "s" ≠ b := fun h => hSFr.1 (h ▸ List.mem_cons_self)
                  have hneBRS : "s" ≠ b ++ "_r" := hSFr.2.2 b (by simp [List.dropLast])
                  have hneBB : b ≠ b ++ "_r" := by
                    intro h; have := congrArg String.length h; simp at this
                  refine ihB (b2 :: rest2).length _ failE contE rfl
                    (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBS),
                              beq_eq_false_iff_ne.mpr (Ne.symm hneBRS), hSlk])
                    htl hFail hCont (b ++ "_r")
                    (by simp [beq_eq_false_iff_ne.mpr hneBB])
                    (Or.inl (Ne.symm hneBRS))
                    ⟨fun h => hSFr.1 (List.mem_cons_of_mem _ h), hSFr.2.1,
                      fun x hx => hSFr.2.2 x (by simp [List.dropLast, hx])⟩
                    ⟨fun h => hRFr.1 (List.mem_cons_of_mem _ h),
                      fun x hx => hRFr.2 x (by simp [List.dropLast, hx])⟩
                    evArmP
                · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                    matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                    Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
    have hFail2 : ∀ (l1 : Environment F Nat) (h1 : Heap F),
        l1.find? (·.1 == "s") = some ("s", sPtr) →
        EvalExprN wS dSub [] l1 (elabNatExpr (.tuple [litE 0, vE "s"])) hS rS h1 →
        h1 = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ rS = .tuple [.field okF, sRes] := by
      intro l1 h1 hlk evF
      simp only [litE, vE, elabNatExpr, Aiur.Generic.Expr.map, List.map] at evF
      cases evF with
      | tuple ha =>
        rcases ha with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩
        cases hnil
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hlk e1
        exact ⟨rfl, 0, bs, sPtr, hs, by simp⟩
    have hOk2 : ∀ (l1 : Environment F Nat) (bs1 : List UInt8) (s1 : SourceValue F) (h1 : Heap F),
        l1.find? (·.1 == "s") = some ("s", sPtr) →
        l1.find? (·.1 == "rest") = some ("rest", s1) → ByteStreamRel hS bs1 s1 →
        EvalExprN wS dSub [] l1 (elabNatExpr (.tuple [litE 1, vE "rest"])) hS rS h1 →
        h1 = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ rS = .tuple [.field okF, sRes] := by
      intro l1 bs1 s1 h1 _ hlk hBS1 evO
      simp only [litE, vE, elabNatExpr, Aiur.Generic.Expr.map, List.map] at evO
      cases evO with
      | tuple ha =>
        rcases ha with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩
        cases hnil
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hlk e1
        exact ⟨rfl, 1, bs1, s1, hBS1, by simp⟩
    have matchLitStep : ∀ {v : SourceValue F} {c : F} {armE : Aiur.Generic.Expr F} {rest}
        {bsX armX},
        SourceSemantics.selectArm wS [] hS v ((.literal c, armE) :: rest) =
          .ok (some (bsX, armX)) →
        (bsX = [] ∧ armX = armE) ∨
        SourceSemantics.selectArm wS [] hS v rest = .ok (some (bsX, armX)) := by
      intro v c armE rest bsX armX h
      rcases Blake3Spec.selectArm_cons_inv h with ⟨hm, rfl⟩ | ⟨_, hr⟩
      · cases v with
        | field y =>
          simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm
          split at hm
          · simp only [Except.ok.injEq, Option.some.injEq] at hm; exact Or.inl ⟨hm.symm, rfl⟩
          · cases hm
        | ptr _ _ | tuple _ | construct _ _ _ =>
          simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm
      · exact Or.inr hr
    rcases matchLitStep hsel with ⟨rfl, rfl⟩ | hsel1
    · rw [List.nil_append] at evArm
      cases evArm with
      | tuple ha =>
        rcases ha with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩
        cases hnil
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
        exact ⟨rfl, 1, bs, sPtr, hs, by simp⟩
    rcases matchLitStep hsel1 with ⟨rfl, rfl⟩ | hsel2
    · exact popKShape 1 ["b0"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases matchLitStep hsel2 with ⟨rfl, rfl⟩ | hsel3
    · exact popKShape 2 ["b0", "b1"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases matchLitStep hsel3 with ⟨rfl, rfl⟩ | hsel4
    · exact popKShape 3 ["b0", "b1", "b2"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases matchLitStep hsel4 with ⟨rfl, rfl⟩ | hsel5
    · exact popKShape 4 ["b0", "b1", "b2", "b3"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases matchLitStep hsel5 with ⟨rfl, rfl⟩ | hsel6
    · exact popKShape 5 ["b0", "b1", "b2", "b3", "b4"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases matchLitStep hsel6 with ⟨rfl, rfl⟩ | hsel7
    · exact popKShape 6 ["b0", "b1", "b2", "b3", "b4", "b5"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases matchLitStep hsel7 with ⟨rfl, rfl⟩ | hselW
    · exact popKShape 7 ["b0", "b1", "b2", "b3", "b4", "b5", "b6"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases Blake3Spec.selectArm_cons_inv hselW with ⟨hmW, rfl⟩ | ⟨_, hnil⟩
    · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
        Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
      rw [List.nil_append] at evArm
      -- Recursive 8-byte step
      have hPop8 : ∀ (l : Environment F Nat),
          l.find? (·.1 == "s") = some ("s", sPtr) →
          l.find? (·.1 == "n") = some ("n", .field x) →
          EvalExprN wS dSub [] l
            (elabNatExpr (CodecPrimSpec.popBytesE .field (.tuple [litE 0, vE "s"])
              ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (vE "s") "r8"
              (.letValue (.tuple [.bind "ok", .bind "rest"])
                (callE ("IxCodec::" ++ "skip_bytes_n") [subE (vE "n") (litE 8), vE "r8"])
                (matchE (vE "ok") [(.literal 1, .tuple [litE 1, vE "rest"]),
                                   (.wildcard, .tuple [litE 0, vE "s"])]))))
            hS rS hS' →
          hS' = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ rS = .tuple [.field okF, sRes] := by
        intro l hSl hNl evP
        have hPopR8 : ∀ (bVars : List String) (loc : Environment F Nat)
            {bs0 : List UInt8} {s0 : SourceValue F} (curVar : String),
            bVars ≠ [] →
            loc.find? (·.1 == "s") = some ("s", sPtr) →
            loc.find? (·.1 == "n") = some ("n", .field x) →
            loc.find? (·.1 == curVar) = some (curVar, s0) →
            ByteStreamRel hS bs0 s0 →
            ("s" ∉ bVars ∧ "s" ≠ "r8" ∧ ∀ b ∈ bVars.dropLast, "s" ≠ b ++ "_r") →
            ("n" ∉ bVars ∧ "n" ≠ "r8" ∧ ∀ b ∈ bVars.dropLast, "n" ≠ b ++ "_r") →
            ("r8" ∉ bVars ∧ ∀ b ∈ bVars.dropLast, "r8" ≠ b ++ "_r") →
            EvalExprN wS dSub [] loc
              (elabNatExpr (CodecPrimSpec.popBytesE .field (.tuple [litE 0, vE "s"]) bVars (vE curVar) "r8"
                (.letValue (.tuple [.bind "ok", .bind "rest"])
                  (callE ("IxCodec::" ++ "skip_bytes_n") [subE (vE "n") (litE 8), vE "r8"])
                  (matchE (vE "ok") [(.literal 1, .tuple [litE 1, vE "rest"]),
                                     (.wildcard, .tuple [litE 0, vE "s"])]))))
              hS rS hS' →
            hS' = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ rS = .tuple [.field okF, sRes] := by
          intro bVars
          induction bVars with
          | nil => intro _ _ _ _ hne; exact False.elim (hne rfl)
          | cons b rest ihR =>
            intro loc bs0 s0 curVar _ hSl0 hNl0 hCur hBS0 hSF hNF hRF evQ
            cases rest with
            | nil =>
              simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
                Aiur.Generic.Expr.map, List.map] at evQ
              obtain ⟨vL, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evQ
              cases evL with
              | load evC hget =>
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
                cases hBS0 with
                | nil hgetN =>
                  simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
                  rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                    subst hmN; rw [List.nil_append] at evArmP
                    exact hFail2 loc hS' hSl0 (by simpa [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] using evArmP)
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoN
                | cons hgetC _ htl =>
                  simp [loadValue, hgetC, bind, Except.bind, pure, Except.pure] at hget; subst hget
                  rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, _⟩ | ⟨_, hselC⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, pure, Except.pure] at hmN
                  · rcases Blake3Spec.selectArm_cons_inv hselC with ⟨hmC, rfl⟩ | ⟨hnoC, _⟩
                    · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                        matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                        Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmC
                      subst hmC
                      have hneBS : "s" ≠ b := fun h => hSF.1 (h ▸ List.mem_cons_self)
                      have hneBN : "n" ≠ b := fun h => hNF.1 (h ▸ List.mem_cons_self)
                      have hneBR : "r8" ≠ b := fun h => hRF.1 (h ▸ List.mem_cons_self)
                      simp only [callE, subE, Aiur.Generic.Expr.map,
                        Aiur.Generic.Pattern.map, List.map] at evArmP
                      obtain ⟨vRec, hRec, bindsRec, evRec, hmRec, evMRec⟩ := evalExprN_let_inv_ab evArmP
                      obtain ⟨d1, vsub, vr8, _, _, hlt1, eSub, eR8, calRec⟩ :=
                        KernelPrimSpec.evalExprN_call2_inv evRec
                      obtain ⟨_, _, _, eN', e8', hopSub⟩ := Backward.evalExprN_binary_inv eSub
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
                        (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBN), hNl0]; rfl) eN'
                      simp only [litE, Aiur.Generic.Expr.map] at e8'
                      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8'
                      simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
                        (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBR)]; rfl) eR8
                      obtain ⟨rfl, ok1, bs1, s1, hBS1, rfl⟩ := ih d1 hlt1 htl calRec
                      simp [World.matchPattern, matchPatternWith, matchListWith, bind,
                        Except.bind, pure, Except.pure] at hmRec
                      subst hmRec
                      obtain ⟨_, _, _, _, evOk, hselM, evArmM⟩ :=
                        KernelPrimSpec.evalExprN_match_inv (by simpa using evMRec)
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evOk
                      rcases matchLitStep hselM with ⟨rfl, rfl⟩ | hselMW
                      · rw [List.nil_append] at evArmM
                        cases evArmM with
                        | tuple ha =>
                          rcases ha with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩
                          cases hnil
                          simp only [litE, Aiur.Generic.Expr.map] at e0
                          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
                          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
                          exact ⟨rfl, 1, bs1, s1, hBS1, by simp⟩
                      · rcases Blake3Spec.selectArm_cons_inv hselMW with ⟨hmMW, rfl⟩ | ⟨_, hnilMW⟩
                        · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
                            Except.ok.injEq, Option.some.injEq] at hmMW; subst hmMW
                          rw [List.nil_append] at evArmM
                          cases evArmM with
                          | tuple ha =>
                            rcases ha with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩
                            cases hnil
                            simp only [litE, Aiur.Generic.Expr.map] at e0
                            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
                            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
                              (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBS), hSl0]; rfl) e1
                            exact ⟨rfl, 0, bs, sPtr, hs, by simp⟩
                        · exact False.elim (Blake3Spec.selectArm_nil_inv hnilMW)
                    · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                        matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                        Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
            | cons b2 rest2 =>
              simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
                Aiur.Generic.Expr.map, List.map] at evQ
              obtain ⟨vL, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evQ
              cases evL with
              | load evC hget =>
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
                cases hBS0 with
                | nil hgetN =>
                  simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
                  rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                    subst hmN; rw [List.nil_append] at evArmP
                    exact hFail2 loc hS' hSl0 (by simpa [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] using evArmP)
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoN
                | cons hgetC _ htl =>
                  simp [loadValue, hgetC, bind, Except.bind, pure, Except.pure] at hget; subst hget
                  rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, _⟩ | ⟨_, hselC⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, pure, Except.pure] at hmN
                  · rcases Blake3Spec.selectArm_cons_inv hselC with ⟨hmC, rfl⟩ | ⟨hnoC, _⟩
                    · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                        matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                        Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmC
                      subst hmC
                      have hneBS : "s" ≠ b := fun h => hSF.1 (h ▸ List.mem_cons_self)
                      have hneBRS : "s" ≠ b ++ "_r" := hSF.2.2 b (by simp [List.dropLast])
                      have hneBN : "n" ≠ b := fun h => hNF.1 (h ▸ List.mem_cons_self)
                      have hneBRN : "n" ≠ b ++ "_r" := hNF.2.2 b (by simp [List.dropLast])
                      have hneBB : b ≠ b ++ "_r" := by
                        intro h; have := congrArg String.length h; simp at this
                      exact ihR _ (b ++ "_r") (by simp)
                        (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBS),
                                  beq_eq_false_iff_ne.mpr (Ne.symm hneBRS), hSl0])
                        (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBN),
                                  beq_eq_false_iff_ne.mpr (Ne.symm hneBRN), hNl0])
                        (by simp [beq_eq_false_iff_ne.mpr hneBB])
                        htl
                        ⟨fun h => hSF.1 (List.mem_cons_of_mem _ h), hSF.2.1,
                          fun y hy => hSF.2.2 y (by simp [List.dropLast, hy])⟩
                        ⟨fun h => hNF.1 (List.mem_cons_of_mem _ h), hNF.2.1,
                          fun y hy => hNF.2.2 y (by simp [List.dropLast, hy])⟩
                        ⟨fun h => hRF.1 (List.mem_cons_of_mem _ h),
                          fun y hy => hRF.2 y (by simp [List.dropLast, hy])⟩
                        evArmP
                    · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                        matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                        Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
        exact hPopR8 ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] l "s" (by simp)
          hSl hNl hSl hs (by decide) (by decide) (by decide) evP
      exact hPop8 [("n", .field x), ("s", sPtr)] (by simp) (by simp) evArm
    · exact False.elim (Blake3Spec.selectArm_nil_inv hnil)


set_option maxHeartbeats 800000 in
private theorem bound_call_stageB_skipBytesN_ab
    (fc : FieldCompatible F)
    {wOpt wOrig : World F}
    {lpOrig : LoweredProgram}
    {d : DataByteListDesc} {closed : List String}
    {fnNm : String} {ps : List String} {sd? : Option StageBSkipDesc}
    {f : Fn} {expBody : Lower.Expr}
    (hNeCtor : d.nilCtor ≠ d.consCtor)
    (hEnAnyD : lpOrig.program.enums.any (·.name == d.enumName) = true)
    (hPrepOrig : ∀ args, args.length = ps.length → wOrig.prepare (qualified fnNm) args = .ok ([], ps.zip args, ({ fnName := fnNm, params := ps, kind := .skipBytesN sd? } : StageBSpec).virtualOrigBodyF d))
    (hVCOrig : VCodecWorld wOrig d)
    (hCodecW : (.skipBytesN sd? : StageBOpKind).needsCodecPrim = true → CodecPrimSpec.CodecPrimWorld wOpt)
    (hOrigMatch : checkStageBOrigSig lpOrig.program.enums d ({ fnName := fnNm, params := ps, kind := .skipBytesN sd? } : StageBSpec) f = true)
    (hExp : ({ fnName := fnNm, params := ps, kind := .skipBytesN sd? } : StageBSpec).expectedRunBody = some expBody)
    {d' : Nat} {argsOpt argsOrig : List (SourceValue F)}
    {hOpt hOpt' hOrig : Heap F} {rOpt : SourceValue F}
    (hRelArgs : List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig)
    (hTyArgs : List.Forall₂ (ValHasAbsTy2 d lpOrig.program.enums closed hOpt) (absTyOfLowerList lpOrig.program.enums (f.params.map Prod.snd)) argsOpt)
    (hsh : ShadowHeap d hOpt hOrig)
    (evRunBody : EvalExprN wOpt d' [] (ps.zip argsOpt) (qualifyExprF F expBody) hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalFnN wOrig d' (qualified fnNm) argsOrig hOrig rOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' rOpt rOrig ∧
      ValHasAbsTy2 d lpOrig.program.enums closed hOpt'
        (absTyOfLower lpOrig.program.enums f.result) rOpt ∧
      ShadowHeap d hOpt' hOrig' := by
  unfold checkStageBOrigSig at hOrigMatch
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOrigMatch
  obtain ⟨⟨⟨hOrigPs, _⟩, hNodupPs⟩, hSigMatch⟩ := hOrigMatch
  dsimp only [StageBSpec.expectedRunBody, StageBSpec.virtualOrigBodyF] at hExp hPrepOrig hSigMatch hOrigPs evRunBody hNodupPs hCodecW ⊢
  rcases hFP : f.params with _ | ⟨⟨nNm, nT⟩, _ | ⟨⟨sNm, sT⟩, _ | _⟩⟩ <;> simp [hFP] at hSigMatch
  rw [hFP] at hOrigPs hTyArgs; simp only [List.map_cons, List.map_nil] at hOrigPs hTyArgs
  subst hOrigPs
  have hNeNS : nNm ≠ sNm := by simp only [List.nodup_cons, List.mem_singleton] at hNodupPs; exact hNodupPs.1
  have hLenOpt : argsOpt.length = 2 := hTyArgs.length_eq.symm
  have hLenOrig : argsOrig.length = 2 := hRelArgs.length_eq.symm.trans hLenOpt
  rcases argsOpt with _ | ⟨aOptN, _ | ⟨aOptS, _ | _⟩⟩ <;> try (simp at hLenOpt; done)
  rcases argsOrig with _ | ⟨aOrigN, _ | ⟨aOrigS, _ | _⟩⟩ <;> try (simp at hLenOrig; done)
  cases hTyArgs with | cons hTyN hTy1 =>
  cases hTy1 with | cons hTyS hTyNil =>
  cases hTyNil
  cases hRelArgs with | cons hRelN hRel1 =>
  cases hRel1 with | cons hRelS hRelNil =>
  cases hRelNil
  have hqC : qualifyName "IxCodec::skip_bytes_n" = "IxCodec::skip_bytes_n" := by decide
  -- Helper: forward lockstep for `IxCodec::skip_bytes_n` on ANY `vNOpt`/`vNOrig` related by `StreamValRel`
  have hSkipCall : ∀ {dSub : Nat} {vNOpt vNOrig sPtr vD rS : SourceValue F}
      {bs : List UInt8} {hS hS' hD : Heap F},
      StreamValRel d hS hD vNOpt vNOrig →
      ByteStreamRel hS bs sPtr →
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD →
      EvalFnN wOpt dSub "IxCodec::skip_bytes_n" [vNOpt, sPtr] hS rS hS' →
      hS' = hS ∧ ∃ okF sResS vResD bsRes,
        rS = .tuple [.field okF, sResS] ∧
        ByteStreamRel hS bsRes sResS ∧
        DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bsRes vResD ∧
        EvalFnN wOrig dSub (vCodecQual d "skip_bytes_n") [vNOrig, vD] hD
          (.tuple [.field okF, vResD]) hD := by
    intro dSub vNOpt vNOrig sPtr vD rS bs hS hS' hD hRN hBS0 hDL0 evS0
    by_cases hField : ∃ x, vNOpt = .field x
    · obtain ⟨x, rfl⟩ := hField
      have hOrigEq := streamValRel_field_inv_ab hRN rfl; subst hOrigEq
      obtain ⟨rfl, rD, hrD, calOrig⟩ :=
        vCodec_skip_bytes_n_fwd fc hNeCtor (hCodecW rfl) hVCOrig dSub hBS0 hDL0 evS0
      obtain ⟨_, okF, bsRes, sResS, hBSRes, rfl⟩ := skip_bytes_n_shape_ab (hCodecW rfl) dSub hBS0 evS0
      cases hrD with
      | stream hBS' _ => cases hBS'
      | tuple hfl =>
      rcases hfl with _ | ⟨r0, _ | ⟨r1, hnil⟩⟩; cases hnil
      rw [r0.field_inv_fwd] at calOrig
      exact ⟨rfl, okF, sResS, _, bsRes, rfl, hBSRes, r1.stream_inv_fwd fc hBSRes, calOrig⟩
    · have hNotFieldOpt : ∀ c : F, vNOpt ≠ .field c := fun c h => hField ⟨c, h⟩
      have hNotFieldOrig : ∀ c : F, vNOrig ≠ .field c := by
        intro c heq; subst heq
        cases hRN with
        | field _ => exact hNotFieldOpt _ rfl
        | byteList _ hdl => cases hdl
      have hfnS : WorldHasFn wOpt "IxCodec::skip_bytes_n" ["n", "s"]
          (elabNatExpr (CodecPrimSpec.codecSkipBytesNBody (fun nm => "IxCodec::" ++ nm) .field)) :=
        (hCodecW rfl).hasFn _
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
      have hplainS : isPlainExpr (elabNatExpr (F := F)
          (CodecPrimSpec.codecSkipBytesNBody (fun nm => "IxCodec::" ++ nm) .field)) = true := by
        rw [elabNatExpr, isPlainExpr_map]; rfl
      obtain ⟨_, bodyS⟩ := Backward.evalFnN_plain_inv hfnS hplainS evS0
      simp only [CodecPrimSpec.codecSkipBytesNBody, matchE, vE, litE, subE, callE, elabNatExpr,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at bodyS
      obtain ⟨vn, _, _, _, evN, hselS, evArmS⟩ := KernelPrimSpec.evalExprN_match_inv bodyS
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN
      have hSkipLit : ∀ {v : SourceValue F} {c : F} {eA : Aiur.Generic.Expr F} {rest}
          {w : World F} {h : Heap F},
          (∀ k : F, v ≠ .field k) →
          SourceSemantics.selectArm w [] h v ((.literal c, eA) :: rest) =
          SourceSemantics.selectArm w [] h v rest := by
        intro v c eA rest w h hnf
        have hm : w.matchPattern [] h (.literal c) v = .ok none := by
          cases hv : v with
          | field k => exact False.elim (hnf k hv)
          | ptr _ _ | tuple _ | construct _ _ _ =>
            simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure]
        simp [SourceSemantics.selectArm, hm, bind, Except.bind]
      rw [hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt,
          hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt,
          hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt] at hselS
      rcases Blake3Spec.selectArm_cons_inv hselS with ⟨hmW, rfl⟩ | ⟨_, hnil⟩
      · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
          Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
        rw [List.nil_append] at evArmS
        have hPopFail : ∀ (bVars : List String) (loc : Environment F Nat)
            {bs1 : List UInt8} {s1 : SourceValue F} (curVar : String),
            bVars ≠ [] →
            loc.find? (·.1 == "s") = some ("s", sPtr) →
            loc.find? (·.1 == "n") = some ("n", vNOpt) →
            loc.find? (·.1 == curVar) = some (curVar, s1) →
            ByteStreamRel hS bs1 s1 →
            ("s" ∉ bVars ∧ "s" ≠ "r8" ∧ ∀ b ∈ bVars.dropLast, "s" ≠ b ++ "_r") →
            ("n" ∉ bVars ∧ "n" ≠ "r8" ∧ ∀ b ∈ bVars.dropLast, "n" ≠ b ++ "_r") →
            ("r8" ∉ bVars ∧ ∀ b ∈ bVars.dropLast, "r8" ≠ b ++ "_r") →
            EvalExprN wOpt dSub [] loc
              (elabNatExpr (CodecPrimSpec.popBytesE .field
                (.tuple [litE 0, vE "s"]) bVars (vE curVar) "r8"
                (.letValue (.tuple [.bind "ok", .bind "rest"])
                  (callE ("IxCodec::" ++ "skip_bytes_n") [subE (vE "n") (litE 8), vE "r8"])
                  (matchE (vE "ok") [(.literal 1, .tuple [litE 1, vE "rest"]),
                                     (.wildcard, .tuple [litE 0, vE "s"])]))))
              hS rS hS' →
            bs1.length < bVars.length ∧ hS' = hS ∧ rS = .tuple [.field 0, sPtr] := by
          intro bVars
          induction bVars with
          | nil => intro _ _ _ _ hne; exact False.elim (hne rfl)
          | cons b rest ihP =>
            intro loc bs1 s1 curVar _ hSl hNl hCur hBS1 hSF hNF hRF evP
            have hFailStep : ∀ (evF : EvalExprN wOpt dSub [] loc
                (elabNatExpr (.tuple [litE 0, vE "s"])) hS rS hS'),
                hS' = hS ∧ rS = .tuple [.field 0, sPtr] := by
              intro evF
              simp only [litE, vE, elabNatExpr, Aiur.Generic.Expr.map, List.map] at evF
              cases evF with
              | tuple ha =>
                rcases ha with _ | ⟨e0, _ | ⟨eS, hnil⟩⟩; cases hnil
                obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hSl eS
                exact ⟨rfl, by simp⟩
            cases rest with
            | nil =>
              simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
                Aiur.Generic.Expr.map, List.map] at evP
              obtain ⟨_, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evP
              cases evL with
              | load evC hget =>
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
                cases hBS1 with
                | nil hgetN =>
                  simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
                  rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                    subst hmN; rw [List.nil_append] at evArmP
                    exact ⟨by simp, hFailStep (by simpa [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] using evArmP)⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoN
                | cons hgetC _ htl =>
                  simp [loadValue, hgetC, bind, Except.bind, pure, Except.pure] at hget; subst hget
                  rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, _⟩ | ⟨_, hselC⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, pure, Except.pure] at hmN
                  · rcases Blake3Spec.selectArm_cons_inv hselC with ⟨hmC, rfl⟩ | ⟨hnoC, _⟩
                    · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                        matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                        Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmC
                      subst hmC
                      have hneBN : "n" ≠ b := fun h => hNF.1 (h ▸ List.mem_cons_self)
                      simp only [callE, subE, Aiur.Generic.Expr.map,
                        Aiur.Generic.Pattern.map, List.map] at evArmP
                      obtain ⟨_, _, _, evRec, _, _⟩ := evalExprN_let_inv_ab evArmP
                      obtain ⟨_, _, _, _, _, _, eSub, _, _⟩ := KernelPrimSpec.evalExprN_call2_inv evRec
                      obtain ⟨_, _, _, eN', e8', hopSub⟩ := Backward.evalExprN_binary_inv eSub
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
                        (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBN), hNl]; rfl) eN'
                      simp only [litE, Aiur.Generic.Expr.map] at e8'
                      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8'
                      cases hVN : vNOpt with
                      | field c => exact False.elim (hNotFieldOpt c hVN)
                      | ptr _ _ | tuple _ | construct _ _ _ =>
                        rw [hVN] at hopSub; simp [evalBinOp] at hopSub
                    · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                        matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                        Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
            | cons b2 rest2 =>
              simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
                Aiur.Generic.Expr.map, List.map] at evP
              obtain ⟨_, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evP
              cases evL with
              | load evC hget =>
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
                cases hBS1 with
                | nil hgetN =>
                  simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
                  rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                    subst hmN; rw [List.nil_append] at evArmP
                    exact ⟨by simp, hFailStep (by simpa [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] using evArmP)⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoN
                | cons hgetC _ htl =>
                  simp [loadValue, hgetC, bind, Except.bind, pure, Except.pure] at hget; subst hget
                  rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, _⟩ | ⟨_, hselC⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, pure, Except.pure] at hmN
                  · rcases Blake3Spec.selectArm_cons_inv hselC with ⟨hmC, rfl⟩ | ⟨hnoC, _⟩
                    · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                        matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                        Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmC
                      subst hmC
                      have hneBS : "s" ≠ b := fun h => hSF.1 (h ▸ List.mem_cons_self)
                      have hneBRS : "s" ≠ b ++ "_r" := hSF.2.2 b (by simp [List.dropLast])
                      have hneBN : "n" ≠ b := fun h => hNF.1 (h ▸ List.mem_cons_self)
                      have hneBRN : "n" ≠ b ++ "_r" := hNF.2.2 b (by simp [List.dropLast])
                      have hneBB : b ≠ b ++ "_r" := by
                        intro h; have := congrArg String.length h; simp at this
                      obtain ⟨hltTl, hres⟩ := ihP _ (b ++ "_r") (by simp)
                        (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBS),
                                  beq_eq_false_iff_ne.mpr (Ne.symm hneBRS), hSl])
                        (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBN),
                                  beq_eq_false_iff_ne.mpr (Ne.symm hneBRN), hNl])
                        (by simp [beq_eq_false_iff_ne.mpr hneBB])
                        htl
                        ⟨fun h => hSF.1 (List.mem_cons_of_mem _ h), hSF.2.1,
                          fun y hy => hSF.2.2 y (by simp [List.dropLast, hy])⟩
                        ⟨fun h => hNF.1 (List.mem_cons_of_mem _ h), hNF.2.1,
                          fun y hy => hNF.2.2 y (by simp [List.dropLast, hy])⟩
                        ⟨fun h => hRF.1 (List.mem_cons_of_mem _ h),
                          fun y hy => hRF.2 y (by simp [List.dropLast, hy])⟩
                        evArmP
                      exact ⟨by simp only [List.length_cons] at hltTl ⊢; omega, hres⟩
                    · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                        matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                        Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
        obtain ⟨hlt8, rfl, rfl⟩ :=
          hPopFail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] [("n", vNOpt), ("s", sPtr)] "s"
            (by simp) (by simp) (by simp) (by simp) hBS0 (by decide) (by decide) (by decide) evArmS
        have hBuildPopShort : ∀ (bVars : List String) (loc : Environment F Nat)
            {bs1 : List UInt8} {v1 : SourceValue F} (curVar : String)
            (failD contD : Aiur.Generic.Expr F),
            bs1.length < bVars.length →
            loc.find? (·.1 == "s") = some ("s", vD) →
            loc.find? (·.1 == curVar) = some (curVar, v1) →
            DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs1 v1 →
            ("s" ∉ bVars ∧ "s" ≠ "r8" ∧ (∀ b ∈ bVars.dropLast, "s" ≠ b ++ "_r") ∧ ∀ b ∈ bVars, b ≠ "_v_p") →
            (∀ l1, l1.find? (·.1 == "s") = some ("s", vD) →
              EvalExprN wOrig dSub [] l1 failD hD (.tuple [.field 0, vD]) hD) →
            EvalExprN wOrig dSub [] loc (popDBytesF d failD bVars (.var curVar) "r8" contD) hD
              (.tuple [.field 0, vD]) hD := by
          intro bVars
          induction bVars with
          | nil => intro _ _ _ _ _ _ hlt; simp at hlt
          | cons b rest ihD =>
            intro loc bs1 v1 curVar failD contD hlt hSl hCur hDL1 hSF hFailD
            have hctor : constructorName [] (.named (qualified d.enumName) []) = qualified d.enumName := by
              simp [constructorName, Generic.Ty.toCore, Instance.symbol]
            cases rest with
            | nil =>
              cases hDL1 with
              | nil =>
                simp only [popDBytesF, popDOneF]
                have hsel : SourceSemantics.selectArm wOrig [] hD
                    (.construct (qualified d.enumName) d.nilCtor [])
                    [ (.construct (.named (qualified d.enumName) []) d.nilCtor [], failD)
                    , (.construct (.named (qualified d.enumName) []) d.consCtor [.bind b, .bind "_v_p"],
                       .letValue (.bind "r8") (.load (.var "_v_p")) contD) ] = .ok (some ([], failD)) := by
                  simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hctor,
                    matchListWith, bind, Except.bind, pure, Except.pure]
                exact .matchValue (.var hCur) hsel (by simpa using hFailD loc hSl)
              | cons _ _ => simp at hlt
            | cons b2 rest2 =>
              cases hDL1 with
              | nil =>
                simp only [popDBytesF, popDOneF]
                have hsel : SourceSemantics.selectArm wOrig [] hD
                    (.construct (qualified d.enumName) d.nilCtor [])
                    [ (.construct (.named (qualified d.enumName) []) d.nilCtor [], failD)
                    , (.construct (.named (qualified d.enumName) []) d.consCtor [.bind b, .bind "_v_p"],
                       .letValue (.bind (b ++ "_r")) (.load (.var "_v_p"))
                         (popDBytesF d failD (b2 :: rest2) (.var (b ++ "_r")) "r8" contD)) ] =
                    .ok (some ([], failD)) := by
                  simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hctor,
                    matchListWith, bind, Except.bind, pure, Except.pure]
                exact .matchValue (.var hCur) hsel (by simpa using hFailD loc hSl)
              | @cons hd tl addr tailV hget htl =>
                simp only [popDBytesF, popDOneF]
                have hneBS : "s" ≠ b := fun h => hSF.1 (h ▸ List.mem_cons_self)
                have hneBRS : "s" ≠ b ++ "_r" := hSF.2.2.1 b (by simp [List.dropLast])
                have htyTail : tailV.type = .enum (qualified d.enumName) := by
                  cases htl <;> simp
                have hsel : SourceSemantics.selectArm wOrig [] hD
                    (.construct (qualified d.enumName) d.consCtor [.field (hd.toNat : F), .ptr (.enum (qualified d.enumName)) addr])
                    [ (.construct (.named (qualified d.enumName) []) d.nilCtor [], failD)
                    , (.construct (.named (qualified d.enumName) []) d.consCtor [.bind b, .bind "_v_p"],
                       .letValue (.bind (b ++ "_r")) (.load (.var "_v_p"))
                         (popDBytesF d failD (b2 :: rest2) (.var (b ++ "_r")) "r8" contD)) ] =
                    .ok (some ([(b, .field (hd.toNat : F)), ("_v_p", .ptr (.enum (qualified d.enumName)) addr)],
                       .letValue (.bind (b ++ "_r")) (.load (.var "_v_p"))
                         (popDBytesF d failD (b2 :: rest2) (.var (b ++ "_r")) "r8" contD))) := by
                  simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hctor,
                    matchListWith, bind, Except.bind, pure, Except.pure]
                have hneBVp : b ≠ "_v_p" := hSF.2.2.2 b List.mem_cons_self
                refine .matchValue (.var hCur) hsel
                  (evalExprN_let_bind_mk_ab
                    (.load (.var (by simp [hneBVp]; rfl))
                      (by simp [loadValue, hget, htyTail, bind, Except.bind, pure, Except.pure]; rfl)) ?_)
                exact ihD _ (b ++ "_r") failD contD (by simp only [List.length_cons] at hlt ⊢; omega)
                  (by simp [Ne.symm hneBRS, Ne.symm hneBS, hSl])
                  (by simp) htl
                  ⟨fun h => hSF.1 (List.mem_cons_of_mem _ h), hSF.2.1,
                    fun y hy => hSF.2.2.1 y (by simp [List.dropLast, hy]),
                    fun y hy => hSF.2.2.2 y (List.mem_cons_of_mem _ hy)⟩ hFailD
        have hprepVC : wOrig.prepare (vCodecQual d "skip_bytes_n") [vNOrig, vD] =
            .ok ([], [("n", vNOrig), ("s", vD)], vCodecSkipBytesNBodyF d) :=
          hVCOrig.prep (vCodecQual d "skip_bytes_n", ["n", "s"], vCodecSkipBytesNBodyF d)
            (by simp [vCodecFns]) [vNOrig, vD] rfl
        have hnoLit : ∀ (c : F), wOrig.matchPattern [] hD (.literal c) vNOrig = .ok none := by
          intro c; cases hv : vNOrig with
          | field k => exact False.elim (hNotFieldOrig k hv)
          | ptr _ _ | tuple _ | construct _ _ _ =>
            simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure]
        have hSkipOrig : ∀ {c : F} {eA : Aiur.Generic.Expr F} {rest},
            SourceSemantics.selectArm wOrig [] hD vNOrig ((.literal c, eA) :: rest) =
            SourceSemantics.selectArm wOrig [] hD vNOrig rest := by
          intro c eA rest
          simp [SourceSemantics.selectArm, hnoLit c, bind, Except.bind]
        have evBodyOrig : EvalExprN wOrig dSub [] [("n", vNOrig), ("s", vD)]
            (vCodecSkipBytesNBodyF d) hD (.tuple [.field 0, vD]) hD := by
          unfold vCodecSkipBytesNBodyF
          refine .matchValue (.var (by simp; rfl)) (bindings := []) (by
            rw [hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig]
            simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind, pure, Except.pure]; rfl) ?_
          rw [List.nil_append]
          exact hBuildPopShort ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"]
            [("n", vNOrig), ("s", vD)] "s" _ _ (by simpa using hlt8) (by simp) (by simp) hDL0
            (by decide) (fun l1 hSl1 => .tuple (.cons .literal (.cons (.var hSl1) .nil)))
        exact ⟨rfl, 0, sPtr, vD, bs, rfl, hBS0, hDL0, EvalFnN.intro hprepVC evBodyOrig⟩
      · exact False.elim (Blake3Spec.selectArm_nil_inv hnil)
  cases sd? with
  | none =>
    simp only [Option.some.injEq] at hExp; subst hExp
    simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
    obtain ⟨⟨rfl, rfl⟩, hResEq⟩ := hSigMatch
    rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
    obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
    simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqC] at evRunBody
    obtain ⟨dSub, vN', vS', _, _, hltD, evN, evS, calSk⟩ :=
      KernelPrimSpec.evalExprN_call2_inv evRunBody
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl) evS
    obtain ⟨rfl, okF, sResS, vResD, bsRes, rfl, hBSRes, hDLRes, calOrig⟩ :=
      hSkipCall hRelN hBS hDL calSk
    have hinst : instanceName [] (vCodecQual d "skip_bytes_n") (some []) = vCodecQual d "skip_bytes_n" := by
      simp [instanceName, Instance.symbol]
    have hTup : absTyOfLower lpOrig.program.enums (.tuple [.field, .named d.enumName []]) =
        .tuple [.pf, .enum d.enumName] := by
      simp [absTyOfLower, absTyOfLowerList, hEnAnyD]
    refine ⟨.tuple [.field okF, vResD], hOrig,
      EvalFnN.intro (hPrepOrig _ rfl)
        (.call hltD (.cons (.var (by simp; rfl)) (.cons (.var (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl)) .nil))
          (by rw [hinst]; exact calOrig)),
      Heap.Extends.refl _, Heap.Extends.refl _,
      .tuple (.cons (.field okF) <| .cons (.byteList hBSRes hDLRes) .nil),
      ?_, hsh⟩
    rw [hResEq, hTup]
    exact .tuple (.cons (valHasAbsTy2_field_ab okF) <| .cons (.byteList hBSRes) .nil)
  | some sd =>
    simp only [Option.some.injEq] at hExp; subst hExp
    simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hSafeSd⟩, hResEq⟩, hEdMatch⟩ := hSigMatch
    obtain ⟨hneSd, hNoColSd, hQSdNeD, hQSdNeBS⟩ := safeStageBEnumName_parts_ab hSafeSd
    rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
    obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
    cases hFindEd : lpOrig.program.enums.find? (·.name == sd.enumName) with
    | none => rw [hFindEd] at hEdMatch; cases hEdMatch
    | some ed =>
      rw [hFindEd] at hEdMatch; simp only [Bool.and_eq_true] at hEdMatch
      cases hFindC : ed.constructors.find? (·.name == sd.mkCtor) with
      | none => rw [hFindC] at hEdMatch; cases hEdMatch.2
      | some c =>
        rw [hFindC] at hEdMatch
        rcases hcf : c.fields with _ | ⟨tOk, _ | ⟨tR, _ | _⟩⟩
        all_goals simp [hcf] at hEdMatch
        obtain ⟨hOkRep, rfl⟩ := hEdMatch.2
        have hnoOk : match sd.okKind with | .field => True | .boolEnum be => hasDoubleColon be.enumName.toList = false := by
          cases hk : sd.okKind with
          | field => trivial
          | boolEnum be =>
            rw [hk] at hOkRep; unfold checkStageBBoolRep at hOkRep; simp only [Bool.and_eq_true] at hOkRep
            exact (safeStageBEnumName_parts_ab hOkRep.1.1).2.1
        have hqOk := qualifyExprF_stageBWrapBool (F := F) sd.okKind (vE "_c_ok") hnoOk
        rw [qualifyExprF_vE_ab] at hqOk
        have hqSd := qualifyName_eq_qualified_of_noColon_ab hNoColSd
        have hqBody : qualifyExprF F (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
            (callE "IxCodec::skip_bytes_n" [vE nNm, vE sNm]) <|
            letE "_c_ok_b" (stageBWrapBoolE sd.okKind (vE "_c_ok")) <|
            letE "_c_rest_w" (vE "_c_rest") <|
            .construct sd.enumName (some []) sd.mkCtor [vE "_c_ok_b", vE "_c_rest_w"]) =
            (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
              (.call "IxCodec::skip_bytes_n" (some []) [.var nNm, .var sNm]) <|
            .letValue (.bind "_c_ok_b") (stageBWrapBoolF sd.okKind (.var "_c_ok")) <|
            .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
            .construct (qualified sd.enumName) (some []) sd.mkCtor
              [.var "_c_ok_b", .var "_c_rest_w"]) := by
          simp only [qualifyExprF_letValue_ab, qualifyExprF_letE_ab, qualifyExprF_callE_ab,
            qualifyExprF_construct_ab, qualifyExprF_vE_ab, qualifyPatF, qualifyPat,
            Aiur.Generic.Pattern.map, List.map, hqC, hqSd, hqOk]
        rw [hqBody] at evRunBody
        obtain ⟨vSk, h1, bindsSk, evSk, hmSk, evCont⟩ := evalExprN_let_inv_ab evRunBody
        obtain ⟨dSub, vN', vS', _, _, hltD, evN, evS, calSk⟩ :=
          KernelPrimSpec.evalExprN_call2_inv evSk
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl) evS
        obtain ⟨rfl, okF, sResS, vResD, bsRes, rfl, hBSRes, hDLRes, calOrig⟩ :=
          hSkipCall hRelN hBS hDL calSk
        simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
          pure, Except.pure] at hmSk; subst hmSk
        simp only [List.cons_append, List.nil_append] at evCont
        obtain ⟨vOkB, _, evOkB, evC1⟩ := Backward.evalExprN_let_bind_inv evCont
        obtain ⟨rfl, evOkBOrig, hRelOkB, hTyOkB⟩ :=
          evalExprN_stageBWrapBool_fwd (wOrig := wOrig) (enums := lpOrig.program.enums)
            (closed := closed)
            (locOrig := [("_c_ok", .field okF), ("_c_rest", vResD), (nNm, aOrigN), (sNm, aOrigS)])
            (okF := okF) hOkRep (by simp) (by simp) evOkB
        obtain ⟨vRW, _, evRW, evC2⟩ := Backward.evalExprN_let_bind_inv evC1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evRW
        obtain ⟨vsOut, haOut, rfl⟩ := evalExprN_construct_inv_ab evC2
        rcases haOut with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩; cases hnil
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
        have hEnAnySd : lpOrig.program.enums.any (·.name == sd.enumName) = true :=
          List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hFindEd, by simpa using List.find?_some hFindEd⟩
        have hinst : instanceName [] (vCodecQual d "skip_bytes_n") (some []) = vCodecQual d "skip_bytes_n" := by
          simp [instanceName, Instance.symbol]
        have hmSkOrig : wOrig.matchPattern [] hOrig (.tuple [.bind "_c_ok", .bind "_c_rest"])
            (.tuple [.field okF, vResD]) =
            .ok (some [("_c_ok", .field okF), ("_c_rest", vResD)]) := by
          simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
        refine ⟨.construct (qualified sd.enumName) sd.mkCtor [vOkB, vResD], hOrig,
          EvalFnN.intro (hPrepOrig _ rfl)
            (.letValue (.call hltD (.cons (.var (by simp; rfl)) (.cons (.var (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl)) .nil))
              (by rw [hinst]; exact calOrig)) hmSkOrig
              (evalExprN_let_bind_mk_ab (by simpa using evOkBOrig)
                (evalExprN_let_bind_mk_ab (.var (by simp; rfl))
                  (evalExprN_construct_mk_ab
                    (.cons (.var (by simp)) <| .cons (.var (by simp)) .nil))))),
          Heap.Extends.refl _, Heap.Extends.refl _,
          .construct hQSdNeD hQSdNeBS (.cons hRelOkB <| .cons (.byteList hBSRes hDLRes) .nil),
          ?_, hsh⟩
        rw [hResEq, absTyOfLower_named_of_any_ab hEnAnySd]
        exact .enum hneSd hFindEd hFindC (by
          simp only [hcf, absTyOfLowerList, absTyOfLower_named_of_any_ab hEnAnyD]
          exact .cons hTyOkB <| .cons (.byteList hBSRes) .nil)



end StageBForwardBridge

end IxCC.AiurBackend.StreamElimStageBBridge
