import IxCCAiur.InlineFuseCore
import IxCCAiur.Peephole
import Batteries.Tactic.OpenPrivate

set_option linter.unusedTactic false

/-! # `Peephole.rewriteExpr` Backward Soundness (`IxCCAiur.InlineFusePeephole`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.InlineFuseProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyTy qualifyPat
   qualifyExpr qualifyPatF qualifyExprF hasDoubleColon allDistinct allDistinct_iff_nodup
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets
  (WorldHasFn no_evalExit_of_plain evalFn_plain_inv
   evalExpr_literal_inv evalExpr_var_inv evalExpr_binary_inv evalExpr_index_inv
   evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv evalExpr_tuple2_inv
   evalExpr_let_wildcard_inv evalExpr_let_bind_inv evalExpr_let_tuple2_inv
   evalExpr_let_tuple2_wild_inv)
open IxCC.AiurBackend.TypedRep (u8Ty u32Ty u64Ty)
open IxCC.AiurBackend.TypedLower (u32OfFieldFn)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 evalExpr_call3_inv evalExpr_array4_inv)
open IxCC.AiurBackend.Backward (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN)
open IxCC.AiurBackend.Peephole (isU32Val isU32Val_lt isU32Val_unique isU32Val_val_unique)
open IxCC.AiurBackend.InlineFuse


open private qualifyExprF_letValue matchPattern_bind_ok evalExpr_let_bind_qual_inv from IxCCAiur.InlineFuseCore

section PeepholeProof

variable {F : Type} [Field F] [DecidableEq F]
variable {extra : ExtraSigs}

/-! ### Part 6B: Phase 2 (`Peephole.lowerByteShifts`) Typing, `literalsBounded`, & Backward Soundness -/

theorem hasTy_byteShuffleE {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    {Γ : TyEnv} {x : Expr} {slots : List (Option Nat)}
    (hlen : slots.length = 4)
    (hx : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ x u32Ty) :
    HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ (Peephole.byteShuffleE x slots) u32Ty := by
  unfold Peephole.byteShuffleE Lower.letE Lower.callE Lower.litE Lower.vE
  refine .letValue (tx := .array u8Ty 4) (Δ := [("__peep_b", .array u8Ty 4)])
    (.call (ptys := [u32Ty]) (rty := .array u8Ty 4) ?_ (.cons hx .nil)) .bind ?_
  · rw [TypedGadgets.qualifyName_u32_to_bytes, sigsWithU32OfField_ext_lib fns rfl]; rfl
  refine .letValue (tx := .tuple [u8Ty, u8Ty]) (Δ := [("__peep_z", u8Ty)])
    (.call (ptys := [.field, .field]) (rty := .tuple [u8Ty, u8Ty]) ?_ (.cons .literal (.cons .literal .nil)))
    (.tuple (.cons (.bind (t := u8Ty)) (.cons (.wildcard (t := u8Ty)) .nil))) ?_
  · rw [TypedGadgets.qualifyName_u8_from_fields, sigsWithU32OfField_ext_lib fns rfl]; rfl
  refine .call (ptys := [.array u8Ty 4]) (rty := u32Ty) ?_ (.cons (.array (by simp [hlen]) ?_) .nil)
  · rw [show qualifyName "UInt32::from_bytes" = "UInt32::from_bytes" from rfl,
        sigsWithU32OfField_ext_lib fns rfl]; rfl
  rcases slots with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  have hslot : ∀ s : Option Nat,
      HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums
        ([("__peep_z", u8Ty)] ++ [("__peep_b", .array u8Ty 4)] ++ Γ)
        (match s with | some idx => .index (.var "__peep_b") idx | none => .var "__peep_z") u8Ty := by
    intro s; cases s with
    | none => exact .var (by simp)
    | some idx => exact .index (n := 4) (.var (by rfl))
  exact .cons (hslot s0) (.cons (hslot s1) (.cons (hslot s2) (.cons (hslot s3) .nil)))

theorem hasTy_tryLowerByteShift {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) {env : Peephole.ConstEnv} {Γ : TyEnv}
    {nm : String} {xs : List Expr} {e' : Expr} {t : Lower.Ty}
    (h : Peephole.tryLowerByteShift env nm (some []) xs = some e')
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ (.call nm (some []) xs) t) :
    HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e' t := by
  unfold Peephole.tryLowerByteShift at h
  cases xs with
  | nil => cases h
  | cons x rest =>
    cases rest with
    | nil => cases h
    | cons c rest2 =>
      cases rest2 with
      | cons _ _ => cases h
      | nil =>
        cases hty with | call hsig items =>
        cases items with | cons hx items1 =>
        cases items1 with | cons hc items2 =>
        cases items2
        dsimp only at h
        split at h
        · next hshr =>
          rw [qualifyName_of_isShrName hshr, sigsWithU32OfField_of_ne _ (by decide)] at hsig
          obtain ⟨hpt, rfl⟩ := hSigs.2.1 _ _ hsig
          simp only [List.cons.injEq, and_true] at hpt
          obtain ⟨rfl, rfl⟩ := hpt
          cases hcext : Peephole.extractU32Const? env c with
          | none => simp [hcext] at h
          | some k =>
            rw [hcext] at h; simp only [Option.bind_some, Peephole.byteShrE] at h
            split at h
            · simp only [Option.some.injEq] at h; subst h; exact hx
            · simp only [Option.some.injEq] at h; subst h; exact hasTy_byteShuffleE rfl hx
            · simp only [Option.some.injEq] at h; subst h; exact hasTy_byteShuffleE rfl hx
            · simp only [Option.some.injEq] at h; subst h; exact hasTy_byteShuffleE rfl hx
            · cases h
        · split at h
          · next hshl =>
            rw [qualifyName_of_isShlName hshl, sigsWithU32OfField_of_ne _ (by decide)] at hsig
            obtain ⟨hpt, rfl⟩ := hSigs.2.2.1 _ _ hsig
            simp only [List.cons.injEq, and_true] at hpt
            obtain ⟨rfl, rfl⟩ := hpt
            cases hcext : Peephole.extractU32Const? env c with
            | none => simp [hcext] at h
            | some k =>
              rw [hcext] at h; simp only [Option.bind_some, Peephole.byteShlE] at h
              split at h
              · simp only [Option.some.injEq] at h; subst h; exact hx
              · simp only [Option.some.injEq] at h; subst h; exact hasTy_byteShuffleE rfl hx
              · simp only [Option.some.injEq] at h; subst h; exact hasTy_byteShuffleE rfl hx
              · simp only [Option.some.injEq] at h; subst h; exact hasTy_byteShuffleE rfl hx
              · cases h
          · cases h

theorem lowerByteShiftsList_length (env : Peephole.ConstEnv) :
    ∀ xs : List Expr, (Peephole.lowerByteShiftsList env xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (lowerByteShiftsList_length env xs)

mutual

theorem hasTy_lowerByteShifts {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) :
    ∀ (env : Peephole.ConstEnv) {Γ : TyEnv} {e : Expr} {t : Lower.Ty},
      HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e t →
      HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ (Peephole.lowerByteShifts env e) t
  | _, _, _, _, .literal => .literal
  | _, _, _, _, .var hl => .var hl
  | env, _, _, _, .tuple items => .tuple (hasTy_lowerByteShiftsList hSigs env items)
  | env, _, _, _, .array hlen items =>
    .array (by rw [lowerByteShiftsList_length]; exact hlen) (hasTy_lowerByteShiftsList hSigs env items)
  | env, _, _, _, .repeat hx => .repeat (hasTy_lowerByteShifts hSigs env hx)
  | env, _, _, _, .index hx => .index (hasTy_lowerByteShifts hSigs env hx)
  | env, _, _, _, .project hx hget => .project (hasTy_lowerByteShifts hSigs env hx) hget
  | env, _, _, _, .slice hnot hx => .slice hnot (hasTy_lowerByteShifts hSigs env hx)
  | env, _, _, _, .construct h1 h2 h3 h4 hctor items =>
    .construct h1 h2 h3 h4 hctor (hasTy_lowerByteShiftsList hSigs env items)
  | env, _, _, _, .builtin items => .builtin (hasTy_lowerByteShiftsList hSigs env items)
  | env, _, _, _, .store hx => .store (hasTy_lowerByteShifts hSigs env hx)
  | env, _, _, _, .load hx => .load (hasTy_lowerByteShifts hSigs env hx)
  | env, _, _, _, .hint hfo hx => .hint hfo (hasTy_lowerByteShifts hSigs env hx)
  | env, _, _, _, .neg hx => .neg (hasTy_lowerByteShifts hSigs env hx)
  | env, _, _, _, .binary hl hr =>
    .binary (hasTy_lowerByteShifts hSigs env hl) (hasTy_lowerByteShifts hSigs env hr)
  | env, _, _, _, .call (nm := nm) hsig items => by
    simp only [Peephole.lowerByteShifts]
    have hcall : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums _
        (.call nm (some []) (Peephole.lowerByteShiftsList env _)) _ :=
      .call hsig (hasTy_lowerByteShiftsList hSigs env items)
    cases htr : Peephole.tryLowerByteShift env nm (some []) (Peephole.lowerByteShiftsList env _) with
    | none => simpa using hcall
    | some e' => simpa using hasTy_tryLowerByteShift hSigs htr hcall
  | env, _, _, _, .letValue (p := p) hx hp hb => by
    cases p with
    | bind nm =>
      simp only [Peephole.lowerByteShifts]
      exact .letValue (hasTy_lowerByteShifts hSigs env hx) hp (hasTy_lowerByteShifts hSigs _ hb)
    | literal _ | wildcard | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp only [Peephole.lowerByteShifts]
      exact .letValue (hasTy_lowerByteShifts hSigs env hx) hp (hasTy_lowerByteShifts hSigs _ hb)
  | env, _, _, _, .matchValue hs harms =>
    .matchValue (hasTy_lowerByteShifts hSigs env hs) (hasTy_lowerByteShiftsArms hSigs env harms)

theorem hasTy_lowerByteShiftsList {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) :
    ∀ (env : Peephole.ConstEnv) {Γ : TyEnv} {xs : List Expr} {ts : List Lower.Ty},
      HasTyList (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ xs ts →
      HasTyList (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ (Peephole.lowerByteShiftsList env xs) ts
  | _, _, _, _, .nil => .nil
  | env, _, _, _, .cons hd tl =>
    .cons (hasTy_lowerByteShifts hSigs env hd) (hasTy_lowerByteShiftsList hSigs env tl)

theorem hasTy_lowerByteShiftsArms {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) :
    ∀ (env : Peephole.ConstEnv) {Γ : TyEnv} {ts tb : Lower.Ty} {arms : List (Pat × Expr)},
      HasTyArms (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ ts arms tb →
      HasTyArms (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ ts (Peephole.lowerByteShiftsArms env arms) tb
  | _, _, _, _, _, .nil => .nil
  | env, _, _, _, _, .cons hp hb tl =>
    .cons hp (hasTy_lowerByteShifts hSigs _ hb) (hasTy_lowerByteShiftsArms hSigs env tl)

end

theorem literalsBounded_byteShuffleE {x : Expr} {slots : List (Option Nat)}
    (hx : literalsBounded x = true) :
    literalsBounded (Peephole.byteShuffleE x slots) = true := by
  have hslots : ∀ l : List (Option Nat),
      literalsBoundedList (l.map fun
        | some idx => .index (.var "__peep_b") idx
        | none => .var "__peep_z") = true := by
    intro l; induction l with
    | nil => rfl
    | cons o tl ih => cases o <;> simp [literalsBoundedList, literalsBounded, ih]
  unfold Peephole.byteShuffleE Lower.letE Lower.callE Lower.litE Lower.vE
  simp [literalsBounded, literalsBoundedList, hx]
  exact hslots slots

theorem allLitsLt_byteShuffleE {bound : Nat} (hb : 0 < bound) {x : Expr} {slots : List (Option Nat)}
    (hx : allLitsLt bound x = true) :
    allLitsLt bound (Peephole.byteShuffleE x slots) = true := by
  have hslots : ∀ l : List (Option Nat),
      allLitsLtList bound (l.map fun
        | some idx => .index (.var "__peep_b") idx
        | none => .var "__peep_z") = true := by
    intro l; induction l with
    | nil => rfl
    | cons o tl ih => cases o <;> simp [allLitsLtList, allLitsLt, ih]
  unfold Peephole.byteShuffleE Lower.letE Lower.callE Lower.litE Lower.vE
  simp [allLitsLt, allLitsLtList, hx, hb]
  exact hslots slots

mutual

theorem allLitsLt_lowerByteShifts {bound : Nat} (hb : 0 < bound) :
    ∀ (env : Peephole.ConstEnv) {e : Expr},
      allLitsLt bound e = true → allLitsLt bound (Peephole.lowerByteShifts env e) = true
  | _, .literal _, h => h
  | _, .var _, _ | _, .global _ _, _ => rfl
  | env, .repeat x _, h | env, .index x _, h | env, .slice x _ _, h
  | env, .member x _, h | env, .project x _, h | env, .store x, h
  | env, .load x, h | env, .hint _ x _, h | env, .neg x, h | env, .control _ x, h =>
    allLitsLt_lowerByteShifts hb env (e := x) h
  | env, .tuple xs, h | env, .array xs, h | env, .construct _ _ _ xs, h
  | env, .constructAs _ _ _ xs, h | env, .record _ xs, h | env, .update _ xs, h
  | env, .builtin _ xs, h => allLitsLt_lowerByteShiftsList hb env h
  | env, .binary _ l r, h => by
    simp only [Peephole.lowerByteShifts, allLitsLt, Bool.and_eq_true] at h ⊢
    exact ⟨allLitsLt_lowerByteShifts hb env h.1, allLitsLt_lowerByteShifts hb env h.2⟩
  | env, .letValue p v b, h => by
    simp only [allLitsLt, Bool.and_eq_true] at h
    cases p <;> simp only [Peephole.lowerByteShifts, allLitsLt, Bool.and_eq_true] <;>
      exact ⟨allLitsLt_lowerByteShifts hb env h.1, allLitsLt_lowerByteShifts hb _ h.2⟩
  | env, .matchValue s arms, h => by
    simp only [Peephole.lowerByteShifts, allLitsLt, Bool.and_eq_true] at h ⊢
    exact ⟨allLitsLt_lowerByteShifts hb env h.1, allLitsLt_lowerByteShiftsArms hb env h.2⟩
  | env, .call nm targs xs, h => by
    simp only [Peephole.lowerByteShifts]
    have hxs' := allLitsLt_lowerByteShiftsList hb env h
    cases htr : Peephole.tryLowerByteShift env nm targs (Peephole.lowerByteShiftsList env xs) with
    | none => simpa [allLitsLt] using hxs'
    | some e' =>
      simp only [Option.getD_some]
      unfold Peephole.tryLowerByteShift at htr
      split at htr
      · next x' c' heq =>
        rw [heq] at hxs'; simp only [allLitsLtList, Bool.and_eq_true] at hxs'
        split at htr
        · cases hc : Peephole.extractU32Const? env c' with
          | none => simp [hc] at htr
          | some k =>
            rw [hc] at htr; simp only [Option.bind_some, Peephole.byteShrE] at htr
            split at htr
            · simp only [Option.some.injEq] at htr; subst htr; exact hxs'.1
            · simp only [Option.some.injEq] at htr; subst htr; exact allLitsLt_byteShuffleE hb hxs'.1
            · simp only [Option.some.injEq] at htr; subst htr; exact allLitsLt_byteShuffleE hb hxs'.1
            · simp only [Option.some.injEq] at htr; subst htr; exact allLitsLt_byteShuffleE hb hxs'.1
            · cases htr
        · split at htr
          · cases hc : Peephole.extractU32Const? env c' with
            | none => simp [hc] at htr
            | some k =>
              rw [hc] at htr; simp only [Option.bind_some, Peephole.byteShlE] at htr
              split at htr
              · simp only [Option.some.injEq] at htr; subst htr; exact hxs'.1
              · simp only [Option.some.injEq] at htr; subst htr; exact allLitsLt_byteShuffleE hb hxs'.1
              · simp only [Option.some.injEq] at htr; subst htr; exact allLitsLt_byteShuffleE hb hxs'.1
              · simp only [Option.some.injEq] at htr; subst htr; exact allLitsLt_byteShuffleE hb hxs'.1
              · cases htr
          · cases htr
      · cases htr
termination_by structural _ e _ => e

theorem allLitsLt_lowerByteShiftsList {bound : Nat} (hb : 0 < bound) :
    ∀ (env : Peephole.ConstEnv) {xs : List Expr},
      allLitsLtList bound xs = true → allLitsLtList bound (Peephole.lowerByteShiftsList env xs) = true
  | _, [], _ => rfl
  | env, x :: xs, h => by
    simp only [Peephole.lowerByteShiftsList, allLitsLtList, Bool.and_eq_true] at h ⊢
    exact ⟨allLitsLt_lowerByteShifts hb env h.1, allLitsLt_lowerByteShiftsList hb env h.2⟩
termination_by structural _ xs _ => xs

theorem allLitsLt_lowerByteShiftsArms {bound : Nat} (hb : 0 < bound) :
    ∀ (env : Peephole.ConstEnv) {arms : List (Pat × Expr)},
      allLitsLtArms bound arms = true → allLitsLtArms bound (Peephole.lowerByteShiftsArms env arms) = true
  | _, [], _ => rfl
  | env, (p, b) :: rest, h => by
    simp only [Peephole.lowerByteShiftsArms, allLitsLtArms, Bool.and_eq_true] at h ⊢
    exact ⟨allLitsLt_lowerByteShifts hb _ h.1, allLitsLt_lowerByteShiftsArms hb env h.2⟩
termination_by structural _ arms _ => arms

end

mutual

theorem literalsBounded_lowerByteShifts :
    ∀ (env : Peephole.ConstEnv) {e : Expr},
      literalsBounded e = true → literalsBounded (Peephole.lowerByteShifts env e) = true
  | _, .literal _, _ | _, .var _, _ | _, .global _ _, _ => rfl
  | env, .repeat x _, h | env, .index x _, h | env, .slice x _ _, h
  | env, .member x _, h | env, .project x _, h | env, .store x, h
  | env, .load x, h | env, .hint _ x _, h | env, .neg x, h | env, .control _ x, h =>
    literalsBounded_lowerByteShifts env (e := x) h
  | env, .tuple xs, h | env, .array xs, h | env, .construct _ _ _ xs, h
  | env, .constructAs _ _ _ xs, h | env, .record _ xs, h | env, .update _ xs, h
  | env, .builtin _ xs, h => literalsBounded_lowerByteShiftsList env h
  | env, .binary _ l r, h => by
    simp only [Peephole.lowerByteShifts, literalsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨literalsBounded_lowerByteShifts env h.1, literalsBounded_lowerByteShifts env h.2⟩
  | env, .letValue p v b, h => by
    simp only [literalsBounded, Bool.and_eq_true] at h
    cases p <;> simp only [Peephole.lowerByteShifts, literalsBounded, Bool.and_eq_true] <;>
      exact ⟨literalsBounded_lowerByteShifts env h.1, literalsBounded_lowerByteShifts _ h.2⟩
  | env, .matchValue s arms, h => by
    simp only [Peephole.lowerByteShifts, literalsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨literalsBounded_lowerByteShifts env h.1, literalsBounded_lowerByteShiftsArms env h.2⟩
  | env, .call nm targs xs, h => by
    simp only [Peephole.lowerByteShifts]
    have hxs' : literalsBoundedList (Peephole.lowerByteShiftsList env xs) = true :=
      literalsBounded_lowerByteShiftsList env (literalsBounded_call_args h)
    cases htr : Peephole.tryLowerByteShift env nm targs (Peephole.lowerByteShiftsList env xs) with
    | some e' =>
      simp only [Option.getD_some]
      unfold Peephole.tryLowerByteShift at htr
      split at htr
      · next x' c' heq =>
        rw [heq] at hxs'
        simp only [literalsBoundedList, Bool.and_eq_true] at hxs'
        split at htr
        · cases hc : Peephole.extractU32Const? env c' with
          | none => simp [hc] at htr
          | some k =>
            rw [hc] at htr; simp only [Option.bind_some, Peephole.byteShrE] at htr
            split at htr
            · simp only [Option.some.injEq] at htr; subst htr; exact hxs'.1
            · simp only [Option.some.injEq] at htr; subst htr; exact literalsBounded_byteShuffleE hxs'.1
            · simp only [Option.some.injEq] at htr; subst htr; exact literalsBounded_byteShuffleE hxs'.1
            · simp only [Option.some.injEq] at htr; subst htr; exact literalsBounded_byteShuffleE hxs'.1
            · cases htr
        · split at htr
          · cases hc : Peephole.extractU32Const? env c' with
            | none => simp [hc] at htr
            | some k =>
              rw [hc] at htr; simp only [Option.bind_some, Peephole.byteShlE] at htr
              split at htr
              · simp only [Option.some.injEq] at htr; subst htr; exact hxs'.1
              · simp only [Option.some.injEq] at htr; subst htr; exact literalsBounded_byteShuffleE hxs'.1
              · simp only [Option.some.injEq] at htr; subst htr; exact literalsBounded_byteShuffleE hxs'.1
              · simp only [Option.some.injEq] at htr; subst htr; exact literalsBounded_byteShuffleE hxs'.1
              · cases htr
          · cases htr
      · cases htr
    | none =>
      simp only [Option.getD_none]
      cases targs with
      | none => simpa [literalsBounded] using hxs'
      | some ts =>
        cases ts with
        | cons _ _ => simpa [literalsBounded] using hxs'
        | nil =>
          cases xs with
          | nil => rfl
          | cons x rest =>
            cases rest with
            | cons y rest2 =>
              simp only [Peephole.lowerByteShiftsList, literalsBounded, literalsBoundedList,
                Bool.and_eq_true] at hxs' ⊢
              exact hxs'
            | nil =>
              simp only [Peephole.lowerByteShiftsList, literalsBounded] at h ⊢
              cases h1 : (nm == "u32_of_field" || nm == "Prog::u32_of_field") with
              | true =>
                simp only [h1, ↓reduceIte, Bool.and_eq_true] at h ⊢
                exact ⟨allLitsLt_lowerByteShifts (by unfold natLimit; omega) env h.1,
                       literalsBounded_lowerByteShifts env h.2⟩
              | false =>
                simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases h2 : (nm == "UInt32::from_field") with
                | true =>
                  simp only [h2, ↓reduceIte, Bool.and_eq_true] at h ⊢
                  exact ⟨allLitsLt_lowerByteShifts (by unfold U32.base; omega) env h.1,
                         literalsBounded_lowerByteShifts env h.2⟩
                | false =>
                  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  exact literalsBounded_lowerByteShifts env h
termination_by structural _ e _ => e

theorem literalsBounded_lowerByteShiftsList :
    ∀ (env : Peephole.ConstEnv) {xs : List Expr},
      literalsBoundedList xs = true → literalsBoundedList (Peephole.lowerByteShiftsList env xs) = true
  | _, [], _ => rfl
  | env, x :: xs, h => by
    simp only [Peephole.lowerByteShiftsList, literalsBoundedList, Bool.and_eq_true] at h ⊢
    exact ⟨literalsBounded_lowerByteShifts env h.1, literalsBounded_lowerByteShiftsList env h.2⟩
termination_by structural _ xs _ => xs

theorem literalsBounded_lowerByteShiftsArms :
    ∀ (env : Peephole.ConstEnv) {arms : List (Pat × Expr)},
      literalsBoundedArms arms = true → literalsBoundedArms (Peephole.lowerByteShiftsArms env arms) = true
  | _, [], _ => rfl
  | env, (p, b) :: rest, h => by
    simp only [Peephole.lowerByteShiftsArms, literalsBoundedArms, Bool.and_eq_true] at h ⊢
    exact ⟨literalsBounded_lowerByteShifts _ h.1, literalsBounded_lowerByteShiftsArms env h.2⟩
termination_by structural _ arms _ => arms

end

section LowerByteShiftsEval

variable {F : Type} [Field F] [DecidableEq F]

private def pickSlotByte (b0 b1 b2 b3 : Nat) : Option Nat → Nat
  | some 0 => b0
  | some 1 => b1
  | some 2 => b2
  | some 3 => b3
  | _ => 0

/-- Invert `Peephole.byteShuffleE x [s0, s1, s2, s3]` for arbitrary (possibly heap-allocating!)
well-typed `x : u32Ty`. -/
private theorem evalExpr_byteShuffleE_inv_gen {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns)
    {Γ : TyEnv} {locals : Environment F Nat} {x : Expr}
    {s0 s1 s2 s3 : Option Nat} {h h' : Heap F} {r : SourceValue F}
    (hs0 : s0.all (· < 4) = true) (hs1 : s1.all (· < 4) = true)
    (hs2 : s2.all (· < 4) = true) (hs3 : s3.all (· < 4) = true)
    (hx : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ x u32Ty)
    (henv : EnvOk enums h h.length Γ locals)
    (ev : EvalExpr world [] locals (qualifyExprF F (Peephole.byteShuffleE x [s0, s1, s2, s3])) h r h') :
    ∃ vx b0 b1 b2 b3,
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
      EvalExpr world [] locals (qualifyExprF F x) h vx h' ∧
      isU32Val (U32.pack b0 b1 b2 b3) vx ∧
      isU32Val (U32.pack (pickSlotByte b0 b1 b2 b3 s0) (pickSlotByte b0 b1 b2 b3 s1)
        (pickSlotByte b0 b1 b2 b3 s2) (pickSlotByte b0 b1 b2 b3 s3)) r := by
  unfold Peephole.byteShuffleE Lower.letE Lower.callE Lower.litE Lower.vE at ev
  rw [qualifyExprF_letValue, qualifyExprF_call, qualifyExprF_letValue, qualifyExprF_call,
    qualifyExprF_call] at ev
  simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, Option.map_some, List.map_nil,
    List.map_cons, qualifyExprF_array, qualifyExprF_literal,
    TypedGadgets.qualifyName_u32_to_bytes, TypedGadgets.qualifyName_u8_from_fields,
    show qualifyName "UInt32::from_bytes" = "UInt32::from_bytes" from rfl] at ev
  obtain ⟨vb, h1, evTb, evRest1⟩ := evalExpr_let_bind_inv ev
  obtain ⟨vx, h0', evX, hfnTb⟩ := evalExpr_call1_inv evTb
  have hokX := evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hx henv evX
  obtain ⟨nx, hvx⟩ := (ValOk_u32 ..).mp hokX
  obtain ⟨rfl, rfl⟩ := spec.peep.to_bytes nx vx h0' vb h1 hvx hfnTb
  obtain ⟨vz, vw, h2, evZ, evRest2⟩ := evalExpr_let_tuple2_wild_inv evRest1
  obtain ⟨v0, v1, hz1, hz2, evL0, evL1, hfnZ⟩ := evalExpr_call2_inv evZ
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evL0
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evL1
  obtain ⟨rfl, a0, a1, _ha0, _ha1, hfa0, _hfa1, htupZ⟩ := spec.peep.u8_from_fields _ _ _ _ _ hfnZ
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htupZ
  obtain ⟨rfl, _⟩ := htupZ
  have ha0Zero : a0 = 0 := by
    have heq : ((0 : Nat) : F) = (a0 : F) := by simpa [Value.field.injEq] using hfa0
    exact (spec.fc.toU32Compatible (by unfold U32.base; change 0 < 3 * 4294967296; omega)
      (by unfold U32.base; change a0 < 3 * 4294967296; omega) heq).symm
  subst ha0Zero
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hvx
  obtain ⟨varr, h3, evArr, hfnFb⟩ := evalExpr_call1_inv evRest2
  obtain ⟨w0, w1, w2, w3, ha1, ha2, ha3, ev0, ev1, ev2, ev3, rfl⟩ := evalExpr_array4_inv evArr
  have evalSlot : ∀ (s : Option Nat) (hf : Heap F) (w : SourceValue F) (hf' : Heap F),
      EvalExpr world []
        (("__peep_z", Value.field ((0 : Nat) : F)) ::
          ("__peep_b", Value.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) ::
          locals)
        (qualifyExprF F (match s with | some idx => .index (.var "__peep_b") idx | none => .var "__peep_z"))
        hf w hf' →
      s.all (· < 4) = true →
      w = .field ((pickSlotByte b0 b1 b2 b3 s : Nat) : F) ∧ hf' = hf := by
    intro s hf w hf' evs hi
    cases s with
    | none =>
      rw [qualifyExprF_var] at evs
      obtain ⟨hlook, rfl⟩ := evalExpr_var_inv evs
      simp at hlook
      exact ⟨by simpa [pickSlotByte] using hlook.symm, rfl⟩
    | some idx =>
      rw [qualifyExprF_index, qualifyExprF_var] at evs
      obtain ⟨vv, evv, hproj⟩ := evalExpr_index_inv evs
      obtain ⟨hlook, rfl⟩ := evalExpr_var_inv evv
      simp at hlook; subst hlook
      simp only [Option.all_some, decide_eq_true_eq] at hi
      rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3) with rfl | rfl | rfl | rfl <;>
        · simp [Aiur.projectValue] at hproj
          exact ⟨by simpa [pickSlotByte] using hproj.symm, rfl⟩
  obtain ⟨rfl, rfl⟩ := evalSlot s0 _ w0 ha1 ev0 hs0
  obtain ⟨rfl, rfl⟩ := evalSlot s1 _ w1 ha2 ev1 hs1
  obtain ⟨rfl, rfl⟩ := evalSlot s2 _ w2 ha3 ev2 hs2
  obtain ⟨rfl, rfl⟩ := evalSlot s3 _ w3 h3 ev3 hs3
  have pickLt : ∀ s : Option Nat, pickSlotByte b0 b1 b2 b3 s < 256 := by
    intro s; cases s with
    | none => simp [pickSlotByte]
    | some idx => rcases idx with _ | _ | _ | _ | _ <;> simp [pickSlotByte] <;> omega
  have hU32Arr : isU32Val
      (U32.pack (pickSlotByte b0 b1 b2 b3 s0) (pickSlotByte b0 b1 b2 b3 s1)
        (pickSlotByte b0 b1 b2 b3 s2) (pickSlotByte b0 b1 b2 b3 s3))
      (.tuple [
        .field ((pickSlotByte b0 b1 b2 b3 s0 : Nat) : F),
        .field ((pickSlotByte b0 b1 b2 b3 s1 : Nat) : F),
        .field ((pickSlotByte b0 b1 b2 b3 s2 : Nat) : F),
        .field ((pickSlotByte b0 b1 b2 b3 s3 : Nat) : F)]) :=
    ⟨_, _, _, _, pickLt s0, pickLt s1, pickLt s2, pickLt s3, rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := spec.peep.from_bytes _ _ _ _ _ hU32Arr hfnFb
  exact ⟨_, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX,
    ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩, hU32Arr⟩

theorem evalExpr_tryLowerByteShift_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns)
    {env : Peephole.ConstEnv} {Γ : TyEnv} {locals : Environment F Nat}
    {nm : String} {xs : List Expr} {e' : Expr} {t : Lower.Ty} {h h' : Heap F} {r : SourceValue F}
    (htr : Peephole.tryLowerByteShift env nm (some []) xs = some e')
    (hlb : literalsBounded (.call nm (some []) xs) = true)
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ (.call nm (some []) xs) t)
    (henv : EnvOk enums h h.length Γ locals)
    (hce : ConstEnvOk env locals Γ)
    (ev : EvalExpr world [] locals (qualifyExprF F e') h r h') :
    EvalExpr world [] locals (qualifyExprF F (.call nm (some []) xs)) h r h' := by
  unfold Peephole.tryLowerByteShift at htr
  cases xs with
  | nil => cases htr
  | cons x rest =>
    cases rest with
    | nil => cases htr
    | cons c rest2 =>
      cases rest2 with
      | cons _ _ => cases htr
      | nil =>
        cases hty with | call hsig items =>
        cases items with | cons hx items1 =>
        cases items1 with | cons hc items2 =>
        cases items2
        have hlbArgs := literalsBounded_call_args hlb
        simp only [literalsBoundedList, Bool.and_eq_true] at hlbArgs
        dsimp only at htr
        split at htr
        · next hshr =>
          have hq := qualifyName_of_isShrName hshr
          rw [hq, sigsWithU32OfField_of_ne _ (by decide)] at hsig
          obtain ⟨hpt, rfl⟩ := hSigs.2.1 _ _ hsig
          simp only [List.cons.injEq, and_true] at hpt
          obtain ⟨rfl, rfl⟩ := hpt
          cases hcext : Peephole.extractU32Const? env c with
          | none => simp [hcext] at htr
          | some k =>
            rw [hcext] at htr; simp only [Option.bind_some, Peephole.byteShrE] at htr
            rw [qualifyExprF_call]
            simp only [Option.map_some, List.map_nil, List.map_cons, hq]
            have hinst : instanceName [] (qualified "u32_shr") (some []) = qualified "u32_shr" := by
              simp [instanceName, Instance.symbol]
            split at htr
            · next hk0 =>
              simp only [Option.some.injEq] at htr; subst htr
              have hokX := evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hx henv ev
              obtain ⟨nx, hnx⟩ := (ValOk_u32 ..).mp hokX
              obtain ⟨vc, evC, hvc⟩ := evalExpr_extractU32Const?_mk spec h' hcext hlbArgs.2.1 hc hce
              have hres : isU32Val (nx >>> (k % 32)) r := by rwa [hk0, Nat.shiftRight_zero]
              exact .call (.cons ev (.cons evC .nil))
                (by rw [hinst]; exact spec.shr_mk nx k r vc r h' hnx (hvc rfl) hres)
            · next hk8 =>
              simp only [Option.some.injEq] at htr; subst htr
              obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hres⟩ :=
                evalExpr_byteShuffleE_inv_gen hnd hHas hProv hLib spec hWT rfl rfl rfl rfl hx henv ev
              obtain ⟨vc, evC, hvc⟩ := evalExpr_extractU32Const?_mk spec h' hcext hlbArgs.2.1 hc hce
              have hpack : U32.pack b0 b1 b2 b3 >>> (k % 32) =
                  U32.pack (pickSlotByte b0 b1 b2 b3 (some 1)) (pickSlotByte b0 b1 b2 b3 (some 2))
                    (pickSlotByte b0 b1 b2 b3 (some 3)) (pickSlotByte b0 b1 b2 b3 none) := by
                rw [hk8]; exact Peephole.shr8_pack hb0 hb1 hb2 hb3
              rw [← hpack] at hres
              exact .call (.cons evX (.cons evC .nil))
                (by rw [hinst]; exact spec.shr_mk _ k vx vc r h' hvx (hvc rfl) hres)
            · next hk16 =>
              simp only [Option.some.injEq] at htr; subst htr
              obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hres⟩ :=
                evalExpr_byteShuffleE_inv_gen hnd hHas hProv hLib spec hWT rfl rfl rfl rfl hx henv ev
              obtain ⟨vc, evC, hvc⟩ := evalExpr_extractU32Const?_mk spec h' hcext hlbArgs.2.1 hc hce
              have hpack : U32.pack b0 b1 b2 b3 >>> (k % 32) =
                  U32.pack (pickSlotByte b0 b1 b2 b3 (some 2)) (pickSlotByte b0 b1 b2 b3 (some 3))
                    (pickSlotByte b0 b1 b2 b3 none) (pickSlotByte b0 b1 b2 b3 none) := by
                rw [hk16]; exact Peephole.shr16_pack hb0 hb1 hb2 hb3
              rw [← hpack] at hres
              exact .call (.cons evX (.cons evC .nil))
                (by rw [hinst]; exact spec.shr_mk _ k vx vc r h' hvx (hvc rfl) hres)
            · next hk24 =>
              simp only [Option.some.injEq] at htr; subst htr
              obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hres⟩ :=
                evalExpr_byteShuffleE_inv_gen hnd hHas hProv hLib spec hWT rfl rfl rfl rfl hx henv ev
              obtain ⟨vc, evC, hvc⟩ := evalExpr_extractU32Const?_mk spec h' hcext hlbArgs.2.1 hc hce
              have hpack : U32.pack b0 b1 b2 b3 >>> (k % 32) =
                  U32.pack (pickSlotByte b0 b1 b2 b3 (some 3)) (pickSlotByte b0 b1 b2 b3 none)
                    (pickSlotByte b0 b1 b2 b3 none) (pickSlotByte b0 b1 b2 b3 none) := by
                rw [hk24]; exact Peephole.shr24_pack hb0 hb1 hb2 hb3
              rw [← hpack] at hres
              exact .call (.cons evX (.cons evC .nil))
                (by rw [hinst]; exact spec.shr_mk _ k vx vc r h' hvx (hvc rfl) hres)
            · cases htr
        · split at htr
          · next hshl =>
            have hq := qualifyName_of_isShlName hshl
            rw [hq, sigsWithU32OfField_of_ne _ (by decide)] at hsig
            obtain ⟨hpt, rfl⟩ := hSigs.2.2.1 _ _ hsig
            simp only [List.cons.injEq, and_true] at hpt
            obtain ⟨rfl, rfl⟩ := hpt
            cases hcext : Peephole.extractU32Const? env c with
            | none => simp [hcext] at htr
            | some k =>
              rw [hcext] at htr; simp only [Option.bind_some, Peephole.byteShlE] at htr
              rw [qualifyExprF_call]
              simp only [Option.map_some, List.map_nil, List.map_cons, hq]
              have hinst : instanceName [] (qualified "u32_shl") (some []) = qualified "u32_shl" := by
                simp [instanceName, Instance.symbol]
              split at htr
              · next hk0 =>
                simp only [Option.some.injEq] at htr; subst htr
                have hokX := evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hx henv ev
                obtain ⟨nx, hnx⟩ := (ValOk_u32 ..).mp hokX
                obtain ⟨vc, evC, hvc⟩ := evalExpr_extractU32Const?_mk spec h' hcext hlbArgs.2.1 hc hce
                have hres : isU32Val ((nx <<< (k % 32)) % U32.base) r := by
                  rwa [hk0, Nat.shiftLeft_zero, Nat.mod_eq_of_lt (isU32Val_lt hnx)]
                exact .call (.cons ev (.cons evC .nil))
                  (by rw [hinst]; exact spec.shl_mk nx k r vc r h' hnx (hvc rfl) hres)
              · next hk8 =>
                simp only [Option.some.injEq] at htr; subst htr
                obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hres⟩ :=
                  evalExpr_byteShuffleE_inv_gen hnd hHas hProv hLib spec hWT rfl rfl rfl rfl hx henv ev
                obtain ⟨vc, evC, hvc⟩ := evalExpr_extractU32Const?_mk spec h' hcext hlbArgs.2.1 hc hce
                have hpack : (U32.pack b0 b1 b2 b3 <<< (k % 32)) % U32.base =
                    U32.pack (pickSlotByte b0 b1 b2 b3 none) (pickSlotByte b0 b1 b2 b3 (some 0))
                      (pickSlotByte b0 b1 b2 b3 (some 1)) (pickSlotByte b0 b1 b2 b3 (some 2)) := by
                  rw [hk8]; exact Peephole.shl8_pack hb0 hb1 hb2 hb3
                rw [← hpack] at hres
                exact .call (.cons evX (.cons evC .nil))
                  (by rw [hinst]; exact spec.shl_mk _ k vx vc r h' hvx (hvc rfl) hres)
              · next hk16 =>
                simp only [Option.some.injEq] at htr; subst htr
                obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hres⟩ :=
                  evalExpr_byteShuffleE_inv_gen hnd hHas hProv hLib spec hWT rfl rfl rfl rfl hx henv ev
                obtain ⟨vc, evC, hvc⟩ := evalExpr_extractU32Const?_mk spec h' hcext hlbArgs.2.1 hc hce
                have hpack : (U32.pack b0 b1 b2 b3 <<< (k % 32)) % U32.base =
                    U32.pack (pickSlotByte b0 b1 b2 b3 none) (pickSlotByte b0 b1 b2 b3 none)
                      (pickSlotByte b0 b1 b2 b3 (some 0)) (pickSlotByte b0 b1 b2 b3 (some 1)) := by
                  rw [hk16]; exact Peephole.shl16_pack hb0 hb1 hb2 hb3
                rw [← hpack] at hres
                exact .call (.cons evX (.cons evC .nil))
                  (by rw [hinst]; exact spec.shl_mk _ k vx vc r h' hvx (hvc rfl) hres)
              · next hk24 =>
                simp only [Option.some.injEq] at htr; subst htr
                obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hres⟩ :=
                  evalExpr_byteShuffleE_inv_gen hnd hHas hProv hLib spec hWT rfl rfl rfl rfl hx henv ev
                obtain ⟨vc, evC, hvc⟩ := evalExpr_extractU32Const?_mk spec h' hcext hlbArgs.2.1 hc hce
                have hpack : (U32.pack b0 b1 b2 b3 <<< (k % 32)) % U32.base =
                    U32.pack (pickSlotByte b0 b1 b2 b3 none) (pickSlotByte b0 b1 b2 b3 none)
                      (pickSlotByte b0 b1 b2 b3 none) (pickSlotByte b0 b1 b2 b3 (some 0)) := by
                  rw [hk24]; exact Peephole.shl24_pack hb0 hb1 hb2 hb3
                rw [← hpack] at hres
                exact .call (.cons evX (.cons evC .nil))
                  (by rw [hinst]; exact spec.shl_mk _ k vx vc r h' hvx (hvc rfl) hres)
              · cases htr
          · cases htr

private theorem lowerByteShiftsArms_eq_map (env : Peephole.ConstEnv) (arms : List (Pat × Expr)) :
    Peephole.lowerByteShiftsArms env arms =
      arms.map fun arm => (arm.1, Peephole.lowerByteShifts (Peephole.envRemove (Peephole.patBoundNames arm.1) env) arm.2) := by
  induction arms with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨p, b⟩; simp [Peephole.lowerByteShiftsArms, ih]

mutual

/-- **Phase 2 (`Peephole.lowerByteShifts`) Backward Soundness!** -/
theorem evalExpr_lowerByteShifts_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ (env : Peephole.ConstEnv) {Γ : TyEnv} {locals : Environment F Nat}
      {e : Expr} {t : Lower.Ty} {h h' : Heap F} {r : SourceValue F},
      literalsBounded e = true →
      HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e t →
      EnvOk enums h h.length Γ locals →
      ConstEnvOk env locals Γ →
      EvalExpr world [] locals (qualifyExprF F (Peephole.lowerByteShifts env e)) h r h' →
      EvalExpr world [] locals (qualifyExprF F e) h r h'
  | _, _, _, _, _, _, _, _, _, .literal, _, _, ev => ev
  | _, _, _, _, _, _, _, _, _, .var _, _, _, ev => ev
  | env, _, _, _, _, _, _, _, hlb, .tuple items, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple evs =>
      exact .tuple (evalArgs_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlb items henv hce evs)
  | env, _, _, _, _, _, _, _, hlb, .array _ items, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array evs =>
      exact .array (evalArgs_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlb items henv hce evs)
  | env, _, _, _, _, _, _, _, hlb, .repeat hx, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item =>
      exact .repeat (evalExpr_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlb hx henv hce item)
  | env, _, _, _, _, _, _, _, hlb, .index hx, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp =>
      exact .index (evalExpr_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlb hx henv hce item) hp
  | env, _, _, _, _, _, _, _, hlb, .project hx _, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp =>
      exact .project (evalExpr_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlb hx henv hce item) hp
  | env, _, _, _, _, _, _, _, hlb, .slice _ hx, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs =>
      exact .slice (evalExpr_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlb hx henv hce item) hs
  | env, _, _, _, _, _, _, _, hlb, .construct _ _ _ _ _ items, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct evs =>
      exact .construct (evalArgs_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlb items henv hce evs)
  | env, _, _, _, _, _, _, _, hlb, .builtin items, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin evs ha =>
      exact .builtin (evalArgs_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlb items henv hce evs) ha
  | env, _, _, _, _, _, _, _, hlb, .store hx, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item =>
      exact .store (evalExpr_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlb hx henv hce item)
  | env, _, _, _, _, _, _, _, hlb, .load hx, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl =>
      exact .load (evalExpr_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlb hx henv hce item) hl
  | env, _, _, _, _, _, _, _, hlb, .hint _ hx, henv, hce, ev => by
    simp only [literalsBounded] at hlb
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht =>
      exact .hint (evalExpr_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlb hx henv hce item) ht
  | env, _, _, _, _, _, _, _, hlb, .neg hx, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop =>
      exact .neg (evalExpr_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlb hx henv hce item) hop
  | env, _, _, _, _, _, _, _, hlb, .binary hl hr, henv, hce, ev => by
    simp only [literalsBounded, Bool.and_eq_true] at hlb
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR hop =>
      have evL' := evalExpr_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlb.1 hl henv hce evL
      have hext := evL'.heap_extends
      have evR' := evalExpr_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlb.2 hr
        (henv.mono hext hext.length_le) hce evR
      exact .binary evL' evR' hop
  | env, Γ, locals, .call nm (some []) xs, t, h, h', r, hlb, .call hsig items, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts] at ev
    have hlbXs := literalsBounded_call_args hlb
    have hlbXs' := literalsBounded_lowerByteShiftsList env hlbXs
    have htyCall' : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ
        (.call nm (some []) (Peephole.lowerByteShiftsList env xs)) t :=
      .call hsig (hasTy_lowerByteShiftsList hSigs env items)
    have evCall' : EvalExpr world [] locals
        (qualifyExprF F (.call nm (some []) (Peephole.lowerByteShiftsList env xs))) h r h' := by
      cases htr : Peephole.tryLowerByteShift env nm (some []) (Peephole.lowerByteShiftsList env xs) with
      | none => simpa [htr] using ev
      | some e' =>
        rw [htr, Option.getD_some] at ev
        have hlbCall' : literalsBounded (.call nm (some []) (Peephole.lowerByteShiftsList env xs)) = true := by
          unfold Peephole.tryLowerByteShift at htr
          split at htr
          · next x' c' heq => rw [heq]; simpa [literalsBounded, heq] using hlbXs'
          · cases htr
        exact evalExpr_tryLowerByteShift_backward hnd hHas hProv hLib spec hWT hSigs
          htr hlbCall' htyCall' henv hce ev
    rw [qualifyExprF_call] at evCall' ⊢
    cases evCall' with | call evArgs hfn =>
      exact .call
        (evalArgs_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlbXs items henv hce evArgs) hfn
  | env, Γ, locals, .letValue p v b, _, h, h', r, hlb, .letValue (tx := tv) (Δ := Δ) hv hp hb,
      henv, hce, ev => by
    simp only [literalsBounded, Bool.and_eq_true] at hlb
    cases p with
    | bind nm =>
      cases hp
      simp only [Peephole.lowerByteShifts] at ev
      rw [qualifyExprF_letValue] at ev ⊢
      cases ev with | letValue evV' hm evB' =>
        rename_i inp _ _
        have evV := evalExpr_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlb.1 hv henv hce evV'
        have hokV := evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hv henv evV
        have hext := evV.heap_extends
        have hbs := patHasTy_matchPattern .bind hokV hm
        have henvB := envOk_append hbs (henv.mono hext hext.length_le)
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
        subst hm
        have hceB : ConstEnvOk
            (match Peephole.extractU32Const? env (Peephole.lowerByteShifts env v) with
             | some k => (nm, k) :: Peephole.envRemove [nm] env
             | none => Peephole.envRemove [nm] env)
            ([(nm, inp)] ++ locals) ([(nm, tv)] ++ Γ) := by
          cases hcext : Peephole.extractU32Const? env (Peephole.lowerByteShifts env v) with
          | none =>
            exact constEnvOk_envRemove (by simp) (by simp) hce
          | some k =>
            refine constEnvOk_cons_val hce fun htv => ?_
            subst htv
            have hlbV' := literalsBounded_lowerByteShifts env hlb.1
            have htyV' := hasTy_lowerByteShifts hSigs env hv
            exact (evalExpr_extractU32Const?_sound spec hcext hlbV' htyV' hce evV').1
        exact .letValue evV (by simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
          World.matchPattern, matchPatternWith])
          (evalExpr_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs _ hlb.2 hb henvB hceB evB')
    | wildcard | literal _ | tuple _ | array _ | construct _ _ _ =>
      simp only [Peephole.lowerByteShifts] at ev
      rw [qualifyExprF_letValue] at ev ⊢
      cases ev with | letValue evV' hm evB' =>
        rename_i _ _ bs
        have evV := evalExpr_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlb.1 hv henv hce evV'
        have hokV := evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hv henv evV
        have hext := evV.heap_extends
        have hbs := patHasTy_matchPattern hp hokV hm
        have henvB := envOk_append hbs (henv.mono hext hext.length_le)
        have hdomB := matchPattern_names_of_simple hp.isSimple hm
        have hceB := constEnvOk_envRemove hdomB hp.dom_eq hce
        rw [patBoundVars_eq_patBoundNames hp.isSimple] at hceB
        exact .letValue evV hm
          (evalExpr_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs _ hlb.2 hb henvB hceB evB')
    | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => cases hp
  | env, Γ, locals, .matchValue s arms, _, h, h', r, hlb, .matchValue hs harms, henv, hce, ev => by
    simp only [literalsBounded, Bool.and_eq_true] at hlb
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | matchValue evS' hsel evB' =>
      rename_i _ _ bindings _
      have evS := evalExpr_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlb.1 hs henv hce evS'
      have hokS := evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hs henv evS
      have hext := evS.heap_extends
      rw [map_qualifyArmsF, lowerByteShiftsArms_eq_map, List.map_map] at hsel
      have hsel' : SourceSemantics.selectArm world [] _ _
          (arms.map fun arm => (qualifyPatF F arm.1,
            qualifyExprF F (Peephole.lowerByteShifts (Peephole.envRemove (Peephole.patBoundNames arm.1) env) arm.2))) =
          .ok (some (bindings, _)) := hsel
      obtain ⟨p, b, hmem, rfl, hm, hselOrig⟩ :=
        selectArm_mapBody (fun p b => Peephole.lowerByteShifts (Peephole.envRemove (Peephole.patBoundNames p) env) b) hsel'
      obtain ⟨Δ, hp, hb⟩ := harms.mem hmem
      have hlbB := literalsBounded_mem_arms hlb.2 hmem
      have hbs := patHasTy_matchPattern hp hokS hm
      have henvB := envOk_append hbs (henv.mono hext hext.length_le)
      have hdomB := matchPattern_names_of_simple hp.isSimple hm
      have hceB : ConstEnvOk (Peephole.envRemove (Peephole.patBoundNames p) env) (bindings ++ locals) (Δ ++ Γ) := by
        rw [← patBoundVars_eq_patBoundNames hp.isSimple]
        exact constEnvOk_envRemove hdomB hp.dom_eq hce
      rw [← map_qualifyArmsF] at hselOrig
      exact .matchValue evS hselOrig
        (evalExpr_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs _ hlbB hb henvB hceB evB')
termination_by _ _ _ e _ _ _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

theorem evalArgs_lowerByteShifts_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ (env : Peephole.ConstEnv) {Γ : TyEnv} {locals : Environment F Nat}
      {xs : List Expr} {ts : List Lower.Ty} {h h' : Heap F} {vs : List (SourceValue F)},
      literalsBoundedList xs = true →
      HasTyList (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ xs ts →
      EnvOk enums h h.length Γ locals →
      ConstEnvOk env locals Γ →
      EvalArgs world [] locals ((Peephole.lowerByteShiftsList env xs).map (qualifyExprF F)) h vs h' →
      EvalArgs world [] locals (xs.map (qualifyExprF F)) h vs h'
  | _, _, _, _, _, _, _, _, _, .nil, _, _, ev => by cases ev; exact .nil
  | env, _, _, _, _, _, _, _, hlb, .cons hd tl, henv, hce, ev => by
    simp only [literalsBoundedList, Bool.and_eq_true] at hlb
    cases ev with | cons evH evT =>
      have evH' := evalExpr_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlb.1 hd henv hce evH
      have hext := evH'.heap_extends
      exact .cons evH'
        (evalArgs_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs env hlb.2 tl
          (henv.mono hext hext.length_le) hce evT)
termination_by _ _ _ xs _ _ _ _ _ _ _ _ _ => sizeOf xs

end

end LowerByteShiftsEval

/-! ### Part 6C: Phase 1 (`Peephole.fuseExpr`) Syntactic, Typing, & Backward Soundness -/

section FuseExprHelpers

theorem matchAdd_eq {e a b : Expr} (h : Peephole.matchAdd e = some (a, b)) :
    e = .call "UInt32::add" (some []) [a, b] := by
  unfold Peephole.matchAdd at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  · cases h

theorem matchXor_eq {e a b : Expr} (h : Peephole.matchXor e = some (a, b)) :
    e = .call "UInt32::xor" (some []) [a, b] := by
  unfold Peephole.matchXor at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  · cases h

theorem matchOr_eq {e a b : Expr} (h : Peephole.matchOr e = some (a, b)) :
    e = .call "UInt32::or" (some []) [a, b] := by
  unfold Peephole.matchOr at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  · cases h

theorem matchShiftConst_inv {env : Peephole.ConstEnv} {e x : Expr} {isR : Bool} {k : Nat}
    (h : Peephole.matchShiftConst env e = some (isR, x, k)) :
    ∃ nm c k0,
      e = .call nm (some []) [x, c] ∧
      Peephole.extractU32Const? env c = some k0 ∧
      k = k0 % 32 ∧
      ((isR = true ∧ Peephole.isShrName nm = true) ∨
       (isR = false ∧ Peephole.isShlName nm = true)) := by
  unfold Peephole.matchShiftConst at h; split at h
  · next nm a c =>
    split at h
    · next hshr =>
      cases hc : Peephole.extractU32Const? env c with
      | none => simp [hc] at h
      | some k0 =>
        rw [hc] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨nm, c, k0, rfl, hc, rfl, Or.inl ⟨rfl, hshr⟩⟩
    · split at h
      · next hshl =>
        cases hc : Peephole.extractU32Const? env c with
        | none => simp [hc] at h
        | some k0 =>
          rw [hc] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨nm, c, k0, rfl, hc, rfl, Or.inr ⟨rfl, hshl⟩⟩
      · cases h
  · cases h

theorem matchRotPair_inv {env : Peephole.ConstEnv} {e1 e2 x : Expr} {kShr kShl : Nat}
    (h : Peephole.matchRotPair env e1 e2 = some (x, kShr, kShl)) :
    Peephole.isHeapPure x = true ∧
    ((Peephole.matchShiftConst env e1 = some (true, x, kShr) ∧
      Peephole.matchShiftConst env e2 = some (false, x, kShl)) ∨
     (Peephole.matchShiftConst env e1 = some (false, x, kShl) ∧
      Peephole.matchShiftConst env e2 = some (true, x, kShr))) := by
  unfold Peephole.matchRotPair at h; split at h
  · next x1 k1 x2 k2 h1 h2 =>
    split at h
    · next hcond =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond; obtain ⟨rfl, hp⟩ := hcond
      exact ⟨hp, Or.inl ⟨h1, h2⟩⟩
    · cases h
  · next x1 k1 x2 k2 h1 h2 =>
    split at h
    · next hcond =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond; obtain ⟨rfl, hp⟩ := hcond
      exact ⟨hp, Or.inr ⟨h1, h2⟩⟩
    · cases h
  · cases h

theorem rotrFnOf?_inv {kShr kShl : Nat} {nm : String}
    (h : Peephole.rotrFnOf? kShr kShl = some nm) :
    (kShr = 16 ∧ kShl = 16 ∧ nm = "UInt32::rotr16") ∨
    (kShr = 8 ∧ kShl = 24 ∧ nm = "UInt32::rotr8") := by
  unfold Peephole.rotrFnOf? at h; split at h
  · simp only [Option.some.injEq] at h; exact Or.inl ⟨rfl, rfl, h.symm⟩
  · simp only [Option.some.injEq] at h; exact Or.inr ⟨rfl, rfl, h.symm⟩
  · cases h

theorem xorRotrFnOf?_inv {kShr kShl : Nat} {nm : String}
    (h : Peephole.xorRotrFnOf? kShr kShl = some nm) :
    (kShr = 12 ∧ kShl = 20 ∧ nm = "UInt32::xor_rotr12") ∨
    (kShr = 7 ∧ kShl = 25 ∧ nm = "UInt32::xor_rotr7") := by
  unfold Peephole.xorRotrFnOf? at h; split at h
  · simp only [Option.some.injEq] at h; exact Or.inl ⟨rfl, rfl, h.symm⟩
  · simp only [Option.some.injEq] at h; exact Or.inr ⟨rfl, rfl, h.symm⟩
  · cases h

theorem isVarPair_inv {a b : String} {o1 o2 : Expr}
    (h : Peephole.isVarPair a b o1 o2 = true) :
    (o1 = .var a ∧ o2 = .var b) ∨ (o1 = .var b ∧ o2 = .var a) := by
  simp only [Peephole.isVarPair, Lower.vE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- Helper: `hasBoundVar` on a `tryFuseCall` result is a subset of the original args' bound vars. -/
theorem hasBoundVar_tryFuseCall_sub {env : Peephole.ConstEnv} {nm : String}
    {targs : Option (List Lower.Ty)} {xs : List Expr} {e' : Expr} {v : String}
    (htr : Peephole.tryFuseCall env nm targs xs = some e')
    (hb : hasBoundVar v e' = true) :
    hasBoundVarList v xs = true := by
  unfold Peephole.tryFuseCall at htr; split at htr
  · next a b =>
    split at htr
    · cases ha : Peephole.matchAdd a with
      | some pab =>
        rcases pab with ⟨x, y⟩; rw [ha] at htr; simp only [Option.some.injEq] at htr; subst htr
        rw [matchAdd_eq ha]
        simp only [Lower.callE, hasBoundVar, hasBoundVarList, Bool.or_false, Bool.or_eq_true] at hb ⊢
        rcases hb with hx | hy | hbb
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr hy)
        · exact Or.inr hbb
      | none =>
        rw [ha] at htr; dsimp only at htr
        cases hbm : Peephole.matchAdd b with
        | none => simp [hbm] at htr
        | some pyz =>
          rcases pyz with ⟨y, z⟩; rw [hbm] at htr; simp only [Option.some.injEq] at htr; subst htr
          rw [matchAdd_eq hbm]
          simp only [Lower.callE, hasBoundVar, hasBoundVarList, Bool.or_false, Bool.or_eq_true] at hb ⊢
          rcases hb with ha' | hy | hz
          · exact Or.inl ha'
          · exact Or.inr (Or.inl hy)
          · exact Or.inr (Or.inr hz)
    · split at htr
      · cases hr : Peephole.matchRotPair env a b with
        | none => simp [hr] at htr
        | some tr =>
          rcases tr with ⟨x, k1, k2⟩; rw [hr] at htr; dsimp only at htr
          have ⟨_, hpair⟩ := matchRotPair_inv hr
          have hxIn : hasBoundVar v x = true → hasBoundVarList v [a, b] = true := by
            intro hvx
            rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              · obtain ⟨_, _, _, rfl, _, _, _⟩ := matchShiftConst_inv h1
                simp [hasBoundVarList, hasBoundVar, hvx]
          cases hrot : Peephole.rotrFnOf? k1 k2 with
          | some rnm =>
            rw [hrot] at htr; simp only [Option.some.injEq] at htr; subst htr
            simp only [Lower.callE, hasBoundVar, hasBoundVarList, Bool.or_false] at hb
            exact hxIn hb
          | none =>
            rw [hrot] at htr; dsimp only at htr
            cases hxr : Peephole.xorRotrFnOf? k1 k2 with
            | none => simp [hxr] at htr
            | some xfn =>
              cases hxor : Peephole.matchXor x with
              | none => simp [hxr, hxor] at htr
              | some puv =>
                rcases puv with ⟨u, w⟩; rw [hxr, hxor] at htr
                simp only [Option.some.injEq] at htr; subst htr
                simp only [Lower.callE, hasBoundVar, hasBoundVarList, Bool.or_false] at hb
                exact hxIn (by rw [matchXor_eq hxor]; simpa [hasBoundVar, hasBoundVarList] using hb)
      · split at htr
        · cases b with
          | var vn =>
            dsimp only at htr
            cases hl : env.lookup vn with
            | none => simp [hl] at htr
            | some k =>
              rw [hl] at htr; simp only [Option.some.injEq] at htr; subst htr
              simp only [Lower.callE, Lower.litE, hasBoundVar, hasBoundVarList, Bool.or_false] at hb ⊢
              exact hb
          | _ => cases htr
        · cases htr
  · cases htr

/-- Helper: `hasBoundVar` on a `tryFuseLet` result is a subset of `.letValue (.bind nm) val body`. -/
theorem hasBoundVar_tryFuseLet_sub {env : Peephole.ConstEnv} {nm : String} {val body e' : Expr} {v : String}
    (htr : Peephole.tryFuseLet env nm val body = some e')
    (hb : hasBoundVar v e' = true) :
    hasBoundVar v (.letValue (.bind nm) val body) = true := by
  have ofVal : hasBoundVar v val = true → hasBoundVar v (.letValue (.bind nm) val body) = true :=
    fun h => by simp [hasBoundVar, h]
  have ofBody : hasBoundVar v body = true → hasBoundVar v (.letValue (.bind nm) val body) = true :=
    fun h => by simp [hasBoundVar, h]
  unfold Peephole.tryFuseLet at htr
  cases h1 : Peephole.tryDropDeadConst env nm val body with
  | some e =>
    rw [h1] at htr; simp only [Option.some.injEq] at htr; subst htr
    unfold Peephole.tryDropDeadConst at h1
    cases hc : Peephole.extractU32Const? env val with
    | none => simp [hc] at h1
    | some _ =>
      rw [hc] at h1; dsimp only at h1; split at h1
      · simp only [Option.some.injEq] at h1; subst h1; exact ofBody hb
      · cases h1
  | none =>
    rw [h1] at htr
    cases h2 : Peephole.tryFuseLetAdd3 nm val body with
    | some e =>
      rw [h2] at htr; simp only [Option.some.injEq] at htr; subst htr
      unfold Peephole.tryFuseLetAdd3 at h2
      cases ha : Peephole.matchAdd val with
      | none => simp [ha] at h2
      | some pab =>
        rcases pab with ⟨a, b⟩; rw [ha] at h2; dsimp only at h2
        have hval := matchAdd_eq ha
        split at h2
        · next y rhs rest =>
          cases hr : Peephole.matchAdd rhs with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            have hrhs := matchAdd_eq hr
            split at h2
            · simp only [Option.some.injEq] at h2; subst h2
              rw [hval, hrhs]
              simp only [Lower.letE, Lower.callE, hasBoundVar, hasBoundVarList, patBoundVars,
                Bool.or_false, Bool.or_eq_true] at hb ⊢
              rcases hb with (hy | (ha' | hb' | hq')) | hrest
              · exact Or.inr (Or.inl (Or.inl hy))
              · exact Or.inl (Or.inr (Or.inl ha'))
              · exact Or.inl (Or.inr (Or.inr hb'))
              · exact Or.inr (Or.inl (Or.inr (Or.inr hq')))
              · exact Or.inr (Or.inr hrest)
            · split at h2
              · simp only [Option.some.injEq] at h2; subst h2
                rw [hval, hrhs]
                simp only [Lower.letE, Lower.callE, hasBoundVar, hasBoundVarList, patBoundVars,
                  Bool.or_false, Bool.or_eq_true] at hb ⊢
                rcases hb with (hy | (hp' | ha' | hb')) | hrest
                · exact Or.inr (Or.inl (Or.inl hy))
                · exact Or.inr (Or.inl (Or.inr (Or.inl hp')))
                · exact Or.inl (Or.inr (Or.inl ha'))
                · exact Or.inl (Or.inr (Or.inr hb'))
                · exact Or.inr (Or.inr hrest)
              · cases h2
        · cases hr : Peephole.matchAdd body with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            have hbody := matchAdd_eq hr
            split at h2
            · simp only [Option.some.injEq] at h2; subst h2
              rw [hval, hbody]
              simp only [Lower.callE, hasBoundVar, hasBoundVarList, Bool.or_false, Bool.or_eq_true] at hb ⊢
              rcases hb with ha' | hb' | hq'
              · exact Or.inl (Or.inr (Or.inl ha'))
              · exact Or.inl (Or.inr (Or.inr hb'))
              · exact Or.inr (Or.inr hq')
            · split at h2
              · simp only [Option.some.injEq] at h2; subst h2
                rw [hval, hbody]
                simp only [Lower.callE, hasBoundVar, hasBoundVarList, Bool.or_false, Bool.or_eq_true] at hb ⊢
                rcases hb with hp' | ha' | hb'
                · exact Or.inr (Or.inl hp')
                · exact Or.inl (Or.inr (Or.inl ha'))
                · exact Or.inl (Or.inr (Or.inr hb'))
              · cases h2
    | none =>
      rw [h2] at htr
      cases h3 : Peephole.tryFuseLetRotr env nm val body with
      | some e =>
        rw [h3] at htr; simp only [Option.some.injEq] at htr; subst htr
        unfold Peephole.tryFuseLetRotr at h3
        cases hs1 : Peephole.matchShiftConst env val with
        | none => simp [hs1] at h3
        | some t1 =>
          rcases t1 with ⟨d1, x1, k1⟩; rw [hs1] at h3; dsimp only at h3
          obtain ⟨_, _, _, hval, _, _, _⟩ := matchShiftConst_inv hs1
          split at h3
          · cases h3
          · split at h3
            · next s2 val2 body2 =>
              split at h3
              · cases h3
              · cases hs2 : Peephole.matchShiftConst env val2 with
                | none => simp [hs2] at h3
                | some t2 =>
                  rcases t2 with ⟨d2, x2, k2⟩; rw [hs2] at h3; dsimp only at h3
                  split at h3
                  · cases h3
                  · cases hrot : Peephole.rotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                    | none => simp [hrot] at h3
                    | some rnm =>
                      rw [hrot] at h3; dsimp only at h3
                      split at h3
                      · next y rhs rest =>
                        cases hor : Peephole.matchOr rhs with
                        | none => simp [hor] at h3
                        | some _ =>
                          rw [hor] at h3; dsimp only at h3; split at h3
                          · simp only [Option.some.injEq] at h3; subst h3
                            rw [hval]
                            simp only [Lower.letE, Lower.callE, hasBoundVar, hasBoundVarList,
                              patBoundVars, Bool.or_false, Bool.or_eq_true] at hb ⊢
                            rcases hb with (hy | hx1) | hrest
                            · exact Or.inr (Or.inr (Or.inl (Or.inl hy)))
                            · exact Or.inl (Or.inr (Or.inl hx1))
                            · exact Or.inr (Or.inr (Or.inr hrest))
                          · cases h3
                      · cases hor : Peephole.matchOr body2 with
                        | none => simp [hor] at h3
                        | some _ =>
                          rw [hor] at h3; dsimp only at h3; split at h3
                          · simp only [Option.some.injEq] at h3; subst h3
                            simp only [Lower.callE, hasBoundVar, hasBoundVarList, Bool.or_false] at hb
                            exact ofVal (by rw [hval]; simp [hasBoundVar, hasBoundVarList, hb])
                          · cases h3
            · cases h3
      | none =>
        rw [h3] at htr
        cases h4 : Peephole.tryFuseLetXorRotr4 env nm val body with
        | some e =>
          rw [h4] at htr; simp only [Option.some.injEq] at htr; subst htr
          unfold Peephole.tryFuseLetXorRotr4 at h4; split at h4
          · next a b s1 val1 s2 val2 body2 hx =>
            have hval := matchXor_eq hx
            split at h4
            · cases h4
            · split at h4
              · next d1 _ k1 d2 _ k2 _ _ =>
                split at h4
                · cases h4
                · dsimp only at h4
                  cases hxr : Peephole.xorRotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                  | none => simp [hxr] at h4
                  | some xfn =>
                    rw [hxr] at h4; dsimp only at h4
                    split at h4
                    · next y rhs rest =>
                      cases hor : Peephole.matchOr rhs with
                      | none => simp [hor] at h4
                      | some _ =>
                        rw [hor] at h4; dsimp only at h4; split at h4
                        · simp only [Option.some.injEq] at h4; subst h4
                          rw [hval]
                          simp only [Lower.letE, Lower.callE, hasBoundVar, hasBoundVarList,
                            patBoundVars, Bool.or_false, Bool.or_eq_true] at hb ⊢
                          rcases hb with (hy | (ha' | hb')) | hrest
                          · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hy))))
                          · exact Or.inl (Or.inr (Or.inl ha'))
                          · exact Or.inl (Or.inr (Or.inr hb'))
                          · exact Or.inr (Or.inr (Or.inr (Or.inr hrest)))
                        · cases h4
                    · cases hor : Peephole.matchOr body2 with
                      | none => simp [hor] at h4
                      | some _ =>
                        rw [hor] at h4; dsimp only at h4; split at h4
                        · simp only [Option.some.injEq] at h4; subst h4
                          simp only [Lower.callE, hasBoundVar, hasBoundVarList, Bool.or_false] at hb
                          exact ofVal (by rw [hval]; simpa [hasBoundVar, hasBoundVarList] using hb)
                        · cases h4
              · cases h4
          · cases h4
        | none =>
          rw [h4] at htr
          unfold Peephole.tryFuseLetXorRotrHalf at htr
          cases hx : Peephole.matchXor val with
          | none => simp [hx] at htr
          | some pab =>
            rcases pab with ⟨a, b⟩; rw [hx] at htr; dsimp only at htr
            have hval := matchXor_eq hx
            split at htr
            · next y rhs rest =>
              cases hor : Peephole.matchOr rhs with
              | none => simp [hor] at htr
              | some pe =>
                rcases pe with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨_, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr; split at htr
                  · cases htr
                  · cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      rw [hval]
                      simp only [Lower.letE, Lower.callE, hasBoundVar, hasBoundVarList,
                        patBoundVars, Bool.or_false, Bool.or_eq_true] at hb ⊢
                      rcases hb with (hy | (ha' | hb')) | hrest
                      · exact Or.inr (Or.inl (Or.inl hy))
                      · exact Or.inl (Or.inr (Or.inl ha'))
                      · exact Or.inl (Or.inr (Or.inr hb'))
                      · exact Or.inr (Or.inr hrest)
            · cases hor : Peephole.matchOr body with
              | none => simp [hor] at htr
              | some pe =>
                rcases pe with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨_, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr; split at htr
                  · cases htr
                  · cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      simp only [Lower.callE, hasBoundVar, hasBoundVarList, Bool.or_false] at hb
                      exact ofVal (by rw [hval]; simpa [hasBoundVar, hasBoundVarList] using hb)

mutual

/-- `Peephole.fuseExpr` never introduces any new bound variables! -/
theorem hasBoundVar_fuseExpr_sub (v : String) :
    ∀ (env : Peephole.ConstEnv) (e : Expr),
      hasBoundVar v (Peephole.fuseExpr env e) = true → hasBoundVar v e = true
  | _, .literal _, h | _, .var _, h | _, .global _ _, h | _, .control _ _, h => by
    simp [Peephole.fuseExpr, hasBoundVar] at h
  | env, .tuple xs, h | env, .array xs, h | env, .construct _ _ _ xs, h
  | env, .constructAs _ _ _ xs, h | env, .record _ xs, h | env, .update _ xs, h
  | env, .builtin _ xs, h => hasBoundVarList_fuseExpr_sub v env xs h
  | env, .repeat x _, h | env, .index x _, h | env, .slice x _ _, h
  | env, .member x _, h | env, .project x _, h | env, .store x, h
  | env, .load x, h | env, .hint _ x _, h | env, .neg x, h =>
    hasBoundVar_fuseExpr_sub v env x h
  | env, .binary _ l r, h => by
    simp only [Peephole.fuseExpr, hasBoundVar, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (hasBoundVar_fuseExpr_sub v env l h1)
    · exact Or.inr (hasBoundVar_fuseExpr_sub v env r h2)
  | env, .matchValue s arms, h => by
    simp only [Peephole.fuseExpr, hasBoundVar, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (hasBoundVar_fuseExpr_sub v env s h1)
    · exact Or.inr (hasBoundVarArms_fuseExpr_sub v env arms h2)
  | env, .call nm targs xs, h => by
    simp only [Peephole.fuseExpr] at h
    cases htr : Peephole.tryFuseCall env nm targs (Peephole.fuseList env xs) with
    | none =>
      rw [htr, Option.getD_none] at h
      exact hasBoundVarList_fuseExpr_sub v env xs h
    | some e' =>
      rw [htr, Option.getD_some] at h
      exact hasBoundVarList_fuseExpr_sub v env xs (hasBoundVar_tryFuseCall_sub htr h)
  | env, .letValue p x b, h => by
    cases p with
    | bind nm =>
      simp only [Peephole.fuseExpr] at h
      let env' : Peephole.ConstEnv :=
        match Peephole.extractU32Const? env (Peephole.fuseExpr env x) with
        | some k => (nm, k) :: Peephole.envRemove [nm] env
        | none => Peephole.envRemove [nm] env
      have hlet : hasBoundVar v (.letValue (.bind nm) (Peephole.fuseExpr env x)
          (Peephole.fuseExpr env' b)) = true := by
        cases htr : Peephole.tryFuseLet env nm (Peephole.fuseExpr env x) (Peephole.fuseExpr env' b) with
        | none =>
          change hasBoundVar v ((Peephole.tryFuseLet env nm (Peephole.fuseExpr env x) (Peephole.fuseExpr env' b)).getD _) = true at h
          rw [htr, Option.getD_none] at h; exact h
        | some e' =>
          change hasBoundVar v ((Peephole.tryFuseLet env nm (Peephole.fuseExpr env x) (Peephole.fuseExpr env' b)).getD _) = true at h
          rw [htr, Option.getD_some] at h; exact hasBoundVar_tryFuseLet_sub htr h
      simp only [hasBoundVar, Bool.or_eq_true] at hlet ⊢
      rcases hlet with (h1 | h2) | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (hasBoundVar_fuseExpr_sub v env x h2))
      · exact Or.inr (hasBoundVar_fuseExpr_sub v env' b h3)
    | wildcard | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp only [Peephole.fuseExpr, hasBoundVar, Bool.or_eq_true] at h ⊢
      rcases h with (h1 | h2) | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (hasBoundVar_fuseExpr_sub v env x h2))
      · exact Or.inr (hasBoundVar_fuseExpr_sub v _ b h3)
termination_by structural _ e _ => e

theorem hasBoundVarList_fuseExpr_sub (v : String) :
    ∀ (env : Peephole.ConstEnv) (xs : List Expr),
      hasBoundVarList v (Peephole.fuseList env xs) = true → hasBoundVarList v xs = true
  | _, [], h => by cases h
  | env, x :: xs, h => by
    simp only [Peephole.fuseList, hasBoundVarList, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (hasBoundVar_fuseExpr_sub v env x h1)
    · exact Or.inr (hasBoundVarList_fuseExpr_sub v env xs h2)
termination_by structural _ xs _ => xs

theorem hasBoundVarArms_fuseExpr_sub (v : String) :
    ∀ (env : Peephole.ConstEnv) (arms : List (Pat × Expr)),
      hasBoundVarArms v (Peephole.fuseArms env arms) = true → hasBoundVarArms v arms = true
  | _, [], h => by cases h
  | env, (p, b) :: rest, h => by
    simp only [Peephole.fuseArms, hasBoundVarArms, Bool.or_eq_true] at h ⊢
    rcases h with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (hasBoundVar_fuseExpr_sub v _ b h2))
    · exact Or.inr (hasBoundVarArms_fuseExpr_sub v env rest h3)
termination_by structural _ arms _ => arms

end

/-- `allLitsLt` preservation across `tryFuseCall` (for any `bound ≥ 32`). -/
theorem allLitsLt_tryFuseCall {bound : Nat} (hb : 32 ≤ bound) {env : Peephole.ConstEnv}
    {nm : String} {targs : Option (List Lower.Ty)} {xs : List Expr} {e' : Expr}
    (htr : Peephole.tryFuseCall env nm targs xs = some e')
    (hxs : allLitsLtList bound xs = true) :
    allLitsLt bound e' = true := by
  unfold Peephole.tryFuseCall at htr; split at htr
  · next a b =>
    simp only [allLitsLtList, Bool.and_eq_true] at hxs
    obtain ⟨ha, hb', _⟩ := hxs
    split at htr
    · cases hma : Peephole.matchAdd a with
      | some pab =>
        rcases pab with ⟨x, y⟩; rw [hma] at htr; simp only [Option.some.injEq] at htr; subst htr
        rw [matchAdd_eq hma] at ha
        simp only [allLitsLt, allLitsLtList, Bool.and_eq_true] at ha
        simp [Lower.callE, allLitsLt, allLitsLtList, ha.1, ha.2.1, hb']
      | none =>
        rw [hma] at htr; dsimp only at htr
        cases hmb : Peephole.matchAdd b with
        | none => simp [hmb] at htr
        | some pyz =>
          rcases pyz with ⟨y, z⟩; rw [hmb] at htr; simp only [Option.some.injEq] at htr; subst htr
          rw [matchAdd_eq hmb] at hb'
          simp only [allLitsLt, allLitsLtList, Bool.and_eq_true] at hb'
          simp [Lower.callE, allLitsLt, allLitsLtList, ha, hb'.1, hb'.2.1]
    · split at htr
      · cases hr : Peephole.matchRotPair env a b with
        | none => simp [hr] at htr
        | some tr =>
          rcases tr with ⟨x, k1, k2⟩; rw [hr] at htr; dsimp only at htr
          have hxLt : allLitsLt bound x = true := by
            rcases (matchRotPair_inv hr).2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              · obtain ⟨_, _, _, heq, _, _, _⟩ := matchShiftConst_inv h1
                rw [heq] at ha; simp only [allLitsLt, allLitsLtList, Bool.and_eq_true] at ha; exact ha.1
          cases hrot : Peephole.rotrFnOf? k1 k2 with
          | some rnm =>
            rw [hrot] at htr; simp only [Option.some.injEq] at htr; subst htr
            simp [Lower.callE, allLitsLt, allLitsLtList, hxLt]
          | none =>
            rw [hrot] at htr; dsimp only at htr
            cases hxr : Peephole.xorRotrFnOf? k1 k2 with
            | none => simp [hxr] at htr
            | some xfn =>
              cases hxor : Peephole.matchXor x with
              | none => simp [hxr, hxor] at htr
              | some puv =>
                rcases puv with ⟨u, w⟩; rw [hxr, hxor] at htr
                simp only [Option.some.injEq] at htr; subst htr
                rw [matchXor_eq hxor] at hxLt
                simp only [allLitsLt, allLitsLtList, Bool.and_eq_true] at hxLt
                simp [Lower.callE, allLitsLt, allLitsLtList, hxLt.1, hxLt.2.1]
      · split at htr
        · cases b with
          | var vn =>
            dsimp only at htr
            cases hl : env.lookup vn with
            | none => simp [hl] at htr
            | some k =>
              rw [hl] at htr; simp only [Option.some.injEq] at htr; subst htr
              have hlt : k % 32 < bound := lt_of_lt_of_le (Nat.mod_lt k (by omega)) hb
              simp [Lower.callE, Lower.litE, allLitsLt, allLitsLtList, ha, hlt]
          | _ => cases htr
        · cases htr
  · cases htr

/-- `allLitsLt` preservation across `tryFuseLet`. -/
theorem allLitsLt_tryFuseLet {bound : Nat} {env : Peephole.ConstEnv}
    {nm : String} {val body e' : Expr}
    (htr : Peephole.tryFuseLet env nm val body = some e')
    (hv : allLitsLt bound val = true) (hb : allLitsLt bound body = true) :
    allLitsLt bound e' = true := by
  unfold Peephole.tryFuseLet at htr
  cases h1 : Peephole.tryDropDeadConst env nm val body with
  | some e =>
    rw [h1] at htr; simp only [Option.some.injEq] at htr; subst htr
    unfold Peephole.tryDropDeadConst at h1
    cases hc : Peephole.extractU32Const? env val with
    | none => simp [hc] at h1
    | some _ =>
      rw [hc] at h1; dsimp only at h1; split at h1
      · simp only [Option.some.injEq] at h1; subst h1; exact hb
      · cases h1
  | none =>
    rw [h1] at htr
    cases h2 : Peephole.tryFuseLetAdd3 nm val body with
    | some e =>
      rw [h2] at htr; simp only [Option.some.injEq] at htr; subst htr
      unfold Peephole.tryFuseLetAdd3 at h2
      cases ha : Peephole.matchAdd val with
      | none => simp [ha] at h2
      | some pab =>
        rcases pab with ⟨a, b⟩; rw [ha] at h2; dsimp only at h2
        rw [matchAdd_eq ha] at hv; simp only [allLitsLt, allLitsLtList, Bool.and_eq_true] at hv
        split at h2
        · next y rhs rest =>
          simp only [allLitsLt, Bool.and_eq_true] at hb
          cases hr : Peephole.matchAdd rhs with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            rw [matchAdd_eq hr] at hb; simp only [allLitsLt, allLitsLtList, Bool.and_eq_true] at hb
            split at h2
            · simp only [Option.some.injEq] at h2; subst h2
              simp [Lower.letE, Lower.callE, allLitsLt, allLitsLtList, hv.1, hv.2.1, hb.1.2.1, hb.2]
            · split at h2
              · simp only [Option.some.injEq] at h2; subst h2
                simp [Lower.letE, Lower.callE, allLitsLt, allLitsLtList, hv.1, hv.2.1, hb.1.1, hb.2]
              · cases h2
        · cases hr : Peephole.matchAdd body with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            rw [matchAdd_eq hr] at hb; simp only [allLitsLt, allLitsLtList, Bool.and_eq_true] at hb
            split at h2
            · simp only [Option.some.injEq] at h2; subst h2
              simp [Lower.callE, allLitsLt, allLitsLtList, hv.1, hv.2.1, hb.2.1]
            · split at h2
              · simp only [Option.some.injEq] at h2; subst h2
                simp [Lower.callE, allLitsLt, allLitsLtList, hv.1, hv.2.1, hb.1]
              · cases h2
    | none =>
      rw [h2] at htr
      cases h3 : Peephole.tryFuseLetRotr env nm val body with
      | some e =>
        rw [h3] at htr; simp only [Option.some.injEq] at htr; subst htr
        unfold Peephole.tryFuseLetRotr at h3
        cases hs1 : Peephole.matchShiftConst env val with
        | none => simp [hs1] at h3
        | some t1 =>
          rcases t1 with ⟨d1, x1, k1⟩; rw [hs1] at h3; dsimp only at h3
          obtain ⟨_, _, _, hval, _, _, _⟩ := matchShiftConst_inv hs1
          rw [hval] at hv; simp only [allLitsLt, allLitsLtList, Bool.and_eq_true] at hv
          split at h3
          · cases h3
          · split at h3
            · next s2 val2 body2 =>
              simp only [allLitsLt, Bool.and_eq_true] at hb
              split at h3
              · cases h3
              · cases hs2 : Peephole.matchShiftConst env val2 with
                | none => simp [hs2] at h3
                | some t2 =>
                  rcases t2 with ⟨d2, x2, k2⟩; rw [hs2] at h3; dsimp only at h3
                  split at h3
                  · cases h3
                  · cases hrot : Peephole.rotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                    | none => simp [hrot] at h3
                    | some rnm =>
                      rw [hrot] at h3; dsimp only at h3
                      split at h3
                      · next y rhs rest =>
                        have hrest : allLitsLt bound rest = true := by
                          have hb2 := hb.2; simp only [allLitsLt, Bool.and_eq_true] at hb2; exact hb2.2
                        cases hor : Peephole.matchOr rhs with
                        | none => simp [hor] at h3
                        | some _ =>
                          rw [hor] at h3; dsimp only at h3; split at h3
                          · simp only [Option.some.injEq] at h3; subst h3
                            simp [Lower.letE, Lower.callE, allLitsLt, allLitsLtList, hv.1, hrest]
                          · cases h3
                      · cases hor : Peephole.matchOr body2 with
                        | none => simp [hor] at h3
                        | some _ =>
                          rw [hor] at h3; dsimp only at h3; split at h3
                          · simp only [Option.some.injEq] at h3; subst h3
                            simp [Lower.callE, allLitsLt, allLitsLtList, hv.1]
                          · cases h3
            · cases h3
      | none =>
        rw [h3] at htr
        cases h4 : Peephole.tryFuseLetXorRotr4 env nm val body with
        | some e =>
          rw [h4] at htr; simp only [Option.some.injEq] at htr; subst htr
          unfold Peephole.tryFuseLetXorRotr4 at h4; split at h4
          · next a b s1 val1 s2 val2 body2 hx =>
            rw [matchXor_eq hx] at hv; simp only [allLitsLt, allLitsLtList, Bool.and_eq_true] at hv
            simp only [allLitsLt, Bool.and_eq_true] at hb
            split at h4
            · cases h4
            · split at h4
              · next d1 _ k1 d2 _ k2 _ _ =>
                split at h4
                · cases h4
                · dsimp only at h4
                  cases hxr : Peephole.xorRotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                  | none => simp [hxr] at h4
                  | some xfn =>
                    rw [hxr] at h4; dsimp only at h4
                    split at h4
                    · next y rhs rest =>
                      have hrest : allLitsLt bound rest = true := by
                        have hb2 := hb.2.2; simp only [allLitsLt, Bool.and_eq_true] at hb2; exact hb2.2
                      cases hor : Peephole.matchOr rhs with
                      | none => simp [hor] at h4
                      | some _ =>
                        rw [hor] at h4; dsimp only at h4; split at h4
                        · simp only [Option.some.injEq] at h4; subst h4
                          simp [Lower.letE, Lower.callE, allLitsLt, allLitsLtList, hv.1, hv.2.1, hrest]
                        · cases h4
                    · cases hor : Peephole.matchOr body2 with
                      | none => simp [hor] at h4
                      | some _ =>
                        rw [hor] at h4; dsimp only at h4; split at h4
                        · simp only [Option.some.injEq] at h4; subst h4
                          simp [Lower.callE, allLitsLt, allLitsLtList, hv.1, hv.2.1]
                        · cases h4
              · cases h4
          · cases h4
        | none =>
          rw [h4] at htr
          unfold Peephole.tryFuseLetXorRotrHalf at htr
          cases hx : Peephole.matchXor val with
          | none => simp [hx] at htr
          | some pab =>
            rcases pab with ⟨a, b⟩; rw [hx] at htr; dsimp only at htr
            rw [matchXor_eq hx] at hv; simp only [allLitsLt, allLitsLtList, Bool.and_eq_true] at hv
            split at htr
            · next y rhs rest =>
              simp only [allLitsLt, Bool.and_eq_true] at hb
              cases hor : Peephole.matchOr rhs with
              | none => simp [hor] at htr
              | some pe =>
                rcases pe with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨_, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr; split at htr
                  · cases htr
                  · cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      simp [Lower.letE, Lower.callE, allLitsLt, allLitsLtList, hv.1, hv.2.1, hb.2]
            · cases hor : Peephole.matchOr body with
              | none => simp [hor] at htr
              | some pe =>
                rcases pe with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨_, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr; split at htr
                  · cases htr
                  · cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      simp [Lower.callE, allLitsLt, allLitsLtList, hv.1, hv.2.1]

mutual

theorem allLitsLt_fuseExpr {bound : Nat} (hb : 32 ≤ bound) :
    ∀ (env : Peephole.ConstEnv) {e : Expr},
      allLitsLt bound e = true → allLitsLt bound (Peephole.fuseExpr env e) = true
  | _, .literal _, h => h
  | _, .var _, _ | _, .global _ _, _ => rfl
  | env, .repeat x _, h | env, .index x _, h | env, .slice x _ _, h
  | env, .member x _, h | env, .project x _, h | env, .store x, h
  | env, .load x, h | env, .hint _ x _, h | env, .neg x, h | env, .control _ x, h =>
    allLitsLt_fuseExpr hb env (e := x) h
  | env, .tuple xs, h | env, .array xs, h | env, .construct _ _ _ xs, h
  | env, .constructAs _ _ _ xs, h | env, .record _ xs, h | env, .update _ xs, h
  | env, .builtin _ xs, h => allLitsLt_fuseList hb env h
  | env, .binary _ l r, h => by
    simp only [Peephole.fuseExpr, allLitsLt, Bool.and_eq_true] at h ⊢
    exact ⟨allLitsLt_fuseExpr hb env h.1, allLitsLt_fuseExpr hb env h.2⟩
  | env, .matchValue s arms, h => by
    simp only [Peephole.fuseExpr, allLitsLt, Bool.and_eq_true] at h ⊢
    exact ⟨allLitsLt_fuseExpr hb env h.1, allLitsLt_fuseArms hb env h.2⟩
  | env, .call nm targs xs, h => by
    simp only [Peephole.fuseExpr]
    have hxs' := allLitsLt_fuseList hb env h
    cases htr : Peephole.tryFuseCall env nm targs (Peephole.fuseList env xs) with
    | none => simpa [allLitsLt] using hxs'
    | some e' =>
      simp only [Option.getD_some]
      exact allLitsLt_tryFuseCall hb htr hxs'
  | env, .letValue p v b, h => by
    simp only [allLitsLt, Bool.and_eq_true] at h
    cases p with
    | bind nm =>
      simp only [Peephole.fuseExpr]
      let env' : Peephole.ConstEnv :=
        match Peephole.extractU32Const? env (Peephole.fuseExpr env v) with
        | some k => (nm, k) :: Peephole.envRemove [nm] env
        | none => Peephole.envRemove [nm] env
      have hv' := allLitsLt_fuseExpr hb env h.1
      have hb' := allLitsLt_fuseExpr hb env' h.2
      change allLitsLt bound ((Peephole.tryFuseLet env nm (Peephole.fuseExpr env v)
          (Peephole.fuseExpr env' b)).getD _) = true
      cases htr : Peephole.tryFuseLet env nm (Peephole.fuseExpr env v)
          (Peephole.fuseExpr env' b) with
      | none => simp only [Option.getD_none, allLitsLt, Bool.and_eq_true]; exact ⟨hv', hb'⟩
      | some e' =>
        simp only [Option.getD_some]
        exact allLitsLt_tryFuseLet htr hv' hb'
    | wildcard | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp only [Peephole.fuseExpr, allLitsLt, Bool.and_eq_true]
      exact ⟨allLitsLt_fuseExpr hb env h.1, allLitsLt_fuseExpr hb _ h.2⟩
termination_by structural _ e _ => e

theorem allLitsLt_fuseList {bound : Nat} (hb : 32 ≤ bound) :
    ∀ (env : Peephole.ConstEnv) {xs : List Expr},
      allLitsLtList bound xs = true → allLitsLtList bound (Peephole.fuseList env xs) = true
  | _, [], _ => rfl
  | env, x :: xs, h => by
    simp only [Peephole.fuseList, allLitsLtList, Bool.and_eq_true] at h ⊢
    exact ⟨allLitsLt_fuseExpr hb env h.1, allLitsLt_fuseList hb env h.2⟩
termination_by structural _ xs _ => xs

theorem allLitsLt_fuseArms {bound : Nat} (hb : 32 ≤ bound) :
    ∀ (env : Peephole.ConstEnv) {arms : List (Pat × Expr)},
      allLitsLtArms bound arms = true → allLitsLtArms bound (Peephole.fuseArms env arms) = true
  | _, [], _ => rfl
  | env, (p, b) :: rest, h => by
    simp only [Peephole.fuseArms, allLitsLtArms, Bool.and_eq_true] at h ⊢
    exact ⟨allLitsLt_fuseExpr hb _ h.1, allLitsLt_fuseArms hb env h.2⟩
termination_by structural _ arms _ => arms

end

theorem literalsBounded_tryFuseCall {env : Peephole.ConstEnv}
    {nm : String} {targs : Option (List Lower.Ty)} {xs : List Expr} {e' : Expr}
    (htr : Peephole.tryFuseCall env nm targs xs = some e')
    (hxs : literalsBoundedList xs = true) :
    literalsBounded e' = true := by
  unfold Peephole.tryFuseCall at htr; split at htr
  · next a b =>
    simp only [literalsBoundedList, Bool.and_eq_true] at hxs
    obtain ⟨ha, hb', _⟩ := hxs
    split at htr
    · cases hma : Peephole.matchAdd a with
      | some pab =>
        rcases pab with ⟨x, y⟩; rw [hma] at htr; simp only [Option.some.injEq] at htr; subst htr
        rw [matchAdd_eq hma] at ha
        simp only [literalsBounded, literalsBoundedList, Bool.and_eq_true] at ha
        simp [Lower.callE, literalsBounded, literalsBoundedList, ha.1, ha.2.1, hb']
      | none =>
        rw [hma] at htr; dsimp only at htr
        cases hmb : Peephole.matchAdd b with
        | none => simp [hmb] at htr
        | some pyz =>
          rcases pyz with ⟨y, z⟩; rw [hmb] at htr; simp only [Option.some.injEq] at htr; subst htr
          rw [matchAdd_eq hmb] at hb'
          simp only [literalsBounded, literalsBoundedList, Bool.and_eq_true] at hb'
          simp [Lower.callE, literalsBounded, literalsBoundedList, ha, hb'.1, hb'.2.1]
    · split at htr
      · cases hr : Peephole.matchRotPair env a b with
        | none => simp [hr] at htr
        | some tr =>
          rcases tr with ⟨x, k1, k2⟩; rw [hr] at htr; dsimp only at htr
          have hxLb : literalsBounded x = true := by
            rcases (matchRotPair_inv hr).2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              · obtain ⟨_, _, _, heq, _, _, _⟩ := matchShiftConst_inv h1
                rw [heq] at ha; simp only [literalsBounded, literalsBoundedList, Bool.and_eq_true] at ha
                exact ha.1
          cases hrot : Peephole.rotrFnOf? k1 k2 with
          | some rnm =>
            rw [hrot] at htr; simp only [Option.some.injEq] at htr; subst htr
            rcases rotrFnOf?_inv hrot with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
              simp [Lower.callE, literalsBounded, hxLb]
          | none =>
            rw [hrot] at htr; dsimp only at htr
            cases hxr : Peephole.xorRotrFnOf? k1 k2 with
            | none => simp [hxr] at htr
            | some xfn =>
              cases hxor : Peephole.matchXor x with
              | none => simp [hxr, hxor] at htr
              | some puv =>
                rcases puv with ⟨u, w⟩; rw [hxr, hxor] at htr
                simp only [Option.some.injEq] at htr; subst htr
                rw [matchXor_eq hxor] at hxLb
                simp only [literalsBounded, literalsBoundedList, Bool.and_eq_true] at hxLb
                simp [Lower.callE, literalsBounded, literalsBoundedList, hxLb.1, hxLb.2.1]
      · split at htr
        · cases b with
          | var vn =>
            dsimp only at htr
            cases hl : env.lookup vn with
            | none => simp [hl] at htr
            | some k =>
              rw [hl] at htr; simp only [Option.some.injEq] at htr; subst htr
              have hlt : k % 32 < natLimit := lt_trans (Nat.mod_lt k (by omega)) (by decide)
              simp [Lower.callE, Lower.litE, literalsBounded, literalsBoundedList, allLitsLt, ha, hlt]
          | _ => cases htr
        · cases htr
  · cases htr

theorem literalsBounded_tryFuseLet {env : Peephole.ConstEnv}
    {nm : String} {val body e' : Expr}
    (htr : Peephole.tryFuseLet env nm val body = some e')
    (hv : literalsBounded val = true) (hb : literalsBounded body = true) :
    literalsBounded e' = true := by
  unfold Peephole.tryFuseLet at htr
  cases h1 : Peephole.tryDropDeadConst env nm val body with
  | some e =>
    rw [h1] at htr; simp only [Option.some.injEq] at htr; subst htr
    unfold Peephole.tryDropDeadConst at h1
    cases hc : Peephole.extractU32Const? env val with
    | none => simp [hc] at h1
    | some _ =>
      rw [hc] at h1; dsimp only at h1; split at h1
      · simp only [Option.some.injEq] at h1; subst h1; exact hb
      · cases h1
  | none =>
    rw [h1] at htr
    cases h2 : Peephole.tryFuseLetAdd3 nm val body with
    | some e =>
      rw [h2] at htr; simp only [Option.some.injEq] at htr; subst htr
      unfold Peephole.tryFuseLetAdd3 at h2
      cases ha : Peephole.matchAdd val with
      | none => simp [ha] at h2
      | some pab =>
        rcases pab with ⟨a, b⟩; rw [ha] at h2; dsimp only at h2
        rw [matchAdd_eq ha] at hv; simp only [literalsBounded, literalsBoundedList, Bool.and_eq_true] at hv
        split at h2
        · next y rhs rest =>
          simp only [literalsBounded, Bool.and_eq_true] at hb
          cases hr : Peephole.matchAdd rhs with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            rw [matchAdd_eq hr] at hb; simp only [literalsBounded, literalsBoundedList, Bool.and_eq_true] at hb
            split at h2
            · simp only [Option.some.injEq] at h2; subst h2
              simp [Lower.letE, Lower.callE, literalsBounded, literalsBoundedList, hv.1, hv.2.1, hb.1.2.1, hb.2]
            · split at h2
              · simp only [Option.some.injEq] at h2; subst h2
                simp [Lower.letE, Lower.callE, literalsBounded, literalsBoundedList, hv.1, hv.2.1, hb.1.1, hb.2]
              · cases h2
        · cases hr : Peephole.matchAdd body with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            rw [matchAdd_eq hr] at hb; simp only [literalsBounded, literalsBoundedList, Bool.and_eq_true] at hb
            split at h2
            · simp only [Option.some.injEq] at h2; subst h2
              simp [Lower.callE, literalsBounded, literalsBoundedList, hv.1, hv.2.1, hb.2.1]
            · split at h2
              · simp only [Option.some.injEq] at h2; subst h2
                simp [Lower.callE, literalsBounded, literalsBoundedList, hv.1, hv.2.1, hb.1]
              · cases h2
    | none =>
      rw [h2] at htr
      cases h3 : Peephole.tryFuseLetRotr env nm val body with
      | some e =>
        rw [h3] at htr; simp only [Option.some.injEq] at htr; subst htr
        unfold Peephole.tryFuseLetRotr at h3
        cases hs1 : Peephole.matchShiftConst env val with
        | none => simp [hs1] at h3
        | some t1 =>
          rcases t1 with ⟨d1, x1, k1⟩; rw [hs1] at h3; dsimp only at h3
          obtain ⟨_, _, _, hval, _, _, _⟩ := matchShiftConst_inv hs1
          rw [hval] at hv; simp only [literalsBounded, literalsBoundedList, Bool.and_eq_true] at hv
          split at h3
          · cases h3
          · split at h3
            · next s2 val2 body2 =>
              simp only [literalsBounded, Bool.and_eq_true] at hb
              split at h3
              · cases h3
              · cases hs2 : Peephole.matchShiftConst env val2 with
                | none => simp [hs2] at h3
                | some t2 =>
                  rcases t2 with ⟨d2, x2, k2⟩; rw [hs2] at h3; dsimp only at h3
                  split at h3
                  · cases h3
                  · cases hrot : Peephole.rotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                    | none => simp [hrot] at h3
                    | some rnm =>
                      rw [hrot] at h3; dsimp only at h3
                      split at h3
                      · next y rhs rest =>
                        have hrest : literalsBounded rest = true := by
                          have hb2 := hb.2; simp only [literalsBounded, Bool.and_eq_true] at hb2; exact hb2.2
                        cases hor : Peephole.matchOr rhs with
                        | none => simp [hor] at h3
                        | some _ =>
                          rw [hor] at h3; dsimp only at h3; split at h3
                          · simp only [Option.some.injEq] at h3; subst h3
                            rcases rotrFnOf?_inv hrot with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                              simp [Lower.letE, Lower.callE, literalsBounded, hv.1, hrest]
                          · cases h3
                      · cases hor : Peephole.matchOr body2 with
                        | none => simp [hor] at h3
                        | some _ =>
                          rw [hor] at h3; dsimp only at h3; split at h3
                          · simp only [Option.some.injEq] at h3; subst h3
                            rcases rotrFnOf?_inv hrot with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                              simp [Lower.callE, literalsBounded, hv.1]
                          · cases h3
            · cases h3
      | none =>
        rw [h3] at htr
        cases h4 : Peephole.tryFuseLetXorRotr4 env nm val body with
        | some e =>
          rw [h4] at htr; simp only [Option.some.injEq] at htr; subst htr
          unfold Peephole.tryFuseLetXorRotr4 at h4; split at h4
          · next a b s1 val1 s2 val2 body2 hx =>
            rw [matchXor_eq hx] at hv; simp only [literalsBounded, literalsBoundedList, Bool.and_eq_true] at hv
            simp only [literalsBounded, Bool.and_eq_true] at hb
            split at h4
            · cases h4
            · split at h4
              · next d1 _ k1 d2 _ k2 _ _ =>
                split at h4
                · cases h4
                · dsimp only at h4
                  cases hxr : Peephole.xorRotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                  | none => simp [hxr] at h4
                  | some xfn =>
                    rw [hxr] at h4; dsimp only at h4
                    split at h4
                    · next y rhs rest =>
                      have hrest : literalsBounded rest = true := by
                        have hb2 := hb.2.2; simp only [literalsBounded, Bool.and_eq_true] at hb2; exact hb2.2
                      cases hor : Peephole.matchOr rhs with
                      | none => simp [hor] at h4
                      | some _ =>
                        rw [hor] at h4; dsimp only at h4; split at h4
                        · simp only [Option.some.injEq] at h4; subst h4
                          rcases xorRotrFnOf?_inv hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                            simp [Lower.letE, Lower.callE, literalsBounded, literalsBoundedList, hv.1, hv.2.1, hrest]
                        · cases h4
                    · cases hor : Peephole.matchOr body2 with
                      | none => simp [hor] at h4
                      | some _ =>
                        rw [hor] at h4; dsimp only at h4; split at h4
                        · simp only [Option.some.injEq] at h4; subst h4
                          rcases xorRotrFnOf?_inv hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                            simp [Lower.callE, literalsBounded, literalsBoundedList, hv.1, hv.2.1]
                        · cases h4
              · cases h4
          · cases h4
        | none =>
          rw [h4] at htr
          unfold Peephole.tryFuseLetXorRotrHalf at htr
          cases hx : Peephole.matchXor val with
          | none => simp [hx] at htr
          | some pab =>
            rcases pab with ⟨a, b⟩; rw [hx] at htr; dsimp only at htr
            rw [matchXor_eq hx] at hv; simp only [literalsBounded, literalsBoundedList, Bool.and_eq_true] at hv
            split at htr
            · next y rhs rest =>
              simp only [literalsBounded, Bool.and_eq_true] at hb
              cases hor : Peephole.matchOr rhs with
              | none => simp [hor] at htr
              | some pe =>
                rcases pe with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨_, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr; split at htr
                  · cases htr
                  · cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      rcases xorRotrFnOf?_inv hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                        simp [Lower.letE, Lower.callE, literalsBounded, literalsBoundedList, hv.1, hv.2.1, hb.2]
            · cases hor : Peephole.matchOr body with
              | none => simp [hor] at htr
              | some pe =>
                rcases pe with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨_, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr; split at htr
                  · cases htr
                  · cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      rcases xorRotrFnOf?_inv hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                        simp [Lower.callE, literalsBounded, literalsBoundedList, hv.1, hv.2.1]

mutual

theorem literalsBounded_fuseExpr :
    ∀ (env : Peephole.ConstEnv) {e : Expr},
      literalsBounded e = true → literalsBounded (Peephole.fuseExpr env e) = true
  | _, .literal _, _ | _, .var _, _ | _, .global _ _, _ => rfl
  | env, .repeat x _, h | env, .index x _, h | env, .slice x _ _, h
  | env, .member x _, h | env, .project x _, h | env, .store x, h
  | env, .load x, h | env, .hint _ x _, h | env, .neg x, h | env, .control _ x, h =>
    literalsBounded_fuseExpr env (e := x) h
  | env, .tuple xs, h | env, .array xs, h | env, .construct _ _ _ xs, h
  | env, .constructAs _ _ _ xs, h | env, .record _ xs, h | env, .update _ xs, h
  | env, .builtin _ xs, h => literalsBounded_fuseList env h
  | env, .binary _ l r, h => by
    simp only [Peephole.fuseExpr, literalsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨literalsBounded_fuseExpr env h.1, literalsBounded_fuseExpr env h.2⟩
  | env, .matchValue s arms, h => by
    simp only [Peephole.fuseExpr, literalsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨literalsBounded_fuseExpr env h.1, literalsBounded_fuseArms env h.2⟩
  | env, .call nm targs xs, h => by
    simp only [Peephole.fuseExpr]
    have hxs' := literalsBounded_fuseList env (literalsBounded_call_args h)
    cases htr : Peephole.tryFuseCall env nm targs (Peephole.fuseList env xs) with
    | some e' =>
      simp only [Option.getD_some]
      exact literalsBounded_tryFuseCall htr hxs'
    | none =>
      simp only [Option.getD_none]
      cases targs with
      | none => simpa [literalsBounded] using hxs'
      | some ts =>
        cases ts with
        | cons _ _ => simpa [literalsBounded] using hxs'
        | nil =>
          cases xs with
          | nil => rfl
          | cons x rest =>
            cases rest with
            | cons y rest2 =>
              simp only [Peephole.fuseList, literalsBounded, literalsBoundedList,
                Bool.and_eq_true] at hxs' ⊢
              exact hxs'
            | nil =>
              simp only [Peephole.fuseList, literalsBounded] at h ⊢
              cases h1 : (nm == "u32_of_field" || nm == "Prog::u32_of_field") with
              | true =>
                simp only [h1, ↓reduceIte, Bool.and_eq_true] at h ⊢
                exact ⟨allLitsLt_fuseExpr (by unfold natLimit; omega) env h.1,
                       literalsBounded_fuseExpr env h.2⟩
              | false =>
                simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases h2 : (nm == "UInt32::from_field") with
                | true =>
                  simp only [h2, ↓reduceIte, Bool.and_eq_true] at h ⊢
                  exact ⟨allLitsLt_fuseExpr (by unfold U32.base; omega) env h.1,
                         literalsBounded_fuseExpr env h.2⟩
                | false =>
                  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  exact literalsBounded_fuseExpr env h
  | env, .letValue p v b, h => by
    simp only [literalsBounded, Bool.and_eq_true] at h
    cases p with
    | bind nm =>
      simp only [Peephole.fuseExpr]
      let env' : Peephole.ConstEnv :=
        match Peephole.extractU32Const? env (Peephole.fuseExpr env v) with
        | some k => (nm, k) :: Peephole.envRemove [nm] env
        | none => Peephole.envRemove [nm] env
      have hv' := literalsBounded_fuseExpr env h.1
      have hb' := literalsBounded_fuseExpr env' h.2
      change literalsBounded ((Peephole.tryFuseLet env nm (Peephole.fuseExpr env v)
          (Peephole.fuseExpr env' b)).getD _) = true
      cases htr : Peephole.tryFuseLet env nm (Peephole.fuseExpr env v) (Peephole.fuseExpr env' b) with
      | none => simp only [Option.getD_none, literalsBounded, Bool.and_eq_true]; exact ⟨hv', hb'⟩
      | some e' =>
        simp only [Option.getD_some]
        exact literalsBounded_tryFuseLet htr hv' hb'
    | wildcard | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp only [Peephole.fuseExpr, literalsBounded, Bool.and_eq_true]
      exact ⟨literalsBounded_fuseExpr env h.1, literalsBounded_fuseExpr _ h.2⟩
termination_by structural _ e _ => e

theorem literalsBounded_fuseList :
    ∀ (env : Peephole.ConstEnv) {xs : List Expr},
      literalsBoundedList xs = true → literalsBoundedList (Peephole.fuseList env xs) = true
  | _, [], _ => rfl
  | env, x :: xs, h => by
    simp only [Peephole.fuseList, literalsBoundedList, Bool.and_eq_true] at h ⊢
    exact ⟨literalsBounded_fuseExpr env h.1, literalsBounded_fuseList env h.2⟩
termination_by structural _ xs _ => xs

theorem literalsBounded_fuseArms :
    ∀ (env : Peephole.ConstEnv) {arms : List (Pat × Expr)},
      literalsBoundedArms arms = true → literalsBoundedArms (Peephole.fuseArms env arms) = true
  | _, [], _ => rfl
  | env, (p, b) :: rest, h => by
    simp only [Peephole.fuseArms, literalsBoundedArms, Bool.and_eq_true] at h ⊢
    exact ⟨literalsBounded_fuseExpr _ h.1, literalsBounded_fuseArms env h.2⟩
termination_by structural _ arms _ => arms

end

/-! #### `HasTy` Preservation for `Peephole.fuseExpr` -/

private theorem hasTy_drop_bind {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl}
    {Γ : TyEnv} {nm : String} {tv tb : Lower.Ty} {b : Expr}
    (hb : HasTy sigs enums ((nm, tv) :: Γ) b tb)
    (hnot : Peephole.occursFree nm b = false) :
    HasTy sigs enums Γ b tb := by
  refine hasTy_envAgree hb fun z hz => ?_
  have hne : z ≠ nm := by
    intro heq; subst heq
    rw [hasFreeVar_eq_occursFree z hb.isClean, hnot] at hz; cases hz
  simp [List.lookup, beq_false_of_ne hne]

private theorem hasTy_drop_bind_under {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl}
    {Γ : TyEnv} {y nm : String} {ty tv tb : Lower.Ty} {b : Expr}
    (hb : HasTy sigs enums ((y, ty) :: (nm, tv) :: Γ) b tb)
    (hcond : (nm == y || !Peephole.occursFree nm b) = true) :
    HasTy sigs enums ((y, ty) :: Γ) b tb := by
  refine hasTy_envAgree hb fun z hz => ?_
  by_cases hzy : z = y
  · subst hzy; simp [List.lookup]
  · simp only [List.lookup, beq_false_of_ne hzy]
    have hznm : z ≠ nm := by
      intro heq; subst heq
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
      rcases hcond with rfl | hnf
      · exact hzy rfl
      · rw [hasFreeVar_eq_occursFree z hb.isClean, hnf] at hz; cases hz
    simp [beq_false_of_ne hznm]

private theorem hasTy_u32Bin_inv {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    {Γ : TyEnv} {nm : String} {a b : Expr} {t : Lower.Ty}
    (hnm : nm = "UInt32::add" ∨ nm = "UInt32::xor" ∨ nm = "UInt32::or")
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ (.call nm (some []) [a, b]) t) :
    t = u32Ty ∧
    HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ a u32Ty ∧
    HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ b u32Ty := by
  cases hty with | call hsig items =>
  cases items with | cons ha items1 =>
  cases items1 with | cons hb items2 =>
  cases items2
  rcases hnm with rfl | rfl | rfl <;>
    · rw [show qualifyName _ = _ from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
      injection hsig with hsig; cases hsig; exact ⟨rfl, ha, hb⟩

private theorem hasTy_shift_inv {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) {env : Peephole.ConstEnv} {Γ : TyEnv}
    {e x : Expr} {isR : Bool} {k : Nat} {t : Lower.Ty}
    (hsh : Peephole.matchShiftConst env e = some (isR, x, k))
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e t) :
    t = u32Ty ∧ HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ x u32Ty := by
  obtain ⟨nm, c, k0, rfl, _, _, hdir⟩ := matchShiftConst_inv hsh
  cases hty with | call hsig items =>
  cases items with | cons hx items1 =>
  cases items1 with | cons hc items2 =>
  cases items2
  rcases hdir with ⟨_, hshr⟩ | ⟨_, hshl⟩
  · rw [qualifyName_of_isShrName hshr, sigsWithU32OfField_of_ne _ (by decide)] at hsig
    obtain ⟨hpt, rfl⟩ := hSigs.2.1 _ _ hsig
    simp only [List.cons.injEq, and_true] at hpt; obtain ⟨rfl, rfl⟩ := hpt
    exact ⟨rfl, hx⟩
  · rw [qualifyName_of_isShlName hshl, sigsWithU32OfField_of_ne _ (by decide)] at hsig
    obtain ⟨hpt, rfl⟩ := hSigs.2.2.1 _ _ hsig
    simp only [List.cons.injEq, and_true] at hpt; obtain ⟨rfl, rfl⟩ := hpt
    exact ⟨rfl, hx⟩

theorem hasTy_tryFuseCall {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) {env : Peephole.ConstEnv} {Γ : TyEnv}
    {nm : String} {xs : List Expr} {e' : Expr} {t : Lower.Ty}
    (htr : Peephole.tryFuseCall env nm (some []) xs = some e')
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ (.call nm (some []) xs) t) :
    HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e' t := by
  unfold Peephole.tryFuseCall at htr; split at htr
  · next a b _ =>
    split at htr
    · next hadd =>
      simp only [beq_iff_eq] at hadd; subst hadd
      obtain ⟨rfl, ha, hb⟩ := hasTy_u32Bin_inv (Or.inl rfl) hty
      cases hma : Peephole.matchAdd a with
      | some pab =>
        rcases pab with ⟨x, y⟩; rw [hma] at htr; simp only [Option.some.injEq] at htr; subst htr
        rw [matchAdd_eq hma] at ha
        obtain ⟨_, hx, hy⟩ := hasTy_u32Bin_inv (Or.inl rfl) ha
        refine .call (ptys := [u32Ty, u32Ty, u32Ty]) ?_ (.cons hx (.cons hy (.cons hb .nil)))
        rw [show qualifyName "UInt32::add3" = "UInt32::add3" from rfl,
            sigsWithU32OfField_ext_lib fns rfl]; rfl
      | none =>
        rw [hma] at htr; dsimp only at htr
        cases hmb : Peephole.matchAdd b with
        | none => simp [hmb] at htr
        | some pyz =>
          rcases pyz with ⟨y, z⟩; rw [hmb] at htr; simp only [Option.some.injEq] at htr; subst htr
          rw [matchAdd_eq hmb] at hb
          obtain ⟨_, hy, hz⟩ := hasTy_u32Bin_inv (Or.inl rfl) hb
          refine .call (ptys := [u32Ty, u32Ty, u32Ty]) ?_ (.cons ha (.cons hy (.cons hz .nil)))
          rw [show qualifyName "UInt32::add3" = "UInt32::add3" from rfl,
              sigsWithU32OfField_ext_lib fns rfl]; rfl
    · split at htr
      · next hor =>
        simp only [beq_iff_eq] at hor; subst hor
        obtain ⟨rfl, ha, hb⟩ := hasTy_u32Bin_inv (Or.inr (Or.inr rfl)) hty
        cases hr : Peephole.matchRotPair env a b with
        | none => simp [hr] at htr
        | some tr =>
          rcases tr with ⟨x, k1, k2⟩; rw [hr] at htr; dsimp only at htr
          have hx : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ x u32Ty := by
            rcases (matchRotPair_inv hr).2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              exact (hasTy_shift_inv hSigs h1 ha).2
          cases hrot : Peephole.rotrFnOf? k1 k2 with
          | some rnm =>
            rw [hrot] at htr; simp only [Option.some.injEq] at htr; subst htr
            rcases rotrFnOf?_inv hrot with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
            · refine .call (ptys := [u32Ty]) ?_ (.cons hx .nil)
              rw [show qualifyName "UInt32::rotr16" = "UInt32::rotr16" from rfl,
                  sigsWithU32OfField_ext_lib fns rfl]; rfl
            · refine .call (ptys := [u32Ty]) ?_ (.cons hx .nil)
              rw [show qualifyName "UInt32::rotr8" = "UInt32::rotr8" from rfl,
                  sigsWithU32OfField_ext_lib fns rfl]; rfl
          | none =>
            rw [hrot] at htr; dsimp only at htr
            cases hxr : Peephole.xorRotrFnOf? k1 k2 with
            | none => simp [hxr] at htr
            | some xfn =>
              cases hxor : Peephole.matchXor x with
              | none => simp [hxr, hxor] at htr
              | some puv =>
                rcases puv with ⟨u, w⟩; rw [hxr, hxor] at htr
                simp only [Option.some.injEq] at htr; subst htr
                rw [matchXor_eq hxor] at hx
                obtain ⟨_, hu, hw⟩ := hasTy_u32Bin_inv (Or.inr (Or.inl rfl)) hx
                rcases xorRotrFnOf?_inv hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
                · refine .call (ptys := [u32Ty, u32Ty]) ?_ (.cons hu (.cons hw .nil))
                  rw [show qualifyName "UInt32::xor_rotr12" = "UInt32::xor_rotr12" from rfl,
                      sigsWithU32OfField_ext_lib fns rfl]; rfl
                · refine .call (ptys := [u32Ty, u32Ty]) ?_ (.cons hu (.cons hw .nil))
                  rw [show qualifyName "UInt32::xor_rotr7" = "UInt32::xor_rotr7" from rfl,
                      sigsWithU32OfField_ext_lib fns rfl]; rfl
      · split at htr
        · next hsh =>
          cases b with
          | var vn =>
            dsimp only at htr
            cases hl : env.lookup vn with
            | none => simp [hl] at htr
            | some k =>
              rw [hl] at htr; simp only [Option.some.injEq] at htr; subst htr
              cases hty with | call hsig items =>
              cases items with | @cons _ _ t1 _ _ ha items1 =>
              cases items1 with | @cons _ _ t2 _ _ hb items2 =>
              cases items2
              have hpt : [t1, t2] = [u32Ty, u32Ty] ∧ t = u32Ty := by
                simp only [Bool.or_eq_true] at hsh
                rcases hsh with hshr | hshl
                · rw [qualifyName_of_isShrName hshr, sigsWithU32OfField_of_ne _ (by decide)] at hsig
                  exact hSigs.2.1 _ _ hsig
                · rw [qualifyName_of_isShlName hshl, sigsWithU32OfField_of_ne _ (by decide)] at hsig
                  exact hSigs.2.2.1 _ _ hsig
              obtain ⟨hpts, rfl⟩ := hpt
              injection hpts with h1 htl
              injection htl with h2 _
              subst h1; subst h2
              refine .call hsig (.cons ha (.cons (.call (ptys := [.field]) ?_ (.cons .literal .nil)) .nil))
              rw [show qualifyName "u32_of_field" = qualified "u32_of_field" from rfl,
                  sigsWithU32OfField_u32_of_field]
          | _ => cases htr
        · cases htr
  · cases htr

theorem hasTy_tryFuseLet {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) {env : Peephole.ConstEnv} {Γ : TyEnv}
    {nm : String} {val body e' : Expr} {tv tb : Lower.Ty}
    (htr : Peephole.tryFuseLet env nm val body = some e')
    (hv : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ val tv)
    (hb : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums ((nm, tv) :: Γ) body tb) :
    HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e' tb := by
  unfold Peephole.tryFuseLet at htr
  cases h1 : Peephole.tryDropDeadConst env nm val body with
  | some e =>
    rw [h1] at htr; simp only [Option.some.injEq] at htr; subst htr
    unfold Peephole.tryDropDeadConst at h1
    cases hc : Peephole.extractU32Const? env val with
    | none => simp [hc] at h1
    | some _ =>
      rw [hc] at h1; dsimp only at h1; split at h1
      · next hnf =>
        simp only [Option.some.injEq] at h1; subst h1
        simp only [Bool.not_eq_true'] at hnf
        exact hasTy_drop_bind hb hnf
      · cases h1
  | none =>
    rw [h1] at htr
    cases h2 : Peephole.tryFuseLetAdd3 nm val body with
    | some e =>
      rw [h2] at htr; simp only [Option.some.injEq] at htr; subst htr
      unfold Peephole.tryFuseLetAdd3 at h2
      cases ha : Peephole.matchAdd val with
      | none => simp [ha] at h2
      | some pab =>
        rcases pab with ⟨a, b⟩; rw [ha] at h2; dsimp only at h2
        rw [matchAdd_eq ha] at hv
        obtain ⟨rfl, haTy, hbTy⟩ := hasTy_u32Bin_inv (Or.inl rfl) hv
        split at h2
        · next y rhs rest =>
          cases hb with | letValue hrhsTy hpY hrestTy =>
          cases hpY
          cases hr : Peephole.matchAdd rhs with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            rw [matchAdd_eq hr] at hrhsTy
            obtain ⟨rfl, hpTy, hqTy⟩ := hasTy_u32Bin_inv (Or.inl rfl) hrhsTy
            split at h2
            · next hcond =>
              simp only [Option.some.injEq] at h2; subst h2
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
              have hqTy' := hasTy_drop_bind hqTy hcond.1.2
              have hrestTy' := hasTy_drop_bind_under hrestTy hcond.2
              refine .letValue (.call (ptys := [u32Ty, u32Ty, u32Ty]) ?_
                (.cons haTy (.cons hbTy (.cons hqTy' .nil)))) .bind hrestTy'
              rw [show qualifyName "UInt32::add3" = "UInt32::add3" from rfl,
                  sigsWithU32OfField_ext_lib fns rfl]; rfl
            · split at h2
              · next hcond =>
                simp only [Option.some.injEq] at h2; subst h2
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                have hpTy' := hasTy_drop_bind hpTy hcond.1.1.2
                have hrestTy' := hasTy_drop_bind_under hrestTy hcond.2
                refine .letValue (.call (ptys := [u32Ty, u32Ty, u32Ty]) ?_
                  (.cons hpTy' (.cons haTy (.cons hbTy .nil)))) .bind hrestTy'
                rw [show qualifyName "UInt32::add3" = "UInt32::add3" from rfl,
                    sigsWithU32OfField_ext_lib fns rfl]; rfl
              · cases h2
        · cases hr : Peephole.matchAdd body with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            rw [matchAdd_eq hr] at hb
            obtain ⟨rfl, hpTy, hqTy⟩ := hasTy_u32Bin_inv (Or.inl rfl) hb
            split at h2
            · next hcond =>
              simp only [Option.some.injEq] at h2; subst h2
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
              have hqTy' := hasTy_drop_bind hqTy hcond.2
              refine .call (ptys := [u32Ty, u32Ty, u32Ty]) ?_
                (.cons haTy (.cons hbTy (.cons hqTy' .nil)))
              rw [show qualifyName "UInt32::add3" = "UInt32::add3" from rfl,
                  sigsWithU32OfField_ext_lib fns rfl]; rfl
            · split at h2
              · next hcond =>
                simp only [Option.some.injEq] at h2; subst h2
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                have hpTy' := hasTy_drop_bind hpTy hcond.1.2
                refine .call (ptys := [u32Ty, u32Ty, u32Ty]) ?_
                  (.cons hpTy' (.cons haTy (.cons hbTy .nil)))
                rw [show qualifyName "UInt32::add3" = "UInt32::add3" from rfl,
                    sigsWithU32OfField_ext_lib fns rfl]; rfl
              · cases h2
    | none =>
      rw [h2] at htr
      cases h3 : Peephole.tryFuseLetRotr env nm val body with
      | some e =>
        rw [h3] at htr; simp only [Option.some.injEq] at htr; subst htr
        unfold Peephole.tryFuseLetRotr at h3
        cases hs1 : Peephole.matchShiftConst env val with
        | none => simp [hs1] at h3
        | some t1 =>
          rcases t1 with ⟨d1, x1, k1⟩; rw [hs1] at h3; dsimp only at h3
          obtain ⟨rfl, hx1Ty⟩ := hasTy_shift_inv hSigs hs1 hv
          split at h3
          · cases h3
          · split at h3
            · next s2 val2 body2 =>
              cases hb with | letValue hval2Ty hpS2 hbody2Ty =>
              cases hpS2
              split at h3
              · cases h3
              · cases hs2 : Peephole.matchShiftConst env val2 with
                | none => simp [hs2] at h3
                | some t2 =>
                  rcases t2 with ⟨d2, x2, k2⟩; rw [hs2] at h3; dsimp only at h3
                  obtain ⟨rfl, _⟩ := hasTy_shift_inv hSigs hs2 hval2Ty
                  split at h3
                  · cases h3
                  · cases hrot : Peephole.rotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                    | none => simp [hrot] at h3
                    | some rnm =>
                      rw [hrot] at h3; dsimp only at h3
                      have hrotTy : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ
                          (Lower.callE rnm [x1]) u32Ty := by
                        rcases rotrFnOf?_inv hrot with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
                        · refine .call (ptys := [u32Ty]) ?_ (.cons hx1Ty .nil)
                          rw [show qualifyName "UInt32::rotr16" = "UInt32::rotr16" from rfl,
                              sigsWithU32OfField_ext_lib fns rfl]; rfl
                        · refine .call (ptys := [u32Ty]) ?_ (.cons hx1Ty .nil)
                          rw [show qualifyName "UInt32::rotr8" = "UInt32::rotr8" from rfl,
                              sigsWithU32OfField_ext_lib fns rfl]; rfl
                      split at h3
                      · next y rhs rest =>
                        cases hbody2Ty with | letValue hrhsTy hpY hrestTy =>
                        cases hpY
                        cases hor : Peephole.matchOr rhs with
                        | none => simp [hor] at h3
                        | some _ =>
                          rw [hor] at h3; dsimp only at h3; split at h3
                          · next hcond =>
                            simp only [Option.some.injEq] at h3; subst h3
                            rw [matchOr_eq hor] at hrhsTy
                            obtain ⟨rfl, _, _⟩ := hasTy_u32Bin_inv (Or.inr (Or.inr rfl)) hrhsTy
                            simp only [Bool.and_eq_true] at hcond
                            have hrest1 := hasTy_drop_bind_under hrestTy hcond.2
                            have hrest2 := hasTy_drop_bind_under hrest1 hcond.1.2
                            exact .letValue hrotTy .bind hrest2
                          · cases h3
                      · cases hor : Peephole.matchOr body2 with
                        | none => simp [hor] at h3
                        | some _ =>
                          rw [hor] at h3; dsimp only at h3; split at h3
                          · simp only [Option.some.injEq] at h3; subst h3
                            rw [matchOr_eq hor] at hbody2Ty
                            obtain ⟨rfl, _, _⟩ := hasTy_u32Bin_inv (Or.inr (Or.inr rfl)) hbody2Ty
                            exact hrotTy
                          · cases h3
            · cases h3
      | none =>
        rw [h3] at htr
        cases h4 : Peephole.tryFuseLetXorRotr4 env nm val body with
        | some e =>
          rw [h4] at htr; simp only [Option.some.injEq] at htr; subst htr
          unfold Peephole.tryFuseLetXorRotr4 at h4; split at h4
          · next a b s1 val1 s2 val2 body2 hx =>
            rw [matchXor_eq hx] at hv
            obtain ⟨rfl, haTy, hbTy⟩ := hasTy_u32Bin_inv (Or.inr (Or.inl rfl)) hv
            cases hb with | letValue hval1Ty hpS1 hinner =>
            cases hpS1
            cases hinner with | letValue hval2Ty hpS2 hbody2Ty =>
            cases hpS2
            split at h4
            · cases h4
            · split at h4
              · next d1 _ k1 d2 _ k2 _ _ =>
                split at h4
                · cases h4
                · dsimp only at h4
                  cases hxr : Peephole.xorRotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                  | none => simp [hxr] at h4
                  | some xfn =>
                    rw [hxr] at h4; dsimp only at h4
                    have hxrTy : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ
                        (Lower.callE xfn [a, b]) u32Ty := by
                      rcases xorRotrFnOf?_inv hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
                      · refine .call (ptys := [u32Ty, u32Ty]) ?_ (.cons haTy (.cons hbTy .nil))
                        rw [show qualifyName "UInt32::xor_rotr12" = "UInt32::xor_rotr12" from rfl,
                            sigsWithU32OfField_ext_lib fns rfl]; rfl
                      · refine .call (ptys := [u32Ty, u32Ty]) ?_ (.cons haTy (.cons hbTy .nil))
                        rw [show qualifyName "UInt32::xor_rotr7" = "UInt32::xor_rotr7" from rfl,
                            sigsWithU32OfField_ext_lib fns rfl]; rfl
                    split at h4
                    · next y rhs rest =>
                      cases hbody2Ty with | letValue hrhsTy hpY hrestTy =>
                      cases hpY
                      cases hor : Peephole.matchOr rhs with
                      | none => simp [hor] at h4
                      | some _ =>
                        rw [hor] at h4; dsimp only at h4; split at h4
                        · next hcond =>
                          simp only [Option.some.injEq] at h4; subst h4
                          rw [matchOr_eq hor] at hrhsTy
                          obtain ⟨rfl, _, _⟩ := hasTy_u32Bin_inv (Or.inr (Or.inr rfl)) hrhsTy
                          simp only [Bool.and_eq_true] at hcond
                          have hrest1 := hasTy_drop_bind_under hrestTy hcond.2
                          have hrest2 := hasTy_drop_bind_under hrest1 hcond.1.2
                          have hrest3 := hasTy_drop_bind_under hrest2 hcond.1.1.2
                          exact .letValue hxrTy .bind hrest3
                        · cases h4
                    · cases hor : Peephole.matchOr body2 with
                      | none => simp [hor] at h4
                      | some _ =>
                        rw [hor] at h4; dsimp only at h4; split at h4
                        · simp only [Option.some.injEq] at h4; subst h4
                          rw [matchOr_eq hor] at hbody2Ty
                          obtain ⟨rfl, _, _⟩ := hasTy_u32Bin_inv (Or.inr (Or.inr rfl)) hbody2Ty
                          exact hxrTy
                        · cases h4
              · cases h4
          · cases h4
        | none =>
          rw [h4] at htr
          unfold Peephole.tryFuseLetXorRotrHalf at htr
          cases hx : Peephole.matchXor val with
          | none => simp [hx] at htr
          | some pab =>
            rcases pab with ⟨a, b⟩; rw [hx] at htr; dsimp only at htr
            rw [matchXor_eq hx] at hv
            obtain ⟨rfl, haTy, hbTy⟩ := hasTy_u32Bin_inv (Or.inr (Or.inl rfl)) hv
            split at htr
            · next y rhs rest =>
              cases hb with | letValue hrhsTy hpY hrestTy =>
              cases hpY
              cases hor : Peephole.matchOr rhs with
              | none => simp [hor] at htr
              | some pe =>
                rcases pe with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                rw [matchOr_eq hor] at hrhsTy
                obtain ⟨rfl, _, _⟩ := hasTy_u32Bin_inv (Or.inr (Or.inr rfl)) hrhsTy
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨_, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr; split at htr
                  · cases htr
                  · next hnot =>
                    cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      have hcond : (nm == y || !Peephole.occursFree nm rest) = true := by
                        by_contra hfalse
                        apply hnot
                        simp [Bool.eq_false_iff.mpr hfalse]
                      have hrestTy' := hasTy_drop_bind_under hrestTy hcond
                      rcases xorRotrFnOf?_inv hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
                      · refine .letValue (.call (ptys := [u32Ty, u32Ty]) ?_ (.cons haTy (.cons hbTy .nil))) .bind hrestTy'
                        rw [show qualifyName "UInt32::xor_rotr12" = "UInt32::xor_rotr12" from rfl,
                            sigsWithU32OfField_ext_lib fns rfl]; rfl
                      · refine .letValue (.call (ptys := [u32Ty, u32Ty]) ?_ (.cons haTy (.cons hbTy .nil))) .bind hrestTy'
                        rw [show qualifyName "UInt32::xor_rotr7" = "UInt32::xor_rotr7" from rfl,
                            sigsWithU32OfField_ext_lib fns rfl]; rfl
            · cases hor : Peephole.matchOr body with
              | none => simp [hor] at htr
              | some pe =>
                rcases pe with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                rw [matchOr_eq hor] at hb
                obtain ⟨rfl, _, _⟩ := hasTy_u32Bin_inv (Or.inr (Or.inr rfl)) hb
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨_, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr; split at htr
                  · cases htr
                  · cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      rcases xorRotrFnOf?_inv hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
                      · refine .call (ptys := [u32Ty, u32Ty]) ?_ (.cons haTy (.cons hbTy .nil))
                        rw [show qualifyName "UInt32::xor_rotr12" = "UInt32::xor_rotr12" from rfl,
                            sigsWithU32OfField_ext_lib fns rfl]; rfl
                      · refine .call (ptys := [u32Ty, u32Ty]) ?_ (.cons haTy (.cons hbTy .nil))
                        rw [show qualifyName "UInt32::xor_rotr7" = "UInt32::xor_rotr7" from rfl,
                            sigsWithU32OfField_ext_lib fns rfl]; rfl

theorem fuseList_length (env : Peephole.ConstEnv) :
    ∀ xs : List Expr, (Peephole.fuseList env xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (fuseList_length env xs)

mutual

theorem hasTy_fuseExpr {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) :
    ∀ (env : Peephole.ConstEnv) {Γ : TyEnv} {e : Expr} {t : Lower.Ty},
      HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e t →
      HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ (Peephole.fuseExpr env e) t
  | _, _, _, _, .literal => .literal
  | _, _, _, _, .var hl => .var hl
  | env, _, _, _, .tuple items => .tuple (hasTy_fuseList hSigs env items)
  | env, _, _, _, .array hlen items =>
    .array (by rw [fuseList_length]; exact hlen) (hasTy_fuseList hSigs env items)
  | env, _, _, _, .repeat hx => .repeat (hasTy_fuseExpr hSigs env hx)
  | env, _, _, _, .index hx => .index (hasTy_fuseExpr hSigs env hx)
  | env, _, _, _, .project hx hget => .project (hasTy_fuseExpr hSigs env hx) hget
  | env, _, _, _, .slice hnot hx => .slice hnot (hasTy_fuseExpr hSigs env hx)
  | env, _, _, _, .construct h1 h2 h3 h4 hctor items =>
    .construct h1 h2 h3 h4 hctor (hasTy_fuseList hSigs env items)
  | env, _, _, _, .builtin items => .builtin (hasTy_fuseList hSigs env items)
  | env, _, _, _, .store hx => .store (hasTy_fuseExpr hSigs env hx)
  | env, _, _, _, .load hx => .load (hasTy_fuseExpr hSigs env hx)
  | env, _, _, _, .hint hfo hx => .hint hfo (hasTy_fuseExpr hSigs env hx)
  | env, _, _, _, .neg hx => .neg (hasTy_fuseExpr hSigs env hx)
  | env, _, _, _, .binary hl hr =>
    .binary (hasTy_fuseExpr hSigs env hl) (hasTy_fuseExpr hSigs env hr)
  | env, _, _, _, .call (nm := nm) hsig items => by
    simp only [Peephole.fuseExpr]
    have hcall : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums _
        (.call nm (some []) (Peephole.fuseList env _)) _ :=
      .call hsig (hasTy_fuseList hSigs env items)
    cases htr : Peephole.tryFuseCall env nm (some []) (Peephole.fuseList env _) with
    | none => simpa using hcall
    | some e' => simpa using hasTy_tryFuseCall hSigs htr hcall
  | env, _, _, _, .letValue (p := p) (x := v) (b := b) hv hp hb => by
    cases p with
    | bind nm =>
      cases hp
      simp only [Peephole.fuseExpr]
      have hv' := hasTy_fuseExpr hSigs env hv
      have hb' := hasTy_fuseExpr hSigs
        (match Peephole.extractU32Const? env (Peephole.fuseExpr env v) with
         | some k => (nm, k) :: Peephole.envRemove [nm] env
         | none => Peephole.envRemove [nm] env) hb
      cases htr : Peephole.tryFuseLet env nm (Peephole.fuseExpr env v) (Peephole.fuseExpr _ b) with
      | none => exact .letValue hv' .bind hb'
      | some e' => exact hasTy_tryFuseLet hSigs htr hv' hb'
    | wildcard | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp only [Peephole.fuseExpr]
      exact .letValue (hasTy_fuseExpr hSigs env hv) hp (hasTy_fuseExpr hSigs _ hb)
  | env, _, _, _, .matchValue hs harms =>
    .matchValue (hasTy_fuseExpr hSigs env hs) (hasTy_fuseArms hSigs env harms)

theorem hasTy_fuseList {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) :
    ∀ (env : Peephole.ConstEnv) {Γ : TyEnv} {xs : List Expr} {ts : List Lower.Ty},
      HasTyList (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ xs ts →
      HasTyList (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ (Peephole.fuseList env xs) ts
  | _, _, _, _, .nil => .nil
  | env, _, _, _, .cons hd tl =>
    .cons (hasTy_fuseExpr hSigs env hd) (hasTy_fuseList hSigs env tl)

theorem hasTy_fuseArms {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) :
    ∀ (env : Peephole.ConstEnv) {Γ : TyEnv} {ts tb : Lower.Ty} {arms : List (Pat × Expr)},
      HasTyArms (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ ts arms tb →
      HasTyArms (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ ts (Peephole.fuseArms env arms) tb
  | _, _, _, _, _, .nil => .nil
  | env, _, _, _, _, .cons hp hb tl =>
    .cons hp (hasTy_fuseExpr hSigs _ hb) (hasTy_fuseArms hSigs env tl)

end

end FuseExprHelpers

section FuseExprEval

variable {F : Type} [Field F] [DecidableEq F]

private theorem evalExpr_lift_bind {world : World F} {locals : Environment F Nat}
    {nm : String} {v : SourceValue F} {e : Expr} {h h' : Heap F} {r : SourceValue F}
    (hc : isCleanExpr e = true) (hnot : Peephole.occursFree nm e = false)
    (ev : EvalExpr world [] locals (qualifyExprF F e) h r h') :
    EvalExpr world [] ((nm, v) :: locals) (qualifyExprF F e) h r h' := by
  refine evalExpr_localsAgree hc (fun z hz => ?_) ev
  have hne : z ≠ nm := by
    intro heq; subst heq; rw [hasFreeVar_eq_occursFree z hc, hnot] at hz; cases hz
  simp [beq_false_of_ne (Ne.symm hne)]

private theorem evalExpr_lift_bind_under {world : World F} {locals : Environment F Nat}
    {y nm : String} {vy v : SourceValue F} {e : Expr} {h h' : Heap F} {r : SourceValue F}
    (hc : isCleanExpr e = true)
    (hcond : (nm == y || !Peephole.occursFree nm e) = true)
    (ev : EvalExpr world [] ((y, vy) :: locals) (qualifyExprF F e) h r h') :
    EvalExpr world [] ((y, vy) :: (nm, v) :: locals) (qualifyExprF F e) h r h' := by
  refine evalExpr_localsAgree hc (fun z hz => ?_) ev
  by_cases hzy : z = y
  · subst hzy; simp
  · simp only [List.find?_cons, beq_false_of_ne (Ne.symm hzy)]
    have hznm : z ≠ nm := by
      intro heq; subst heq
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
      rcases hcond with rfl | hnf
      · exact hzy rfl
      · rw [hasFreeVar_eq_occursFree z hc, hnf] at hz; cases hz
    simp [beq_false_of_ne (Ne.symm hznm)]

/-- Build `EvalExpr` for any matched constant shift `u32_shr(x, c)` or `u32_shl(x, c)`! -/
private theorem evalExpr_shift_mk {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} (spec : U32WorldSpec world) (hSigs : HasU32HelperSigs fns)
    {env : Peephole.ConstEnv} {Γ : TyEnv} {locals : Environment F Nat}
    {e x : Expr} {isR : Bool} {k nx : Nat} {vx : SourceValue F} {h h1 : Heap F}
    (hsh : Peephole.matchShiftConst env e = some (isR, x, k))
    (hlb : literalsBounded e = true)
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e u32Ty)
    (hce : ConstEnvOk env locals Γ)
    (evX : EvalExpr world [] locals (qualifyExprF F x) h vx h1)
    (hvx : isU32Val nx vx) :
    ∃ r, EvalExpr world [] locals (qualifyExprF F e) h r h1 ∧
      (if isR then isU32Val (nx >>> k) r else isU32Val ((nx <<< k) % U32.base) r) := by
  obtain ⟨nm, c, k0, rfl, hcext, rfl, hdir⟩ := matchShiftConst_inv hsh
  cases hty with | call hsig items =>
  cases items with | cons _ items1 =>
  cases items1 with | cons hc items2 =>
  cases items2
  have hlbArgs := literalsBounded_call_args hlb
  simp only [literalsBoundedList, Bool.and_eq_true] at hlbArgs
  rw [qualifyExprF_call]
  simp only [Option.map_some, List.map_nil, List.map_cons]
  rcases hdir with ⟨rfl, hshr⟩ | ⟨rfl, hshl⟩
  · have hq := qualifyName_of_isShrName hshr
    rw [hq, sigsWithU32OfField_of_ne _ (by decide)] at hsig
    obtain ⟨hpt, _⟩ := hSigs.2.1 _ _ hsig
    simp only [List.cons.injEq, and_true] at hpt; obtain ⟨rfl, rfl⟩ := hpt
    obtain ⟨vc, evC, hvc⟩ := evalExpr_extractU32Const?_mk spec h1 hcext hlbArgs.2.1 hc hce
    have hlt : nx >>> (k0 % 32) < U32.base := by
      rw [Nat.shiftRight_eq_div_pow]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (isU32Val_lt hvx)
    let wr := u32ValOfNat F (nx >>> (k0 % 32))
    have hwr : isU32Val (nx >>> (k0 % 32)) wr := isU32Val_u32ValOfNat hlt
    refine ⟨wr, .call (.cons evX (.cons evC .nil)) ?_, hwr⟩
    rw [hq]
    simpa [instanceName, Instance.symbol] using spec.shr_mk nx k0 vx vc wr h1 hvx (hvc rfl) hwr
  · have hq := qualifyName_of_isShlName hshl
    rw [hq, sigsWithU32OfField_of_ne _ (by decide)] at hsig
    obtain ⟨hpt, _⟩ := hSigs.2.2.1 _ _ hsig
    simp only [List.cons.injEq, and_true] at hpt; obtain ⟨rfl, rfl⟩ := hpt
    obtain ⟨vc, evC, hvc⟩ := evalExpr_extractU32Const?_mk spec h1 hcext hlbArgs.2.1 hc hce
    let wr := u32ValOfNat F ((nx <<< (k0 % 32)) % U32.base)
    have hwr : isU32Val ((nx <<< (k0 % 32)) % U32.base) wr :=
      isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
    refine ⟨wr, .call (.cons evX (.cons evC .nil)) ?_, hwr⟩
    rw [hq]
    simpa [instanceName, Instance.symbol] using spec.shl_mk nx k0 vx vc wr h1 hvx (hvc rfl) hwr

private theorem nat_lor_comm (a b : Nat) : a ||| b = b ||| a := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]

/-- Build `EvalExpr` for `UInt32::or(e1, e2)` from a matched rotation pair `(x, kShr, kShl)`! -/
private theorem evalExpr_rotPair_mk {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} (spec : U32WorldSpec world) (hSigs : HasU32HelperSigs fns)
    {env : Peephole.ConstEnv} {Γ : TyEnv} {locals : Environment F Nat}
    {e1 e2 x : Expr} {kShr kShl nx : Nat} {vx r : SourceValue F} {h : Heap F}
    (hrp : Peephole.matchRotPair env e1 e2 = some (x, kShr, kShl))
    (hlb1 : literalsBounded e1 = true) (hlb2 : literalsBounded e2 = true)
    (hty1 : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e1 u32Ty)
    (hty2 : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e2 u32Ty)
    (hce : ConstEnvOk env locals Γ)
    (evX : EvalExpr world [] locals (qualifyExprF F x) h vx h)
    (hvx : isU32Val nx vx)
    (hr : isU32Val ((nx >>> kShr) ||| ((nx <<< kShl) % U32.base)) r) :
    EvalExpr world [] locals (qualifyExprF F (.call "UInt32::or" (some []) [e1, e2])) h r h := by
  rw [qualifyExprF_call]
  simp only [Option.map_some, List.map_nil, List.map_cons,
    show qualifyName "UInt32::or" = "UInt32::or" from rfl]
  rcases (matchRotPair_inv hrp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨v1, ev1, hv1⟩ := evalExpr_shift_mk spec hSigs h1 hlb1 hty1 hce evX hvx
    obtain ⟨v2, ev2, hv2⟩ := evalExpr_shift_mk spec hSigs h2 hlb2 hty2 hce evX hvx
    exact .call (.cons ev1 (.cons ev2 .nil))
      (by simpa [instanceName, Instance.symbol] using spec.or_mk _ _ v1 v2 r h hv1 hv2 hr)
  · obtain ⟨v1, ev1, hv1⟩ := evalExpr_shift_mk spec hSigs h1 hlb1 hty1 hce evX hvx
    obtain ⟨v2, ev2, hv2⟩ := evalExpr_shift_mk spec hSigs h2 hlb2 hty2 hce evX hvx
    have hr' : isU32Val (((nx <<< kShl) % U32.base) ||| (nx >>> kShr)) r := by
      rwa [nat_lor_comm]
    exact .call (.cons ev1 (.cons ev2 .nil))
      (by simpa [instanceName, Instance.symbol] using spec.or_mk _ _ v1 v2 r h hv1 hv2 hr')

/-- Backward soundness of `Peephole.tryFuseCall`! -/
theorem evalExpr_tryFuseCall_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns)
    {env : Peephole.ConstEnv} {Γ : TyEnv} {locals : Environment F Nat}
    {nm : String} {xs : List Expr} {e' : Expr} {t : Lower.Ty} {h h' : Heap F} {r : SourceValue F}
    (htr : Peephole.tryFuseCall env nm (some []) xs = some e')
    (hlb : literalsBoundedList xs = true)
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ (.call nm (some []) xs) t)
    (henv : EnvOk enums h h.length Γ locals)
    (hce : ConstEnvOk env locals Γ)
    (ev : EvalExpr world [] locals (qualifyExprF F e') h r h') :
    EvalExpr world [] locals (qualifyExprF F (.call nm (some []) xs)) h r h' := by
  unfold Peephole.tryFuseCall at htr; split at htr
  · next a b _ =>
    simp only [literalsBoundedList, Bool.and_eq_true] at hlb
    obtain ⟨hlbA, hlbB, _⟩ := hlb
    split at htr
    · next hadd =>
      simp only [beq_iff_eq] at hadd; subst hadd
      obtain ⟨rfl, haTy, hbTy⟩ := hasTy_u32Bin_inv (Or.inl rfl) hty
      cases hma : Peephole.matchAdd a with
      | some pab =>
        rcases pab with ⟨x, y⟩; rw [hma] at htr; simp only [Option.some.injEq] at htr; subst htr
        have haEq := matchAdd_eq hma; subst haEq
        obtain ⟨_, hxTy, hyTy⟩ := hasTy_u32Bin_inv (Or.inl rfl) haTy
        rw [Lower.callE, qualifyExprF_call] at ev
        simp only [Option.map_some, List.map_nil, List.map_cons,
          show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at ev
        obtain ⟨vx, vy, vb, h1, h2, hm, evX, evY, evB, hfn⟩ := evalExpr_call3_inv ev
        have hokX := evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hxTy henv evX
        have hext1 := evX.heap_extends
        have hokY := evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hyTy (henv.mono hext1 hext1.length_le) evY
        have hext2 := hext1.trans evY.heap_extends
        have hokB := evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hbTy (henv.mono hext2 hext2.length_le) evB
        obtain ⟨nx, hnx⟩ := (ValOk_u32 ..).mp hokX
        obtain ⟨ny, hny⟩ := (ValOk_u32 ..).mp hokY
        obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp hokB
        obtain ⟨hr, rfl⟩ := spec.peep.add3 nx ny nb vx vy vb hm r h' hnx hny hnb hfn
        let vxy := u32ValOfNat F ((nx + ny) % U32.base)
        have hvxy : isU32Val ((nx + ny) % U32.base) vxy := isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
        have hr' : isU32Val (((nx + ny) % U32.base + nb) % U32.base) r := by
          rwa [Peephole.add3_left_nat]
        rw [qualifyExprF_call]
        simp only [Option.map_some, List.map_nil, List.map_cons,
          show qualifyName "UInt32::add" = "UInt32::add" from rfl]
        refine .call (.cons ?_ (.cons evB .nil))
          (by simpa [instanceName, Instance.symbol] using spec.add_mk _ nb vxy vb r h' hvxy hnb hr')
        rw [qualifyExprF_call]
        simp only [Option.map_some, List.map_nil, List.map_cons,
          show qualifyName "UInt32::add" = "UInt32::add" from rfl]
        exact .call (.cons evX (.cons evY .nil))
          (by simpa [instanceName, Instance.symbol] using spec.add_mk nx ny vx vy vxy h2 hnx hny hvxy)
      | none =>
        rw [hma] at htr; dsimp only at htr
        cases hmb : Peephole.matchAdd b with
        | none => simp [hmb] at htr
        | some pyz =>
          rcases pyz with ⟨y, z⟩; rw [hmb] at htr; simp only [Option.some.injEq] at htr; subst htr
          have hbEq := matchAdd_eq hmb; subst hbEq
          obtain ⟨_, hyTy, hzTy⟩ := hasTy_u32Bin_inv (Or.inl rfl) hbTy
          rw [Lower.callE, qualifyExprF_call] at ev
          simp only [Option.map_some, List.map_nil, List.map_cons,
            show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at ev
          obtain ⟨va, vy, vz, h1, h2, hm, evA, evY, evZ, hfn⟩ := evalExpr_call3_inv ev
          have hokA := evalExpr_valOk_ext hnd hHas hProv hLib spec hWT haTy henv evA
          have hext1 := evA.heap_extends
          have hokY := evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hyTy (henv.mono hext1 hext1.length_le) evY
          have hext2 := hext1.trans evY.heap_extends
          have hokZ := evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hzTy (henv.mono hext2 hext2.length_le) evZ
          obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp hokA
          obtain ⟨ny, hny⟩ := (ValOk_u32 ..).mp hokY
          obtain ⟨nz, hnz⟩ := (ValOk_u32 ..).mp hokZ
          obtain ⟨hr, rfl⟩ := spec.peep.add3 na ny nz va vy vz hm r h' hna hny hnz hfn
          let vyz := u32ValOfNat F ((ny + nz) % U32.base)
          have hvyz : isU32Val ((ny + nz) % U32.base) vyz := isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
          have hr' : isU32Val ((na + (ny + nz) % U32.base) % U32.base) r := by
            rwa [Peephole.add3_right_nat]
          rw [qualifyExprF_call]
          simp only [Option.map_some, List.map_nil, List.map_cons,
            show qualifyName "UInt32::add" = "UInt32::add" from rfl]
          refine .call (.cons evA (.cons ?_ .nil))
            (by simpa [instanceName, Instance.symbol] using spec.add_mk na _ va vyz r h' hna hvyz hr')
          rw [qualifyExprF_call]
          simp only [Option.map_some, List.map_nil, List.map_cons,
            show qualifyName "UInt32::add" = "UInt32::add" from rfl]
          exact .call (.cons evY (.cons evZ .nil))
            (by simpa [instanceName, Instance.symbol] using spec.add_mk ny nz vy vz vyz h' hny hnz hvyz)
    · split at htr
      · next hor =>
        simp only [beq_iff_eq] at hor; subst hor
        obtain ⟨rfl, haTy, hbTy⟩ := hasTy_u32Bin_inv (Or.inr (Or.inr rfl)) hty
        cases hr : Peephole.matchRotPair env a b with
        | none => simp [hr] at htr
        | some tr =>
          rcases tr with ⟨x, kShr, kShl⟩; rw [hr] at htr; dsimp only at htr
          obtain ⟨hpX, hpair⟩ := matchRotPair_inv hr
          have hxTy : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ x u32Ty := by
            rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (hasTy_shift_inv hSigs h1 haTy).2
          cases hrot : Peephole.rotrFnOf? kShr kShl with
          | some rnm =>
            rw [hrot] at htr; simp only [Option.some.injEq] at htr; subst htr
            rw [Lower.callE, qualifyExprF_call] at ev
            simp only [Option.map_some, List.map_nil, List.map_cons] at ev
            obtain ⟨vx, hm, evX, hfn⟩ := evalExpr_call1_inv ev
            have h1 := evalExpr_isHeapPure hnd hHas hProv hLib spec hWT hSigs hpX hxTy henv evX
            subst h1
            have hokX := evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hxTy henv evX
            obtain ⟨nx, hnx⟩ := (ValOk_u32 ..).mp hokX
            rcases rotrFnOf?_inv hrot with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · obtain ⟨hrU, rfl⟩ := spec.peep.rotr16 nx vx hm r h' hnx hfn
              exact evalExpr_rotPair_mk spec hSigs hr hlbA hlbB haTy hbTy hce evX hnx hrU
            · obtain ⟨hrU, rfl⟩ := spec.peep.rotr8 nx vx hm r h' hnx hfn
              exact evalExpr_rotPair_mk spec hSigs hr hlbA hlbB haTy hbTy hce evX hnx hrU
          | none =>
            rw [hrot] at htr; dsimp only at htr
            cases hxr : Peephole.xorRotrFnOf? kShr kShl with
            | none => simp [hxr] at htr
            | some xfn =>
              cases hxor : Peephole.matchXor x with
              | none => simp [hxr, hxor] at htr
              | some puv =>
                rcases puv with ⟨u, w⟩; rw [hxr, hxor] at htr
                simp only [Option.some.injEq] at htr; subst htr
                have hxEq := matchXor_eq hxor; subst hxEq
                obtain ⟨_, huTy, hwTy⟩ := hasTy_u32Bin_inv (Or.inr (Or.inl rfl)) hxTy
                simp only [Peephole.isHeapPure, Peephole.isHeapPureList, Bool.and_eq_true] at hpX
                obtain ⟨_, hpU, hpW, _⟩ := hpX
                rw [Lower.callE, qualifyExprF_call] at ev
                simp only [Option.map_some, List.map_nil, List.map_cons] at ev
                obtain ⟨vu, vw, h1, hm, evU, evW, hfn⟩ := evalExpr_call2_inv ev
                have hh1 := evalExpr_isHeapPure hnd hHas hProv hLib spec hWT hSigs hpU huTy henv evU
                subst hh1
                have hh2 := evalExpr_isHeapPure hnd hHas hProv hLib spec hWT hSigs hpW hwTy henv evW
                subst hh2
                obtain ⟨nu, hnu⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT huTy henv evU)
                obtain ⟨nw, hnw⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hwTy henv evW)
                let vxor := u32ValOfNat F (Nat.xor nu nw)
                have hvxor : isU32Val (Nat.xor nu nw) vxor :=
                  isU32Val_u32ValOfNat (Nat.xor_lt_two_pow (n := 32) (isU32Val_lt hnu) (isU32Val_lt hnw))
                have evXor : EvalExpr world [] locals (qualifyExprF F (.call "UInt32::xor" (some []) [u, w])) hm vxor hm := by
                  rw [qualifyExprF_call]
                  simp only [Option.map_some, List.map_nil, List.map_cons,
                    show qualifyName "UInt32::xor" = "UInt32::xor" from rfl]
                  exact .call (.cons evU (.cons evW .nil))
                    (by simpa [instanceName, Instance.symbol] using spec.xor_mk nu nw vu vw vxor hm hnu hnw hvxor)
                rcases xorRotrFnOf?_inv hxr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                · obtain ⟨hrU, rfl⟩ := spec.peep.xor_rotr12 nu nw vu vw hm r h' hnu hnw hfn
                  exact evalExpr_rotPair_mk spec hSigs hr hlbA hlbB haTy hbTy hce evXor hvxor hrU
                · obtain ⟨hrU, rfl⟩ := spec.peep.xor_rotr7 nu nw vu vw hm r h' hnu hnw hfn
                  exact evalExpr_rotPair_mk spec hSigs hr hlbA hlbB haTy hbTy hce evXor hvxor hrU
      · split at htr
        · next hsh =>
          cases b with
          | var vn =>
            dsimp only at htr
            cases hl : env.lookup vn with
            | none => simp [hl] at htr
            | some k =>
              rw [hl] at htr; simp only [Option.some.injEq] at htr; subst htr
              cases hty with | call hsig items =>
              cases items with | cons haTy items1 =>
              cases items1 with | cons hbTy items2 =>
              cases items2
              cases hbTy with | var hΓvn =>
              obtain ⟨vvn, hfound, huVn⟩ := hce vn k hl
              rw [Lower.callE] at ev
              rw [qualifyExprF_call] at ev ⊢
              simp only [Option.map_some, List.map_nil, List.map_cons] at ev ⊢
              obtain ⟨va, vk, h1, h2, evA, evK, hfn⟩ := evalExpr_call2_inv ev
              rw [Lower.callE, Lower.litE, qualifyExprF_call] at evK
              simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_literal,
                show qualifyName "u32_of_field" = qualified "u32_of_field" from rfl] at evK
              obtain ⟨vl, hl1, evL, hfnK⟩ := evalExpr_call1_inv evK
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evL
              obtain ⟨⟨k', hk', hfeq, hvk⟩, rfl⟩ := spec.u32_of_field _ _ _ _ hfnK
              have hkEq : k % 32 = k' := spec.fc.natCast_inj56
                (lt_trans (Nat.mod_lt k (by omega)) (by decide)) hk' (Value.field.inj hfeq)
              subst hkEq
              have hvk' : isU32Val (k % 32) vk := by
                rwa [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt k (by omega)) (by decide))] at hvk
              simp only [Bool.or_eq_true] at hsh
              rcases hsh with hshr | hshl
              · have hq := qualifyName_of_isShrName hshr
                rw [hq, sigsWithU32OfField_of_ne _ (by decide)] at hsig
                obtain ⟨hpt, rfl⟩ := hSigs.2.1 _ _ hsig
                simp only [List.cons.injEq, and_true] at hpt; obtain ⟨rfl, rfl⟩ := hpt
                obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT haTy henv evA)
                rw [hq] at hfn ⊢
                obtain ⟨hrU, rfl⟩ := spec.peep.shr na (k % 32) va vk h2 r h' hna hvk' hfn
                rw [Nat.mod_mod] at hrU
                refine .call (.cons evA (.cons (by rw [qualifyExprF_var]; exact .var hfound) .nil)) ?_
                simpa [instanceName, Instance.symbol] using
                  spec.shr_mk na k va vvn r h' hna (huVn hΓvn) hrU
              · have hq := qualifyName_of_isShlName hshl
                rw [hq, sigsWithU32OfField_of_ne _ (by decide)] at hsig
                obtain ⟨hpt, rfl⟩ := hSigs.2.2.1 _ _ hsig
                simp only [List.cons.injEq, and_true] at hpt; obtain ⟨rfl, rfl⟩ := hpt
                obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT haTy henv evA)
                rw [hq] at hfn ⊢
                obtain ⟨hrU, rfl⟩ := spec.peep.shl na (k % 32) va vk h2 r h' hna hvk' hfn
                rw [Nat.mod_mod] at hrU
                refine .call (.cons evA (.cons (by rw [qualifyExprF_var]; exact .var hfound) .nil)) ?_
                simpa [instanceName, Instance.symbol] using
                  spec.shl_mk na k va vvn r h' hna (huVn hΓvn) hrU
          | _ => cases htr
        · cases htr
  · cases htr

/-- Backward soundness of `Peephole.tryFuseLet`! -/
theorem evalExpr_tryFuseLet_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns)
    {env : Peephole.ConstEnv} {Γ : TyEnv} {locals : Environment F Nat}
    {nm : String} {val body e' : Expr} {tv tb : Lower.Ty} {h h' : Heap F} {r : SourceValue F}
    (htr : Peephole.tryFuseLet env nm val body = some e')
    (hlbV : literalsBounded val = true) (hlbB : literalsBounded body = true)
    (hv : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ val tv)
    (hb : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums ((nm, tv) :: Γ) body tb)
    (henv : EnvOk enums h h.length Γ locals)
    (hce : ConstEnvOk env locals Γ)
    (hnotNm : nm ∉ env.map Prod.fst)
    (hnotB : ∀ s, hasBoundVar s body = true → s ∉ env.map Prod.fst)
    (ev : EvalExpr world [] locals (qualifyExprF F e') h r h') :
    EvalExpr world [] locals (qualifyExprF F (.letValue (.bind nm) val body)) h r h' := by
  unfold Peephole.tryFuseLet at htr
  cases h1 : Peephole.tryDropDeadConst env nm val body with
  | some e =>
    rw [h1] at htr; simp only [Option.some.injEq] at htr; subst htr
    unfold Peephole.tryDropDeadConst at h1
    cases hcext : Peephole.extractU32Const? env val with
    | none => simp [hcext] at h1
    | some k =>
      rw [hcext] at h1; dsimp only at h1; split at h1
      · next hnf =>
        simp only [Option.some.injEq] at h1; subst h1
        simp only [Bool.not_eq_true'] at hnf
        obtain ⟨v0, evV, _⟩ := evalExpr_extractU32Const?_mk spec h hcext hlbV hv hce
        rw [qualifyExprF_letValue]
        exact .letValue evV (matchPattern_bind_ok nm v0)
          (evalExpr_lift_bind hb.isClean hnf ev)
      · cases h1
  | none =>
    rw [h1] at htr
    cases h2 : Peephole.tryFuseLetAdd3 nm val body with
    | some e =>
      rw [h2] at htr; simp only [Option.some.injEq] at htr; subst htr
      unfold Peephole.tryFuseLetAdd3 at h2
      cases ha : Peephole.matchAdd val with
      | none => simp [ha] at h2
      | some pab =>
        rcases pab with ⟨a, b⟩; rw [ha] at h2; dsimp only at h2
        have hvalEq := matchAdd_eq ha; subst hvalEq
        obtain ⟨rfl, haTy, hbTy⟩ := hasTy_u32Bin_inv (Or.inl rfl) hv
        split at h2
        · next y rhs rest =>
          cases hb with | letValue hrhsTy hpY hrestTy =>
          cases hpY
          cases hr : Peephole.matchAdd rhs with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            have hrhsEq := matchAdd_eq hr; subst hrhsEq
            obtain ⟨rfl, hpTy, hqTy⟩ := hasTy_u32Bin_inv (Or.inl rfl) hrhsTy
            split at h2
            · next hcond =>
              simp only [Option.some.injEq] at h2; subst h2
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
              obtain ⟨⟨rfl, hnfQ⟩, hcondRest⟩ := hcond
              have hqTy' := hasTy_drop_bind hqTy hnfQ
              rw [Lower.letE] at ev
              obtain ⟨vy, h1', evAdd3, evRest⟩ := evalExpr_let_bind_qual_inv ev
              rw [Lower.callE, qualifyExprF_call] at evAdd3
              simp only [Option.map_some, List.map_nil, List.map_cons,
                show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at evAdd3
              obtain ⟨va, vb, vq, ha1, hb1, hm, evA, evB, evQ, hfn⟩ := evalExpr_call3_inv evAdd3
              obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT haTy henv evA)
              have hext1 := evA.heap_extends
              obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hbTy (henv.mono hext1 hext1.length_le) evB)
              have hext2 := hext1.trans evB.heap_extends
              obtain ⟨nq, hnq⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hqTy' (henv.mono hext2 hext2.length_le) evQ)
              obtain ⟨hvy, rfl⟩ := spec.peep.add3 na nb nq va vb vq hm vy h1' hna hnb hnq hfn
              let vnm := u32ValOfNat F ((na + nb) % U32.base)
              have hvnm : isU32Val ((na + nb) % U32.base) vnm := isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
              have hvy' : isU32Val (((na + nb) % U32.base + nq) % U32.base) vy := by
                rwa [Peephole.add3_left_nat]
              rw [qualifyExprF_letValue, qualifyExprF_call, qualifyExprF_letValue, qualifyExprF_call]
              simp only [Option.map_some, List.map_nil, List.map_cons,
                show qualifyName "UInt32::add" = "UInt32::add" from rfl]
              refine .letValue (.call (.cons evA (.cons evB .nil))
                  (by simpa [instanceName, Instance.symbol] using spec.add_mk na nb va vb vnm hb1 hna hnb hvnm))
                (matchPattern_bind_ok nm vnm) ?_
              have evVar : EvalExpr world [] ((nm, vnm) :: locals) (qualifyExprF F (Lower.vE nm)) hb1 vnm hb1 := by
                rw [Lower.vE, qualifyExprF_var]; exact .var (by simp)
              refine .letValue (.call (.cons evVar (.cons (evalExpr_lift_bind hqTy.isClean hnfQ evQ) .nil))
                  (by simpa [instanceName, Instance.symbol] using spec.add_mk _ nq vnm vq vy h1' hvnm hnq hvy'))
                (matchPattern_bind_ok y vy)
                (evalExpr_lift_bind_under hrestTy.isClean hcondRest evRest)
            · split at h2
              · next hcond =>
                simp only [Option.some.injEq] at h2; subst h2
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                obtain ⟨⟨⟨rfl, hnfP⟩, hatomP⟩, hcondRest⟩ := hcond
                have hpTy' := hasTy_drop_bind hpTy hnfP
                rw [Lower.letE] at ev
                obtain ⟨vy, h1', evAdd3, evRest⟩ := evalExpr_let_bind_qual_inv ev
                rw [Lower.callE, qualifyExprF_call] at evAdd3
                simp only [Option.map_some, List.map_nil, List.map_cons,
                  show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at evAdd3
                obtain ⟨vp, va, vb, hp1, ha1, hm, evP, evA, evB, hfn⟩ := evalExpr_call3_inv evAdd3
                obtain ⟨rfl, evPm⟩ := evalExpr_isPureU32Atom_heapIndep spec (h2 := hm) hatomP evP
                obtain ⟨np, hnp⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hpTy' henv evP)
                obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT haTy henv evA)
                have hext1 := evA.heap_extends
                obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hbTy (henv.mono hext1 hext1.length_le) evB)
                obtain ⟨hvy, rfl⟩ := spec.peep.add3 np na nb vp va vb hm vy h1' hnp hna hnb hfn
                let vnm := u32ValOfNat F ((na + nb) % U32.base)
                have hvnm : isU32Val ((na + nb) % U32.base) vnm := isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
                have hvy' : isU32Val ((np + (na + nb) % U32.base) % U32.base) vy := by
                  rwa [Peephole.add3_right_nat]
                rw [qualifyExprF_letValue, qualifyExprF_call, qualifyExprF_letValue, qualifyExprF_call]
                simp only [Option.map_some, List.map_nil, List.map_cons,
                  show qualifyName "UInt32::add" = "UInt32::add" from rfl]
                refine .letValue (.call (.cons evA (.cons evB .nil))
                    (by simpa [instanceName, Instance.symbol] using spec.add_mk na nb va vb vnm h1' hna hnb hvnm))
                  (matchPattern_bind_ok nm vnm) ?_
                have evVar : EvalExpr world [] ((nm, vnm) :: locals) (qualifyExprF F (Lower.vE nm)) h1' vnm h1' := by
                  rw [Lower.vE, qualifyExprF_var]; exact .var (by simp)
                refine .letValue (.call (.cons (evalExpr_lift_bind hpTy.isClean hnfP evPm) (.cons evVar .nil))
                    (by simpa [instanceName, Instance.symbol] using spec.add_mk np _ vp vnm vy h1' hnp hvnm hvy'))
                  (matchPattern_bind_ok y vy)
                  (evalExpr_lift_bind_under hrestTy.isClean hcondRest evRest)
              · cases h2
        · cases hr : Peephole.matchAdd body with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            have hbodyEq := matchAdd_eq hr; subst hbodyEq
            obtain ⟨rfl, hpTy, hqTy⟩ := hasTy_u32Bin_inv (Or.inl rfl) hb
            split at h2
            · next hcond =>
              simp only [Option.some.injEq] at h2; subst h2
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
              obtain ⟨rfl, hnfQ⟩ := hcond
              have hqTy' := hasTy_drop_bind hqTy hnfQ
              rw [Lower.callE, qualifyExprF_call] at ev
              simp only [Option.map_some, List.map_nil, List.map_cons,
                show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at ev
              obtain ⟨va, vb, vq, ha1, hb1, hm, evA, evB, evQ, hfn⟩ := evalExpr_call3_inv ev
              obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT haTy henv evA)
              have hext1 := evA.heap_extends
              obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hbTy (henv.mono hext1 hext1.length_le) evB)
              have hext2 := hext1.trans evB.heap_extends
              obtain ⟨nq, hnq⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hqTy' (henv.mono hext2 hext2.length_le) evQ)
              obtain ⟨hvr, rfl⟩ := spec.peep.add3 na nb nq va vb vq hm r h' hna hnb hnq hfn
              let vnm := u32ValOfNat F ((na + nb) % U32.base)
              have hvnm : isU32Val ((na + nb) % U32.base) vnm := isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
              have hvr' : isU32Val (((na + nb) % U32.base + nq) % U32.base) r := by
                rwa [Peephole.add3_left_nat]
              rw [qualifyExprF_letValue, qualifyExprF_call, qualifyExprF_call]
              simp only [Option.map_some, List.map_nil, List.map_cons,
                show qualifyName "UInt32::add" = "UInt32::add" from rfl]
              refine .letValue (.call (.cons evA (.cons evB .nil))
                  (by simpa [instanceName, Instance.symbol] using spec.add_mk na nb va vb vnm hb1 hna hnb hvnm))
                (matchPattern_bind_ok nm vnm) ?_
              have evVar : EvalExpr world [] ((nm, vnm) :: locals) (qualifyExprF F (Lower.vE nm)) hb1 vnm hb1 := by
                rw [Lower.vE, qualifyExprF_var]; exact .var (by simp)
              exact .call (.cons evVar (.cons (evalExpr_lift_bind hqTy.isClean hnfQ evQ) .nil))
                (by simpa [instanceName, Instance.symbol] using spec.add_mk _ nq vnm vq r h' hvnm hnq hvr')
            · split at h2
              · next hcond =>
                simp only [Option.some.injEq] at h2; subst h2
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                obtain ⟨⟨rfl, hnfP⟩, hatomP⟩ := hcond
                have hpTy' := hasTy_drop_bind hpTy hnfP
                rw [Lower.callE, qualifyExprF_call] at ev
                simp only [Option.map_some, List.map_nil, List.map_cons,
                  show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at ev
                obtain ⟨vp, va, vb, hp1, ha1, hm, evP, evA, evB, hfn⟩ := evalExpr_call3_inv ev
                obtain ⟨rfl, evPm⟩ := evalExpr_isPureU32Atom_heapIndep spec (h2 := hm) hatomP evP
                obtain ⟨np, hnp⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hpTy' henv evP)
                obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT haTy henv evA)
                have hext1 := evA.heap_extends
                obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hbTy (henv.mono hext1 hext1.length_le) evB)
                obtain ⟨hvr, rfl⟩ := spec.peep.add3 np na nb vp va vb hm r h' hnp hna hnb hfn
                let vnm := u32ValOfNat F ((na + nb) % U32.base)
                have hvnm : isU32Val ((na + nb) % U32.base) vnm := isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
                have hvr' : isU32Val ((np + (na + nb) % U32.base) % U32.base) r := by
                  rwa [Peephole.add3_right_nat]
                rw [qualifyExprF_letValue, qualifyExprF_call, qualifyExprF_call]
                simp only [Option.map_some, List.map_nil, List.map_cons,
                  show qualifyName "UInt32::add" = "UInt32::add" from rfl]
                refine .letValue (.call (.cons evA (.cons evB .nil))
                    (by simpa [instanceName, Instance.symbol] using spec.add_mk na nb va vb vnm h' hna hnb hvnm))
                  (matchPattern_bind_ok nm vnm) ?_
                have evVar : EvalExpr world [] ((nm, vnm) :: locals) (qualifyExprF F (Lower.vE nm)) h' vnm h' := by
                  rw [Lower.vE, qualifyExprF_var]; exact .var (by simp)
                exact .call (.cons (evalExpr_lift_bind hpTy.isClean hnfP evPm) (.cons evVar .nil))
                  (by simpa [instanceName, Instance.symbol] using spec.add_mk np _ vp vnm r h' hnp hvnm hvr')
              · cases h2
    | none =>
      rw [h2] at htr
      cases h3 : Peephole.tryFuseLetRotr env nm val body with
      | some e =>
        rw [h3] at htr; simp only [Option.some.injEq] at htr; subst htr
        unfold Peephole.tryFuseLetRotr at h3
        cases hs1 : Peephole.matchShiftConst env val with
        | none => simp [hs1] at h3
        | some t1 =>
          rcases t1 with ⟨d1, x1, k1⟩; rw [hs1] at h3; dsimp only at h3
          obtain ⟨rfl, hx1Ty⟩ := hasTy_shift_inv hSigs hs1 hv
          split at h3
          · cases h3
          · next hpX1 =>
            have hpX1' : Peephole.isHeapPure x1 = true := by
              cases h : Peephole.isHeapPure x1 <;> simp_all
            split at h3
            · next s2 val2 body2 =>
              simp only [literalsBounded, Bool.and_eq_true] at hlbB
              cases hb with | letValue hval2Ty hpS2 hbody2Ty =>
              cases hpS2
              split at h3
              · cases h3
              · next hs2Ne =>
                have hs2Ne' : s2 ≠ nm := fun heq => hs2Ne (by simp [heq])
                cases hs2 : Peephole.matchShiftConst env val2 with
                | none => simp [hs2] at h3
                | some t2 =>
                  rcases t2 with ⟨d2, x2, k2⟩; rw [hs2] at h3; dsimp only at h3
                  obtain ⟨rfl, hx2Ty⟩ := hasTy_shift_inv hSigs hs2 hval2Ty
                  split at h3
                  · cases h3
                  · next hchk =>
                    have hdNe : d1 ≠ d2 := fun heq => hchk (by simp [heq])
                    have hxEq : x1 = x2 := by
                      by_contra hneq; apply hchk; simp [beq_false_of_ne hneq]
                    have hnfX2 : Peephole.occursFree nm x2 = false := by
                      cases h : Peephole.occursFree nm x2
                      · rfl
                      · exact False.elim (hchk (by simp [h]))
                    subst hxEq
                    cases hrot : Peephole.rotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                    | none => simp [hrot] at h3
                    | some rnm =>
                      rw [hrot] at h3; dsimp only at h3
                      have buildOr : ∀ {o1 o2 : Expr} {vy : SourceValue F} {hh : Heap F},
                          Peephole.isVarPair nm s2 o1 o2 = true →
                          EvalExpr world [] locals (qualifyExprF F (Lower.callE rnm [x1])) hh vy hh →
                          EnvOk enums hh hh.length Γ locals →
                          ∃ v1 v2,
                            EvalExpr world [] locals (qualifyExprF F val) hh v1 hh ∧
                            EvalExpr world [] ((nm, v1) :: locals) (qualifyExprF F val2) hh v2 hh ∧
                            EvalExpr world [] ((s2, v2) :: (nm, v1) :: locals)
                              (qualifyExprF F (.call "UInt32::or" (some []) [o1, o2])) hh vy hh := by
                        intro o1 o2 vy hh hvp evRot henvH
                        rw [Lower.callE, qualifyExprF_call] at evRot
                        simp only [Option.map_some, List.map_nil, List.map_cons] at evRot
                        obtain ⟨vx, hm, evX, hfnRot⟩ := evalExpr_call1_inv evRot
                        have hhh := evalExpr_isHeapPure hnd hHas hProv hLib spec hWT hSigs hpX1' hx1Ty henvH evX
                        subst hhh
                        obtain ⟨nx, hnx⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hx1Ty henvH evX)
                        have hvyRot : isU32Val ((nx >>> (if d1 = true then k1 else k2)) |||
                            ((nx <<< (if d1 = true then k2 else k1)) % U32.base)) vy := by
                          rcases rotrFnOf?_inv hrot with ⟨hk1, hk2, rfl⟩ | ⟨hk1, hk2, rfl⟩
                          · obtain ⟨hru, _⟩ := spec.peep.rotr16 nx vx hm vy hm hnx hfnRot
                            rwa [hk1, hk2]
                          · obtain ⟨hru, _⟩ := spec.peep.rotr8 nx vx hm vy hm hnx hfnRot
                            rwa [hk1, hk2]
                        obtain ⟨v1, ev1, hv1⟩ := evalExpr_shift_mk spec hSigs hs1 hlbV hv hce evX hnx
                        have evX' := evalExpr_lift_bind (v := v1) hx1Ty.isClean hnfX2 evX
                        have hce1 := constEnvOk_cons_not_mem (val := v1) (tv := u32Ty) hce hnotNm
                        obtain ⟨v2, ev2, hv2⟩ := evalExpr_shift_mk spec hSigs hs2 hlbB.1 hval2Ty hce1 evX' hnx
                        refine ⟨v1, v2, ev1, ev2, ?_⟩
                        rw [qualifyExprF_call]
                        simp only [Option.map_some, List.map_nil, List.map_cons,
                          show qualifyName "UInt32::or" = "UInt32::or" from rfl]
                        have hvar1 : EvalExpr world [] ((s2, v2) :: (nm, v1) :: locals) (.var nm) hm v1 hm :=
                          .var (by simp [beq_false_of_ne hs2Ne'])
                        have hvar2 : EvalExpr world [] ((s2, v2) :: (nm, v1) :: locals) (.var s2) hm v2 hm :=
                          .var (by simp)
                        cases d1 <;> cases d2
                        · exact absurd rfl hdNe
                        · simp only [Bool.false_eq_true, ↓reduceIte] at hv1 hv2 hvyRot
                          rcases isVarPair_inv hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · exact .call (.cons (by rw [qualifyExprF_var]; exact hvar1)
                                (.cons (by rw [qualifyExprF_var]; exact hvar2) .nil))
                              (by simpa [instanceName, Instance.symbol] using
                                spec.or_mk _ _ v1 v2 vy hm hv1 hv2 (by rwa [nat_lor_comm]))
                          · exact .call (.cons (by rw [qualifyExprF_var]; exact hvar2)
                                (.cons (by rw [qualifyExprF_var]; exact hvar1) .nil))
                              (by simpa [instanceName, Instance.symbol] using
                                spec.or_mk _ _ v2 v1 vy hm hv2 hv1 hvyRot)
                        · simp only [↓reduceIte, Bool.false_eq_true] at hv1 hv2 hvyRot
                          rcases isVarPair_inv hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · exact .call (.cons (by rw [qualifyExprF_var]; exact hvar1)
                                (.cons (by rw [qualifyExprF_var]; exact hvar2) .nil))
                              (by simpa [instanceName, Instance.symbol] using
                                spec.or_mk _ _ v1 v2 vy hm hv1 hv2 hvyRot)
                          · exact .call (.cons (by rw [qualifyExprF_var]; exact hvar2)
                                (.cons (by rw [qualifyExprF_var]; exact hvar1) .nil))
                              (by simpa [instanceName, Instance.symbol] using
                                spec.or_mk _ _ v2 v1 vy hm hv2 hv1 (by rwa [nat_lor_comm]))
                        · exact absurd rfl hdNe
                      have rotPure : ∀ {vy : SourceValue F} {hh hh' : Heap F},
                          EvalExpr world [] locals (qualifyExprF F (Lower.callE rnm [x1])) hh vy hh' →
                          EnvOk enums hh hh.length Γ locals → hh' = hh := by
                        intro vy hh hh' evRot henvH
                        rw [Lower.callE, qualifyExprF_call] at evRot
                        simp only [Option.map_some, List.map_nil, List.map_cons] at evRot
                        obtain ⟨vx, hm, evX, hfnRot⟩ := evalExpr_call1_inv evRot
                        have hhh := evalExpr_isHeapPure hnd hHas hProv hLib spec hWT hSigs hpX1' hx1Ty henvH evX
                        subst hhh
                        obtain ⟨nx, hnx⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hx1Ty henvH evX)
                        rcases rotrFnOf?_inv hrot with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
                        · exact (spec.peep.rotr16 nx vx hm vy hh' hnx hfnRot).2
                        · exact (spec.peep.rotr8 nx vx hm vy hh' hnx hfnRot).2
                      split at h3
                      · next y rhs rest =>
                        cases hbody2Ty with | letValue hrhsTy hpY hrestTy =>
                        cases hpY
                        cases hor : Peephole.matchOr rhs with
                        | none => simp [hor] at h3
                        | some po =>
                          rcases po with ⟨o1, o2⟩; rw [hor] at h3; dsimp only at h3
                          have hrhsEq := matchOr_eq hor; subst hrhsEq
                          split at h3
                          · next hcond =>
                            simp only [Option.some.injEq] at h3; subst h3
                            simp only [Bool.and_eq_true] at hcond
                            obtain ⟨⟨hvp, hcondNm⟩, hcondS2⟩ := hcond
                            rw [Lower.letE] at ev
                            obtain ⟨vy, h1', evRot, evRest⟩ := evalExpr_let_bind_qual_inv ev
                            have hh1 := rotPure evRot henv; subst hh1
                            obtain ⟨v1, v2, ev1, ev2, evOr⟩ := buildOr hvp evRot henv
                            have evRest1 := evalExpr_lift_bind_under (v := v1) hrestTy.isClean hcondNm evRest
                            have evRest2 := evalExpr_lift_bind_under (v := v2) hrestTy.isClean hcondS2 evRest1
                            rw [qualifyExprF_letValue, qualifyExprF_letValue, qualifyExprF_letValue]
                            exact .letValue ev1 (matchPattern_bind_ok nm v1)
                              (.letValue ev2 (matchPattern_bind_ok s2 v2)
                                (.letValue evOr (matchPattern_bind_ok y vy) evRest2))
                          · cases h3
                      · cases hor : Peephole.matchOr body2 with
                        | none => simp [hor] at h3
                        | some po =>
                          rcases po with ⟨o1, o2⟩; rw [hor] at h3; dsimp only at h3
                          have hbody2Eq := matchOr_eq hor; subst hbody2Eq
                          split at h3
                          · next hvp =>
                            simp only [Option.some.injEq] at h3; subst h3
                            have hh1 := rotPure ev henv; subst hh1
                            obtain ⟨v1, v2, ev1, ev2, evOr⟩ := buildOr hvp ev henv
                            rw [qualifyExprF_letValue, qualifyExprF_letValue]
                            exact .letValue ev1 (matchPattern_bind_ok nm v1)
                              (.letValue ev2 (matchPattern_bind_ok s2 v2) evOr)
                          · cases h3
            · cases h3
      | none =>
        rw [h3] at htr
        cases h4 : Peephole.tryFuseLetXorRotr4 env nm val body with
        | some e =>
          rw [h4] at htr; simp only [Option.some.injEq] at htr; subst htr
          unfold Peephole.tryFuseLetXorRotr4 at h4; split at h4
          · next a b s1 val1 s2 val2 body2 hx =>
            have hvalEq := matchXor_eq hx; subst hvalEq
            obtain ⟨rfl, haTy, hbTy⟩ := hasTy_u32Bin_inv (Or.inr (Or.inl rfl)) hv
            simp only [literalsBounded, Bool.and_eq_true] at hlbB
            cases hb with | letValue hval1Ty hpS1 hinner =>
            cases hpS1
            cases hinner with | letValue hval2Ty hpS2 hbody2Ty =>
            cases hpS2
            have hnotS1 : s1 ∉ env.map Prod.fst :=
              hnotB s1 (by simp [hasBoundVar, patBoundVars])
            split at h4
            · cases h4
            · next hne =>
              have hs1Nm : s1 ≠ nm := fun heq => hne (by simp [heq])
              have hs2Nm : s2 ≠ nm := fun heq => hne (by simp [heq])
              have hs1S2 : s1 ≠ s2 := fun heq => hne (by simp [heq])
              split at h4
              · next d1 x1 k1 d2 x2 k2 hs1 hs2 =>
                obtain ⟨rfl, _⟩ := hasTy_shift_inv hSigs hs1 hval1Ty
                obtain ⟨rfl, _⟩ := hasTy_shift_inv hSigs hs2 hval2Ty
                split at h4
                · cases h4
                · next hchk =>
                  have hdNe : d1 ≠ d2 := fun heq => hchk (by simp [heq])
                  have hx1Eq : x1 = .var nm := by
                    by_contra hneq; apply hchk; simp [Lower.vE, beq_false_of_ne hneq]
                  have hx2Eq : x2 = .var nm := by
                    by_contra hneq; apply hchk; simp [Lower.vE, beq_false_of_ne hneq]
                  subst hx1Eq; subst hx2Eq
                  dsimp only at h4
                  cases hxr : Peephole.xorRotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                  | none => simp [hxr] at h4
                  | some xfn =>
                    rw [hxr] at h4; dsimp only at h4
                    have buildChain : ∀ {o1 o2 : Expr} {vy : SourceValue F} {hh hm : Heap F},
                        Peephole.isVarPair s1 s2 o1 o2 = true →
                        EvalExpr world [] locals (qualifyExprF F (Lower.callE xfn [a, b])) hh vy hm →
                        EnvOk enums hh hh.length Γ locals →
                        ∃ vxor vs1 vs2,
                          EvalExpr world [] locals (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) hh vxor hm ∧
                          EvalExpr world [] ((nm, vxor) :: locals) (qualifyExprF F val1) hm vs1 hm ∧
                          EvalExpr world [] ((s1, vs1) :: (nm, vxor) :: locals) (qualifyExprF F val2) hm vs2 hm ∧
                          EvalExpr world [] ((s2, vs2) :: (s1, vs1) :: (nm, vxor) :: locals)
                            (qualifyExprF F (.call "UInt32::or" (some []) [o1, o2])) hm vy hm := by
                      intro o1 o2 vy hh hm hvp evXr henvH
                      rw [Lower.callE, qualifyExprF_call] at evXr
                      simp only [Option.map_some, List.map_nil, List.map_cons] at evXr
                      obtain ⟨va, vb, h1', h2', evA, evB, hfnXr⟩ := evalExpr_call2_inv evXr
                      obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT haTy henvH evA)
                      have hext1 := evA.heap_extends
                      obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hbTy (henvH.mono hext1 hext1.length_le) evB)
                      have hvyRot : isU32Val ((Nat.xor na nb >>> (if d1 = true then k1 else k2)) |||
                          ((Nat.xor na nb <<< (if d1 = true then k2 else k1)) % U32.base)) vy ∧ hm = h2' := by
                        rcases xorRotrFnOf?_inv hxr with ⟨hk1, hk2, rfl⟩ | ⟨hk1, hk2, rfl⟩
                        · obtain ⟨hru, heq⟩ := spec.peep.xor_rotr12 na nb va vb h2' vy hm hna hnb hfnXr
                          rw [hk1, hk2]; exact ⟨hru, heq⟩
                        · obtain ⟨hru, heq⟩ := spec.peep.xor_rotr7 na nb va vb h2' vy hm hna hnb hfnXr
                          rw [hk1, hk2]; exact ⟨hru, heq⟩
                      obtain ⟨hvyRot, rfl⟩ := hvyRot
                      let vxor := u32ValOfNat F (Nat.xor na nb)
                      have hvxor : isU32Val (Nat.xor na nb) vxor :=
                        isU32Val_u32ValOfNat (Nat.xor_lt_two_pow (n := 32) (isU32Val_lt hna) (isU32Val_lt hnb))
                      have evXor : EvalExpr world [] locals (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) hh vxor hm := by
                        rw [qualifyExprF_call]
                        simp only [Option.map_some, List.map_nil, List.map_cons,
                          show qualifyName "UInt32::xor" = "UInt32::xor" from rfl]
                        exact .call (.cons evA (.cons evB .nil))
                          (by simpa [instanceName, Instance.symbol] using spec.xor_mk na nb va vb vxor hm hna hnb hvxor)
                      have hce1 := constEnvOk_cons_not_mem (val := vxor) (tv := u32Ty) hce hnotNm
                      have evNm1 : EvalExpr world [] ((nm, vxor) :: locals) (qualifyExprF F (.var nm)) hm vxor hm := by
                        rw [qualifyExprF_var]; exact .var (by simp)
                      obtain ⟨vs1, evS1, hvs1⟩ := evalExpr_shift_mk spec hSigs hs1 hlbB.1 hval1Ty hce1 evNm1 hvxor
                      have hce2 := constEnvOk_cons_not_mem (val := vs1) (tv := u32Ty) hce1 hnotS1
                      have evNm2 : EvalExpr world [] ((s1, vs1) :: (nm, vxor) :: locals) (qualifyExprF F (.var nm)) hm vxor hm := by
                        rw [qualifyExprF_var]; exact .var (by simp [beq_false_of_ne hs1Nm])
                      obtain ⟨vs2, evS2, hvs2⟩ := evalExpr_shift_mk spec hSigs hs2 hlbB.2.1 hval2Ty hce2 evNm2 hvxor
                      refine ⟨vxor, vs1, vs2, evXor, evS1, evS2, ?_⟩
                      rw [qualifyExprF_call]
                      simp only [Option.map_some, List.map_nil, List.map_cons,
                        show qualifyName "UInt32::or" = "UInt32::or" from rfl]
                      have hvar1 : EvalExpr world [] ((s2, vs2) :: (s1, vs1) :: (nm, vxor) :: locals) (.var s1) hm vs1 hm :=
                        .var (by simp [beq_false_of_ne (Ne.symm hs1S2)])
                      have hvar2 : EvalExpr world [] ((s2, vs2) :: (s1, vs1) :: (nm, vxor) :: locals) (.var s2) hm vs2 hm :=
                        .var (by simp)
                      cases d1 <;> cases d2
                      · exact absurd rfl hdNe
                      · simp only [Bool.false_eq_true, ↓reduceIte] at hvs1 hvs2 hvyRot
                        rcases isVarPair_inv hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · exact .call (.cons (by rw [qualifyExprF_var]; exact hvar1)
                              (.cons (by rw [qualifyExprF_var]; exact hvar2) .nil))
                            (by simpa [instanceName, Instance.symbol] using
                              spec.or_mk _ _ vs1 vs2 vy hm hvs1 hvs2 (by rwa [nat_lor_comm]))
                        · exact .call (.cons (by rw [qualifyExprF_var]; exact hvar2)
                              (.cons (by rw [qualifyExprF_var]; exact hvar1) .nil))
                            (by simpa [instanceName, Instance.symbol] using
                              spec.or_mk _ _ vs2 vs1 vy hm hvs2 hvs1 hvyRot)
                      · simp only [↓reduceIte, Bool.false_eq_true] at hvs1 hvs2 hvyRot
                        rcases isVarPair_inv hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · exact .call (.cons (by rw [qualifyExprF_var]; exact hvar1)
                              (.cons (by rw [qualifyExprF_var]; exact hvar2) .nil))
                            (by simpa [instanceName, Instance.symbol] using
                              spec.or_mk _ _ vs1 vs2 vy hm hvs1 hvs2 hvyRot)
                        · exact .call (.cons (by rw [qualifyExprF_var]; exact hvar2)
                              (.cons (by rw [qualifyExprF_var]; exact hvar1) .nil))
                            (by simpa [instanceName, Instance.symbol] using
                              spec.or_mk _ _ vs2 vs1 vy hm hvs2 hvs1 (by rwa [nat_lor_comm]))
                      · exact absurd rfl hdNe
                    split at h4
                    · next y rhs rest =>
                      cases hbody2Ty with | letValue hrhsTy hpY hrestTy =>
                      cases hpY
                      cases hor : Peephole.matchOr rhs with
                      | none => simp [hor] at h4
                      | some po =>
                        rcases po with ⟨o1, o2⟩; rw [hor] at h4; dsimp only at h4
                        have hrhsEq := matchOr_eq hor; subst hrhsEq
                        split at h4
                        · next hcond =>
                          simp only [Option.some.injEq] at h4; subst h4
                          simp only [Bool.and_eq_true] at hcond
                          obtain ⟨⟨⟨hvp, hcondNm⟩, hcondS1⟩, hcondS2⟩ := hcond
                          rw [Lower.letE] at ev
                          obtain ⟨vy, hm, evXr, evRest⟩ := evalExpr_let_bind_qual_inv ev
                          obtain ⟨vxor, vs1, vs2, evXor, evS1, evS2, evOr⟩ := buildChain hvp evXr henv
                          have evR1 := evalExpr_lift_bind_under (v := vxor) hrestTy.isClean hcondNm evRest
                          have evR2 := evalExpr_lift_bind_under (v := vs1) hrestTy.isClean hcondS1 evR1
                          have evR3 := evalExpr_lift_bind_under (v := vs2) hrestTy.isClean hcondS2 evR2
                          rw [qualifyExprF_letValue, qualifyExprF_letValue, qualifyExprF_letValue, qualifyExprF_letValue]
                          exact .letValue evXor (matchPattern_bind_ok nm vxor)
                            (.letValue evS1 (matchPattern_bind_ok s1 vs1)
                              (.letValue evS2 (matchPattern_bind_ok s2 vs2)
                                (.letValue evOr (matchPattern_bind_ok y vy) evR3)))
                        · cases h4
                    · cases hor : Peephole.matchOr body2 with
                      | none => simp [hor] at h4
                      | some po =>
                        rcases po with ⟨o1, o2⟩; rw [hor] at h4; dsimp only at h4
                        have hbody2Eq := matchOr_eq hor; subst hbody2Eq
                        split at h4
                        · next hvp =>
                          simp only [Option.some.injEq] at h4; subst h4
                          obtain ⟨vxor, vs1, vs2, evXor, evS1, evS2, evOr⟩ := buildChain hvp ev henv
                          rw [qualifyExprF_letValue, qualifyExprF_letValue, qualifyExprF_letValue]
                          exact .letValue evXor (matchPattern_bind_ok nm vxor)
                            (.letValue evS1 (matchPattern_bind_ok s1 vs1)
                              (.letValue evS2 (matchPattern_bind_ok s2 vs2) evOr))
                        · cases h4
              · cases h4
          · cases h4
        | none =>
          rw [h4] at htr
          unfold Peephole.tryFuseLetXorRotrHalf at htr
          cases hx : Peephole.matchXor val with
          | none => simp [hx] at htr
          | some pab =>
            rcases pab with ⟨a, b⟩; rw [hx] at htr; dsimp only at htr
            have hvalEq := matchXor_eq hx; subst hvalEq
            obtain ⟨rfl, haTy, hbTy⟩ := hasTy_u32Bin_inv (Or.inr (Or.inl rfl)) hv
            have buildHalf : ∀ {e1 e2 : Expr} {kShr kShl : Nat} {xfn : String}
                {vy : SourceValue F} {hh hm : Heap F},
                Peephole.matchRotPair env e1 e2 = some (.var nm, kShr, kShl) →
                Peephole.xorRotrFnOf? kShr kShl = some xfn →
                literalsBounded e1 = true → literalsBounded e2 = true →
                HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums ((nm, u32Ty) :: Γ) e1 u32Ty →
                HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums ((nm, u32Ty) :: Γ) e2 u32Ty →
                EvalExpr world [] locals (qualifyExprF F (Lower.callE xfn [a, b])) hh vy hm →
                EnvOk enums hh hh.length Γ locals →
                ∃ vxor,
                  EvalExpr world [] locals (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) hh vxor hm ∧
                  EvalExpr world [] ((nm, vxor) :: locals)
                    (qualifyExprF F (.call "UInt32::or" (some []) [e1, e2])) hm vy hm := by
              intro e1 e2 kShr kShl xfn vy hh hm hrp hxr hlb1 hlb2 hty1 hty2 evXr henvH
              rw [Lower.callE, qualifyExprF_call] at evXr
              simp only [Option.map_some, List.map_nil, List.map_cons] at evXr
              obtain ⟨va, vb, h1', h2', evA, evB, hfnXr⟩ := evalExpr_call2_inv evXr
              obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT haTy henvH evA)
              have hext1 := evA.heap_extends
              obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hbTy (henvH.mono hext1 hext1.length_le) evB)
              have hvyRot : isU32Val ((Nat.xor na nb >>> kShr) ||| ((Nat.xor na nb <<< kShl) % U32.base)) vy ∧ hm = h2' := by
                rcases xorRotrFnOf?_inv hxr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                · exact spec.peep.xor_rotr12 na nb va vb h2' vy hm hna hnb hfnXr
                · exact spec.peep.xor_rotr7 na nb va vb h2' vy hm hna hnb hfnXr
              obtain ⟨hvyRot, rfl⟩ := hvyRot
              let vxor := u32ValOfNat F (Nat.xor na nb)
              have hvxor : isU32Val (Nat.xor na nb) vxor :=
                isU32Val_u32ValOfNat (Nat.xor_lt_two_pow (n := 32) (isU32Val_lt hna) (isU32Val_lt hnb))
              have evXor : EvalExpr world [] locals (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) hh vxor hm := by
                rw [qualifyExprF_call]
                simp only [Option.map_some, List.map_nil, List.map_cons,
                  show qualifyName "UInt32::xor" = "UInt32::xor" from rfl]
                exact .call (.cons evA (.cons evB .nil))
                  (by simpa [instanceName, Instance.symbol] using spec.xor_mk na nb va vb vxor hm hna hnb hvxor)
              have hce1 := constEnvOk_cons_not_mem (val := vxor) (tv := u32Ty) hce hnotNm
              have evNm : EvalExpr world [] ((nm, vxor) :: locals) (qualifyExprF F (.var nm)) hm vxor hm := by
                rw [qualifyExprF_var]; exact .var (by simp)
              exact ⟨vxor, evXor, evalExpr_rotPair_mk spec hSigs hrp hlb1 hlb2 hty1 hty2 hce1 evNm hvxor hvyRot⟩
            split at htr
            · next y rhs rest =>
              simp only [literalsBounded, Bool.and_eq_true] at hlbB
              cases hb with | letValue hrhsTy hpY hrestTy =>
              cases hpY
              cases hor : Peephole.matchOr rhs with
              | none => simp [hor] at htr
              | some pe =>
                rcases pe with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                have hrhsEq := matchOr_eq hor; subst hrhsEq
                obtain ⟨rfl, hty1, hty2⟩ := hasTy_u32Bin_inv (Or.inr (Or.inr rfl)) hrhsTy
                have hlbRhs := literalsBounded_call_args hlbB.1
                simp only [literalsBoundedList, Bool.and_eq_true] at hlbRhs
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨x, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr
                  split at htr
                  · cases htr
                  · next hnot =>
                    have hxEq : x = .var nm := by
                      by_contra hneq; apply hnot; simp [Lower.vE, beq_false_of_ne hneq]
                    subst hxEq
                    have hcondNm : (nm == y || !Peephole.occursFree nm rest) = true := by
                      by_contra hf; apply hnot; simp [Bool.eq_false_iff.mpr hf]
                    cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      rw [Lower.letE] at ev
                      obtain ⟨vy, hm, evXr, evRest⟩ := evalExpr_let_bind_qual_inv ev
                      obtain ⟨vxor, evXor, evOr⟩ :=
                        buildHalf hrp hxr hlbRhs.1 hlbRhs.2.1 hty1 hty2 evXr henv
                      rw [qualifyExprF_letValue, qualifyExprF_letValue]
                      exact .letValue evXor (matchPattern_bind_ok nm vxor)
                        (.letValue evOr (matchPattern_bind_ok y vy)
                          (evalExpr_lift_bind_under hrestTy.isClean hcondNm evRest))
            · cases hor : Peephole.matchOr body with
              | none => simp [hor] at htr
              | some pe =>
                rcases pe with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                have hbodyEq := matchOr_eq hor; subst hbodyEq
                obtain ⟨rfl, hty1, hty2⟩ := hasTy_u32Bin_inv (Or.inr (Or.inr rfl)) hb
                have hlbOr := literalsBounded_call_args hlbB
                simp only [literalsBoundedList, Bool.and_eq_true] at hlbOr
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨x, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr
                  split at htr
                  · cases htr
                  · next hnot =>
                    have hxEq : x = .var nm := by
                      by_contra hneq; apply hnot; simp [Lower.vE, beq_false_of_ne hneq]
                    subst hxEq
                    cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      obtain ⟨vxor, evXor, evOr⟩ :=
                        buildHalf hrp hxr hlbOr.1 hlbOr.2.1 hty1 hty2 ev henv
                      rw [qualifyExprF_letValue]
                      exact .letValue evXor (matchPattern_bind_ok nm vxor) evOr

private theorem fuseArms_eq_map (env : Peephole.ConstEnv) (arms : List (Pat × Expr)) :
    Peephole.fuseArms env arms =
      arms.map fun arm => (arm.1, Peephole.fuseExpr (Peephole.envRemove (Peephole.patBoundNames arm.1) env) arm.2) := by
  induction arms with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨p, b⟩; simp [Peephole.fuseArms, ih]

mutual

/-- **Phase 1 (`Peephole.fuseExpr`) Backward Soundness!** -/
theorem evalExpr_fuseExpr_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ (env : Peephole.ConstEnv) {scope : List String} {Γ : TyEnv} {locals : Environment F Nat}
      {e : Expr} {t : Lower.Ty} {h h' : Heap F} {r : SourceValue F},
      literalsBounded e = true →
      NoLetShadow scope e →
      (∀ k ∈ env.map Prod.fst, k ∈ scope) →
      HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e t →
      EnvOk enums h h.length Γ locals →
      ConstEnvOk env locals Γ →
      EvalExpr world [] locals (qualifyExprF F (Peephole.fuseExpr env e)) h r h' →
      EvalExpr world [] locals (qualifyExprF F e) h r h'
  | _, _, _, _, _, _, _, _, _, _, _, _, .literal, _, _, ev => ev
  | _, _, _, _, _, _, _, _, _, _, _, _, .var _, _, _, ev => ev
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .tuple items, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple evs =>
      exact .tuple (evalArgs_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlb hns hsub items henv hce evs)
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .array _ items, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array evs =>
      exact .array (evalArgs_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlb hns hsub items henv hce evs)
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .repeat hx, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item =>
      exact .repeat (evalExpr_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlb hns hsub hx henv hce item)
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .index hx, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp =>
      exact .index (evalExpr_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlb hns hsub hx henv hce item) hp
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .project hx _, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp =>
      exact .project (evalExpr_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlb hns hsub hx henv hce item) hp
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .slice _ hx, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs =>
      exact .slice (evalExpr_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlb hns hsub hx henv hce item) hs
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .construct _ _ _ _ _ items, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct evs =>
      exact .construct (evalArgs_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlb hns hsub items henv hce evs)
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .builtin items, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin evs ha =>
      exact .builtin (evalArgs_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlb hns hsub items henv hce evs) ha
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .store hx, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item =>
      exact .store (evalExpr_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlb hns hsub hx henv hce item)
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .load hx, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl =>
      exact .load (evalExpr_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlb hns hsub hx henv hce item) hl
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .hint _ hx, henv, hce, ev => by
    simp only [literalsBounded] at hlb
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht =>
      exact .hint (evalExpr_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlb hns hsub hx henv hce item) ht
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .neg hx, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop =>
      exact .neg (evalExpr_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlb hns hsub hx henv hce item) hop
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .binary hl hr, henv, hce, ev => by
    simp only [literalsBounded, Bool.and_eq_true] at hlb
    rcases hns with ⟨_, hnsL, hnsR⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR hop =>
      have evL' := evalExpr_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlb.1 hnsL hsub hl henv hce evL
      have hext := evL'.heap_extends
      have evR' := evalExpr_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlb.2 hnsR hsub hr
        (henv.mono hext hext.length_le) hce evR
      exact .binary evL' evR' hop
  | env, _, Γ, locals, .call nm (some []) xs, t, h, h', r, hlb, hns, hsub, .call hsig items, henv, hce, ev => by
    simp only [Peephole.fuseExpr] at ev
    have hlbXs := literalsBounded_call_args hlb
    have hlbXs' := literalsBounded_fuseList env hlbXs
    have htyCall' : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ
        (.call nm (some []) (Peephole.fuseList env xs)) t :=
      .call hsig (hasTy_fuseList hSigs env items)
    have evCall' : EvalExpr world [] locals
        (qualifyExprF F (.call nm (some []) (Peephole.fuseList env xs))) h r h' := by
      cases htr : Peephole.tryFuseCall env nm (some []) (Peephole.fuseList env xs) with
      | none => simpa [htr] using ev
      | some e' =>
        rw [htr, Option.getD_some] at ev
        exact evalExpr_tryFuseCall_backward hnd hHas hProv hLib spec hWT hSigs
          htr hlbXs' htyCall' henv hce ev
    rw [qualifyExprF_call] at evCall' ⊢
    cases evCall' with | call evArgs hfn =>
      exact .call
        (evalArgs_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlbXs hns hsub items henv hce evArgs) hfn
  | env, scope, Γ, locals, .letValue p v b, tb, h, h', r, hlb, hns, hsub,
      .letValue (tx := tv) (Δ := Δ) hv hp hb, henv, hce, ev => by
    simp only [literalsBounded, Bool.and_eq_true] at hlb
    rcases hns with ⟨hnp, _, hnsV, hnsB⟩
    cases p with
    | bind nm =>
      cases hp
      simp only [Peephole.fuseExpr] at ev
      let v' := Peephole.fuseExpr env v
      let env' : Peephole.ConstEnv :=
        match Peephole.extractU32Const? env v' with
        | some k => (nm, k) :: Peephole.envRemove [nm] env
        | none => Peephole.envRemove [nm] env
      let b' := Peephole.fuseExpr env' b
      have hlbV' : literalsBounded v' = true := literalsBounded_fuseExpr env hlb.1
      have hlbB' : literalsBounded b' = true := literalsBounded_fuseExpr env' hlb.2
      have hv' : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ v' tv := hasTy_fuseExpr hSigs env hv
      have hb' : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums ((nm, tv) :: Γ) b' tb := hasTy_fuseExpr hSigs env' hb
      have hnotNm : nm ∉ env.map Prod.fst := fun hmem => hnp nm (by simp [patBoundVars]) (hsub nm hmem)
      have hnotB' : ∀ s, hasBoundVar s b' = true → s ∉ env.map Prod.fst := by
        intro s hs hmem
        have hsB := hasBoundVar_fuseExpr_sub s env' b hs
        have hfalse := noLetShadow_implies_noBoundVar hnsB s (List.mem_append_right _ (hsub s hmem))
        rw [hfalse] at hsB; cases hsB
      have evLet' : EvalExpr world [] locals (qualifyExprF F (.letValue (.bind nm) v' b')) h r h' := by
        cases htr : Peephole.tryFuseLet env nm v' b' with
        | none =>
          change EvalExpr world [] locals (qualifyExprF F ((Peephole.tryFuseLet env nm v' b').getD (.letValue (.bind nm) v' b'))) h r h' at ev
          simpa [htr] using ev
        | some e' =>
          change EvalExpr world [] locals (qualifyExprF F ((Peephole.tryFuseLet env nm v' b').getD (.letValue (.bind nm) v' b'))) h r h' at ev
          rw [htr, Option.getD_some] at ev
          exact evalExpr_tryFuseLet_backward hnd hHas hProv hLib spec hWT hSigs
            htr hlbV' hlbB' hv' hb' henv hce hnotNm hnotB' ev
      rw [qualifyExprF_letValue] at evLet' ⊢
      cases evLet' with | letValue evV' hm evB' =>
        rename_i inp _ _
        have evV := evalExpr_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlb.1 hnsV hsub hv henv hce evV'
        have hokV := evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hv henv evV
        have hext := evV.heap_extends
        have hbs := patHasTy_matchPattern .bind hokV hm
        have henvB := envOk_append hbs (henv.mono hext hext.length_le)
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
        subst hm
        have hsub' : ∀ k ∈ env'.map Prod.fst, k ∈ patBoundVars (.bind nm) ++ scope := by
          intro k hk
          dsimp only [env'] at hk
          cases hcext : Peephole.extractU32Const? env v' with
          | none =>
            rw [hcext] at hk; exact List.mem_append_right _ (hsub k (envRemove_subset hk))
          | some _ =>
            rw [hcext] at hk
            rcases List.mem_cons.mp hk with rfl | htl
            · exact List.mem_append_left _ (by simp [patBoundVars])
            · exact List.mem_append_right _ (hsub k (envRemove_subset htl))
        have hceB : ConstEnvOk env' ([(nm, inp)] ++ locals) ([(nm, tv)] ++ Γ) := by
          dsimp only [env']
          cases hcext : Peephole.extractU32Const? env v' with
          | none => exact constEnvOk_envRemove (by simp) (by simp) hce
          | some k =>
            refine constEnvOk_cons_val hce fun htv => ?_
            subst htv
            exact (evalExpr_extractU32Const?_sound spec hcext hlbV' hv' hce evV').1
        exact .letValue evV (matchPattern_bind_ok nm inp)
          (evalExpr_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env' hlb.2 hnsB hsub' hb henvB hceB evB')
    | wildcard | literal _ | tuple _ | array _ | construct _ _ _ =>
      simp only [Peephole.fuseExpr] at ev
      rw [qualifyExprF_letValue] at ev ⊢
      cases ev with | letValue evV' hm evB' =>
        rename_i _ _ bs
        have evV := evalExpr_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlb.1 hnsV hsub hv henv hce evV'
        have hokV := evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hv henv evV
        have hext := evV.heap_extends
        have hbs := patHasTy_matchPattern hp hokV hm
        have henvB := envOk_append hbs (henv.mono hext hext.length_le)
        have hdomB := matchPattern_names_of_simple hp.isSimple hm
        have hceB := constEnvOk_envRemove hdomB hp.dom_eq hce
        rw [patBoundVars_eq_patBoundNames hp.isSimple] at hceB
        exact .letValue evV hm
          (evalExpr_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs _ hlb.2 hnsB
            (fun k hk => List.mem_append_right _ (hsub k (envRemove_subset hk))) hb henvB hceB evB')
    | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => cases hp
  | env, scope, Γ, locals, .matchValue s arms, _, h, h', r, hlb, hns, hsub,
      .matchValue hs harms, henv, hce, ev => by
    simp only [literalsBounded, Bool.and_eq_true] at hlb
    rcases hns with ⟨hnsS, hnsArms⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | matchValue evS' hsel evB' =>
      have evS := evalExpr_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlb.1 hnsS hsub hs henv hce evS'
      have hokS := evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hs henv evS
      have hext := evS.heap_extends
      rw [map_qualifyArmsF, fuseArms_eq_map, List.map_map] at hsel
      have hsel' : SourceSemantics.selectArm world [] _ _
          (arms.map fun arm => (qualifyPatF F arm.1,
            qualifyExprF F (Peephole.fuseExpr (Peephole.envRemove (Peephole.patBoundNames arm.1) env) arm.2))) =
          .ok (some (_, _)) := hsel
      obtain ⟨p, b, hmem, rfl, hm, hselOrig⟩ :=
        selectArm_mapBody (fun p b => Peephole.fuseExpr (Peephole.envRemove (Peephole.patBoundNames p) env) b) hsel'
      obtain ⟨Δ, hp, hb⟩ := harms.mem hmem
      have hlbB := literalsBounded_mem_arms hlb.2 hmem
      have ⟨_, hnsB⟩ := noLetShadowArms_mem hnsArms hmem
      have hbs := patHasTy_matchPattern hp hokS hm
      have henvB := envOk_append hbs (henv.mono hext hext.length_le)
      have hdomB := matchPattern_names_of_simple hp.isSimple hm
      have hceB := constEnvOk_envRemove hdomB hp.dom_eq hce
      rw [patBoundVars_eq_patBoundNames hp.isSimple] at hceB
      have hsub' : ∀ k ∈ (Peephole.envRemove (Peephole.patBoundNames p) env).map Prod.fst,
          k ∈ patBoundVars p ++ scope :=
        fun k hk => List.mem_append_right _ (hsub k (envRemove_subset hk))
      rw [← map_qualifyArmsF] at hselOrig
      exact .matchValue evS hselOrig
        (evalExpr_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs _ hlbB hnsB hsub' hb henvB hceB evB')
termination_by _ _ _ _ e _ _ _ _ _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

theorem evalArgs_fuseExpr_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ (env : Peephole.ConstEnv) {scope : List String} {Γ : TyEnv} {locals : Environment F Nat}
      {xs : List Expr} {ts : List Lower.Ty} {h h' : Heap F} {vs : List (SourceValue F)},
      literalsBoundedList xs = true →
      NoLetShadowList scope xs →
      (∀ k ∈ env.map Prod.fst, k ∈ scope) →
      HasTyList (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ xs ts →
      EnvOk enums h h.length Γ locals →
      ConstEnvOk env locals Γ →
      EvalArgs world [] locals ((Peephole.fuseList env xs).map (qualifyExprF F)) h vs h' →
      EvalArgs world [] locals (xs.map (qualifyExprF F)) h vs h'
  | _, _, _, _, _, _, _, _, _, _, _, _, .nil, _, _, ev => by cases ev; exact .nil
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .cons hd tl, henv, hce, ev => by
    simp only [literalsBoundedList, Bool.and_eq_true] at hlb
    rcases hns with ⟨_, hnsH, hnsT⟩
    cases ev with | cons evH evT =>
      have evH' := evalExpr_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlb.1 hnsH hsub hd henv hce evH
      have hext := evH'.heap_extends
      exact .cons evH'
        (evalArgs_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs env hlb.2 hnsT hsub tl
          (henv.mono hext hext.length_le) hce evT)
termination_by _ _ _ _ xs _ _ _ _ _ _ _ _ _ _ _ => sizeOf xs

end

/-- **Stage 3 (`Peephole.rewriteExpr`) Full `UInt32` Backward Soundness:**
Composes Phase 2 (`lowerByteShifts`) and Phase 1 (`fuseExpr`) cleanly! -/
theorem evalExpr_peephole_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns)
    {scope : List String} {Γ : TyEnv} {locals : Environment F Nat}
    {e : Expr} {t : Lower.Ty} {h h' : Heap F} {r : SourceValue F}
    (hlb : literalsBounded e = true)
    (hns : NoLetShadow scope e)
    (hty : HasTy (fnSigsOfExt enums extra fns) enums Γ e t)
    (henv : EnvOk enums h h.length Γ locals)
    (ev : EvalExpr world [] locals (qualifyExprF F (Peephole.rewriteExpr e)) h r h') :
    EvalExpr world [] locals (qualifyExprF F e) h r h' := by
  have htyExt := hasTy_to_sigsWithU32OfField hSigs hty
  have htyFused := hasTy_fuseExpr hSigs [] htyExt
  have hlbFused := literalsBounded_fuseExpr [] hlb
  have evFused := evalExpr_lowerByteShifts_backward hnd hHas hProv hLib spec hWT hSigs []
    hlbFused htyFused henv (constEnvOk_nil locals Γ) ev
  exact evalExpr_fuseExpr_backward hnd hHas hProv hLib spec hWT hSigs []
    hlb hns (fun _ h => by cases h) htyExt henv (constEnvOk_nil locals Γ) evFused

end FuseExprEval

/-! #### Eliminating `sigsWithU32OfField` after `foldConstU32OfField` -/

mutual

/-- Every `u32_of_field` / `Prog::u32_of_field` call in `e` is a bounded constant
`u32_of_field (.literal n)` with `n < natLimit`. -/
def u32OfFieldIsConst : Expr → Bool
  | .call nm (some []) xs =>
    if nm == "u32_of_field" || nm == "Prog::u32_of_field" then
      match xs with
      | [.literal n] => nm == "u32_of_field" && decide (n < natLimit)
      | _ => false
    else u32OfFieldIsConstList xs
  | .call _ _ xs | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => u32OfFieldIsConstList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => u32OfFieldIsConst x
  | .binary _ l r => u32OfFieldIsConst l && u32OfFieldIsConst r
  | .letValue _ v b => u32OfFieldIsConst v && u32OfFieldIsConst b
  | .matchValue s arms => u32OfFieldIsConst s && u32OfFieldIsConstArms arms
  | .literal _ | .var _ | .global _ _ => true

def u32OfFieldIsConstList : List Expr → Bool
  | [] => true
  | x :: xs => u32OfFieldIsConst x && u32OfFieldIsConstList xs

def u32OfFieldIsConstArms : List (Pat × Expr) → Bool
  | [] => true
  | (_, b) :: rest => u32OfFieldIsConst b && u32OfFieldIsConstArms rest

end

theorem u32OfFieldIsConst_call_args {nm : String} {targs : Option (List Lower.Ty)} {xs : List Expr}
    (h : u32OfFieldIsConst (.call nm targs xs) = true) :
    u32OfFieldIsConstList xs = true := by
  cases targs with
  | none => exact h
  | some ts =>
    cases ts with
    | cons _ _ => exact h
    | nil =>
      simp only [u32OfFieldIsConst] at h
      split at h
      · cases xs with
        | nil => cases h
        | cons x rest =>
          cases rest with
          | cons _ _ => simp at h
          | nil =>
            cases x <;> try cases h
            rfl
      · exact h

mutual

/-- If `u32_of_field` is not in `fnSigsOfExt enums extra fns`, any well-typed expression under `fnSigsOfExt enums extra fns`
contains no `u32_of_field` calls at all, hence satisfies `u32OfFieldIsConst = true`. -/
theorem u32OfFieldIsConst_of_hasTy_none {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hnone : fnSigsOfExt enums extra fns (qualified "u32_of_field") = none) :
    ∀ {Γ : TyEnv} {e : Expr} {t : Lower.Ty},
      HasTy (fnSigsOfExt enums extra fns) enums Γ e t → u32OfFieldIsConst e = true
  | _, _, _, .literal | _, _, _, .var _ => rfl
  | _, _, _, .tuple items | _, _, _, .array _ items | _, _, _, .construct _ _ _ _ _ items
  | _, _, _, .builtin items => u32OfFieldIsConstList_of_hasTy_none hnone items
  | _, _, _, .repeat hx | _, _, _, .index hx | _, _, _, .project hx _ | _, _, _, .slice _ hx
  | _, _, _, .store hx | _, _, _, .load hx | _, _, _, .hint _ hx | _, _, _, .neg hx => by
    simpa [u32OfFieldIsConst] using u32OfFieldIsConst_of_hasTy_none hnone hx
  | _, _, _, .binary hl hr => by
    simp [u32OfFieldIsConst, u32OfFieldIsConst_of_hasTy_none hnone hl,
      u32OfFieldIsConst_of_hasTy_none hnone hr]
  | _, _, _, .letValue hx _ hb => by
    simp [u32OfFieldIsConst, u32OfFieldIsConst_of_hasTy_none hnone hx,
      u32OfFieldIsConst_of_hasTy_none hnone hb]
  | _, _, _, .matchValue hs harms => by
    simp [u32OfFieldIsConst, u32OfFieldIsConst_of_hasTy_none hnone hs,
      u32OfFieldIsConstArms_of_hasTy_none hnone harms]
  | _, _, _, .call (nm := nm) hsig items => by
    have hnot : (nm == "u32_of_field" || nm == "Prog::u32_of_field") = false := by
      cases hc : (nm == "u32_of_field" || nm == "Prog::u32_of_field")
      · rfl
      · simp only [Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc with rfl | rfl <;>
          · rw [show qualifyName _ = qualified "u32_of_field" from rfl, hnone] at hsig; cases hsig
    simp [u32OfFieldIsConst, hnot, u32OfFieldIsConstList_of_hasTy_none hnone items]

theorem u32OfFieldIsConstList_of_hasTy_none {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hnone : fnSigsOfExt enums extra fns (qualified "u32_of_field") = none) :
    ∀ {Γ : TyEnv} {xs : List Expr} {ts : List Lower.Ty},
      HasTyList (fnSigsOfExt enums extra fns) enums Γ xs ts → u32OfFieldIsConstList xs = true
  | _, _, _, .nil => rfl
  | _, _, _, .cons hd tl => by
    simp [u32OfFieldIsConstList, u32OfFieldIsConst_of_hasTy_none hnone hd,
      u32OfFieldIsConstList_of_hasTy_none hnone tl]

theorem u32OfFieldIsConstArms_of_hasTy_none {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hnone : fnSigsOfExt enums extra fns (qualified "u32_of_field") = none) :
    ∀ {Γ : TyEnv} {ts tb : Lower.Ty} {arms : List (Pat × Expr)},
      HasTyArms (fnSigsOfExt enums extra fns) enums Γ ts arms tb → u32OfFieldIsConstArms arms = true
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons _ hb tl => by
    simp [u32OfFieldIsConstArms, u32OfFieldIsConst_of_hasTy_none hnone hb,
      u32OfFieldIsConstArms_of_hasTy_none hnone tl]

end

theorem u32OfFieldIsConst_byteShuffleE {x : Expr} {slots : List (Option Nat)}
    (hx : u32OfFieldIsConst x = true) :
    u32OfFieldIsConst (Peephole.byteShuffleE x slots) = true := by
  have hslots : ∀ l : List (Option Nat),
      u32OfFieldIsConstList (l.map fun
        | some idx => .index (.var "__peep_b") idx
        | none => .var "__peep_z") = true := by
    intro l; induction l with
    | nil => rfl
    | cons o tl ih => cases o <;> simp [u32OfFieldIsConstList, u32OfFieldIsConst, ih]
  unfold Peephole.byteShuffleE Lower.letE Lower.callE Lower.litE Lower.vE
  simp [u32OfFieldIsConst, u32OfFieldIsConstList, hx]
  exact hslots slots

mutual

theorem u32OfFieldIsConst_lowerByteShifts :
    ∀ (env : Peephole.ConstEnv) {e : Expr},
      u32OfFieldIsConst e = true → u32OfFieldIsConst (Peephole.lowerByteShifts env e) = true
  | _, .literal _, _ | _, .var _, _ | _, .global _ _, _ => rfl
  | env, .repeat x _, h | env, .index x _, h | env, .slice x _ _, h
  | env, .member x _, h | env, .project x _, h | env, .store x, h
  | env, .load x, h | env, .hint _ x _, h | env, .neg x, h | env, .control _ x, h =>
    u32OfFieldIsConst_lowerByteShifts env (e := x) h
  | env, .tuple xs, h | env, .array xs, h | env, .construct _ _ _ xs, h
  | env, .constructAs _ _ _ xs, h | env, .record _ xs, h | env, .update _ xs, h
  | env, .builtin _ xs, h => u32OfFieldIsConst_lowerByteShiftsList env h
  | env, .binary _ l r, h => by
    simp only [Peephole.lowerByteShifts, u32OfFieldIsConst, Bool.and_eq_true] at h ⊢
    exact ⟨u32OfFieldIsConst_lowerByteShifts env h.1, u32OfFieldIsConst_lowerByteShifts env h.2⟩
  | env, .letValue p v b, h => by
    simp only [u32OfFieldIsConst, Bool.and_eq_true] at h
    cases p <;> simp only [Peephole.lowerByteShifts, u32OfFieldIsConst, Bool.and_eq_true] <;>
      exact ⟨u32OfFieldIsConst_lowerByteShifts env h.1, u32OfFieldIsConst_lowerByteShifts _ h.2⟩
  | env, .matchValue s arms, h => by
    simp only [Peephole.lowerByteShifts, u32OfFieldIsConst, Bool.and_eq_true] at h ⊢
    exact ⟨u32OfFieldIsConst_lowerByteShifts env h.1, u32OfFieldIsConst_lowerByteShiftsArms env h.2⟩
  | env, .call nm targs xs, h => by
    simp only [Peephole.lowerByteShifts]
    have hxs' := u32OfFieldIsConst_lowerByteShiftsList env (u32OfFieldIsConst_call_args h)
    cases htr : Peephole.tryLowerByteShift env nm targs (Peephole.lowerByteShiftsList env xs) with
    | some e' =>
      simp only [Option.getD_some]
      unfold Peephole.tryLowerByteShift at htr; split at htr
      · next x' c' heq =>
        rw [heq] at hxs'; simp only [u32OfFieldIsConstList, Bool.and_eq_true] at hxs'
        split at htr
        · cases hc : Peephole.extractU32Const? env c' with
          | none => simp [hc] at htr
          | some k =>
            rw [hc] at htr; simp only [Option.bind_some, Peephole.byteShrE] at htr
            split at htr
            · simp only [Option.some.injEq] at htr; subst htr; exact hxs'.1
            · simp only [Option.some.injEq] at htr; subst htr; exact u32OfFieldIsConst_byteShuffleE hxs'.1
            · simp only [Option.some.injEq] at htr; subst htr; exact u32OfFieldIsConst_byteShuffleE hxs'.1
            · simp only [Option.some.injEq] at htr; subst htr; exact u32OfFieldIsConst_byteShuffleE hxs'.1
            · cases htr
        · split at htr
          · cases hc : Peephole.extractU32Const? env c' with
            | none => simp [hc] at htr
            | some k =>
              rw [hc] at htr; simp only [Option.bind_some, Peephole.byteShlE] at htr
              split at htr
              · simp only [Option.some.injEq] at htr; subst htr; exact hxs'.1
              · simp only [Option.some.injEq] at htr; subst htr; exact u32OfFieldIsConst_byteShuffleE hxs'.1
              · simp only [Option.some.injEq] at htr; subst htr; exact u32OfFieldIsConst_byteShuffleE hxs'.1
              · simp only [Option.some.injEq] at htr; subst htr; exact u32OfFieldIsConst_byteShuffleE hxs'.1
              · cases htr
          · cases htr
      · cases htr
    | none =>
      simp only [Option.getD_none]
      cases targs with
      | none => exact hxs'
      | some ts =>
        cases ts with
        | cons _ _ => exact hxs'
        | nil =>
          simp only [u32OfFieldIsConst] at h ⊢
          cases h1 : (nm == "u32_of_field" || nm == "Prog::u32_of_field") with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hxs'
          | true =>
            simp only [h1, ↓reduceIte] at h ⊢
            cases xs with
            | nil => cases h
            | cons x rest =>
              cases rest with
              | cons _ _ => simp at h
              | nil =>
                cases x <;> try cases h
                simpa [Peephole.lowerByteShiftsList, Peephole.lowerByteShifts] using h
termination_by structural _ e _ => e

theorem u32OfFieldIsConst_lowerByteShiftsList :
    ∀ (env : Peephole.ConstEnv) {xs : List Expr},
      u32OfFieldIsConstList xs = true → u32OfFieldIsConstList (Peephole.lowerByteShiftsList env xs) = true
  | _, [], _ => rfl
  | env, x :: xs, h => by
    simp only [Peephole.lowerByteShiftsList, u32OfFieldIsConstList, Bool.and_eq_true] at h ⊢
    exact ⟨u32OfFieldIsConst_lowerByteShifts env h.1, u32OfFieldIsConst_lowerByteShiftsList env h.2⟩
termination_by structural _ xs _ => xs

theorem u32OfFieldIsConst_lowerByteShiftsArms :
    ∀ (env : Peephole.ConstEnv) {arms : List (Pat × Expr)},
      u32OfFieldIsConstArms arms = true → u32OfFieldIsConstArms (Peephole.lowerByteShiftsArms env arms) = true
  | _, [], _ => rfl
  | env, (p, b) :: rest, h => by
    simp only [Peephole.lowerByteShiftsArms, u32OfFieldIsConstArms, Bool.and_eq_true] at h ⊢
    exact ⟨u32OfFieldIsConst_lowerByteShifts _ h.1, u32OfFieldIsConst_lowerByteShiftsArms env h.2⟩
termination_by structural _ arms _ => arms

end

theorem u32OfFieldIsConst_tryFuseCall {env : Peephole.ConstEnv}
    {nm : String} {targs : Option (List Lower.Ty)} {xs : List Expr} {e' : Expr}
    (htr : Peephole.tryFuseCall env nm targs xs = some e')
    (hxs : u32OfFieldIsConstList xs = true) :
    u32OfFieldIsConst e' = true := by
  unfold Peephole.tryFuseCall at htr; split at htr
  · next a b =>
    simp only [u32OfFieldIsConstList, Bool.and_eq_true] at hxs
    obtain ⟨ha, hb, _⟩ := hxs
    split at htr
    · cases hma : Peephole.matchAdd a with
      | some pab =>
        rcases pab with ⟨x, y⟩; rw [hma] at htr; simp only [Option.some.injEq] at htr; subst htr
        rw [matchAdd_eq hma] at ha; simp [u32OfFieldIsConst, u32OfFieldIsConstList] at ha
        simp [Lower.callE, u32OfFieldIsConst, u32OfFieldIsConstList, ha.1, ha.2, hb]
      | none =>
        rw [hma] at htr; dsimp only at htr
        cases hmb : Peephole.matchAdd b with
        | none => simp [hmb] at htr
        | some pyz =>
          rcases pyz with ⟨y, z⟩; rw [hmb] at htr; simp only [Option.some.injEq] at htr; subst htr
          rw [matchAdd_eq hmb] at hb; simp [u32OfFieldIsConst, u32OfFieldIsConstList] at hb
          simp [Lower.callE, u32OfFieldIsConst, u32OfFieldIsConstList, ha, hb.1, hb.2]
    · split at htr
      · cases hr : Peephole.matchRotPair env a b with
        | none => simp [hr] at htr
        | some tr =>
          rcases tr with ⟨x, k1, k2⟩; rw [hr] at htr; dsimp only at htr
          have hxC : u32OfFieldIsConst x = true := by
            rcases (matchRotPair_inv hr).2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              · obtain ⟨_, _, _, heq, _, _, _⟩ := matchShiftConst_inv h1
                rw [heq] at ha; have ha' := u32OfFieldIsConst_call_args ha
                simp only [u32OfFieldIsConstList, Bool.and_eq_true] at ha'; exact ha'.1
          cases hrot : Peephole.rotrFnOf? k1 k2 with
          | some rnm =>
            rw [hrot] at htr; simp only [Option.some.injEq] at htr; subst htr
            rcases rotrFnOf?_inv hrot with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
              simp [Lower.callE, u32OfFieldIsConst, u32OfFieldIsConstList, hxC]
          | none =>
            rw [hrot] at htr; dsimp only at htr
            cases hxr : Peephole.xorRotrFnOf? k1 k2 with
            | none => simp [hxr] at htr
            | some xfn =>
              cases hxor : Peephole.matchXor x with
              | none => simp [hxr, hxor] at htr
              | some puv =>
                rcases puv with ⟨u, w⟩; rw [hxr, hxor] at htr
                simp only [Option.some.injEq] at htr; subst htr
                rw [matchXor_eq hxor] at hxC; simp [u32OfFieldIsConst, u32OfFieldIsConstList] at hxC
                rcases xorRotrFnOf?_inv hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                  simp [Lower.callE, u32OfFieldIsConst, u32OfFieldIsConstList, hxC.1, hxC.2]
      · split at htr
        · next hsh =>
          cases b with
          | var vn =>
            dsimp only at htr
            cases hl : env.lookup vn with
            | none => simp [hl] at htr
            | some k =>
              rw [hl] at htr; simp only [Option.some.injEq] at htr; subst htr
              have hlt : k % 32 < natLimit := lt_trans (Nat.mod_lt k (by omega)) (by decide)
              simp only [Bool.or_eq_true, Peephole.isShrName, Peephole.isShlName, beq_iff_eq] at hsh
              rcases hsh with (rfl | rfl) | (rfl | rfl) <;>
                simp [Lower.callE, Lower.litE, u32OfFieldIsConst, u32OfFieldIsConstList, ha, hlt]
          | _ => cases htr
        · cases htr
  · cases htr

theorem u32OfFieldIsConst_tryFuseLet {env : Peephole.ConstEnv}
    {nm : String} {val body e' : Expr}
    (htr : Peephole.tryFuseLet env nm val body = some e')
    (hv : u32OfFieldIsConst val = true) (hb : u32OfFieldIsConst body = true) :
    u32OfFieldIsConst e' = true := by
  unfold Peephole.tryFuseLet at htr
  cases h1 : Peephole.tryDropDeadConst env nm val body with
  | some e =>
    rw [h1] at htr; simp only [Option.some.injEq] at htr; subst htr
    unfold Peephole.tryDropDeadConst at h1
    cases hc : Peephole.extractU32Const? env val with
    | none => simp [hc] at h1
    | some _ =>
      rw [hc] at h1; dsimp only at h1; split at h1
      · simp only [Option.some.injEq] at h1; subst h1; exact hb
      · cases h1
  | none =>
    rw [h1] at htr
    cases h2 : Peephole.tryFuseLetAdd3 nm val body with
    | some e =>
      rw [h2] at htr; simp only [Option.some.injEq] at htr; subst htr
      unfold Peephole.tryFuseLetAdd3 at h2
      cases ha : Peephole.matchAdd val with
      | none => simp [ha] at h2
      | some pab =>
        rcases pab with ⟨a, b⟩; rw [ha] at h2; dsimp only at h2
        rw [matchAdd_eq ha] at hv; simp [u32OfFieldIsConst, u32OfFieldIsConstList] at hv
        split at h2
        · next y rhs rest =>
          simp only [u32OfFieldIsConst, Bool.and_eq_true] at hb
          cases hr : Peephole.matchAdd rhs with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            rw [matchAdd_eq hr] at hb; simp [u32OfFieldIsConst, u32OfFieldIsConstList] at hb
            split at h2
            · simp only [Option.some.injEq] at h2; subst h2
              simp [Lower.letE, Lower.callE, u32OfFieldIsConst, u32OfFieldIsConstList, hv.1, hv.2, hb.1.2, hb.2]
            · split at h2
              · simp only [Option.some.injEq] at h2; subst h2
                simp [Lower.letE, Lower.callE, u32OfFieldIsConst, u32OfFieldIsConstList, hv.1, hv.2, hb.1.1, hb.2]
              · cases h2
        · cases hr : Peephole.matchAdd body with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            rw [matchAdd_eq hr] at hb; simp [u32OfFieldIsConst, u32OfFieldIsConstList] at hb
            split at h2
            · simp only [Option.some.injEq] at h2; subst h2
              simp [Lower.callE, u32OfFieldIsConst, u32OfFieldIsConstList, hv.1, hv.2, hb.2]
            · split at h2
              · simp only [Option.some.injEq] at h2; subst h2
                simp [Lower.callE, u32OfFieldIsConst, u32OfFieldIsConstList, hv.1, hv.2, hb.1]
              · cases h2
    | none =>
      rw [h2] at htr
      cases h3 : Peephole.tryFuseLetRotr env nm val body with
      | some e =>
        rw [h3] at htr; simp only [Option.some.injEq] at htr; subst htr
        unfold Peephole.tryFuseLetRotr at h3
        cases hs1 : Peephole.matchShiftConst env val with
        | none => simp [hs1] at h3
        | some t1 =>
          rcases t1 with ⟨d1, x1, k1⟩; rw [hs1] at h3; dsimp only at h3
          obtain ⟨_, _, _, hval, _, _, _⟩ := matchShiftConst_inv hs1
          rw [hval] at hv; have hv' := u32OfFieldIsConst_call_args hv
          simp only [u32OfFieldIsConstList, Bool.and_eq_true] at hv'
          split at h3
          · cases h3
          · split at h3
            · next s2 val2 body2 =>
              simp only [u32OfFieldIsConst, Bool.and_eq_true] at hb
              split at h3
              · cases h3
              · cases hs2 : Peephole.matchShiftConst env val2 with
                | none => simp [hs2] at h3
                | some t2 =>
                  rcases t2 with ⟨d2, x2, k2⟩; rw [hs2] at h3; dsimp only at h3
                  split at h3
                  · cases h3
                  · cases hrot : Peephole.rotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                    | none => simp [hrot] at h3
                    | some rnm =>
                      rw [hrot] at h3; dsimp only at h3
                      split at h3
                      · next y rhs rest =>
                        have hrest : u32OfFieldIsConst rest = true := by
                          have hb2 := hb.2; simp only [u32OfFieldIsConst, Bool.and_eq_true] at hb2; exact hb2.2
                        cases hor : Peephole.matchOr rhs with
                        | none => simp [hor] at h3
                        | some _ =>
                          rw [hor] at h3; dsimp only at h3; split at h3
                          · simp only [Option.some.injEq] at h3; subst h3
                            rcases rotrFnOf?_inv hrot with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                              simp [Lower.letE, Lower.callE, u32OfFieldIsConst, u32OfFieldIsConstList, hv'.1, hrest]
                          · cases h3
                      · cases hor : Peephole.matchOr body2 with
                        | none => simp [hor] at h3
                        | some _ =>
                          rw [hor] at h3; dsimp only at h3; split at h3
                          · simp only [Option.some.injEq] at h3; subst h3
                            rcases rotrFnOf?_inv hrot with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                              simp [Lower.callE, u32OfFieldIsConst, u32OfFieldIsConstList, hv'.1]
                          · cases h3
            · cases h3
      | none =>
        rw [h3] at htr
        cases h4 : Peephole.tryFuseLetXorRotr4 env nm val body with
        | some e =>
          rw [h4] at htr; simp only [Option.some.injEq] at htr; subst htr
          unfold Peephole.tryFuseLetXorRotr4 at h4; split at h4
          · next a b s1 val1 s2 val2 body2 hx =>
            rw [matchXor_eq hx] at hv; simp [u32OfFieldIsConst, u32OfFieldIsConstList] at hv
            simp only [u32OfFieldIsConst, Bool.and_eq_true] at hb
            split at h4
            · cases h4
            · split at h4
              · next d1 _ k1 d2 _ k2 _ _ =>
                split at h4
                · cases h4
                · dsimp only at h4
                  cases hxr : Peephole.xorRotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                  | none => simp [hxr] at h4
                  | some xfn =>
                    rw [hxr] at h4; dsimp only at h4
                    split at h4
                    · next y rhs rest =>
                      have hrest : u32OfFieldIsConst rest = true := by
                        have hb2 := hb.2.2; simp only [u32OfFieldIsConst, Bool.and_eq_true] at hb2; exact hb2.2
                      cases hor : Peephole.matchOr rhs with
                      | none => simp [hor] at h4
                      | some _ =>
                        rw [hor] at h4; dsimp only at h4; split at h4
                        · simp only [Option.some.injEq] at h4; subst h4
                          rcases xorRotrFnOf?_inv hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                            simp [Lower.letE, Lower.callE, u32OfFieldIsConst, u32OfFieldIsConstList, hv.1, hv.2, hrest]
                        · cases h4
                    · cases hor : Peephole.matchOr body2 with
                      | none => simp [hor] at h4
                      | some _ =>
                        rw [hor] at h4; dsimp only at h4; split at h4
                        · simp only [Option.some.injEq] at h4; subst h4
                          rcases xorRotrFnOf?_inv hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                            simp [Lower.callE, u32OfFieldIsConst, u32OfFieldIsConstList, hv.1, hv.2]
                        · cases h4
              · cases h4
          · cases h4
        | none =>
          rw [h4] at htr
          unfold Peephole.tryFuseLetXorRotrHalf at htr
          cases hx : Peephole.matchXor val with
          | none => simp [hx] at htr
          | some pab =>
            rcases pab with ⟨a, b⟩; rw [hx] at htr; dsimp only at htr
            rw [matchXor_eq hx] at hv; simp [u32OfFieldIsConst, u32OfFieldIsConstList] at hv
            split at htr
            · next y rhs rest =>
              simp only [u32OfFieldIsConst, Bool.and_eq_true] at hb
              cases hor : Peephole.matchOr rhs with
              | none => simp [hor] at htr
              | some pe =>
                rcases pe with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨_, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr; split at htr
                  · cases htr
                  · cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      rcases xorRotrFnOf?_inv hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                        simp [Lower.letE, Lower.callE, u32OfFieldIsConst, u32OfFieldIsConstList, hv.1, hv.2, hb.2]
            · cases hor : Peephole.matchOr body with
              | none => simp [hor] at htr
              | some pe =>
                rcases pe with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨_, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr; split at htr
                  · cases htr
                  · cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      rcases xorRotrFnOf?_inv hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                        simp [Lower.callE, u32OfFieldIsConst, u32OfFieldIsConstList, hv.1, hv.2]

mutual

theorem u32OfFieldIsConst_fuseExpr :
    ∀ (env : Peephole.ConstEnv) {e : Expr},
      u32OfFieldIsConst e = true → u32OfFieldIsConst (Peephole.fuseExpr env e) = true
  | _, .literal _, _ | _, .var _, _ | _, .global _ _, _ => rfl
  | env, .repeat x _, h | env, .index x _, h | env, .slice x _ _, h
  | env, .member x _, h | env, .project x _, h | env, .store x, h
  | env, .load x, h | env, .hint _ x _, h | env, .neg x, h | env, .control _ x, h =>
    u32OfFieldIsConst_fuseExpr env (e := x) h
  | env, .tuple xs, h | env, .array xs, h | env, .construct _ _ _ xs, h
  | env, .constructAs _ _ _ xs, h | env, .record _ xs, h | env, .update _ xs, h
  | env, .builtin _ xs, h => u32OfFieldIsConst_fuseList env h
  | env, .binary _ l r, h => by
    simp only [Peephole.fuseExpr, u32OfFieldIsConst, Bool.and_eq_true] at h ⊢
    exact ⟨u32OfFieldIsConst_fuseExpr env h.1, u32OfFieldIsConst_fuseExpr env h.2⟩
  | env, .matchValue s arms, h => by
    simp only [Peephole.fuseExpr, u32OfFieldIsConst, Bool.and_eq_true] at h ⊢
    exact ⟨u32OfFieldIsConst_fuseExpr env h.1, u32OfFieldIsConst_fuseArms env h.2⟩
  | env, .call nm targs xs, h => by
    simp only [Peephole.fuseExpr]
    have hxs' := u32OfFieldIsConst_fuseList env (u32OfFieldIsConst_call_args h)
    cases htr : Peephole.tryFuseCall env nm targs (Peephole.fuseList env xs) with
    | some e' =>
      simp only [Option.getD_some]; exact u32OfFieldIsConst_tryFuseCall htr hxs'
    | none =>
      simp only [Option.getD_none]
      cases targs with
      | none => exact hxs'
      | some ts =>
        cases ts with
        | cons _ _ => exact hxs'
        | nil =>
          simp only [u32OfFieldIsConst] at h ⊢
          cases h1 : (nm == "u32_of_field" || nm == "Prog::u32_of_field") with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hxs'
          | true =>
            simp only [h1, ↓reduceIte] at h ⊢
            cases xs with
            | nil => cases h
            | cons x rest =>
              cases rest with
              | cons _ _ => simp at h
              | nil =>
                cases x <;> try cases h
                simpa [Peephole.fuseList, Peephole.fuseExpr] using h
  | env, .letValue p v b, h => by
    simp only [u32OfFieldIsConst, Bool.and_eq_true] at h
    cases p with
    | bind nm =>
      simp only [Peephole.fuseExpr]
      let env' : Peephole.ConstEnv :=
        match Peephole.extractU32Const? env (Peephole.fuseExpr env v) with
        | some k => (nm, k) :: Peephole.envRemove [nm] env
        | none => Peephole.envRemove [nm] env
      have hv' := u32OfFieldIsConst_fuseExpr env h.1
      have hb' := u32OfFieldIsConst_fuseExpr env' h.2
      change u32OfFieldIsConst ((Peephole.tryFuseLet env nm (Peephole.fuseExpr env v)
          (Peephole.fuseExpr env' b)).getD _) = true
      cases htr : Peephole.tryFuseLet env nm (Peephole.fuseExpr env v) (Peephole.fuseExpr env' b) with
      | none => simp only [Option.getD_none, u32OfFieldIsConst, Bool.and_eq_true]; exact ⟨hv', hb'⟩
      | some e' => simp only [Option.getD_some]; exact u32OfFieldIsConst_tryFuseLet htr hv' hb'
    | wildcard | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp only [Peephole.fuseExpr, u32OfFieldIsConst, Bool.and_eq_true]
      exact ⟨u32OfFieldIsConst_fuseExpr env h.1, u32OfFieldIsConst_fuseExpr _ h.2⟩
termination_by structural _ e _ => e

theorem u32OfFieldIsConst_fuseList :
    ∀ (env : Peephole.ConstEnv) {xs : List Expr},
      u32OfFieldIsConstList xs = true → u32OfFieldIsConstList (Peephole.fuseList env xs) = true
  | _, [], _ => rfl
  | env, x :: xs, h => by
    simp only [Peephole.fuseList, u32OfFieldIsConstList, Bool.and_eq_true] at h ⊢
    exact ⟨u32OfFieldIsConst_fuseExpr env h.1, u32OfFieldIsConst_fuseList env h.2⟩
termination_by structural _ xs _ => xs

theorem u32OfFieldIsConst_fuseArms :
    ∀ (env : Peephole.ConstEnv) {arms : List (Pat × Expr)},
      u32OfFieldIsConstArms arms = true → u32OfFieldIsConstArms (Peephole.fuseArms env arms) = true
  | _, [], _ => rfl
  | env, (p, b) :: rest, h => by
    simp only [Peephole.fuseArms, u32OfFieldIsConstArms, Bool.and_eq_true] at h ⊢
    exact ⟨u32OfFieldIsConst_fuseExpr _ h.1, u32OfFieldIsConst_fuseArms env h.2⟩
termination_by structural _ arms _ => arms

end

mutual

/-- After `foldConstU32OfField`, any expression typed under `sigsWithU32OfField (fnSigsOfExt enums extra fns)`
with `u32OfFieldIsConst e = true` is well-typed directly under `fnSigsOfExt enums extra fns`! -/
theorem hasTy_foldConstU32OfField_of_const {fns : List Fn} {enums : List Aiur.Generic.EnumDecl} :
    ∀ {Γ : TyEnv} {e : Expr} {t : Lower.Ty},
      u32OfFieldIsConst e = true →
      HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e t →
      HasTy (fnSigsOfExt enums extra fns) enums Γ (foldConstU32OfField e) t
  | _, _, _, _, .literal => .literal
  | _, _, _, _, .var hl => .var hl
  | _, _, _, hc, .tuple items => .tuple (hasTy_foldConstU32OfFieldList_of_const hc items)
  | _, _, _, hc, .array hlen items =>
    .array (by rw [foldConstU32OfFieldList_length]; exact hlen)
      (hasTy_foldConstU32OfFieldList_of_const hc items)
  | _, _, _, hc, .repeat hx => .repeat (hasTy_foldConstU32OfField_of_const hc hx)
  | _, _, _, hc, .index hx => .index (hasTy_foldConstU32OfField_of_const hc hx)
  | _, _, _, hc, .project hx hget => .project (hasTy_foldConstU32OfField_of_const hc hx) hget
  | _, _, _, hc, .slice hnot hx => .slice hnot (hasTy_foldConstU32OfField_of_const hc hx)
  | _, _, _, hc, .construct h1 h2 h3 h4 hctor items =>
    .construct h1 h2 h3 h4 hctor (hasTy_foldConstU32OfFieldList_of_const hc items)
  | _, _, _, hc, .builtin items => .builtin (hasTy_foldConstU32OfFieldList_of_const hc items)
  | _, _, _, hc, .store hx => .store (hasTy_foldConstU32OfField_of_const hc hx)
  | _, _, _, hc, .load hx => .load (hasTy_foldConstU32OfField_of_const hc hx)
  | _, _, _, hc, .hint hfo hx => .hint hfo (hasTy_foldConstU32OfField_of_const hc hx)
  | _, _, _, hc, .neg hx => .neg (hasTy_foldConstU32OfField_of_const hc hx)
  | _, _, _, hc, .binary hl hr => by
    simp only [u32OfFieldIsConst, Bool.and_eq_true] at hc
    exact .binary (hasTy_foldConstU32OfField_of_const hc.1 hl)
      (hasTy_foldConstU32OfField_of_const hc.2 hr)
  | _, _, _, hc, .letValue hx hp hb => by
    simp only [u32OfFieldIsConst, Bool.and_eq_true] at hc
    exact .letValue (hasTy_foldConstU32OfField_of_const hc.1 hx) hp
      (hasTy_foldConstU32OfField_of_const hc.2 hb)
  | _, _, _, hc, .matchValue hs harms => by
    simp only [u32OfFieldIsConst, Bool.and_eq_true] at hc
    exact .matchValue (hasTy_foldConstU32OfField_of_const hc.1 hs)
      (hasTy_foldConstU32OfFieldArms_of_const hc.2 harms)
  | _, .call nm (some []) xs, _, hc, .call hsig items => by
    by_cases hq : qualifyName nm = qualified "u32_of_field"
    · rw [hq, sigsWithU32OfField_u32_of_field] at hsig
      simp only [Option.some.injEq, Prod.mk.injEq] at hsig
      obtain ⟨_, rfl⟩ := hsig
      have hnm : (nm == "u32_of_field" || nm == "Prog::u32_of_field") = true := by
        unfold qualifyName qualified moduleName at hq
        split at hq
        · simp [hq]
        · have heq : nm = "u32_of_field" := qualified_inj hq
          simp [heq]
      simp only [u32OfFieldIsConst, hnm, ↓reduceIte] at hc
      cases xs with
      | nil => cases hc
      | cons x rest =>
        cases rest with
        | cons _ _ => simp at hc
        | nil =>
          cases x <;> try cases hc
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨rfl, hlt⟩ := hc
          simp only [foldConstU32OfField, hlt, ↓reduceIte]
          refine .call (ptys := [.array .field 4]) ?_ ?_
          · rw [TypedGadgets.qualifyName_u32_from_fields, fnSigsOfExt_lib fns rfl]; rfl
          · exact .cons (.array rfl (.cons .literal (.cons .literal (.cons .literal (.cons .literal .nil))))) .nil
    · rw [sigsWithU32OfField_of_ne _ hq] at hsig
      have hxs := u32OfFieldIsConst_call_args hc
      unfold foldConstU32OfField
      split
      · next n =>
        exfalso; exact hq rfl
      · exact .call hsig (hasTy_foldConstU32OfFieldList_of_const hxs items)
termination_by structural _ e _ _ _ => e

theorem hasTy_foldConstU32OfFieldList_of_const {fns : List Fn} {enums : List Aiur.Generic.EnumDecl} :
    ∀ {Γ : TyEnv} {xs : List Expr} {ts : List Lower.Ty},
      u32OfFieldIsConstList xs = true →
      HasTyList (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ xs ts →
      HasTyList (fnSigsOfExt enums extra fns) enums Γ (foldConstU32OfFieldList xs) ts
  | _, _, _, _, .nil => .nil
  | _, _, _, hc, .cons hd tl => by
    simp only [u32OfFieldIsConstList, Bool.and_eq_true] at hc
    exact .cons (hasTy_foldConstU32OfField_of_const hc.1 hd)
      (hasTy_foldConstU32OfFieldList_of_const hc.2 tl)
termination_by structural _ xs _ _ _ => xs

theorem hasTy_foldConstU32OfFieldArms_of_const {fns : List Fn} {enums : List Aiur.Generic.EnumDecl} :
    ∀ {Γ : TyEnv} {ts tb : Lower.Ty} {arms : List (Pat × Expr)},
      u32OfFieldIsConstArms arms = true →
      HasTyArms (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ ts arms tb →
      HasTyArms (fnSigsOfExt enums extra fns) enums Γ ts (foldConstU32OfFieldArms arms) tb
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, hc, .cons hp hb tl => by
    simp only [u32OfFieldIsConstArms, Bool.and_eq_true] at hc
    exact .cons hp (hasTy_foldConstU32OfField_of_const hc.1 hb)
      (hasTy_foldConstU32OfFieldArms_of_const hc.2 tl)
termination_by structural _ _ _ arms _ _ => arms

end

/-- **Unified `HasTy` Preservation for `foldConstU32OfField ∘ Peephole.rewriteExpr`:**
Works uniformly whether or not `u32_of_field` is present in `fns`! -/
theorem hasTy_foldConst_rewriteExpr {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) {Γ : TyEnv} {e : Expr} {t : Lower.Ty}
    (hty : HasTy (fnSigsOfExt enums extra fns) enums Γ e t) :
    HasTy (fnSigsOfExt enums extra fns) enums Γ (foldConstU32OfField (Peephole.rewriteExpr e)) t := by
  have htyRw : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ (Peephole.rewriteExpr e) t :=
    hasTy_lowerByteShifts hSigs [] (hasTy_fuseExpr hSigs [] (hasTy_to_sigsWithU32OfField hSigs hty))
  cases huf : fnSigsOfExt enums extra fns (qualified "u32_of_field") with
  | some p =>
    rcases p with ⟨pts, rt⟩
    obtain ⟨rfl, rfl⟩ := hSigs.1 pts rt huf
    have hback : HasTy (fnSigsOfExt enums extra fns) enums Γ (Peephole.rewriteExpr e) t := by
      refine hasTy_mono_sigs ?_ htyRw
      intro qnm v hv
      by_cases hq : qnm = qualified "u32_of_field"
      · subst hq; rw [sigsWithU32OfField_u32_of_field] at hv; rw [huf]; exact hv
      · rwa [sigsWithU32OfField_of_ne _ hq] at hv
    exact hasTy_foldConstU32OfField hSigs hback
  | none =>
    have hc0 := u32OfFieldIsConst_of_hasTy_none huf hty
    have hc1 := u32OfFieldIsConst_fuseExpr [] hc0
    have hc2 := u32OfFieldIsConst_lowerByteShifts [] hc1
    exact hasTy_foldConstU32OfField_of_const hc2 htyRw

end PeepholeProof


end IxCC.AiurBackend.InlineFuseProof
