module

public import IxCK.Kernel.Verify.BlockFastClasses
public import IxCK.Kernel.Checker.BlockFastPos
public import IxCK.Kernel.Verify.AbstractRange

public section

/-!
# The uniform installer's first-order copy: positivity

`checkBlockPositivityFO_eq` and `nestSeedsFO_eq`: the first-order positivity check and seeds'
walk (`IxCK/Kernel/Checker/BlockFastPos.lean`) are `checkBlockPositivity` and `nestSeeds` at
`fastOpsSilentNat natOps fastCheckFuel false`, the context's lookup being the trie's.  The walk
is compared at every fuel by induction on the fuel: at a fixed fuel, the container case, the
frame, the constructors and the fields agree once the walk one fuel lower does.
-/

namespace Ix.Kernel.BlockFast

open Ix.Kernel

variable {md : Mode}

/-- The first-order context of a walk's context at `trie`. -/
@[expose] def NestCtxF.ofCtx (ctx : NestCtx md) (trie : FinalTrie md) : NestCtxF md :=
  ⟨ctx.names, ctx.lps, ctx.nP, ctx.nIdxs, ctx.params, ctx.sort, trie⟩

/-! ## Telescopes -/

/-- Peeling the bottom variable off a bulk abstraction: the range from one variable higher, then
`abstract1` of the bottom variable at the cursor past the range. -/
theorem abstract1_abstractRange_bot :
    ∀ (e : Expr md) (i k c : Nat),
      (e.abstractRange (i + 1) k c).abstract1 i (c + k) = e.abstractRange i (k + 1) c := by
  intro e
  induction e with
  | fvar idx ty _ih =>
    intro i k c
    by_cases hin : i + 1 ≤ idx ∧ idx < i + 1 + k
    · have hin1 : i ≤ idx ∧ idx < i + (k + 1) := by omega
      simp only [Expr.abstractRange, ite_eq_left hin, ite_eq_left hin1, Expr.abstract1]
      congr 1
      omega
    · by_cases hbot : idx = i
      · subst hbot
        have hout : ¬ (idx + 1 ≤ idx ∧ idx < idx + 1 + k) := by omega
        have hin1 : idx ≤ idx ∧ idx < idx + (k + 1) := by omega
        simp only [Expr.abstractRange, ite_eq_right hout, ite_eq_left hin1, Expr.abstract1, ite_true]
        congr 1
        omega
      · have hout1 : ¬ (i ≤ idx ∧ idx < i + (k + 1)) := by omega
        simp only [Expr.abstractRange, ite_eq_right hin, ite_eq_right hout1, Expr.abstract1, ite_eq_right hbot]
  | lam ty body m iht ihb =>
    intro i k c
    simp only [Expr.abstractRange, Expr.abstract1, iht, ← ihb, Nat.add_right_comm c 1 k]
  | forallE ty body m iht ihb =>
    intro i k c
    simp only [Expr.abstractRange, Expr.abstract1, iht, ← ihb, Nat.add_right_comm c 1 k]
  | letE ty v body m iht ihv ihb =>
    intro i k c
    simp only [Expr.abstractRange, Expr.abstract1, iht, ihv, ← ihb, Nat.add_right_comm c 1 k]
  | _ =>
    intro i k c
    simp_all [Expr.abstractRange, Expr.abstract1]

theorem abstract1_closePisFromFO (i : Nat) :
    ∀ (bs : List (Expr md × BinderMeta)) (j : Nat) (B : Expr md),
      (closePisFromFO (i + 1) j bs B).abstract1 i j = closePisFromFO i (j + 1) bs B
  | [], j, B => by
    have := abstract1_abstractRange_bot B i j 0
    simp only [Nat.zero_add] at this
    simp only [closePisFromFO, abstractRangeFO_eq, this]
  | (dom, bm) :: bs, j, B => by
    have := abstract1_abstractRange_bot dom i j 0
    simp only [Nat.zero_add] at this
    simp only [closePisFromFO, Expr.abstract1, abstractRangeFO_eq, this,
      abstract1_closePisFromFO i bs (j + 1) B]

theorem closeTelescopeFO_eq :
    ∀ (bs : List (Expr md × BinderMeta)) (i : Nat) (body : Expr md),
      closeTelescopeFO bs i body = closeTelescope bs i body
  | [], i, body => by
    simp only [closeTelescopeFO, closePisFromFO, abstractRangeFO_eq, abstractRange_zero,
      closeTelescope]
  | (dom, bm) :: bs, i, body => by
    rw [closeTelescope, ← closeTelescopeFO_eq bs (i + 1) body]
    simp only [closeTelescopeFO, closePisFromFO, abstractRangeFO_eq, abstractRange_zero,
      abstract1_closePisFromFO]


/-! ## Pure helpers -/

theorem allNotNestOccFO_eq (names : List (Key md)) (lo hi : Nat) :
    ∀ xs : List (Expr md),
      allNotNestOccFO names lo hi xs = xs.all (fun x => !x.nestOcc names lo hi)
  | [] => rfl
  | x :: xs => by simp only [allNotNestOccFO, List.all_cons, allNotNestOccFO_eq names lo hi xs]

theorem bindersAnyNestOccFO_eq (names : List (Key md)) (lo hi : Nat) :
    ∀ bs : List (Expr md × BinderMeta),
      bindersAnyNestOccFO names lo hi bs = bs.any (fun b => b.1.nestOcc names lo hi)
  | [] => rfl
  | b :: bs => by
    simp only [bindersAnyNestOccFO, List.any_cons, bindersAnyNestOccFO_eq names lo hi bs]

theorem fvarAllLeFO_eq (bound : Nat) :
    ∀ xs : List (Expr md), fvarAllLeFO bound xs = xs.all (fun x => decide (x.fvarB ≤ bound))
  | [] => rfl
  | x :: xs => by
    simp only [fvarAllLeFO, List.all_cons, fvarAllLeFO_eq bound xs, Expr.fvarB_eq]
    congr 1
    exact Bool.eq_iff_iff.mpr (by simp [Nat.ble_eq])

theorem nestKeyEqFO_eq (a b : NestKey md) : nestKeyEqFO a b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  rcases a with ⟨c, us, ds⟩
  rcases b with ⟨c', us', ds'⟩
  simp only [nestKeyEqFO, keyEqFO_eq, levelListEqFO_eq, exprListEqFO_eq, Bool.and_eq_true,
    beq_iff_eq, NestKey.mk.injEq, and_assoc]

theorem nestKeyListContainsFO_eq :
    ∀ (ks : List (NestKey md)) (k : NestKey md), nestKeyListContainsFO ks k = ks.contains k
  | [], _ => rfl
  | x :: xs, k => by
    rw [nestKeyListContainsFO, List.contains_cons, nestKeyEqFO_eq, nestKeyListContainsFO_eq xs k]
    congr 1
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)

theorem nestKeyArrContainsFO_eq (ks : Array (NestKey md)) (k : NestKey md) :
    nestKeyListContainsFO ks.toList k = ks.contains k := by
  rw [nestKeyListContainsFO_eq, Array.contains_toList]

section ctx

variable {ctx : NestCtx md} {trie : FinalTrie md}

theorem nestHoleAtFO_eq (prog : List (NestHole md)) (i : Nat) :
    nestHoleAtFO (NestCtxF.ofCtx ctx trie) prog i = nestHoleAt ctx prog i := by
  unfold nestHoleAtFO nestHoleAt NestCtx.rootHoles
  simp only [NestCtxF.ofCtx, levelParamsToLevels_eq]
  by_cases h : ctx.nP ≤ i
  · rw [ite_eq_left (Nat.ble_eq_true_of_le h), ite_eq_left h]
    by_cases hl : i - ctx.nP < ctx.names.length
    · rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map,
        List.getElem?_eq_getElem hl]
      rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_append_right (by simp; omega),
        List.length_map]
  · rw [ite_eq_right (fun h' => h (Nat.le_of_ble_eq_true h')), ite_eq_right h]

variable (hf : ∀ k, indexedFind? trie 0 k = ctx.find? k)
include hf

theorem nestArityFO_eq (C : Key md) :
    nestArityFO (NestCtxF.ofCtx ctx trie) C = nestArity ctx C := by
  unfold nestArityFO nestArity
  simp only [NestCtxF.ofCtx, hf]
  rcases ctx.find? C with _ | ci
  · rfl
  · cases ci <;> rfl

theorem nestBlockOfFO_eq (C : Key md) :
    nestBlockOfFO (NestCtxF.ofCtx ctx trie) C = nestBlockOf ctx C := by
  unfold nestBlockOfFO nestBlockOf
  simp only [NestCtxF.ofCtx, hf]
  rcases ctx.find? C with _ | ci
  · rfl
  · cases ci <;> rfl

omit hf in
theorem keyEraseDupsLoopFO_eq :
    ∀ (as bs : List (Key md)),
      keyEraseDupsLoopFO as bs = List.eraseDupsBy.loop (· == ·) as bs
  | [], _ => rfl
  | a :: as, bs => by
    rw [keyEraseDupsLoopFO, List.eraseDupsBy.loop, keyListContainsFO_eq]
    have hc : bs.contains a = bs.any (fun b => a == b) := by
      rw [List.contains_eq_any_beq]
    rw [hc]
    cases bs.any (fun b => a == b) with
    | true => exact keyEraseDupsLoopFO_eq as bs
    | false => exact keyEraseDupsLoopFO_eq as (a :: bs)

omit hf in
theorem keyFilterNeFO_eq (C : Key md) :
    ∀ ks : List (Key md), keyFilterNeFO C ks = ks.filter (· != C)
  | [] => rfl
  | k :: ks => by
    rw [keyFilterNeFO, List.filter_cons, keyEqFO_eq, keyFilterNeFO_eq C ks, bne]
    cases (k == C) <;> rfl

theorem nestFrameMatesFO_eq (C : Key md) :
    nestFrameMatesFO (NestCtxF.ofCtx ctx trie) C = nestFrameMates ctx C := by
  unfold nestFrameMatesFO nestFrameMates
  rw [keyFilterNeFO_eq, keyEraseDupsLoopFO_eq, nestBlockOfFO_eq hf]
  rfl

end ctx

theorem nestPhsFO_eq :
    ∀ s n : Nat,
      (nestPhsFO s n : List (Expr md)) = (List.range' s n).map fun i => .fvar i (.sort .zero)
  | _, 0 => rfl
  | s, n + 1 => by rw [nestPhsFO, List.range'_succ, List.map_cons, nestPhsFO_eq (s + 1) n]

theorem nestPhsFO_zero (n : Nat) : (nestPhsFO 0 n : List (Expr md)) = nestPhs n := by
  rw [nestPhsFO_eq, nestPhs, List.range_eq_range']

theorem nestCanonSubFO_eq (names : List (Key md)) (us : List Level) (n : Nat) (c : Key md)
    (v : List Level) : nestCanonSubFO names us n c v = nestCanonSub names us n c v := by
  unfold nestCanonSubFO nestCanonSub
  rw [levelListEqFO_eq, keyIndexOfFO_zero]
  cases (v == us) with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    cases names.findIdx? (· == c) <;> rfl

theorem placeholderAppFO_eq (e : Expr md) (n : Nat) :
    placeholderAppFO e n = e.phApp? 0 n := by
  induction e generalizing n with
  | app f a ihf _ =>
    cases n with
    | zero => cases a <;> rfl
    | succ k =>
      cases a <;> simp [placeholderAppFO, Expr.phApp?, natBeq_eq_beq, ihf]
  | const c us => cases n <;> rfl
  | _ => cases n <;> rfl

theorem nestCanonHoleFO_eq (names : List (Key md)) (us : List Level) (n : Nat) (e : Expr md) :
    nestCanonHoleFO names us n e = e.appHole? (nestCanonSub names us n) 0 n := by
  unfold nestCanonHoleFO Expr.appHole?
  rw [placeholderAppFO_eq]
  cases e.phApp? 0 n with
  | none => rfl
  | some p => exact nestCanonSubFO_eq names us n p.1 p.2

theorem replaceAppsCanonFO_eq (names : List (Key md)) (us : List Level) (n : Nat) :
    ∀ e : Expr md,
      replaceAppsCanonFO names us n e = e.replaceApps (nestCanonSub names us n) 0 n := by
  intro e
  induction e with
  | app a x iha ihx =>
    simp only [replaceAppsCanonFO, Expr.replaceApps, nestCanonHoleFO_eq, iha, ihx]
    cases (Expr.app a x).appHole? (nestCanonSub names us n) 0 n <;> rfl
  | const c vs =>
    simp only [replaceAppsCanonFO, Expr.replaceApps, nestCanonHoleFO_eq]
    cases (Expr.const c vs).appHole? (nestCanonSub names us n) 0 n <;> rfl
  | lam t body m iht ihb => simp only [replaceAppsCanonFO, Expr.replaceApps, iht, ihb]
  | forallE t body m iht ihb => simp only [replaceAppsCanonFO, Expr.replaceApps, iht, ihb]
  | letE t v body l iht ihv ihb =>
    simp only [replaceAppsCanonFO, Expr.replaceApps, iht, ihv, ihb]
  | proj s i x ih => simp only [replaceAppsCanonFO, Expr.replaceApps, ih]
  | bvar _ | fvar _ _ | sort _ | lit _ => rfl

theorem nestKeyMapFO_eq (ds holes : List (Expr md)) (i : Nat) :
    nestKeyMapFO ds holes i = nestKeyMap ds holes i := by
  unfold nestKeyMapFO nestKeyMap
  by_cases h : i < ds.length
  · rw [ite_eq_left (Nat.blt_eq.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (Nat.blt_eq.mp h')), ite_eq_right h]

theorem replaceFVarsKeyMapFO_eq (ds holes : List (Expr md)) :
    ∀ e : Expr md, replaceFVarsKeyMapFO ds holes e = e.replaceFVars (nestKeyMap ds holes) := by
  intro e
  induction e with
  | fvar i ty =>
    simp only [replaceFVarsKeyMapFO, Expr.replaceFVars, nestKeyMapFO_eq]
    cases nestKeyMap ds holes i <;> rfl
  | app a b iha ihb => simp only [replaceFVarsKeyMapFO, Expr.replaceFVars, iha, ihb]
  | lam ty body m iht ihb => simp only [replaceFVarsKeyMapFO, Expr.replaceFVars, iht, ihb]
  | forallE ty body m iht ihb => simp only [replaceFVarsKeyMapFO, Expr.replaceFVars, iht, ihb]
  | letE ty v body l iht ihv ihb =>
    simp only [replaceFVarsKeyMapFO, Expr.replaceFVars, iht, ihv, ihb]
  | proj s i e ih => simp only [replaceFVarsKeyMapFO, Expr.replaceFVars, ih]
  | bvar _ | sort _ | const _ _ | lit _ => rfl

theorem replaceAppsKeyMapFO_eq (names : List (Key md)) (us : List Level) (n : Nat)
    (ds holes : List (Expr md)) : ∀ e : Expr md,
      replaceAppsKeyMapFO names us n ds holes e =
        replaceFVarsKeyMapFO ds holes (replaceAppsCanonFO names us n e) := by
  intro e
  induction e with
  | app a x iha ihx =>
    simp only [replaceAppsKeyMapFO, replaceAppsCanonFO, iha, ihx]
    cases nestCanonHoleFO names us n (.app a x) <;> rfl
  | const c vs =>
    simp only [replaceAppsKeyMapFO, replaceAppsCanonFO]
    cases nestCanonHoleFO names us n (.const c vs) <;> rfl
  | lam t b m iht ihb => simp only [replaceAppsKeyMapFO, replaceAppsCanonFO, replaceFVarsKeyMapFO, iht, ihb]
  | forallE t b m iht ihb =>
    simp only [replaceAppsKeyMapFO, replaceAppsCanonFO, replaceFVarsKeyMapFO, iht, ihb]
  | letE t v b l iht ihv ihb =>
    simp only [replaceAppsKeyMapFO, replaceAppsCanonFO, replaceFVarsKeyMapFO, iht, ihv, ihb]
  | proj s i x ih => simp only [replaceAppsKeyMapFO, replaceAppsCanonFO, replaceFVarsKeyMapFO, ih]
  | _ => rfl

theorem nestCanonCrestFO_eq (names : List (Key md)) (us : List Level) (n : Nat) (cty : Expr md) :
    nestCanonCrestFO names us n cty = nestCanonCrest names us n cty := by
  unfold nestCanonCrestFO nestCanonCrest
  rw [nestPhsFO_zero, instPisWithFO_eq]
  cases instPisWith (nestPhs n) cty with
  | none => rfl
  | some t => simp only [Option.map_some, replaceAppsCanonFO_eq]

theorem nestCrestFO_eq (names : List (Key md)) (us : List Level) (ds holes : List (Expr md))
    (cty : Expr md) : nestCrestFO names us ds holes cty = nestCrest names us ds holes cty := by
  unfold nestCrestFO nestCrest
  rw [← nestCanonCrestFO_eq]
  unfold nestCanonCrestFO
  cases instPisWithFO (nestPhsFO 0 ds.length) cty with
  | none => rfl
  | some t => simp only [Option.map_some, replaceAppsKeyMapFO_eq, replaceFVarsKeyMapFO_eq]

@[simp] theorem ofCtx_trie (ctx : NestCtx md) (trie : FinalTrie md) :
    (NestCtxF.ofCtx ctx trie).trie = trie := rfl

@[simp] theorem ofCtx_names (ctx : NestCtx md) (trie : FinalTrie md) :
    (NestCtxF.ofCtx ctx trie).names = ctx.names := rfl

@[simp] theorem ofCtx_nP (ctx : NestCtx md) (trie : FinalTrie md) :
    (NestCtxF.ofCtx ctx trie).nP = ctx.nP := rfl

@[simp] theorem ofCtx_lps (ctx : NestCtx md) (trie : FinalTrie md) :
    (NestCtxF.ofCtx ctx trie).lps = ctx.lps := rfl

@[simp] theorem ofCtx_params (ctx : NestCtx md) (trie : FinalTrie md) :
    (NestCtxF.ofCtx ctx trie).params = ctx.params := rfl

@[simp] theorem ofCtx_sort (ctx : NestCtx md) (trie : FinalTrie md) :
    (NestCtxF.ofCtx ctx trie).sort = ctx.sort := rfl

theorem hiAt_ofCtx (ctx : NestCtx md) (trie : FinalTrie md) (n : Nat) :
    (NestCtxF.ofCtx ctx trie).hiAt n = ctx.hiAt n := rfl

/-! ## The holes read back -/

section img

variable {ctx : NestCtx md} {trie : FinalTrie md}

theorem substHoleFO_of (prog : List (NestHole md))
    (h : ∀ i, lookupHoleFO (NestCtxF.ofCtx ctx trie) (holeImagesFO (NestCtxF.ofCtx ctx trie) prog) i = nestHoleImg ctx prog i) :
    ∀ e : Expr md,
      substHoleFO (NestCtxF.ofCtx ctx trie) (holeImagesFO (NestCtxF.ofCtx ctx trie) prog) e = e.replaceFVars (nestHoleImg ctx prog) := by
  intro e
  induction e with
  | fvar i ty =>
    simp only [substHoleFO, Expr.replaceFVars, h]
    cases nestHoleImg ctx prog i <;> rfl
  | app a b iha ihb => simp only [substHoleFO, Expr.replaceFVars, iha, ihb]
  | lam ty body m iht ihb => simp only [substHoleFO, Expr.replaceFVars, iht, ihb]
  | forallE ty body m iht ihb => simp only [substHoleFO, Expr.replaceFVars, iht, ihb]
  | letE ty v body l iht ihv ihb =>
    simp only [substHoleFO, Expr.replaceFVars, iht, ihv, ihb]
  | proj s i e ih => simp only [substHoleFO, Expr.replaceFVars, ih]
  | bvar _ => simp only [substHoleFO, Expr.replaceFVars]
  | sort _ => simp only [substHoleFO, Expr.replaceFVars]
  | const _ _ => simp only [substHoleFO, Expr.replaceFVars]
  | lit _ => simp only [substHoleFO, Expr.replaceFVars]

theorem substHoleListFO_of (prog : List (NestHole md))
    (h : ∀ i, lookupHoleFO (NestCtxF.ofCtx ctx trie) (holeImagesFO (NestCtxF.ofCtx ctx trie) prog) i = nestHoleImg ctx prog i) :
    ∀ es : List (Expr md),
      substHoleListFO (NestCtxF.ofCtx ctx trie) (holeImagesFO (NestCtxF.ofCtx ctx trie) prog) es =
        es.map (·.replaceFVars (nestHoleImg ctx prog))
  | [] => by simp only [substHoleListFO, List.map_nil]
  | e :: es => by
    simp only [substHoleListFO, List.map_cons, substHoleFO_of prog h,
      substHoleListFO_of prog h es]

theorem lookupHoleFO_eq :
    ∀ (prog : List (NestHole md)) (i : Nat),
      lookupHoleFO (NestCtxF.ofCtx ctx trie) (holeImagesFO (NestCtxF.ofCtx ctx trie) prog) i = nestHoleImg ctx prog i
  | [], i => by
    simp only [holeImagesFO, lookupHoleFO, nestHoleImg, hiAt_ofCtx, levelParamsToLevels_eq]
    simp only [NestCtxF.ofCtx]
    by_cases h : ctx.nP ≤ i ∧ i < ctx.hiAt 0
    · have hb : (Nat.ble ctx.nP i && Nat.blt i (ctx.hiAt 0)) = true := by
        simp [Nat.ble_eq, Nat.blt_eq, h.1, h.2]
      simp only [hb, h, ↓reduceIte, and_self]
    · have hb : ¬ (Nat.ble ctx.nP i && Nat.blt i (ctx.hiAt 0)) = true := by
        intro hb'
        apply h
        simpa [Nat.ble_eq, Nat.blt_eq] using hb'
      simp only [hb, h, ↓reduceIte, Bool.false_eq_true]
  | hd :: prog, i => by
    simp only [holeImagesFO, lookupHoleFO, nestHoleImg, hiAt_ofCtx, natBeq_eq_beq,
      substHoleListFO_of prog (lookupHoleFO_eq prog), lookupHoleFO_eq prog i]
    by_cases h : i = ctx.hiAt prog.length
    · rw [ite_eq_left (beq_iff_eq.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (beq_iff_eq.mp h')), ite_eq_right h]

theorem substHoleFO_eq (prog : List (NestHole md)) (e : Expr md) :
    substHoleFO (NestCtxF.ofCtx ctx trie) (holeImagesFO (NestCtxF.ofCtx ctx trie) prog) e = e.replaceFVars (nestHoleImg ctx prog) :=
  substHoleFO_of prog (lookupHoleFO_eq prog) e

theorem substHoleListFO_eq (prog : List (NestHole md)) (es : List (Expr md)) :
    substHoleListFO (NestCtxF.ofCtx ctx trie) (holeImagesFO (NestCtxF.ofCtx ctx trie) prog) es =
      es.map (·.replaceFVars (nestHoleImg ctx prog)) :=
  substHoleListFO_of prog (lookupHoleFO_eq prog) es

theorem nestCtorNfFO_eq (prog : List (NestHole md)) (hi : Nat) (us : List Level)
    (ds : List (Expr md)) (cv : ConstantVal md) (nds : List (Expr md × BinderMeta))
    (cur : Expr md) :
    nestCtorNfFO (NestCtxF.ofCtx ctx trie) prog hi us ds cv nds cur =
      nestCtorNf ctx prog hi us ds cv nds cur := by
  unfold nestCtorNfFO nestCtorNf
  dsimp only
  rw [closeTelescopeFO_eq, substHoleListFO_eq, substHoleFO_eq]

end img

/-! ## Frames, kinds and the field-order check -/

theorem kindNotOrdinaryFO_eq (k : NestFieldKind) : kindNotOrdinaryFO k = (k != .ordinary) := by
  cases k <;> rfl

theorem fieldOrderBadFO_eq (ks : List NestFieldKind) (cty : Expr md) :
    ∀ s n, fieldOrderBadFO ks cty s n =
      (List.range' s n).any (fun i => ks.getD i .ordinary != .ordinary && structUsedLater cty 0 i)
  | _, 0 => rfl
  | s, n + 1 => by
    rw [fieldOrderBadFO, List.range'_succ, List.any_cons, kindNotOrdinaryFO_eq,
      structUsedLaterFO_eq, fieldOrderBadFO_eq ks cty (s + 1) n]

theorem groupKeysFO_eq (us : List Level) (ds : List (Expr md)) :
    ∀ grp : List (Key md × Expr md),
      groupKeysFO us ds grp = grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : NestKey md))
  | [] => rfl
  | p :: ps => by simp only [groupKeysFO, List.map_cons, groupKeysFO_eq us ds ps]

theorem frameHolesFO_eq (us : List Level) (ds : List (Expr md)) (hi : Nat) :
    ∀ (grp : List (Key md × Expr md)) (f : Nat → Key md × Expr md → NestHole md),
      (∀ i p, f i p = { key := ⟨p.1, us, ds⟩, base := hi }) →
      frameHolesFO us ds hi grp = grp.mapIdx f
  | [], _, _ => rfl
  | p :: ps, f, hf => by
    rw [frameHolesFO, List.mapIdx_cons, hf 0 p,
      frameHolesFO_eq us ds hi ps (fun i => f (i + 1)) (fun i q => hf (i + 1) q)]

theorem frameHoleVarsFO_eq (hi : Nat) :
    ∀ (i : Nat) (grp : List (Key md × Expr md)) (f : Nat → Key md × Expr md → Expr md),
      (∀ j p, f j p = .fvar (hi + (i + j)) p.2) →
      frameHoleVarsFO hi i grp = grp.mapIdx f
  | _, [], _, _ => rfl
  | i, p :: ps, f, hf => by
    rw [frameHoleVarsFO, List.mapIdx_cons, hf 0 p, Nat.add_zero,
      frameHoleVarsFO_eq hi (i + 1) ps (fun j => f (j + 1))
        (fun j q => by rw [hf (j + 1) q, Nat.add_assoc, Nat.add_comm 1 j])]
    simp only [Nat.add_zero]

theorem frameHolesFO_eq0 (us : List Level) (ds : List (Expr md)) (hi : Nat)
    (grp : List (Key md × Expr md)) :
    frameHolesFO us ds hi grp =
      grp.mapIdx (fun _ p => ({ key := ⟨p.1, us, ds⟩, base := hi } : NestHole md)) :=
  frameHolesFO_eq us ds hi grp _ (fun _ _ => rfl)

theorem frameHoleVarsFO_eq0 (hi : Nat) (grp : List (Key md × Expr md)) :
    frameHoleVarsFO hi 0 grp = grp.mapIdx (fun i p => (Expr.fvar (hi + i) p.2 : Expr md)) :=
  frameHoleVarsFO_eq hi 0 grp _ (fun j p => by rw [Nat.zero_add])

theorem nestAcceptGroupFO_eq (us : List Level) (ds : List (Expr md)) :
    ∀ (grp : List (Key md × Expr md)) (keys : Array (NestKey md)),
      nestAcceptGroupFO us ds grp keys = nestAcceptGroup us ds grp keys
  | [], _ => rfl
  | p :: ps, keys => by
    rcases p with ⟨c, ty⟩
    simp only [nestAcceptGroupFO, nestAcceptGroup, nestKeyArrContainsFO_eq,
      nestAcceptGroupFO_eq us ds ps]

theorem nestWalkStackFO_eq (ctx : NestCtx md) (trie : FinalTrie md) (prog : List (NestHole md))
    (ds : List (Expr md)) :
    nestWalkStackFO (NestCtxF.ofCtx ctx trie) prog ds = nestWalkStack ctx prog ds := by
  unfold nestWalkStackFO nestWalkStack
  rw [fvarAllLeFO_eq, hiAt_ofCtx]

/-! ## The fuel of a walk -/

/-- The depth memo's invariant: every recorded depth is the term's. -/
def DepthMemoInv (memo : Std.HashMap (Expr md) Nat) : Prop :=
  ∀ (k : Expr md) (r : Nat), memo[k]? = some r → r = depthFO k

theorem DepthMemoInv.insert {memo : Std.HashMap (Expr md) Nat} (hm : DepthMemoInv memo)
    {e : Expr md} {r : Nat} (heq : r = depthFO e) : DepthMemoInv (memo.insert e r) := by
  intro e' r' hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq
    cases hk
    rw [← eq_of_beq hbeq]
    exact heq
  · exact hm e' r' hk

theorem depthGo_spec :
    ∀ (e : Expr md) (memo : Std.HashMap (Expr md) Nat), DepthMemoInv memo →
      (e.depthGo memo).1 = depthFO e ∧ DepthMemoInv (e.depthGo memo).2 := by
  intro e
  induction e with
  | bvar i => intro memo hm; exact ⟨rfl, hm⟩
  | fvar i ty _ => intro memo hm; exact ⟨rfl, hm⟩
  | sort u => intro memo hm; exact ⟨rfl, hm⟩
  | const n us => intro memo hm; exact ⟨rfl, hm⟩
  | lit l => intro memo hm; exact ⟨rfl, hm⟩
  | app a b iha ihb =>
    intro memo hm
    rw [Expr.depthGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := iha memo hm
      obtain ⟨h3, h4⟩ := ihb _ h2
      refine ⟨by simp [depthFO, h1, h3], ?_⟩
      exact h4.insert (by simp [depthFO, h1, h3])
  | lam ty body bi iht ihb =>
    intro memo hm
    rw [Expr.depthGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := iht memo hm
      obtain ⟨h3, h4⟩ := ihb _ h2
      refine ⟨by simp [depthFO, h1, h3], ?_⟩
      exact h4.insert (by simp [depthFO, h1, h3])
  | forallE ty body bi iht ihb =>
    intro memo hm
    rw [Expr.depthGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := iht memo hm
      obtain ⟨h3, h4⟩ := ihb _ h2
      refine ⟨by simp [depthFO, h1, h3], ?_⟩
      exact h4.insert (by simp [depthFO, h1, h3])
  | letE ty val body _ iht ihv ihb =>
    intro memo hm
    rw [Expr.depthGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := iht memo hm
      obtain ⟨h3, h4⟩ := ihv _ h2
      obtain ⟨h5, h6⟩ := ihb _ h4
      refine ⟨by simp [depthFO, h1, h3, h5], ?_⟩
      exact h6.insert (by simp [depthFO, h1, h3, h5])
  | proj s i sub ih =>
    intro memo hm
    rw [Expr.depthGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := ih memo hm
      refine ⟨by simp [depthFO, h1], ?_⟩
      exact h2.insert (by simp [depthFO, h1])

theorem depthFO_eq (e : Expr md) : depthFO e = e.depth :=
  (depthGo_spec e {} (fun k r h => by simp at h)).1.symm

theorem whnfWalkFuel_eq (e : Expr md) : depthFO e + fuelSlack = whnfWalkFuel e := by
  rw [depthFO_eq]; rfl

/-! ## Level parameters, uniform occurrences, holes and seeds -/

theorem levelsAllDefinedFO_eq (lps : List LevelParam) :
    ∀ us : List Level, levelsAllDefinedFO lps us = us.all (Level.allParamsDefined lps)
  | [] => rfl
  | u :: us => by simp only [levelsAllDefinedFO, List.all_cons, levelsAllDefinedFO_eq lps us]

theorem exprAllLpsDefinedFO_eq (lps : List LevelParam) :
    ∀ e : Expr md, exprAllLpsDefinedFO lps e = e.allLevelParamsDefined lps := by
  intro e
  induction e with
  | fvar _ t ih => simp only [exprAllLpsDefinedFO, Expr.allLevelParamsDefined, ih]
  | const _ us => simp only [exprAllLpsDefinedFO, Expr.allLevelParamsDefined, levelsAllDefinedFO_eq]
  | app f a ihf iha => simp only [exprAllLpsDefinedFO, Expr.allLevelParamsDefined, ihf, iha]
  | lam t b m iht ihb => simp only [exprAllLpsDefinedFO, Expr.allLevelParamsDefined, iht, ihb]
  | forallE t b m iht ihb => simp only [exprAllLpsDefinedFO, Expr.allLevelParamsDefined, iht, ihb]
  | letE t v b _ iht ihv ihb =>
    simp only [exprAllLpsDefinedFO, Expr.allLevelParamsDefined, iht, ihv, ihb]
  | proj _ _ e ih => simp only [exprAllLpsDefinedFO, Expr.allLevelParamsDefined, ih]
  | bvar _ | sort _ | lit _ => rfl

section ctx2

variable {ctx : NestCtx md} {trie : FinalTrie md}

theorem nestRootCanonFO_eq (cv : ConstantVal md) :
    nestRootCanonFO (NestCtxF.ofCtx ctx trie) cv = nestRootCanon ctx cv := by
  unfold nestRootCanonFO nestRootCanon
  simp only [NestCtxF.ofCtx, levelParamsToLevels_eq, exprInstLevelParamsFO_eq, nestCanonCrestFO_eq]

theorem nestUniformOkFO_eq (cv : ConstantVal md) :
    nestUniformOkFO (NestCtxF.ofCtx ctx trie) cv = nestUniformOk ctx cv := by
  unfold nestUniformOkFO nestUniformOk
  rw [nestRootCanonFO_eq]
  rfl

theorem nestUniformBadCtorsFO_eq :
    ∀ cs : List ((ConstantVal md) × Nat),
      nestUniformBadCtorsFO (NestCtxF.ofCtx ctx trie) cs =
        (cs.find? (fun c => !nestUniformOk ctx c.1)).isSome
  | [] => rfl
  | c :: cs => by
    rw [nestUniformBadCtorsFO, List.find?_cons, nestUniformOkFO_eq, nestUniformBadCtorsFO_eq cs]
    cases nestUniformOk ctx c.1 <;> rfl

theorem nestUniformBadFO_eq :
    ∀ css : List (List ((ConstantVal md) × Nat)),
      nestUniformBadFO (NestCtxF.ofCtx ctx trie) css =
        (css.findSome? (·.find? (!nestUniformOk ctx ·.1))).isSome
  | [] => rfl
  | cs :: css => by
    rw [nestUniformBadFO, List.findSome?_cons, nestUniformBadCtorsFO_eq, nestUniformBadFO_eq css]
    cases cs.find? (fun c => !nestUniformOk ctx c.1) <;> rfl

theorem nestUniform_silent (ctorss : List (List ((ConstantVal md) × Nat))) :
    nestUniform (m := SilentM md) ctx ctorss =
      if nestUniformBadFO (NestCtxF.ofCtx ctx trie) ctorss then .error () else .ok () := by
  unfold nestUniform
  rw [nestUniformBadFO_eq]
  cases ctorss.findSome? (·.find? (!nestUniformOk ctx ·.1)) <;> rfl

variable (hf : ∀ k, indexedFind? trie 0 k = ctx.find? k)
include hf

theorem nestHolesFO_eq (g : Nat → Option (Expr md))
    (hg : ∀ mm, g mm = match ctx.find? (ctx.names.getD mm default) with
      | some (.indInfo cv _) => (instPisWith ctx.params cv.type).map (.fvar (ctx.nP + mm) ·)
      | _ => none) :
    ∀ s n, nestHolesFO (NestCtxF.ofCtx ctx trie) s n = (List.range' s n).mapM g
  | _, 0 => rfl
  | s, n + 1 => by
    rw [nestHolesFO, List.range'_succ, List.mapM_cons, hg s]
    simp only [NestCtxF.ofCtx, hf]
    rcases ctx.find? (ctx.names.getD s default) with _ | ci
    · rfl
    · cases ci with
      | indInfo cv _ =>
        simp only [instPisWithFO_eq]
        rcases instPisWith ctx.params cv.type with _ | t
        · rfl
        · simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
          rw [← nestHolesFO_eq g hg (s + 1) n]
          simp only [NestCtxF.ofCtx]
          cases nestHolesFO ⟨ctx.names, ctx.lps, ctx.nP, ctx.nIdxs, ctx.params, ctx.sort, trie⟩
            (s + 1) n <;> rfl
      | _ => rfl

end ctx2

theorem memberNIdxsFO_eq : ∀ ms : List (MemberShape md), memberNIdxsFO ms = ms.map (·.nIdx)
  | [] => rfl
  | m :: ms => by simp only [memberNIdxsFO, List.map_cons, memberNIdxsFO_eq ms]

theorem outsKindsFO_eq :
    ∀ outs : List (List (List NestFieldKind × Expr md)),
      outsKindsFO outs = outs.map (·.map (·.1))
  | [] => rfl
  | o :: os => by simp only [outsKindsFO, List.map_cons, listMapFst_eq, outsKindsFO_eq os]

theorem outsNfsFO_eq :
    ∀ outs : List (List (List NestFieldKind × Expr md)),
      outsNfsFO outs = outs.map (·.map (·.2))
  | [] => rfl
  | o :: os => by simp only [outsNfsFO, List.map_cons, listMapSnd_eq, outsNfsFO_eq os]

theorem seedFuelFO_eq :
    ∀ (ds : List (Expr md)) (a : Nat),
      seedFuelFO ds a = ds.foldl (fun a d => max a (whnfWalkFuel d)) a
  | [], _ => rfl
  | d :: ds, a => by rw [seedFuelFO, List.foldl_cons, whnfWalkFuel_eq, seedFuelFO_eq ds]

theorem seedDsFO_eq (ctx : NestCtx md) (trie : FinalTrie md) (holes : List (Expr md)) :
    ∀ ds : List (Expr md),
      seedDsFO (NestCtxF.ofCtx ctx trie) holes ds =
        ds.map fun x =>
          (x.replaceApps (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).replaceFVars
            (nestKeyMap ctx.params holes)
  | [] => rfl
  | x :: xs => by
    rw [seedDsFO, List.map_cons, seedDsFO_eq ctx trie holes xs]
    simp only [NestCtxF.ofCtx, replaceAppsKeyMapFO_eq, levelParamsToLevels_eq,
      replaceAppsCanonFO_eq, replaceFVarsKeyMapFO_eq]

theorem classSeedsFO_eq (ctx : NestCtx md) (trie : FinalTrie md) (holes : List (Expr md)) :
    ∀ Ms : List (TargetMajor md),
      classSeedsFO (NestCtxF.ofCtx ctx trie) holes Ms = classSeeds ctx holes Ms
  | [] => rfl
  | M :: Ms => by
    unfold classSeeds
    rw [classSeedsFO, List.filterMap_cons]
    cases M.member with
    | none =>
      simp only [Option.isNone_none, ↓reduceIte, seedDsFO_eq, nestSeedOf]
      rw [classSeedsFO_eq ctx trie holes Ms]
      rfl
    | some _ =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      exact classSeedsFO_eq ctx trie holes Ms

/-! ## The container, its type former and its group -/

section look

variable {ctx : NestCtx md} {trie : FinalTrie md}
  (hf : ∀ k, indexedFind? trie 0 k = ctx.find? k)
include hf

theorem nestCtorEntriesIdx_ctx (C : Key md) :
    ∀ ns : List (Key md),
      nestCtorEntriesIdx trie C ns = ns.filterMap fun n => (ctx.find? n).bind (nestCtorEntry C)
  | [] => rfl
  | n :: ns => by
    rw [nestCtorEntriesIdx, List.filterMap_cons, hf]
    cases ctx.find? n with
    | none => exact nestCtorEntriesIdx_ctx C ns
    | some ci =>
      simp only [Option.bind_some, nestCtorEntryFO_eq]
      cases nestCtorEntry C ci with
      | none => exact nestCtorEntriesIdx_ctx C ns
      | some e => simp only [nestCtorEntriesIdx_ctx C ns]

theorem nestContainerIdx_ctx (C : Key md) : nestContainerIdx trie C = nestContainer ctx C := by
  unfold nestContainerIdx nestContainer
  simp only [hf, nestCtorEntriesIdx_ctx hf]
  rcases ctx.find? C with _ | ci
  · rfl
  · cases ci with
    | indInfo _ caps =>
      dsimp only
      cases caps.ctors.filterMap (fun n => (ctx.find? n).bind (nestCtorEntry C)) with
      | nil => rfl
      | cons c cs => simp only [ctorEntriesFieldsFO_eq]
    | _ => rfl

theorem nestInstTypeFO_eq (hi : Nat) (key : NestKey md) :
    nestInstTypeFO (NestCtxF.ofCtx ctx trie) hi key = nestInstType (m := SilentM md) ctx hi key := by
  unfold nestInstTypeFO nestInstType
  simp only [NestCtxF.ofCtx, hf]
  rcases ctx.find? key.cname with _ | ci
  · rfl
  cases ci with
  | indInfo cvC _ =>
    simp only [unwrapOr_bind_silent, natBeq_eq_beq]
    by_cases hl : key.lvls.length = cvC.levelParams.length
    · simp only [hl, BEq.rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        stripPisFO_eq, instPisWithFO_eq, exprInstLevelParamsFO_eq,
        bindersAnyNestOccFO_eq]
      cases Expr.stripPis key.ds.length cvC.type with
      | none => rfl
      | some _ =>
        simp only [Option.isSome_some, ↓reduceIte]
        cases instPisWith key.ds (Expr.instantiateLevelParams cvC.levelParams key.lvls cvC.type) with
        | none => rfl
        | some ty =>
          dsimp only
          cases ty.piBinders.2 with
          | sort s =>
            dsimp only
            cases (ty.piBinders.fst.any fun b => Expr.nestOcc ctx.names ctx.nP hi b.fst) with
            | true => rfl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases s.isEquiv ctx.sort with
              | none => rfl
              | some b => cases b <;> rfl
          | _ => rfl
    · have hb : (key.lvls.length == cvC.levelParams.length) = false := by simp [hl]
      simp only [hb, hl, Bool.not_false, ↓reduceIte]
      rfl
  | _ => rfl

end look

section look2

variable {ctx : NestCtx md} {trie : FinalTrie md}
  (hf : ∀ k, indexedFind? trie 0 k = ctx.find? k)
include hf

theorem nestGroupCtorsFO_eq (nPc : Nat) :
    ∀ cs : List (Key md),
      nestGroupCtorsFO (NestCtxF.ofCtx ctx trie) nPc cs = nestGroupCtors (m := SilentM md) ctx nPc cs
  | [] => rfl
  | c :: cs => by
    unfold nestGroupCtorsFO nestGroupCtors
    simp only [ofCtx_trie, nestContainerIdx_ctx hf, nestCtorsResolvedIdx_eq hf,
      unwrapOr_bind_silent]
    rcases nestContainer ctx c with _ | ⟨nPc', ctors⟩
    · rfl
    dsimp only
    cases nestCtorsResolved ctx.find? c with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [← nestGroupCtorsFO_eq nPc cs]
      cases ctors with
      | nil =>
        simp only [List.isEmpty_nil, Bool.or_true, ↓reduceIte, silentM_bind_eq]
        cases nestGroupCtorsFO (NestCtxF.ofCtx ctx trie) nPc cs with
        | error u => cases u; rfl
        | ok _ => rfl
      | cons c' cs' =>
        simp only [natBeq_eq_beq, List.isEmpty_cons, Bool.or_false]
        cases (nPc' == nPc) with
        | false => rfl
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_bind_eq]
          cases nestGroupCtorsFO (NestCtxF.ofCtx ctx trie) nPc cs with
          | error u => cases u; rfl
          | ok _ => rfl

theorem nestGrowGroupFO_eq (hi : Nat) (us : List Level) (ds : List (Expr md)) :
    ∀ (cs : List (Key md)) (grp : List ((Key md) × (Expr md))),
      nestGrowGroupFO (NestCtxF.ofCtx ctx trie) hi us ds cs grp =
        nestGrowGroup (m := SilentM md) ctx hi us ds cs grp
  | [], _ => rfl
  | c :: cs, grp => by
    unfold nestGrowGroupFO nestGrowGroup
    rw [nestInstTypeFO_eq hf, silentM_bind_eq]
    cases nestInstType (m := SilentM md) ctx hi ⟨c, us, ds⟩ with
    | error u => cases u; rfl
    | ok r =>
      rcases r with ⟨_, cty⟩
      exact nestGrowGroupFO_eq hi us ds cs (grp ++ [(c, cty)])

end look2

/-! ## The walk -/

/-- `nestPos`'s last arm: a reduct that mentions the block and is no `Π`. -/
def nestPosHeadM (ops : CheckerOps md (SilentM md)) (env : Env md) (ctx : NestCtx md)
    (fuel : Nat) (prog : List (NestHole md)) (kb : Nat) (w : Expr md) (st : NestState md) :
    SilentM md (NestFieldKind × Expr md × NestState md) := do
  let hi := ctx.hiAt prog.length
  let args := w.getAppArgs
  match w.getAppFn with
  | .fvar i _ =>
    match nestHoleAt ctx prog i with
    | some h =>
      if args.all (fun x => !x.nestOcc ctx.names ctx.nP hi) &&
          args.length + h.key.ds.length == nestArity ctx h.key.cname then
        return (if i < ctx.hiAt 0 then
            (if kb == 0 then .recursive (i - ctx.nP) else .reflexive (i - ctx.nP))
          else .inProgress, w, st)
      else throw nestNonValid
    | none => throw nestNonValid
  | .const n us =>
    if ctx.names.contains n then throw nestNonValid
    let (k, st) ← nestCont ctx ops env (nestPos ops env ctx fuel) prog kb n us args st
    pure (k, w, st)
  | _ => throw nestNonValid

section walk

variable (natOps : Bool) {env : Env md} {ctx : NestCtx md}

theorem nestFieldsFO_eq (fuel : Nat)
    (hP : ∀ prog dep kb e st,
      nestPosFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps fuel prog dep kb e st =
        nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel prog dep kb e st)
    (prog : List (NestHole md)) (base : Nat) (err : CheckError md) :
    ∀ nF j cur st,
      nestFieldsFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps fuel prog base nF j cur st =
        nestFields (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel) prog base
          err nF j cur st
  | 0, _, _, _ => by rw [nestFieldsFO.eq_def]; rfl
  | nF + 1, j, cur, st => by
    rw [nestFieldsFO.eq_def]
    dsimp only
    cases cur with
    | forallE a b bm =>
      simp only [nestFields, hP, silentM_bind_eq, instantiate1FO_eq]
      cases nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel prog (base + j) 0 a st with
      | error u => cases u; rfl
      | ok r =>
        rcases r with ⟨k, nd, st'⟩
        dsimp only
        rw [nestFieldsFO_eq fuel hP prog base err nF (j + 1)]
        cases nestFields (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel) prog
            base err nF (j + 1) (b.instantiate1 (.fvar (base + j) a)) st' with
        | error u => cases u; rfl
        | ok _ => rfl
    | _ => rfl

variable (hf : ∀ k, indexedFind? (mkTrieOfEnv env) 0 k = ctx.find? k)
include hf

omit hf in
theorem nestCtors_gen (prog : List (NestHole md)) (hi : Nat) (us : List Level)
    (ds : List (Expr md)) (names : List (Key md)) (holes : List (Expr md))
    (rec : Expr md → List (NestHole md) → Nat → Nat → Expr md → NestState md →
      SilentM md (NestFieldKind × Expr md × NestState md))
    (FLD : Expr md → Nat → NestState md →
      SilentM md (List NestFieldKind × List (Expr md × BinderMeta) × Expr md × NestState md))
    (hFLD : ∀ crest nF st (err : CheckError md),
      FLD crest nF st = nestFields (rec crest) prog hi err nF 0 crest st)
    (LOOP : List ((ConstantVal md) × Nat) → NestState md →
      SilentM md (List (List NestFieldKind × Expr md) × NestState md))
    (hnil : ∀ st, LOOP [] st = .ok ([], st))
    (hcons : ∀ cv nF cs st, LOOP ((cv, nF) :: cs) st =
      match nestCtorPreFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps hi us ds names holes cv with
      | .error _ => .error ()
      | .ok crest =>
        match FLD crest nF st with
        | .error _ => .error ()
        | .ok (ks, nds, cur, st) =>
          match nestCtorPostFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) prog hi us ds cv nF ks nds
              cur st with
          | .error _ => .error ()
          | .ok (o, st) =>
            match LOOP cs st with
            | .error _ => .error ()
            | .ok (os, st) => .ok (o :: os, st)) :
    ∀ cs st, LOOP cs st =
      nestCtors ctx (fastOpsSilentNat natOps fastCheckFuel false) env rec prog hi us ds names
        holes cs st
  | [], st => by rw [hnil]; rfl
  | (cv, nF) :: cs, st => by
    rw [hcons]
    unfold nestCtorPreFO nestCtorPostFO
    simp only [nestCtors]
    cases LevelParam.nodup cv.levelParams with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        nestCrestFO_eq, exprInstLevelParamsFO_eq, unwrapOr_bind_silent, ofCtx_trie]
      cases nestCrest names us ds holes (Expr.instantiateLevelParams cv.levelParams us cv.type) with
      | none => rfl
      | some crest =>
        dsimp only
        rw [fo_inferType, silentM_bind_eq]
        cases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) hi crest with
        | error u => cases u; rfl
        | ok ty =>
          dsimp only
          rw [fo_ensureSort, silentM_bind_eq]
          cases ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) hi ty with
          | error u => cases u; rfl
          | ok _ =>
            dsimp only
            rw [← hFLD crest nF st, silentM_bind_eq]
            cases FLD crest nF st with
            | error u => cases u; rfl
            | ok r =>
              rcases r with ⟨ks, nds, cur, st'⟩
              dsimp only
              rw [closeTelescopeFO_eq, fieldOrderBadFO_eq, ← List.range_eq_range']
              cases ((List.range nF).any fun i =>
                  ks.getD i NestFieldKind.ordinary != NestFieldKind.ordinary &&
                    structUsedLater (closeTelescope nds hi cur) 0 i) with
              | true => rfl
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, ofCtx_names, ofCtx_nP,
                  Expr.getAppArgsFast_eq, allNotNestOccFO_eq]
                cases (nestResHead cur && cur.getAppArgs.all fun x => !Expr.nestOcc ctx.names ctx.nP hi x) with
                | false => rfl
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    nestCtorNfFO_eq, silentM_bind_eq]
                  rw [nestCtors_gen prog hi us ds names holes rec FLD hFLD LOOP hnil hcons cs]
                  cases nestCtors ctx (fastOpsSilentNat natOps fastCheckFuel false) env rec prog hi us
                      ds names holes cs
                      { keys := st'.keys, active := st'.active,
                        ctorNfs := st'.ctorNfs.push (nestCtorNf ctx prog hi us ds cv nds cur) } with
                  | error u => cases u; rfl
                  | ok _ => rfl

omit hf in
theorem nestCtorsFO_eq (fuel : Nat)
    (hP : ∀ prog dep kb e st,
      nestPosFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps fuel prog dep kb e st =
        nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel prog dep kb e st)
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md))
    (names : List (Key md)) (holes : List (Expr md)) :
    ∀ cs st,
      nestCtorsFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps fuel prog hi us ds names holes cs st =
        nestCtors ctx (fastOpsSilentNat natOps fastCheckFuel false) env
          (fun _ => nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel) prog hi us ds
          names holes cs st :=
  nestCtors_gen natOps prog hi us ds names holes
    (fun _ => nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel)
    (fun crest nF st =>
      nestFieldsFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps fuel prog hi nF 0 crest st)
    (fun crest nF st err => nestFieldsFO_eq natOps fuel hP prog hi err nF 0 crest st)
    (nestCtorsFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps fuel prog hi us ds names holes)
    (fun st => by rw [nestCtorsFO.eq_def])
    (fun cv nF cs st => by rw [nestCtorsFO.eq_def]; rfl)

theorem nestFrameFO_eq (fuel : Nat)
    (hP : ∀ prog dep kb e st,
      nestPosFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps fuel prog dep kb e st =
        nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel prog dep kb e st)
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md)) (nPc : Nat)
    (grp : List ((Key md) × (Expr md))) (st : NestState md) :
    nestFrameFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps fuel prog hi us ds nPc grp st =
      nestFrame ctx (fastOpsSilentNat natOps fastCheckFuel false) env
        (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel) prog hi us ds nPc grp st := by
  rw [nestFrameFO.eq_def]
  unfold nestFrame
  simp only [ofCtx_trie]
  rw [fo_inferType, silentM_bind_eq]
  cases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) hi
      (Expr.mkAppN (.const (grp.headD default).1 us) ds) with
  | error u => cases u; rfl
  | ok _ =>
    dsimp only
    rw [listMapFst_eq, nestGroupCtorsFO_eq hf, silentM_bind_eq]
    cases nestGroupCtors (m := SilentM md) ctx nPc (grp.map (·.1)) with
    | error u => cases u; rfl
    | ok ctors =>
      dsimp only
      rw [nestCtorsFO_eq natOps fuel hP, frameHolesFO_eq0, frameHoleVarsFO_eq0, silentM_bind_eq]
      cases nestCtors ctx (fastOpsSilentNat natOps fastCheckFuel false) env
          (fun _ => nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel)
          ((List.mapIdx (fun _ p => ({ key := ⟨p.1, us, ds⟩, base := hi } : NestHole md)) grp).reverse
            ++ prog)
          (hi + grp.length) us ds (grp.map (·.1)) (grp.mapIdx (fun i p => (Expr.fvar (hi + i) p.2 : Expr md)))
          ctors st with
      | error u => cases u; rfl
      | ok _ => rfl

theorem nestContNewFO_eq (fuel : Nat)
    (hP : ∀ prog dep kb e st,
      nestPosFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps fuel prog dep kb e st =
        nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel prog dep kb e st)
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (cty : Expr md) (st : NestState md) :
    nestContNewFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps fuel prog kb n us ds nPc cty st =
      nestContNew ctx (fastOpsSilentNat natOps fastCheckFuel false) env
        (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel) prog kb n us ds nPc cty st := by
  rw [nestContNewFO.eq_def]
  unfold nestContNew
  simp only [nestWalkStackFO_eq, hiAt_ofCtx, nestFrameMatesFO_eq hf, nestGrowGroupFO_eq hf,
    silentM_bind_eq]
  cases nestGrowGroup (m := SilentM md) ctx (ctx.hiAt (nestWalkStack ctx prog ds).length) us ds
      (nestFrameMates ctx n) [(n, cty)] with
  | error u => cases u; rfl
  | ok grp =>
    dsimp only
    rw [groupKeysFO_eq, nestFrameFO_eq natOps hf fuel hP]
    cases nestFrame ctx (fastOpsSilentNat natOps fastCheckFuel false) env
        (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel) (nestWalkStack ctx prog ds)
        (ctx.hiAt (nestWalkStack ctx prog ds).length) us ds nPc grp
        { st with active := grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : NestKey md))
          ++ st.active } with
    | error u => cases u; rfl
    | ok st' =>
      simp only [natBeq_eq_beq, fvarAllLeFO_eq, nestAcceptGroupFO_eq]
      rfl

theorem nestContKeyFO_eq (fuel : Nat)
    (hP : ∀ prog dep kb e st,
      nestPosFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps fuel prog dep kb e st =
        nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel prog dep kb e st)
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (cty : Expr md) (st : NestState md) :
    nestContKeyFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps fuel prog kb n us ds nPc cty st =
      nestContKey ctx (fastOpsSilentNat natOps fastCheckFuel false) env
        (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel) prog kb n us ds nPc cty st := by
  rw [nestContKeyFO.eq_def]
  unfold nestContKey
  simp only [nestKeyListContainsFO_eq, Array.contains_toList, fvarAllLeFO_eq, hiAt_ofCtx,
    natBeq_eq_beq, nestContNewFO_eq natOps hf fuel hP, bne]
  cases st.active.contains ⟨n, us, ds⟩ with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases ((ds.all fun x => decide (x.fvarB ≤ ctx.hiAt 0)) && st.keys.contains ⟨n, us, ds⟩) with
    | true => rfl
    | false => rfl

theorem nestContFO_eq (fuel : Nat)
    (hP : ∀ prog dep kb e st,
      nestPosFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps fuel prog dep kb e st =
        nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel prog dep kb e st)
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (args : List (Expr md))
    (st : NestState md) :
    nestContFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps fuel prog kb n us args st =
      nestCont ctx (fastOpsSilentNat natOps fastCheckFuel false) env
        (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel) prog kb n us args st := by
  rw [nestContFO.eq_def]
  unfold nestCont
  simp only [ofCtx_trie, nestContainerIdx_ctx hf, nestCtorsResolvedIdx_eq hf, unwrapOr_bind_silent]
  rcases nestContainer ctx n with _ | ⟨nPc, ctors⟩
  · rfl
  dsimp only
  cases nestCtorsResolved ctx.find? n with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ofCtx_names,
      ofCtx_nP, hiAt_ofCtx, allNotNestOccFO_eq, paramsClosedFO_eq, keyEqFO_eq]
    have hblt : args.length.blt nPc = decide (args.length < nPc) :=
      Bool.eq_iff_iff.mpr (by simp [Nat.blt_eq])
    rw [hblt]
    cases (decide (args.length < nPc) ||
        !(List.drop nPc args).all fun x => !Expr.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) x) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases (n == quotName) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases ((List.take nPc args).all fun x => x.bvarB == 0 && decide (x.fvarB ≤ ctx.hiAt prog.length)) with
        | false => rfl
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            nestInstTypeFO_eq hf, silentM_bind_eq]
          cases nestInstType (m := SilentM md) ctx (ctx.hiAt prog.length)
              { cname := n, lvls := us, ds := List.take nPc args } with
          | error u => cases u; rfl
          | ok ni =>
            dsimp only
            rw [natBeq_eq_beq, nestContKeyFO_eq natOps hf fuel hP]
            cases (args.length == nPc + ni.fst) with
            | false => rfl
            | true => rfl

theorem nestPosHeadFO_eq (fuel : Nat)
    (hP : ∀ prog dep kb e st,
      nestPosFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps fuel prog dep kb e st =
        nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel prog dep kb e st)
    (prog : List (NestHole md)) (kb : Nat) (w : Expr md) (st : NestState md) :
    nestPosHeadFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps fuel prog kb w st =
      nestPosHeadM (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel prog kb w st := by
  rw [nestPosHeadFO.eq_def]
  unfold nestPosHeadM
  simp only [Expr.getAppArgsFast_eq]
  cases w.getAppFn with
  | fvar i _ =>
    dsimp only
    rw [nestHoleAtFO_eq]
    cases nestHoleAt ctx prog i with
    | none => rfl
    | some h =>
      simp only [allNotNestOccFO_eq, nestArityFO_eq hf, natBeq_eq_beq, hiAt_ofCtx, ofCtx_names,
        ofCtx_nP]
      cases ((w.getAppArgs.all fun x => !Expr.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) x) &&
          w.getAppArgs.length + h.key.ds.length == nestArity ctx h.key.cname) with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        by_cases hi : i < ctx.hiAt 0
        · rw [ite_eq_left (Nat.blt_eq.mpr hi), ite_eq_left hi]
          rfl
        · rw [ite_eq_right (fun h' => hi (Nat.blt_eq.mp h')), ite_eq_right hi]
          rfl
  | const n us =>
    dsimp only
    rw [ofCtx_names, keyListContainsFO_eq]
    cases ctx.names.contains n with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, nestContFO_eq natOps hf fuel hP,
        silentM_bind_eq]
      cases nestCont ctx (fastOpsSilentNat natOps fastCheckFuel false) env
          (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel) prog kb n us
          w.getAppArgs st with
      | error u => cases u; rfl
      | ok _ => rfl
  | _ => rfl

theorem nestPosFO_eq :
    ∀ (fuel : Nat) (prog : List (NestHole md)) (dep kb : Nat) (e : Expr md) (st : NestState md),
      nestPosFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps fuel prog dep kb e st =
        nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel prog dep kb e st
  | 0, _, _, _, _, _ => by rw [nestPosFO.eq_def]; rfl
  | fuel + 1, prog, dep, kb, e, st => by
    rw [nestPosFO.eq_def]
    simp only [nestPos]
    rw [ofCtx_trie, fo_whnf, silentM_bind_eq]
    cases whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) dep e with
    | error u => cases u; rfl
    | ok w =>
      simp only [ofCtx_names, ofCtx_nP, hiAt_ofCtx]
      by_cases hw : (!Expr.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) w) = true
      · simp only [hw, ↓reduceIte]
        rfl
      · simp only [hw, ↓reduceIte, Bool.false_eq_true]
        have hP := nestPosFO_eq fuel
        cases w with
        | forallE a b bm =>
          dsimp only
          by_cases ha : Expr.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) a = true
          · simp only [ha, ↓reduceIte]
            rfl
          · simp only [ha, Bool.false_eq_true, ↓reduceIte, hP, instantiate1FO_eq,
              abstract1FO_eq, silentM_bind_eq]
            cases nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx fuel prog (dep + 1)
                (kb + 1) (b.instantiate1 (.fvar dep a)) st with
            | error u => cases u; rfl
            | ok _ => rfl
        | bvar _ => exact nestPosHeadFO_eq natOps hf fuel hP prog kb _ st
        | fvar _ _ => exact nestPosHeadFO_eq natOps hf fuel hP prog kb _ st
        | sort _ => exact nestPosHeadFO_eq natOps hf fuel hP prog kb _ st
        | const _ _ => exact nestPosHeadFO_eq natOps hf fuel hP prog kb _ st
        | app _ _ => exact nestPosHeadFO_eq natOps hf fuel hP prog kb _ st
        | lam _ _ _ => exact nestPosHeadFO_eq natOps hf fuel hP prog kb _ st
        | letE _ _ _ _ => exact nestPosHeadFO_eq natOps hf fuel hP prog kb _ st
        | lit _ => exact nestPosHeadFO_eq natOps hf fuel hP prog kb _ st
        | proj _ _ _ => exact nestPosHeadFO_eq natOps hf fuel hP prog kb _ st

/-! ## The root frame, the fields' universes and the seeds -/

theorem nestCtorsRootFO_eq (hi : Nat) (us : List Level) (ds : List (Expr md))
    (names : List (Key md)) (holes : List (Expr md)) :
    ∀ cs st,
      nestCtorsRootFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps hi us ds names holes cs st =
        nestCtors ctx (fastOpsSilentNat natOps fastCheckFuel false) env
          (fun crest => nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx
            (whnfWalkFuel crest)) [] hi us ds names holes cs st :=
  nestCtors_gen natOps [] hi us ds names holes
    (fun crest => nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx (whnfWalkFuel crest))
    (fun crest nF st =>
      nestFieldsFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps (depthFO crest + fuelSlack) [] hi nF
        0 crest st)
    (fun crest nF st err => by
      rw [nestFieldsFO_eq natOps (depthFO crest + fuelSlack) (nestPosFO_eq natOps hf _) [] hi err,
        whnfWalkFuel_eq])
    (nestCtorsRootFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps hi us ds names holes)
    (fun _ => rfl) (fun _ _ _ _ => rfl)

theorem nestRootFO_eq (holes : List (Expr md)) :
    ∀ css st,
      nestRootFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps holes css st =
        nestRoot (fastOpsSilentNat natOps fastCheckFuel false) env ctx holes css st
  | [], _ => rfl
  | cs :: css, st => by
    rw [nestRootFO, nestRoot]
    simp only [hiAt_ofCtx, ofCtx_lps, ofCtx_params, ofCtx_names, levelParamsToLevels_eq,
      nestCtorsRootFO_eq natOps hf, silentM_bind_eq]
    cases nestCtors ctx (fastOpsSilentNat natOps fastCheckFuel false) env
        (fun crest => nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx (whnfWalkFuel crest))
        [] (ctx.hiAt 0) (ctx.lps.map Level.param) ctx.params ctx.names holes cs st with
    | error u => cases u; rfl
    | ok r =>
      rcases r with ⟨o, st'⟩
      dsimp only
      rw [nestRootFO_eq holes css st']
      cases nestRoot (fastOpsSilentNat natOps fastCheckFuel false) env ctx holes css st' with
      | error u => cases u; rfl
      | ok _ => rfl

omit hf in
theorem checkAbsCtorSortsFO_eq :
    ∀ (cs : List ((ConstantVal md) × Nat)) (os : List (List NestFieldKind × Expr md)),
      checkAbsCtorSortsFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps cs os =
        checkAbsCtorSorts (fastOpsSilentNat natOps fastCheckFuel false) env ctx cs os
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, o :: os => by
    rw [checkAbsCtorSortsFO, checkAbsCtorSorts]
    simp only [ofCtx_lps, exprAllLpsDefinedFO_eq]
    cases o.2.allLevelParamsDefined ctx.lps with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hiAt_ofCtx,
        openPisAtFvarsFO_eq, unwrapOr_bind_silent]
      cases openPisAtFvars c.2 o.2 (ctx.hiAt 0) with
      | none => rfl
      | some xq =>
        dsimp only
        rw [ofCtx_trie, ofCtx_sort, levelIsEquivZeroFO_eq, checkStructFieldSortsIFast_eq natOps,
          silentM_bind_eq]
        cases checkStructFieldSortsI (fastOpsSilentNat natOps fastCheckFuel false) env
            (Level.isEquiv ctx.sort .zero == some true) false ctx.sort (ctx.hiAt 0) xq.1 [] c.2 with
        | error u => cases u; rfl
        | ok _ => exact checkAbsCtorSortsFO_eq cs os

omit hf in
theorem checkAbsCtorSortsAllFO_eq :
    ∀ (css : List (List ((ConstantVal md) × Nat))) (oss : List (List (List NestFieldKind × Expr md))),
      checkAbsCtorSortsAllFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps css oss =
        checkAbsCtorSortsAll (fastOpsSilentNat natOps fastCheckFuel false) env ctx css oss
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | cs :: css, os :: oss => by
    rw [checkAbsCtorSortsAllFO, checkAbsCtorSortsAll, checkAbsCtorSortsFO_eq natOps,
      silentM_bind_eq]
    cases checkAbsCtorSorts (fastOpsSilentNat natOps fastCheckFuel false) env ctx cs os with
    | error u => cases u; rfl
    | ok _ => exact checkAbsCtorSortsAllFO_eq css oss

theorem nestSeedsFO_eq :
    ∀ (ks : List ((NestKey md) × Nat)) (st : NestState md),
      nestSeedsFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env)) natOps ks st =
        nestSeeds (fastOpsSilentNat natOps fastCheckFuel false) env ctx ks st
  | [], _ => rfl
  | (key, nPc) :: ks, st => by
    rw [nestSeedsFO, nestSeeds]
    simp only [hiAt_ofCtx, nestInstTypeFO_eq hf, silentM_bind_eq]
    cases nestInstType (m := SilentM md) ctx (ctx.hiAt 0) key with
    | error u => cases u; rfl
    | ok r =>
      rcases r with ⟨_, cty⟩
      dsimp only
      rw [seedFuelFO_eq, nestContKeyFO_eq natOps hf _ (nestPosFO_eq natOps hf _)]
      cases nestContKey ctx (fastOpsSilentNat natOps fastCheckFuel false) env
          (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env ctx
            (key.ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack)) [] 0 key.cname key.lvls
          key.ds nPc cty st with
      | error u => cases u; rfl
      | ok r' =>
        rcases r' with ⟨_, st'⟩
        exact nestSeedsFO_eq ks st'

end walk

/-! ## The block's positivity -/

theorem blockNestCtx_find (p : BlockShape md) (cvTas : List (ConstantVal md))
    (find? : Key md → Option (ConstantInfo md)) {ctx : NestCtx md} {holes : List (Expr md)}
    (h : blockNestCtx (m := SilentM md) p cvTas find? = .ok (ctx, holes)) : ctx.find? = find? := by
  unfold blockNestCtx at h
  rcases cvTas with _ | ⟨c, _⟩
  · cases h
  simp only [List.head?_cons, unwrapOr_bind_silent] at h
  rcases hq : openPisAtFvars p.nP c.type 0 with _ | pq <;> rw [hq] at h
  · cases h
  dsimp only at h
  rcases hh : nestHoles (p.nestCtx pq.1 find?) with _ | hs <;> rw [hh] at h
  · cases h
  cases h
  rfl

theorem blockNestCtxFO_eq (env : Env md) (p : BlockShape md) (cvTas : List (ConstantVal md)) :
    blockNestCtxFO (mkTrieOfEnv env) p cvTas =
      match blockNestCtx (m := SilentM md) p cvTas env.find? with
      | .error _ => .error ()
      | .ok (ctx, holes) => .ok (NestCtxF.ofCtx ctx (mkTrieOfEnv env), holes) := by
  unfold blockNestCtxFO blockNestCtx
  rcases cvTas with _ | ⟨c, _⟩
  · rfl
  simp only [List.head?_cons, unwrapOr_bind_silent, openPisAtFvarsFO_eq]
  rcases openPisAtFvars p.nP c.type 0 with _ | pq
  · rfl
  dsimp only
  have hcf : (⟨memberNamesFO p.members, blockLpsFO p.members, p.nP, memberNIdxsFO p.members, pq.1,
      p.resSort, mkTrieOfEnv env⟩ : NestCtxF md) =
      NestCtxF.ofCtx (p.nestCtx pq.1 env.find?) (mkTrieOfEnv env) := by
    simp only [NestCtxF.ofCtx, BlockShape.nestCtx, memberNamesFO_eq, blockLpsFO_eq,
      memberNIdxsFO_eq, BlockShape.nIdxs]
  have hh : nestHolesFO (NestCtxF.ofCtx (p.nestCtx pq.1 env.find?) (mkTrieOfEnv env)) 0
      p.memberNames.length = nestHoles (p.nestCtx pq.1 env.find?) := by
    rw [nestHoles, List.range_eq_range']
    exact nestHolesFO_eq (mkTrieOfEnv_agree env) _ (fun _ => rfl) 0 _
  rw [hcf, memberNamesFO_eq, hh]
  cases nestHoles (p.nestCtx pq.1 env.find?) <;> rfl

theorem checkBlockPositivityFO_eq (natOps : Bool) (env₁ : Env md) (p : BlockParts md)
    (cvTas : List (ConstantVal md)) (ctorsAs : List (List ((ConstantVal md) × Nat))) :
    checkBlockPositivityFO (mkTrieOfEnv env₁) natOps p cvTas ctorsAs =
      checkBlockPositivity (fastOpsSilentNat natOps fastCheckFuel false) env₁ env₁.find? p cvTas
        ctorsAs := by
  unfold checkBlockPositivityFO checkBlockPositivity
  rw [blockNestCtxFO_eq, silentM_bind_eq]
  rcases h : blockNestCtx (m := SilentM md) p.toBlockShape cvTas env₁.find? with u | ⟨ctx, holes⟩
  · cases u; rfl
  have hf : ∀ k, indexedFind? (mkTrieOfEnv env₁) 0 k = ctx.find? k := by
    rw [blockNestCtx_find _ _ _ h]
    exact mkTrieOfEnv_agree env₁
  dsimp only
  rw [nestUniform_silent (trie := mkTrieOfEnv env₁)]
  cases nestUniformBadFO (NestCtxF.ofCtx ctx (mkTrieOfEnv env₁)) ctorsAs with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, nestRootFO_eq natOps hf,
      silentM_bind_eq]
    cases nestRoot (fastOpsSilentNat natOps fastCheckFuel false) env₁ ctx holes ctorsAs {} with
    | error u => cases u; rfl
    | ok r =>
      rcases r with ⟨outs, st⟩
      dsimp only
      rw [checkAbsCtorSortsAllFO_eq natOps]
      cases checkAbsCtorSortsAll (fastOpsSilentNat natOps fastCheckFuel false) env₁ ctx ctorsAs outs with
      | error u => cases u; rfl
      | ok _ => simp only [outsKindsFO_eq, outsNfsFO_eq]; rfl

end Ix.Kernel.BlockFast
