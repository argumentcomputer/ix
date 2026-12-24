module

public import IxCK.Kernel.Verify.Inductives.BlockRunInds
public import IxCK.Kernel.Semantics.Inductives.DeclUniformPosJ
import IxCK.Kernel.Verify.InferLemmas

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

@[expose] public section

/-!
# Inverting the uniform installer's positivity stage (`BlockRunPos`)

Generic (over any error-or-value monad observed by `X : ExcObs md m` and any
soundness bundle `hO : OpsPackW X ops J W P`) inversion of the positivity walk
of `checkBlock` (`checkBlockPositivity` in `BlockInstall.lean`, `nestSeeds` in
`Positivity.lean`) into the carried normal-form derivations of
`IxCK/Kernel/Semantics/Inductives/DeclUniformJ.lean` (`PosFieldRunJ`,
`PosContCtorRunJ`, `PosTeleRunJ`) and the walk-state invariant `StInv = KeysInv ∧
TblInv` of `IxCK/Kernel/Semantics/Inductives/DeclUniformPosJ.lean`:
* `checkBlockPositivity_inv`: the root `ctors_pos` facts, Gate G2 scans, and
  `StInv` on the returned state;
* `nestSeeds_inv`: `StInv` preservation across the outside class seeds.
-/

namespace Ix.Kernel.BlockRun

open Ix.Kernel
open Ix.Kernel.Semantics

/-! ## Section 1: syntactic helpers -/

private theorem hiAt_nil_eq (ctx : NestCtx md) :
    ctx.hiAt ([] : List (NestHole md)).length = (posCtxOf ctx).hi := by
  simp [NestCtx.hiAt, PosCtxJ.hi, posCtxOf]

private theorem scansJ {ctx : NestCtx md} {prog : List (NestHole md)} {a : Expr md}
    (h : a.memberFree ctx.names = true ∧ a.noFvarIn ctx.nP (ctx.hiAt prog.length) = true) :
    a.memberFree (posCtxOf ctx).names = true ∧
      a.noFvarIn (posCtxOf ctx).nP ((posCtxOf ctx).nP + (progHoleKeys ctx prog).length) = true := by
  rw [progHoleKeys_hi]; exact h

private theorem scansJ_of_not {ctx : NestCtx md} {prog : List (NestHole md)} {a : Expr md}
    (h : (!a.nestOccMemo ctx.names ctx.nP (ctx.hiAt prog.length)) = true) :
    a.memberFree (posCtxOf ctx).names = true ∧
      a.noFvarIn (posCtxOf ctx).nP ((posCtxOf ctx).nP + (progHoleKeys ctx prog).length) = true :=
  scansJ (nestOccMemo_false_scans (bang_eq_true_eq_false h))

private theorem posOpenPis_length :
    ∀ {n : Nat} {e : Expr md} {i : Nat} {fvs : List (Expr md)} {r : Expr md},
      openPisAtFvars n e i = some (fvs, r) → fvs.length = n
  | 0, e, i, fvs, r, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  | n + 1, e, i, fvs, r, h => by
    cases e with
    | forallE dom body bm =>
      simp only [openPisAtFvars] at h
      split at h
      · rename_i fvs' e' heq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp [posOpenPis_length heq]
      · exact nomatch h
    | _ => simp [openPisAtFvars] at h

private theorem nestHoleAt_keys {ctx : NestCtx md} (hpl : ctx.params.length = ctx.nP)
    {prog : List (NestHole md)} {i : Nat} {h : NestHole md}
    (hh : nestHoleAt ctx prog i = some h) :
    ctx.nP ≤ i ∧ (progHoleKeys ctx prog)[i - ctx.nP]? = some (h.key.cname, h.key.ds.length) := by
  unfold nestHoleAt at hh
  split at hh
  · rename_i hle
    refine ⟨hle, ?_⟩
    have hmap : progHoleKeys ctx prog =
        (ctx.rootHoles ++ prog.reverse).map (fun x => (x.key.cname, x.key.ds.length)) := by
      simp only [progHoleKeys, NestCtx.rootHoles, List.map_append, List.map_map,
        Function.comp_def, hpl]
    rw [hmap, List.getElem?_map, hh]
    rfl
  · exact nomatch hh

private theorem noFvarIn_mono {lo hi₁ hi₂ : Nat} (hle : hi₁ ≤ hi₂) :
    ∀ {e : Expr md}, e.noFvarIn lo hi₂ = true → e.noFvarIn lo hi₁ = true
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar idx _, hx => by
    simp only [Expr.noFvarIn, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hx ⊢
    omega
  | .app f a, hx => by
    simp only [Expr.noFvarIn, Bool.and_eq_true] at hx ⊢
    exact ⟨noFvarIn_mono hle hx.1, noFvarIn_mono hle hx.2⟩
  | .lam t b _, hx | .forallE t b _, hx => by
    simp only [Expr.noFvarIn, Bool.and_eq_true] at hx ⊢
    exact ⟨noFvarIn_mono hle hx.1, noFvarIn_mono hle hx.2⟩
  | .letE t v b _, hx => by
    simp only [Expr.noFvarIn, Bool.and_eq_true] at hx ⊢
    exact ⟨⟨noFvarIn_mono hle hx.1.1, noFvarIn_mono hle hx.1.2⟩, noFvarIn_mono hle hx.2⟩
  | .proj _ _ sub, hx => noFvarIn_mono hle (e := sub) hx

private theorem nestCtorEntry_some {C : Key md} {ci : ConstantInfo md}
    {y : ConstantVal md × Nat × Nat} (h : nestCtorEntry C ci = some y) :
    ci = .ctorInfo y.1 y.2.1 y.2.2 := by
  cases ci with
  | ctorInfo cv nPc nF =>
    simp only [nestCtorEntry] at h
    split at h
    · split at h
      · split at h
        · obtain rfl := (Option.some.inj h).symm
          rfl
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  | _ => simp [nestCtorEntry] at h

private theorem mapM_option_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      (∀ x ∈ xs, ∃ y ∈ ys, f x = some y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, f x = some y)
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨(fun _ hx => nomatch hx), (fun _ hy => nomatch hy)⟩
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_bind] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      simp only [hx, Option.bind_some] at h
      cases hxs : xs.mapM f with
      | none => simp [hxs] at h
      | some ys' =>
        simp only [hxs, Option.bind_some, pure, Option.pure_def, Option.some.injEq] at h
        subst h
        obtain ⟨hf, hb⟩ := mapM_option_mem hxs
        refine ⟨fun a ha => ?_, fun b hb' => ?_⟩
        · rcases List.mem_cons.mp ha with rfl | ha'
          · exact ⟨y, List.mem_cons_self, hx⟩
          · obtain ⟨b, hbm, hfb⟩ := hf a ha'
            exact ⟨b, List.mem_cons_of_mem _ hbm, hfb⟩
        · rcases List.mem_cons.mp hb' with rfl | hb''
          · exact ⟨x, List.mem_cons_self, hx⟩
          · obtain ⟨a, ham, hfa⟩ := hb b hb''
            exact ⟨a, List.mem_cons_of_mem _ ham, hfa⟩

private theorem nestContainer_spec {env : Env md} {ctx : NestCtx md}
    (hfind : ctx.find? = env.find?) {C : Key md} {nPc : Nat} {cs : List (ConstantVal md × Nat)}
    (h : nestContainer ctx C = some (nPc, cs)) :
    ∃ cvG capsG cs0, env.find? C = some (.indInfo cvG capsG) ∧
      capsG.ctors.mapM (fun n => (env.find? n).bind (nestCtorEntry C)) = some cs0 ∧
      cs = cs0.map (fun c => (c.1, c.2.2)) ∧
      (match cs0 with
        | [] => nPc = capsG.nparams
        | (_, nPc', _) :: _ => nPc' = nPc) := by
  unfold nestContainer at h
  rw [hfind] at h
  split at h
  · rename_i cvG capsG hf
    split at h
    · exact nomatch h
    · rename_i cs0 hmap
      refine ⟨cvG, capsG, cs0, hf, hmap, ?_, ?_⟩
      · cases cs0 with
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]; rfl
        | cons c0 rest =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact h.2.symm
      · cases cs0 with
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact h.1.symm
        | cons c0 rest =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact h.1
  · exact nomatch h

/-! ## Section 3: the walk's stage inversions -/

section Walk

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExcept (CheckError md) m]
  {X : ExcObs md m} {ops : CheckerOps md m} {J : Judgements md}
  {W : Env md → Nat → Expr md → Expr md → Prop} {P : Env md → Prop}

/-- A walk function `rec` at frame stack `prog` yields field derivations and
preserves `StInv`, growing `ctorNfs` and `keys` monotonically. -/
def RecOk (X : ExcObs md m) (J : Judgements md) (W : Env md → Nat → Expr md → Expr md → Prop)
    (env : Env md) (ctx : NestCtx md) (holes0 : List (Expr md))
    (ctorss : List (List (ConstantVal md × Nat)))
    (rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      m (NestFieldKind × Expr md × NestState md))
    (prog : List (NestHole md)) : Prop :=
  NestProgOk J env ctx prog →
  ∀ (dep kb : Nat) (a : Expr md) (st : NestState md) (k : NestFieldKind) (nd : Expr md)
    (st' : NestState md),
    StInv J W env ctx holes0 ctorss st → rec prog dep kb a st = X.ok (k, nd, st') →
    PosFieldRunJ J W env (posCtxOf ctx) (rootHoleImgs ctx.names ctx.lps ctx.params)
      (· ∈ st'.ctorNfs.toList) (progHoleKeys ctx prog) (progHoleImgs ctx prog) dep a nd ∧
    (k = .ordinary → nd.memberFree ctx.names = true ∧
      nd.noFvarIn ctx.nP (ctx.hiAt prog.length) = true) ∧
    StInv J W env ctx holes0 ctorss st' ∧
    (∀ e ∈ st.ctorNfs.toList, e ∈ st'.ctorNfs.toList) ∧
    (∀ key ∈ st.keys.toList, key ∈ st'.keys.toList)

theorem nestInstType_inv {env : Env md} {ctx : NestCtx md} (hfind : ctx.find? = env.find?)
    {hi : Nat} {key : NestKey md} {nI : Nat} {ty : Expr md}
    (h : (nestInstType ctx hi key : m (Nat × Expr md)) = X.ok (nI, ty)) :
    ∃ cvC capsC sC ibs,
      env.find? key.cname = some (.indInfo cvC capsC) ∧
      key.lvls.length = cvC.levelParams.length ∧
      instPisWith key.ds (cvC.type.instantiateLevelParams cvC.levelParams key.lvls) = some ty ∧
      ty.piBinders = (ibs, .sort sC) ∧
      nI = ibs.length ∧
      (∀ b ∈ ibs, b.1.memberFree ctx.names = true ∧ b.1.noFvarIn ctx.nP hi = true) ∧
      (∀ φ : LevelParam → Nat, Level.eval φ sC = Level.eval φ ctx.sort) := by
  unfold nestInstType at h
  rw [hfind] at h
  obtain ⟨cvC, hcv, h⟩ := X.bind_ok h
  have hcv' := X.unwrapOr_ok hcv
  split at hcv'
  · rename_i cv capsC hf
    obtain rfl := Option.some.inj hcv'
    by_cases hlv : key.lvls.length = cv.levelParams.length
    case neg => simp only [if_neg hlv] at h; exact absurd h (X.throw_bind_ne _ _ _)
    simp only [if_pos hlv, pure_bind] at h
    by_cases hsp : (cv.type.stripPis key.ds.length).isSome = true
    case neg => simp only [if_neg hsp] at h; exact absurd h (X.throw_bind_ne _ _ _)
    simp only [if_pos hsp, pure_bind] at h
    obtain ⟨ty', hty, h⟩ := X.bind_ok h
    have hty' := X.unwrapOr_ok hty
    obtain ⟨sC, hs, h⟩ := X.bind_ok h
    have hs' := X.unwrapOr_ok hs
    split at hs'
    · rename_i s hpb2
      obtain rfl := Option.some.inj hs'
      by_cases hocc : ty'.piBinders.1.any (fun b => b.1.nestOccMemo ctx.names ctx.nP hi) = true
      · simp only [if_pos hocc] at h; exact absurd h (X.throw_bind_ne _ _ _)
      simp only [if_neg hocc, pure_bind] at h
      obtain ⟨ok, heq, h⟩ := X.bind_ok h
      have heq' := X.liftFueled_ok heq
      cases ok with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
      | true =>
        simp only [↓reduceIte, pure_bind] at h
        have h' := X.pure_ok h
        simp only [Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        refine ⟨cv, capsC, s, ty'.piBinders.1, hf, hlv, hty', ?_, rfl, ?_,
          Level.isEquiv_sound heq'⟩
        · rw [← hpb2]
        · intro b hb
          have hall := not_eq_true_eq_false hocc
          have hbf : b.1.nestOccMemo ctx.names ctx.nP hi = false := by
            cases hb1 : b.1.nestOccMemo ctx.names ctx.nP hi with
            | false => rfl
            | true =>
              have : ty'.piBinders.1.any (fun b => b.1.nestOccMemo ctx.names ctx.nP hi) = true :=
                List.any_eq_true.mpr ⟨b, hb, hb1⟩
              rw [this] at hall; exact nomatch hall
          exact nestOccMemo_false_scans hbf
    · exact nomatch hs'
  · exact nomatch hcv'

theorem nestGrowGroup_inv {env : Env md} {ctx : NestCtx md} (hfind : ctx.find? = env.find?)
    {hi : Nat} {us : List Level} {ds : List (Expr md)} :
    ∀ {mates : List (Key md)} {acc grp : List (Key md × Expr md)},
      (nestGrowGroup ctx hi us ds mates acc : m (List (Key md × Expr md))) = X.ok grp →
      grp.map (·.1) = acc.map (·.1) ++ mates ∧
      (∀ x ∈ grp, x ∈ acc ∨
        ∃ cvM capsM sM ibs,
          env.find? x.1 = some (.indInfo cvM capsM) ∧
          us.length = cvM.levelParams.length ∧
          instPisWith ds (cvM.type.instantiateLevelParams cvM.levelParams us) = some x.2 ∧
          x.2.piBinders = (ibs, .sort sM) ∧
          (∀ b ∈ ibs, b.1.memberFree ctx.names = true ∧ b.1.noFvarIn ctx.nP hi = true) ∧
          (∀ φ : LevelParam → Nat, Level.eval φ sM = Level.eval φ ctx.sort))
  | [], acc, grp, h => by
    unfold nestGrowGroup at h
    obtain rfl := X.pure_ok h
    exact ⟨by simp, fun _ hx => Or.inl hx⟩
  | c :: cs, acc, grp, h => by
    unfold nestGrowGroup at h
    obtain ⟨⟨nI, cty⟩, hinst, h⟩ := X.bind_ok h
    obtain ⟨hnames, hall⟩ := nestGrowGroup_inv hfind h
    obtain ⟨cvM, capsM, sM, ibs, hf, hlv, hip, hpb, _, hibs, hsort⟩ := nestInstType_inv hfind hinst
    refine ⟨?_, fun x hx => ?_⟩
    · rw [hnames]; simp [List.map_append]
    · rcases hall x hx with hxacc | hxnew
      · rcases List.mem_append.mp hxacc with hx1 | hx2
        · exact Or.inl hx1
        · simp only [List.mem_singleton] at hx2
          subst hx2
          exact Or.inr ⟨cvM, capsM, sM, ibs, hf, hlv, hip, hpb, hibs, hsort⟩
      · exact Or.inr hxnew

theorem nestGroupCtors_inv {env : Env md} {ctx : NestCtx md} (hfind : ctx.find? = env.find?)
    {nPc : Nat} :
    ∀ {cs : List (Key md)} {ctors : List (ConstantVal md × Nat)},
      (nestGroupCtors ctx nPc cs : m (List (ConstantVal md × Nat))) = X.ok ctors →
      (∀ c ∈ cs, ∀ cn ∈ (match env.find? c with | some (.indInfo _ capsM) => capsM.ctors | _ => []),
        ∀ cvCj nPcX nFj, env.find? cn = some (.ctorInfo cvCj nPcX nFj) →
          nestCtorEntry c (.ctorInfo cvCj nPcX nFj) = some (cvCj, nPcX, nFj) →
          (cvCj, nFj) ∈ ctors) ∧
      (∀ x ∈ ctors, ∃ c ∈ cs, ∃ cvG capsG, env.find? c = some (.indInfo cvG capsG) ∧
        ∃ cn ∈ capsG.ctors, ∃ nPc', env.find? cn = some (.ctorInfo x.1 nPc' x.2) ∧
          nestCtorEntry c (.ctorInfo x.1 nPc' x.2) = some (x.1, nPc', x.2)) ∧
      (∀ c ∈ cs, ∀ cvG capsG, env.find? c = some (.indInfo cvG capsG) →
        ∀ cn ∈ capsG.ctors, ∃ cvCj nPc' nFj,
          env.find? cn = some (.ctorInfo cvCj nPc' nFj) ∧
          nestCtorEntry c (.ctorInfo cvCj nPc' nFj) = some (cvCj, nPc', nFj))
  | [], ctors, h => by
    unfold nestGroupCtors at h
    obtain rfl := X.pure_ok h
    exact ⟨(fun _ hc => nomatch hc), (fun _ hx => nomatch hx), (fun _ hc => nomatch hc)⟩
  | c₀ :: rest, ctors, h => by
    unfold nestGroupCtors at h
    obtain ⟨⟨nPc', cs0⟩, hq, h⟩ := X.bind_ok h
    have hq' := X.unwrapOr_ok hq
    simp only at h
    by_cases hnp : (nPc' == nPc || cs0.isEmpty) = true
    case neg => simp only [if_neg hnp] at h; exact absurd h (X.throw_bind_ne _ _ _)
    simp only [if_pos hnp, pure_bind] at h
    obtain ⟨restC, hrest, h⟩ := X.bind_ok h
    obtain rfl := X.pure_ok h
    obtain ⟨hcovR, horgR, hallR⟩ := nestGroupCtors_inv hfind hrest
    obtain ⟨cvG, capsG, csMap, hfG, hmapG, hcs0, _⟩ := nestContainer_spec hfind hq'
    obtain ⟨hmapF, hmapB⟩ := mapM_option_mem hmapG
    refine ⟨fun c hc cn hcn cvCj nPcX nFj hfn hent => ?_, fun x hx => ?_, fun c hc cvM capsM hfM cn hcn => ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hc'
      · apply List.mem_append_left
        simp only [hfG] at hcn
        rw [hcs0]
        obtain ⟨y, hy, hfy⟩ := hmapF cn hcn
        rw [hfn, Option.bind_some, hent] at hfy
        obtain rfl := Option.some.inj hfy
        exact List.mem_map_of_mem hy
      · exact List.mem_append_right cs0 (hcovR c hc' cn hcn cvCj nPcX nFj hfn hent)
    · rcases List.mem_append.mp hx with hx0 | hxR
      · rw [hcs0] at hx0
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx0
        obtain ⟨cn, hcn, hb⟩ := hmapB y hy
        cases hfn : env.find? cn with
        | none => rw [hfn] at hb; exact nomatch hb
        | some ci =>
          rw [hfn] at hb
          have hb' : nestCtorEntry c₀ ci = some y := hb
          have hci := nestCtorEntry_some hb'
          subst hci
          exact ⟨c₀, List.mem_cons_self, cvG, capsG, hfG, cn, hcn, y.2.1, hfn, hb'⟩
      · obtain ⟨c, hc, rest'⟩ := horgR x hxR
        exact ⟨c, List.mem_cons_of_mem _ hc, rest'⟩
    · rcases List.mem_cons.mp hc with rfl | hc'
      · rw [hfG] at hfM
        simp only [Option.some.injEq, ConstantInfo.indInfo.injEq] at hfM
        obtain ⟨rfl, rfl⟩ := hfM
        obtain ⟨y, _, hb⟩ := hmapF cn hcn
        cases hfn : env.find? cn with
        | none => rw [hfn] at hb; exact nomatch hb
        | some ci =>
          rw [hfn] at hb
          have hb' : nestCtorEntry c ci = some y := hb
          have hci := nestCtorEntry_some hb'
          subst hci
          exact ⟨y.1, y.2.1, y.2.2, rfl, hb'⟩
      · exact hallR c hc' cvM capsM hfM cn hcn

theorem nestAcceptGroup_inv {env : Env md} {ctxJ : PosCtxJ md}
    {rootImgs : List (Expr md)} {inTbl : NestCtorNf md → Prop}
    {us : List Level} {ds : List (Expr md)} :
    ∀ (grp : List (Key md × Expr md)) (keys : Array (NestKey md)),
      (∀ k ∈ keys.toList, ContKeyPayload J W env ctxJ rootImgs inTbl k) →
      (∀ g ∈ grp, ContKeyPayload J W env ctxJ rootImgs inTbl ⟨g.1, us, ds⟩) →
      ∀ k ∈ (nestAcceptGroup us ds grp keys).toList, ContKeyPayload J W env ctxJ rootImgs inTbl k
  | [], keys, hk, _ => hk
  | (c, ty) :: rest, keys, hk, hg => by
    unfold nestAcceptGroup
    refine nestAcceptGroup_inv rest _ ?_ (fun g hgm => hg g (List.mem_cons_of_mem _ hgm))
    split
    · exact hk
    · intro k hkm
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hkm
      rcases hkm with h1 | rfl
      · exact hk k h1
      · exact hg (c, ty) List.mem_cons_self

private theorem nestAcceptGroup_mono {us : List Level} {ds : List (Expr md)} :
    ∀ (grp : List (Key md × Expr md)) (keys : Array (NestKey md)) (k : NestKey md),
      k ∈ keys.toList → k ∈ (nestAcceptGroup us ds grp keys).toList
  | [], _, _, hk => hk
  | (_, _) :: rest, keys, k, hk => by
    unfold nestAcceptGroup
    apply nestAcceptGroup_mono rest
    split
    · exact hk
    · rw [Array.toList_push]; exact List.mem_append_left _ hk

private theorem nestAcceptGroup_mem_self {us : List Level} {ds : List (Expr md)} :
    ∀ (grp : List (Key md × Expr md)) (keys : Array (NestKey md)) (g : Key md × Expr md),
      g ∈ grp → (⟨g.1, us, ds⟩ : NestKey md) ∈ (nestAcceptGroup us ds grp keys).toList
  | [], _, _, hg => nomatch hg
  | (c, ty) :: rest, keys, g, hg => by
    unfold nestAcceptGroup
    rcases List.mem_cons.mp hg with rfl | hrest
    · apply nestAcceptGroup_mono rest
      split
      · next hc => simpa using hc
      · rw [Array.toList_push]; exact List.mem_append_right _ List.mem_cons_self
    · exact nestAcceptGroup_mem_self rest _ g hrest

theorem nestFields_inv {env : Env md} {ctx : NestCtx md} {holes0 : List (Expr md)}
    {ctorss : List (List (ConstantVal md × Nat))}
    {rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      m (NestFieldKind × Expr md × NestState md)}
    {prog : List (NestHole md)} (hrec : RecOk X J W env ctx holes0 ctorss rec prog)
    (hprog : NestProgOk J env ctx prog)
    {base : Nat} {err : CheckError md} :
    ∀ {nF j : Nat} {cur : Expr md} {st : NestState md}
      {ks : List NestFieldKind} {nds : List (Expr md × BinderMeta)}
      {res : Expr md} {st' : NestState md},
      StInv J W env ctx holes0 ctorss st →
      nestFields rec prog base err nF j cur st = X.ok (ks, nds, res, st') →
      ks.length = nF ∧ nds.length = nF ∧ StInv J W env ctx holes0 ctorss st' ∧
      (∀ e ∈ st.ctorNfs.toList, e ∈ st'.ctorNfs.toList) ∧
      (∀ key ∈ st.keys.toList, key ∈ st'.keys.toList) ∧
      ∀ {idx : Nat} {hty : Expr md} {resArgs : List (Expr md)},
        res = Expr.mkAppN (.fvar idx hty) resArgs →
        (∀ a ∈ resArgs, a.memberFree ctx.names = true ∧
          a.noFvarIn ctx.nP (ctx.hiAt prog.length) = true) →
        (∀ t, t < nF → ks.getD t .ordinary ≠ .ordinary →
          (∀ b ∈ nds.drop (t + 1), b.1.noFvarIn (base + j + t) (base + j + t + 1) = true) ∧
          res.noFvarIn (base + j + t) (base + j + t + 1) = true) →
        PosTeleRunJ J W env (posCtxOf ctx) (rootHoleImgs ctx.names ctx.lps ctx.params)
          (· ∈ st'.ctorNfs.toList) (progHoleKeys ctx prog) (progHoleImgs ctx prog) base nF j cur
          (ks.map (· == .ordinary)) (nds.map Prod.fst) idx hty resArgs
  | 0, j, cur, st, ks, nds, res, st', hst, h => by
    unfold nestFields at h
    have h' := X.pure_ok h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
    exact ⟨rfl, rfl, hst, fun _ h => h, fun _ h => h,
      fun hres hargs _ => .nil hres (fun a ha => scansJ (hargs a ha))⟩
  | nF + 1, j, cur, st, ks, nds, res, st', hst, h => by
    cases cur with
    | forallE a b bm =>
      unfold nestFields at h
      obtain ⟨⟨k, nd, st1⟩, hr1, h⟩ := X.bind_ok h
      obtain ⟨⟨ksR, ndsR, res', st2⟩, hrest, h⟩ := X.bind_ok h
      have h' := X.pure_ok h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
      obtain ⟨hfd, hord, hst1, hsubN1, hsubK1⟩ := hrec hprog (base + j) 0 a st k nd st1 hst hr1
      obtain ⟨hkl, hnl, hst2, hsubN2, hsubK2, htele⟩ := nestFields_inv hrec hprog hst1 hrest
      refine ⟨by simp [hkl], by simp [hnl], hst2, fun e he => hsubN2 e (hsubN1 e he),
        fun key hk => hsubK2 key (hsubK1 key hk), fun hres hargs hu4 => ?_⟩
      simp only [List.map_cons]
      refine .cons rfl (hfd.monoTbl hsubN2) (fun hko => scansJ (hord (beq_iff_eq.mp hko))) ?_ ?_
      · intro hko
        have hne : k ≠ .ordinary := fun heq => by simp [heq] at hko
        obtain ⟨h1, h2⟩ := hu4 0 (Nat.zero_lt_succ _) (by simpa using hne)
        simp only [Nat.add_zero, List.drop_succ_cons, List.drop_zero] at h1 h2
        refine ⟨fun nf hnf => ?_, ?_⟩
        · obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hnf
          exact h1 pair hp
        · rw [hres] at h2
          exact noFvarIn_mkAppN_args h2
      · refine htele hres hargs fun t ht hne => ?_
        obtain ⟨h1, h2⟩ := hu4 (t + 1) (Nat.succ_lt_succ ht) (by simpa using hne)
        simp only [List.drop_succ_cons] at h1
        have heqIdx : base + (j + 1) + t = base + j + (t + 1) := by omega
        rw [heqIdx]
        exact ⟨h1, h2⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _
    | proj _ _ _ =>
      unfold nestFields at h
      exact absurd h (X.throw_ne _ _)

theorem nestCtors_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {ctx : NestCtx md} {holes0 : List (Expr md)} {ctorss : List (List (ConstantVal md × Nat))}
    {rec : Expr md → List (NestHole md) → Nat → Nat → Expr md → NestState md →
      m (NestFieldKind × Expr md × NestState md)}
    {prog : List (NestHole md)} {hi : Nat} (hhi : hi = ctx.hiAt prog.length)
    {us : List Level} {ds : List (Expr md)} {names : List (Key md)} {holes : List (Expr md)}
    (hrec : ∀ crest, RecOk X J W env ctx holes0 ctorss (rec crest) prog)
    (hprog : NestProgOk J env ctx prog) :
    ∀ {cs : List (ConstantVal md × Nat)} {st : NestState md}
      {outs : List (List NestFieldKind × Expr md)} {st' : NestState md},
      (∀ c ∈ cs, NestFrameOk env ctx holes0 ctorss prog us ds names holes c) →
      StInv J W env ctx holes0 ctorss st →
      nestCtors ctx ops env rec prog hi us ds names holes cs st = X.ok (outs, st') →
      outs.length = cs.length ∧ StInv J W env ctx holes0 ctorss st' ∧
      (∀ e ∈ st.ctorNfs.toList, e ∈ st'.ctorNfs.toList) ∧
      (∀ key ∈ st.keys.toList, key ∈ st'.keys.toList) ∧
      (∀ c ∈ cs, ∃ crest tyC sC ords nds idx hty resArgs,
        WalkedJ J W env ctx (· ∈ st'.ctorNfs.toList) prog us ds names holes c crest tyC sC ords nds
          idx hty resArgs ∧
        nds.length = c.2 ∧
        nestCtorNf ctx prog (ctx.hiAt prog.length) us ds c.1 nds
          (Expr.mkAppN (.fvar idx hty) resArgs) ∈ st'.ctorNfs.toList) ∧
      (∀ (ci : Nat) (c : ConstantVal md × Nat) (o : List NestFieldKind × Expr md),
        cs[ci]? = some c → outs[ci]? = some o →
        ∃ crest tyC sC ords nds idx hty resArgs,
          WalkedJ J W env ctx (· ∈ st'.ctorNfs.toList) prog us ds names holes c crest tyC sC ords
            nds idx hty resArgs ∧
          nds.length = c.2 ∧
          o.2 = closeTelescope nds (ctx.hiAt prog.length) (Expr.mkAppN (.fvar idx hty) resArgs))
  | [], st, outs, st', _, hst, h => by
    unfold nestCtors at h
    have h' := X.pure_ok h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨rfl, hst, fun _ h => h, fun _ h => h, (fun _ hm => nomatch hm), fun _ _ _ hc => nomatch hc⟩
  | (cv, nF) :: cs, st, outs, st', hfr, hst, h => by
    subst hhi
    unfold nestCtors at h
    obtain ⟨crest, hcr, h⟩ := X.bind_ok h
    have hcr' := X.unwrapOr_ok hcr
    obtain ⟨ty, hinf, h⟩ := X.bind_ok h
    obtain ⟨sC, hsr, h⟩ := X.bind_ok h
    obtain ⟨⟨ks, nds, cur, st1⟩, hfds, h⟩ := X.bind_ok h
    simp only at h
    split at h
    · exact absurd h (X.throw_bind_ne _ _ _)
    rename_i hu4Fail
    split at h
    case isFalse => exact absurd h (X.throw_bind_ne _ _ _)
    rename_i hresOk
    split at h
    case isFalse => exact absurd h (X.throw_bind_ne _ _ _)
    rename_i hmfOk
    obtain ⟨⟨os, st2⟩, hrest, h⟩ := X.bind_ok h
    have h' := X.pure_ok h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    obtain ⟨hkl, hnl, hst1, hsubN1, hsubK1, htele⟩ := nestFields_inv (hrec crest) hprog hst hfds
    obtain ⟨hhead, hargNoOcc⟩ := Bool.and_eq_true _ _ |>.mp hresOk
    obtain ⟨hndsMf, hresMf⟩ := Bool.and_eq_true _ _ |>.mp hmfOk
    unfold nestResHead at hhead
    split at hhead
    case h_2 => exact nomatch hhead
    rename_i idx hty hfn
    have hcurEq : cur = Expr.mkAppN (.fvar idx hty) cur.getAppArgs := by
      rw [← hfn]; exact (Expr.mkAppN_getApp cur).symm
    have hargsOk : ∀ a ∈ cur.getAppArgs, a.memberFree ctx.names = true ∧
        a.noFvarIn ctx.nP (ctx.hiAt prog.length) = true := fun a ha =>
      nestOccMemo_false_scans (bang_eq_true_eq_false (List.all_eq_true.mp hargNoOcc a ha))
    have hu4Ok : ∀ t, t < nF → ks.getD t .ordinary ≠ .ordinary →
        (∀ b ∈ nds.drop (t + 1),
          b.1.noFvarIn (ctx.hiAt prog.length + 0 + t) (ctx.hiAt prog.length + 0 + t + 1) = true) ∧
        cur.noFvarIn (ctx.hiAt prog.length + 0 + t) (ctx.hiAt prog.length + 0 + t + 1) = true := by
      intro t ht hne
      have hanyF := not_eq_true_eq_false hu4Fail
      have husedF : structUsedLater (closeTelescope nds (ctx.hiAt prog.length) cur) 0 t = false := by
        cases hu : structUsedLater (closeTelescope nds (ctx.hiAt prog.length) cur) 0 t with
        | false => rfl
        | true =>
          have hneB : (ks.getD t .ordinary != .ordinary) = true := bne_iff_ne.mpr hne
          have hanyT : (List.range nF).any (fun i => ks.getD i .ordinary != .ordinary &&
              structUsedLater (closeTelescope nds (ctx.hiAt prog.length) cur) 0 i) = true :=
            List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht, by simp only [hneB, hu, Bool.and_self]⟩
          rw [hanyT] at hanyF; exact nomatch hanyF
      have h' := u4_of_structUsedLater_false (by rw [hnl]; exact ht) husedF
      simpa only [Nat.add_zero] using h'
    let stP : NestState md :=
      { st1 with
        ctorNfs := st1.ctorNfs.push (nestCtorNf ctx prog (ctx.hiAt prog.length) us ds cv nds cur) }
    have hsubP : ∀ e ∈ st1.ctorNfs.toList, e ∈ stP.ctorNfs.toList := fun e he => by
      simp only [stP, Array.toList_push]; exact List.mem_append_left _ he
    have he0P : nestCtorNf ctx prog (ctx.hiAt prog.length) us ds cv nds
        (Expr.mkAppN (.fvar idx hty) cur.getAppArgs) ∈ stP.ctorNfs.toList := by
      rw [← hcurEq]; simp only [stP, Array.toList_push]; exact List.mem_append_right _ List.mem_cons_self
    have hwalk : WalkedJ J W env ctx (· ∈ stP.ctorNfs.toList) prog us ds names holes (cv, nF) crest
        ty sC (ks.map (· == .ordinary)) nds idx hty cur.getAppArgs :=
      ⟨hcr', hO.infer env _ crest ty hP hinf, hO.sort env _ ty sC hP hsr,
        (htele hcurEq hargsOk hu4Ok).monoTbl hsubP,
        fun d hd => by
          obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hd
          exact List.all_eq_true.mp hndsMf pair hp,
        fun r hr => List.all_eq_true.mp hresMf r hr⟩
    have hstPush : StInv J W env ctx holes0 ctorss stP := by
      refine ⟨hst1.1.monoTbl hsubP, fun e he => ?_⟩
      simp only [stP, Array.toList_push, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact (hst1.2 e he).monoTbl hsubP
      · refine ⟨prog, us, ds, names, holes, (cv, nF), crest, ty, sC, ks.map (· == .ordinary), nds,
          idx, hty, cur.getAppArgs, hprog, hfr (cv, nF) List.mem_cons_self, hwalk, ?_⟩
        rw [← hcurEq]
    obtain ⟨hlR, hst2, hsubN2, hsubK2, hallR, hallR'⟩ := nestCtors_inv hO hP rfl hrec hprog
      (fun c hc => hfr c (List.mem_cons_of_mem _ hc)) hstPush hrest
    refine ⟨by simp [hlR], hst2,
      fun e he => hsubN2 e (hsubP e (hsubN1 e he)),
      fun key hk => hsubK2 key (hsubK1 key hk),
      fun c hc => ?_, fun ci c o hc ho => ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨crest, ty, sC, _, nds, idx, hty, cur.getAppArgs, hwalk.monoTbl hsubN2, hnl,
          hsubN2 _ he0P⟩
      · exact hallR c hc'
    · cases ci with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc ho
        subst hc; subst ho
        exact ⟨crest, ty, sC, _, nds, idx, hty, cur.getAppArgs, hwalk.monoTbl hsubN2, hnl,
          by rw [← hcurEq]⟩
      | succ ci' =>
        simp only [List.getElem?_cons_succ] at hc ho
        exact hallR' ci' c o hc ho

/-! ### Container frames (`nestContKey`, `nestCont`) -/

private theorem progHoleKeys_frame (ctx : NestCtx md) (wp : List (NestHole md))
    (grp : List (Key md × Expr md)) (us : List Level) (ds : List (Expr md)) (B : Nat) :
    progHoleKeys ctx ((grp.mapIdx fun _ (c, _) =>
      ({ key := ⟨c, us, ds⟩, base := B } : NestHole md)).reverse ++ wp) =
      progHoleKeys ctx wp ++ grp.map (fun g => (g.1, ds.length)) := by
  simp only [progHoleKeys, List.reverse_append, List.reverse_reverse, List.map_append,
    List.append_assoc]
  congr 2
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_mapIdx]

private theorem hiAt_frame (ctx : NestCtx md) (wp : List (NestHole md))
    (grp : List (Key md × Expr md)) (us : List Level) (ds : List (Expr md)) (B : Nat) :
    ctx.hiAt wp.length + grp.length = ctx.hiAt ((grp.mapIdx fun _ ((c, _) : Key md × Expr md) =>
      ({ key := ⟨c, us, ds⟩, base := B } : NestHole md)).reverse ++ wp).length := by
  simp only [NestCtx.hiAt, List.length_append, List.length_reverse, List.length_mapIdx]
  omega

private theorem nestHoleImg_eq_none_of_lt (ctx : NestCtx md) :
    ∀ (prog : List (NestHole md)) {i : Nat}, i < ctx.nP → nestHoleImg ctx prog i = none
  | [], i, hlt => by
    unfold nestHoleImg
    split
    · omega
    · rfl
  | _ :: rest, i, hlt => by
    unfold nestHoleImg
    have hne : i ≠ ctx.hiAt rest.length := by simp [NestCtx.hiAt]; omega
    rw [if_neg hne]
    exact nestHoleImg_eq_none_of_lt ctx rest hlt

private theorem nestHoleImg_eq_none_of_ge (ctx : NestCtx md) :
    ∀ (prog : List (NestHole md)) {i : Nat}, ctx.hiAt prog.length ≤ i → nestHoleImg ctx prog i = none
  | [], i, hge => by
    unfold nestHoleImg
    split
    · simp only [List.length_nil] at hge; omega
    · rfl
  | _ :: rest, i, hge => by
    unfold nestHoleImg
    have hgt : ctx.hiAt rest.length < i := by simp [NestCtx.hiAt] at hge ⊢; omega
    rw [if_neg (Nat.ne_of_gt hgt)]
    exact nestHoleImg_eq_none_of_ge ctx rest (Nat.le_of_lt hgt)

private theorem nestHoleImg_isSome (ctx : NestCtx md) :
    ∀ (prog : List (NestHole md)) {i : Nat}, ctx.nP ≤ i → i < ctx.hiAt prog.length →
      ∃ e, nestHoleImg ctx prog i = some e
  | [], i, hlo, hhi => by
    unfold nestHoleImg; rw [if_pos ⟨hlo, hhi⟩]; exact ⟨_, rfl⟩
  | _ :: rest, i, hlo, hhi => by
    unfold nestHoleImg
    by_cases heq : i = ctx.hiAt rest.length
    · rw [if_pos heq]; exact ⟨_, rfl⟩
    · rw [if_neg heq]
      have hlt : i < ctx.hiAt rest.length := by
        simp only [NestCtx.hiAt, List.length_cons] at hhi heq ⊢; omega
      exact nestHoleImg_isSome ctx rest hlo hlt

private theorem holeImgFn_progHoleImgs (ctx : NestCtx md) (prog : List (NestHole md)) :
    holeImgFn ctx.nP (progHoleImgs ctx prog) = nestHoleImg ctx prog := by
  funext i
  unfold holeImgFn
  by_cases hlo : ctx.nP ≤ i
  · rw [if_pos hlo]
    by_cases hhi : i < ctx.hiAt prog.length
    · have hlt : i - ctx.nP < (progHoleImgs ctx prog).length := by
        simp only [progHoleImgs, List.length_map, List.length_range]
        simp only [NestCtx.hiAt] at hhi; omega
      rw [List.getElem?_eq_getElem hlt]
      simp only [progHoleImgs, List.getElem_map, List.getElem_range]
      have hadd : ctx.nP + (i - ctx.nP) = i := Nat.add_sub_of_le hlo
      rw [hadd]
      obtain ⟨e, he⟩ := nestHoleImg_isSome ctx prog hlo hhi
      rw [he]; rfl
    · have hge : (progHoleImgs ctx prog).length ≤ i - ctx.nP := by
        simp only [progHoleImgs, List.length_map, List.length_range]
        simp only [NestCtx.hiAt] at hhi; omega
      rw [List.getElem?_eq_none hge]
      exact (nestHoleImg_eq_none_of_ge ctx prog (Nat.le_of_not_lt hhi)).symm
  · rw [if_neg hlo]
    exact (nestHoleImg_eq_none_of_lt ctx prog (Nat.lt_of_not_le hlo)).symm

private theorem progHoleImgs_nil (ctx : NestCtx md) :
    progHoleImgs ctx [] = rootHoleImgs ctx.names ctx.lps ctx.params := by
  apply List.ext_getElem
  · simp [progHoleImgs, rootHoleImgs]
  · intro k h1 h2
    have hk : k < ctx.names.length := by simpa [rootHoleImgs] using h2
    simp only [progHoleImgs, rootHoleImgs, List.getElem_map, List.getElem_range, nestHoleImg]
    have hc : ctx.nP ≤ ctx.nP + k ∧ ctx.nP + k < ctx.hiAt 0 := by
      simp only [NestCtx.hiAt]; omega
    rw [if_pos hc]
    simp only [Option.getD_some, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some]

private theorem replaceFVars_congr_fvarB {f g : Nat → Option (Expr md)} {bound : Nat}
    (hfg : ∀ i, i < bound → f i = g i) :
    ∀ {e : Expr md}, e.fvarB ≤ bound → e.replaceFVars f = e.replaceFVars g
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar i ty, hb => by
    have hi : i < bound := by rw [Expr.fvarB_eq] at hb; simp [Expr.fvarRange] at hb; omega
    simp [Expr.replaceFVars, hfg i hi]
  | .app a b, hb => by
    have ha : a.fvarB ≤ bound := by simp only [Expr.fvarB_eq, Expr.fvarRange] at hb ⊢; omega
    have hbb : b.fvarB ≤ bound := by simp only [Expr.fvarB_eq, Expr.fvarRange] at hb ⊢; omega
    simp only [Expr.replaceFVars, replaceFVars_congr_fvarB hfg ha, replaceFVars_congr_fvarB hfg hbb]
  | .lam t b _, hb | .forallE t b _, hb => by
    have ht : t.fvarB ≤ bound := by simp only [Expr.fvarB_eq, Expr.fvarRange] at hb ⊢; omega
    have hbb : b.fvarB ≤ bound := by simp only [Expr.fvarB_eq, Expr.fvarRange] at hb ⊢; omega
    simp only [Expr.replaceFVars, replaceFVars_congr_fvarB hfg ht, replaceFVars_congr_fvarB hfg hbb]
  | .letE t v b _, hb => by
    have ht : t.fvarB ≤ bound := by simp only [Expr.fvarB_eq, Expr.fvarRange] at hb ⊢; omega
    have hv : v.fvarB ≤ bound := by simp only [Expr.fvarB_eq, Expr.fvarRange] at hb ⊢; omega
    have hbb : b.fvarB ≤ bound := by simp only [Expr.fvarB_eq, Expr.fvarRange] at hb ⊢; omega
    simp only [Expr.replaceFVars, replaceFVars_congr_fvarB hfg ht, replaceFVars_congr_fvarB hfg hv,
      replaceFVars_congr_fvarB hfg hbb]
  | .proj _ _ x, hb => by
    have hx : x.fvarB ≤ bound := by simp only [Expr.fvarB_eq, Expr.fvarRange] at hb ⊢; omega
    simp only [Expr.replaceFVars, replaceFVars_congr_fvarB hfg hx]

private theorem nestHoleImg_append_lt (ctx : NestCtx md) (wp : List (NestHole md)) :
    ∀ (hs : List (NestHole md)) {i : Nat}, i < ctx.hiAt wp.length →
      nestHoleImg ctx (hs ++ wp) i = nestHoleImg ctx wp i
  | [], _, _ => rfl
  | _ :: hs, i, hlt => by
    simp only [List.cons_append, nestHoleImg]
    have hne : i ≠ ctx.hiAt (hs ++ wp).length := by
      simp only [NestCtx.hiAt, List.length_append] at hlt ⊢; omega
    rw [if_neg hne]
    exact nestHoleImg_append_lt ctx wp hs hlt

private theorem progHoleImgs_cons (ctx : NestCtx md) (h : NestHole md) (prog : List (NestHole md)) :
    progHoleImgs ctx (h :: prog) = progHoleImgs ctx prog ++
      [Expr.mkAppN (.const h.key.cname h.key.lvls)
        (h.key.ds.map (·.replaceFVarsMemo (nestHoleImg ctx prog)))] := by
  apply List.ext_getElem
  · simp [progHoleImgs]; omega
  · intro k h1 _
    have hk : k < ctx.names.length + (prog.length + 1) := by simpa [progHoleImgs] using h1
    by_cases hlt : k < ctx.names.length + prog.length
    · rw [List.getElem_append_left (by simpa [progHoleImgs] using hlt)]
      simp only [progHoleImgs, List.getElem_map, List.getElem_range, nestHoleImg]
      have hne : ctx.nP + k ≠ ctx.hiAt prog.length := by simp [NestCtx.hiAt]; omega
      rw [if_neg hne]
    · rw [List.getElem_append_right (by simpa [progHoleImgs] using Nat.le_of_not_lt hlt)]
      have h0 : k - (progHoleImgs ctx prog).length = 0 := by simp [progHoleImgs]; omega
      simp only [h0, List.getElem_cons_zero]
      simp only [progHoleImgs, List.getElem_map, List.getElem_range, nestHoleImg]
      have hiEq : ctx.nP + k = ctx.hiAt prog.length := by simp [NestCtx.hiAt]; omega
      rw [if_pos hiEq]
      rfl

private theorem mapIdx_frame_eq_map (us : List Level) (ds : List (Expr md)) (B : Nat)
    (grp : List (Key md × Expr md)) :
    (grp.mapIdx fun _ (c, _) => ({ key := ⟨c, us, ds⟩, base := B } : NestHole md)) =
      grp.map fun g => ({ key := ⟨g.1, us, ds⟩, base := B } : NestHole md) := by
  apply List.ext_getElem
  · simp
  · intro i _ _; simp

private theorem progHoleImgs_frame_go (ctx : NestCtx md) (us : List Level) (ds : List (Expr md))
    (B : Nat) :
    ∀ (grp : List (Key md × Expr md)) (wp : List (NestHole md)),
      (∀ d ∈ ds, d.fvarB ≤ ctx.hiAt wp.length) →
      progHoleImgs ctx ((grp.map fun g => ({ key := ⟨g.1, us, ds⟩, base := B } : NestHole md)).reverse ++ wp) =
        progHoleImgs ctx wp ++ grp.map fun g =>
          Expr.mkAppN (.const g.1 us)
            (ds.map (·.replaceFVarsMemo (holeImgFn ctx.nP (progHoleImgs ctx wp))))
  | [], wp, _ => by simp
  | g :: gs, wp, hds => by
    let h0 : NestHole md := ⟨⟨g.1, us, ds⟩, B⟩
    have hds1 : ∀ d ∈ ds, d.fvarB ≤ ctx.hiAt (h0 :: wp).length := fun d hd => by
      have := hds d hd; simp only [NestCtx.hiAt, List.length_cons] at this ⊢; omega
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [progHoleImgs_frame_go ctx us ds B gs (h0 :: wp) hds1, progHoleImgs_cons, List.append_assoc]
    congr 1
    simp only [List.singleton_append, h0]
    congr 1
    · congr 1
      apply List.map_congr_left
      intro d _
      rw [holeImgFn_progHoleImgs]
    · apply List.map_congr_left
      intro g' _
      congr 1
      apply List.map_congr_left
      intro d hd
      rw [Expr.replaceFVarsMemo_eq, Expr.replaceFVarsMemo_eq, ← progHoleImgs_cons ctx h0 wp,
        holeImgFn_progHoleImgs, holeImgFn_progHoleImgs]
      exact replaceFVars_congr_fvarB (fun i hi => nestHoleImg_append_lt ctx wp [h0] hi) (hds d hd)

private theorem progHoleImgs_frame (ctx : NestCtx md) (wp : List (NestHole md))
    (grp : List (Key md × Expr md)) (us : List Level) (ds : List (Expr md)) (B : Nat)
    (hds : ∀ d ∈ ds, d.fvarB ≤ ctx.hiAt wp.length) :
    progHoleImgs ctx ((grp.mapIdx fun _ (c, _) =>
      ({ key := ⟨c, us, ds⟩, base := B } : NestHole md)).reverse ++ wp) =
      progHoleImgs ctx wp ++ grp.map fun g =>
        Expr.mkAppN (.const g.1 us)
          (ds.map (·.replaceFVarsMemo (holeImgFn ctx.nP (progHoleImgs ctx wp)))) := by
  rw [mapIdx_frame_eq_map]
  exact progHoleImgs_frame_go ctx us ds B grp wp hds

private theorem zip_map_fst_snd_pos {α β : Type} :
    ∀ (xs : List (α × β)), (xs.map Prod.fst).zip (xs.map Prod.snd) = xs
  | [] => rfl
  | _ :: rest => congrArg (_ :: ·) (zip_map_fst_snd_pos rest)

theorem nestContKey_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {ctx : NestCtx md} (hfind : ctx.find? = env.find?) {holes0 : List (Expr md)}
    {ctorss : List (List (ConstantVal md × Nat))}
    {rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      m (NestFieldKind × Expr md × NestState md)}
    (hrec : ∀ prog', RecOk X J W env ctx holes0 ctorss rec prog')
    {prog : List (NestHole md)} {kb : Nat} {n : Key md} {us : List Level} {ds : List (Expr md)}
    {nPc nI : Nat} {cty : Expr md} {st : NestState md} {k : NestFieldKind} {st' : NestState md}
    (hdsB : ∀ d ∈ ds, d.bvarB = 0 ∧ d.fvarB ≤ ctx.hiAt prog.length)
    (hinst : (nestInstType ctx (ctx.hiAt prog.length) ⟨n, us, ds⟩ : m (Nat × Expr md)) =
      X.ok (nI, cty))
    (hprog : NestProgOk J env ctx prog)
    (hst : StInv J W env ctx holes0 ctorss st)
    (h : nestContKey ctx ops env rec prog kb n us ds nPc cty st = X.ok (k, st')) :
    StInv J W env ctx holes0 ctorss st' ∧
    (∀ e ∈ st.ctorNfs.toList, e ∈ st'.ctorNfs.toList) ∧
    (∀ key ∈ st.keys.toList, key ∈ st'.keys.toList) ∧
    ((∀ d ∈ ds, d.fvarB ≤ ctx.hiAt 0) → (⟨n, us, ds⟩ : NestKey md) ∈ st'.keys.toList) ∧
    (∃ b, k = .nested b) ∧
    ∃ (wpKeys : List (Key md × Nat)) (wpImgs : List (Expr md)) (grp : List (Key md × Expr md))
      (ctors : List (ConstantVal md × Nat)),
      ((wpKeys = progHoleKeys ctx prog ∧ wpImgs = progHoleImgs ctx prog) ∨
        (wpKeys = ctx.names.map (·, ctx.nP) ∧ wpImgs = rootHoleImgs ctx.names ctx.lps ctx.params)) ∧
      (∀ d ∈ ds, d.fvarB ≤ ctx.nP + wpKeys.length) ∧
      n ∈ grp.map (·.1) ∧
      ContFrameJ J W env (posCtxOf ctx) (rootHoleImgs ctx.names ctx.lps ctx.params)
        (· ∈ st'.ctorNfs.toList) wpKeys wpImgs us ds grp ctors := by
  unfold nestContKey at h
  by_cases hact : st.active.contains ⟨n, us, ds⟩ = true
  · simp only [if_pos hact] at h; exact absurd h (X.throw_ne _ _)
  simp only [if_neg hact] at h
  by_cases hhit : (ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) && st.keys.contains ⟨n, us, ds⟩) = true
  · simp only [if_pos hhit] at h
    have h' := X.pure_ok h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    obtain ⟨hp0, hmemK⟩ := Bool.and_eq_true _ _ |>.mp hhit
    have hmemL : (⟨n, us, ds⟩ : NestKey md) ∈ st.keys.toList := by simpa using hmemK
    obtain ⟨grp, ctors, hnm, hfr⟩ := hst.1 _ hmemL
    refine ⟨hst, fun _ he => he, fun _ hk => hk, fun _ => hmemL, ⟨_, rfl⟩,
      ctx.names.map (·, ctx.nP), rootHoleImgs ctx.names ctx.lps ctx.params, grp, ctors,
      Or.inr ⟨rfl, rfl⟩, fun d hd => ?_, hnm, hfr⟩
    have := of_decide_eq_true (List.all_eq_true.mp hp0 d hd)
    simpa [NestCtx.hiAt] using this
  simp only [if_neg hhit] at h
  unfold nestContNew at h
  simp only at h
  obtain ⟨grp, hgrow, h⟩ := X.bind_ok h
  obtain ⟨stF, hframe, h⟩ := X.bind_ok h
  have h' := X.pure_ok h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  -- the walk stack
  have hwpC : nestWalkStack ctx prog ds = [] ∨ nestWalkStack ctx prog ds = prog := by
    unfold nestWalkStack; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hwpAll : ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) = true → nestWalkStack ctx prog ds = [] := by
    intro hall; unfold nestWalkStack; rw [if_pos hall]
  have hwpDs : ∀ d ∈ ds, d.bvarB = 0 ∧ d.fvarB ≤ ctx.hiAt (nestWalkStack ctx prog ds).length := by
    intro d hd
    refine ⟨(hdsB d hd).1, ?_⟩
    unfold nestWalkStack; split
    · rename_i hall0
      exact of_decide_eq_true (List.all_eq_true.mp hall0 d hd)
    · exact (hdsB d hd).2
  have hwpLe : ctx.hiAt (nestWalkStack ctx prog ds).length ≤ ctx.hiAt prog.length := by
    rcases hwpC with h0 | h0 <;> rw [h0] <;> simp [NestCtx.hiAt]
  have hwpOk : NestProgOk J env ctx (nestWalkStack ctx prog ds) := by
    rcases hwpC with h0 | h0 <;> rw [h0]
    · exact .nil
    · exact hprog
  generalize hwp : nestWalkStack ctx prog ds = wp at hgrow hframe hwpC hwpAll hwpDs hwpLe hwpOk
  -- the container's own instance
  obtain ⟨cvC, capsC, sC, ibsC, hfC, hlvC, hipC, hpbC, _, hibsC, hsortC⟩ :=
    nestInstType_inv hfind hinst
  -- the group
  obtain ⟨hgrpNames, hgrpMem⟩ := nestGrowGroup_inv hfind hgrow
  have hgrpNamesEq : grp.map (·.1) = n :: ((capsC.all.eraseDups).filter (· != n)) := by
    rw [hgrpNames]
    simp [nestFrameMates, nestBlockOf, hfind, hfC]
  have hgrpJ : NestGroupJ env (posCtxOf ctx) (ctx.hiAt wp.length) us ds grp := by
    refine ⟨⟨n, cvC, capsC, hfC, hgrpNamesEq⟩, fun i hi => ?_⟩
    rcases hgrpMem grp[i] (List.getElem_mem hi) with hhead | hmate
    · simp only [List.mem_singleton] at hhead
      rw [hhead]
      refine ⟨cvC, capsC, sC, ibsC, hfC, hlvC, hipC, hpbC, fun b hb => ?_, hsortC⟩
      obtain ⟨h1, h2⟩ := hibsC b hb
      exact ⟨h1, noFvarIn_mono hwpLe h2⟩
    · exact hmate
  -- the frame
  unfold nestFrame at hframe
  obtain ⟨tyF, hinfF, hframe⟩ := X.bind_ok hframe
  obtain ⟨ctorsG, hctorsG, hframe⟩ := X.bind_ok hframe
  obtain ⟨⟨_, stF'⟩, hctWalk, hframe⟩ := X.bind_ok hframe
  obtain rfl := X.pure_ok hframe
  obtain ⟨hcovG, horgG, hallG⟩ := nestGroupCtors_inv hfind hctorsG
  have hfrAll : ∀ c ∈ ctorsG, NestFrameOk env ctx holes0 ctorss
      ((grp.mapIdx fun _ (c, _) =>
        ({ key := ⟨c, us, ds⟩, base := ctx.hiAt wp.length } : NestHole md)).reverse ++ wp)
      us ds (grp.map (·.1))
      (grp.mapIdx fun i (_, ty) => Expr.fvar (ctx.hiAt wp.length + i) ty) c := by
    intro c hc
    refine Or.inr ⟨wp, grp, rfl, rfl, rfl, hgrpJ, ?_⟩
    obtain ⟨c', hc', cvG, capsG, hfG, cn, hcn, nPc', hfn, hent⟩ := horgG c hc
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc'
    exact ⟨g, hg, cvG, capsG, hfG, cn, hcn, nPc', hfn, hent⟩
  obtain ⟨_, hstF, hsubNF, hsubKF, hwalk, _⟩ := nestCtors_inv hO hP (hiAt_frame ctx wp grp us ds _)
    (rec := fun _ => rec) (fun _ => hrec _) (.frame hwpOk hwpDs hgrpJ (hO.infer env _ _ tyF hP hinfF))
    hfrAll (by exact hst) hctWalk
  have hhiWp := progHoleKeys_hi ctx wp
  have hframeJ : ContFrameJ J W env (posCtxOf ctx) (rootHoleImgs ctx.names ctx.lps ctx.params)
      (· ∈ stF'.ctorNfs.toList) (progHoleKeys ctx wp) (progHoleImgs ctx wp) us ds grp ctorsG := by
    refine ⟨by rw [hhiWp]; exact hgrpJ,
      fun g hg cn hcn cvCj nFj => hcovG g.1 (List.mem_map_of_mem hg) cn hcn cvCj _ nFj, ?_,
      ⟨tyF, by rw [hhiWp]; exact hO.infer env _ _ tyF hP hinfF⟩,
      fun g hg => hallG g.1 (List.mem_map_of_mem hg)⟩
    intro c hc
    obtain ⟨crest, tyC, sC', ords, nds, idx, hty, resArgs,
      ⟨hcr, hinf, hsr, hpt, hdm, hrm⟩, hnl, hinTbl⟩ := hwalk c hc
    let prog' : List (NestHole md) :=
      (grp.mapIdx fun _ ((c, _) : Key md × Expr md) =>
        ({ key := ⟨c, us, ds⟩, base := ctx.hiAt wp.length } : NestHole md)).reverse ++ wp
    have hnfEq : nestCtorNf ctx prog' (ctx.hiAt prog'.length) us ds c.1 nds
        (Expr.mkAppN (.fvar idx hty) resArgs) =
        ⟨c.1.name, us, ds.map (·.replaceFVarsMemo (holeImgFn ctx.nP (progHoleImgs ctx wp))),
          (closeTelescope ((nds.map Prod.fst).zip (nds.map Prod.snd))
            (ctx.nP + (progHoleKeys ctx wp).length + grp.length)
            (Expr.mkAppN (.fvar idx hty) resArgs)).replaceFVarsMemo
              (holeImgFn ctx.nP (progHoleImgs ctx wp ++ grp.map fun g =>
                Expr.mkAppN (.const g.1 us)
                  (ds.map (·.replaceFVarsMemo (holeImgFn ctx.nP (progHoleImgs ctx wp))))))⟩ := by
      unfold nestCtorNf
      simp only [prog']
      rw [zip_map_fst_snd_pos, ← hiAt_frame ctx wp grp us ds, ← hhiWp]
      congr 1
      · apply List.map_congr_left
        intro d hd
        rw [Expr.replaceFVarsMemo_eq, Expr.replaceFVarsMemo_eq, holeImgFn_progHoleImgs]
        exact replaceFVars_congr_fvarB (fun i hi => nestHoleImg_append_lt ctx wp _ hi) (hwpDs d hd).2
      · rw [← holeImgFn_progHoleImgs, progHoleImgs_frame ctx wp grp us ds _ (fun d hd => (hwpDs d hd).2)]; rfl
    rw [← hiAt_frame ctx wp grp us ds] at hinf hsr hpt
    rw [progHoleKeys_frame, progHoleImgs_frame ctx wp grp us ds _ (fun d hd => (hwpDs d hd).2)] at hpt
    rw [← hhiWp] at hcr hinf hsr hpt
    rw [hnfEq] at hinTbl
    exact .mk hcr hinf hsr hpt hdm hrm (by rw [List.length_map, hnl]) hinTbl
  have hnMem : ∃ ty0, (n, ty0) ∈ grp := by
    have hmem : n ∈ grp.map (·.1) := by rw [hgrpNamesEq]; exact List.mem_cons_self
    obtain ⟨⟨c0, ty0⟩, hg, hc0⟩ := List.mem_map.mp hmem
    dsimp only at hc0
    subst hc0
    exact ⟨ty0, hg⟩
  refine ⟨⟨?_, hstF.2⟩, hsubNF, ?_, ?_, ⟨_, rfl⟩,
    progHoleKeys ctx wp, progHoleImgs ctx wp, grp, ctorsG, ?_, ?_, ?_, hframeJ⟩
  · -- keys invariant
    show ∀ key ∈ (if ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) = true then
        nestAcceptGroup us ds grp stF'.keys else stF'.keys).toList, _
    by_cases hall0 : ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) = true
    · rw [if_pos hall0]
      have hwpNil : wp = [] := hwpAll hall0
      subst hwpNil
      refine nestAcceptGroup_inv grp stF'.keys hstF.1 fun g hg => ?_
      refine ⟨grp, ctorsG, List.mem_map_of_mem hg, ?_⟩
      have := hframeJ
      rw [progHoleKeys_nil, progHoleImgs_nil] at this
      exact this
    · rw [if_neg hall0]; exact hstF.1
  · -- keys monotonicity
    intro key hk
    show key ∈ (if ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) = true then
        nestAcceptGroup us ds grp stF'.keys else stF'.keys).toList
    by_cases hall0 : ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) = true
    · rw [if_pos hall0]
      exact nestAcceptGroup_mono grp stF'.keys key (hsubKF key hk)
    · rw [if_neg hall0]; exact hsubKF key hk
  · -- self membership when ds are root-scoped
    intro hds0
    have hall0 : ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) = true :=
      List.all_eq_true.mpr fun d hd => decide_eq_true (hds0 d hd)
    show (⟨n, us, ds⟩ : NestKey md) ∈ (if ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) = true then
        nestAcceptGroup us ds grp stF'.keys else stF'.keys).toList
    rw [if_pos hall0]
    obtain ⟨ty0, hg0⟩ := hnMem
    exact nestAcceptGroup_mem_self grp stF'.keys (n, ty0) hg0
  · rcases hwpC with rfl | rfl
    · exact Or.inr ⟨progHoleKeys_nil ctx, progHoleImgs_nil ctx⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · intro d hd
    rw [progHoleKeys_hi']; exact (hwpDs d hd).2
  · rw [hgrpNamesEq]; exact List.mem_cons_self

theorem nestCont_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {ctx : NestCtx md} (hfind : ctx.find? = env.find?) {holes0 : List (Expr md)}
    {ctorss : List (List (ConstantVal md × Nat))}
    {rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      m (NestFieldKind × Expr md × NestState md)}
    (hrec : ∀ prog', RecOk X J W env ctx holes0 ctorss rec prog')
    {prog : List (NestHole md)} {dep kb : Nat} {e w : Expr md} {n : Key md} {us : List Level}
    {st : NestState md} {k : NestFieldKind} {st' : NestState md}
    (hw : W env dep e w) (hfn : w.getAppFn = .const n us) (hnm : ctx.names.contains n = false)
    (hprog : NestProgOk J env ctx prog)
    (hst : StInv J W env ctx holes0 ctorss st)
    (h : nestCont ctx ops env rec prog kb n us w.getAppArgs st = X.ok (k, st')) :
    PosFieldRunJ J W env (posCtxOf ctx) (rootHoleImgs ctx.names ctx.lps ctx.params)
      (· ∈ st'.ctorNfs.toList) (progHoleKeys ctx prog) (progHoleImgs ctx prog) dep e w ∧
    k ≠ .ordinary ∧ StInv J W env ctx holes0 ctorss st' ∧
    (∀ e ∈ st.ctorNfs.toList, e ∈ st'.ctorNfs.toList) ∧
    (∀ key ∈ st.keys.toList, key ∈ st'.keys.toList) := by
  unfold nestCont at h
  obtain ⟨⟨nPcQ, ctorsQ⟩, hq, h⟩ := X.bind_ok h
  have hq' := X.unwrapOr_ok hq
  simp only at h
  split at h
  · exact absurd h (X.throw_bind_ne _ _ _)
  rename_i hargsCond
  split at h
  · exact absurd h (X.throw_bind_ne _ _ _)
  rename_i hnotQuot
  split at h
  case isFalse => exact absurd h (X.throw_bind_ne _ _ _)
  rename_i hpArgsOk
  obtain ⟨⟨nI, cty⟩, hinst, h⟩ := X.bind_ok h
  simp only at h
  split at h
  case isFalse => exact absurd h (X.throw_bind_ne _ _ _)
  rename_i hlenEq
  have hcond : ¬ w.getAppArgs.length < nPcQ ∧
      ∀ x ∈ w.getAppArgs.drop nPcQ,
        x.nestOccMemo ctx.names ctx.nP (ctx.hiAt prog.length) = false := by
    simpa using hargsCond
  obtain ⟨hge, hiArgsNo⟩ := hcond
  have hleLen : nPcQ ≤ w.getAppArgs.length := Nat.le_of_not_lt hge
  have hnotQuotNe : n ≠ quotName := fun heq => hnotQuot (by simp [heq])
  have hpScope : ∀ d ∈ w.getAppArgs.take nPcQ,
      d.bvarB = 0 ∧ d.fvarB ≤ ctx.hiAt prog.length := by
    intro d hd
    have := List.all_eq_true.mp hpArgsOk d hd
    simpa using this
  obtain ⟨cvC, capsC, sC, ibsC, hfC, hlvC, hipC, hpbC, hnI, _, _⟩ := nestInstType_inv hfind hinst
  obtain ⟨hst', hsubN, hsubK, _, ⟨b, rfl⟩, wpKeys, wpImgs, grp, ctors, hwpC, hdsWp, hnmG,
    hgrpJ, hcov, hct, hinfF, hallG⟩ :=
    nestContKey_inv hO hP hfind hrec hpScope hinst hprog hst h
  have hwEq : w = Expr.mkAppN (.const n us)
      (w.getAppArgs.take nPcQ ++ w.getAppArgs.drop nPcQ) := by
    rw [List.take_append_drop, ← hfn]; exact (Expr.mkAppN_getApp w).symm
  have hW' : W env dep e (Expr.mkAppN (.const n us)
      (w.getAppArgs.take nPcQ ++ w.getAppArgs.drop nPcQ)) := by
    rw [← hwEq]; exact hw
  obtain ⟨⟨C₀, cvC₀, caps₀, hf₀, hgn⟩, hgm⟩ := hgrpJ
  -- the container's parameter count (`nestContainer`) and group ctor presence
  have hnpc : ∃ csC, capsC.ctors.mapM (fun n' => (env.find? n').bind (nestCtorEntry n)) = some csC ∧
      (match csC with
        | [] => (w.getAppArgs.take nPcQ).length = capsC.nparams
        | (_, nPc', _) :: _ => nPc' = (w.getAppArgs.take nPcQ).length) ∧
      (∀ g ∈ grp, ∀ cvM capsM, env.find? g.1 = some (.indInfo cvM capsM) →
        ∀ cn ∈ capsM.ctors, ∃ cvCj nPc' nFj,
          env.find? cn = some (.ctorInfo cvCj nPc' nFj) ∧
          nestCtorEntry g.1 (.ctorInfo cvCj nPc' nFj) = some (cvCj, nPc', nFj)) := by
    obtain ⟨cvG, capsG, csC, hfG, hmapG, _, hm⟩ := nestContainer_spec hfind hq'
    rw [hfC] at hfG
    simp only [Option.some.injEq, ConstantInfo.indInfo.injEq] at hfG
    obtain ⟨rfl, rfl⟩ := hfG
    rw [List.length_take_of_le hleLen]
    exact ⟨csC, hmapG, hm, hallG⟩
  -- the index arity against the container's group entry
  have harity : ∃ (iC : Nat) (hiC : iC < grp.length), grp[iC].1 = n ∧
      (w.getAppArgs.drop nPcQ).length = grp[iC].2.piBinders.1.length := by
    obtain ⟨g, hg, hgn'⟩ := List.mem_map.mp hnmG
    obtain ⟨iC, hiC, hgi⟩ := List.getElem_of_mem hg
    refine ⟨iC, hiC, by rw [hgi]; exact hgn', ?_⟩
    obtain ⟨cvM, capsM, sM, ibsM, hfM, _, hipM, hpbM, _, _⟩ := hgm iC hiC
    have hgi1 : grp[iC].1 = n := by rw [hgi]; exact hgn'
    rw [hgi1, hfC] at hfM
    simp only [Option.some.injEq, ConstantInfo.indInfo.injEq] at hfM
    obtain ⟨rfl, rfl⟩ := hfM
    rw [hipC] at hipM
    have hcty : grp[iC].2 = cty := (Option.some.inj hipM).symm
    rw [hcty, hpbC, List.length_drop]
    show w.getAppArgs.length - nPcQ = ibsC.length
    have hl := beq_iff_eq.mp hlenEq
    omega
  have hcont := PosFieldRunJ.cont
    (rootImgs := rootHoleImgs ctx.names ctx.lps ctx.params)
    (inTbl := (· ∈ st'.ctorNfs.toList))
    (holeKeys := progHoleKeys ctx prog) (wpKeys := wpKeys)
    (holeImgs := progHoleImgs ctx prog) (wpImgs := wpImgs)
    (nPc := (w.getAppArgs.take nPcQ).length) hW' hfC hnotQuotNe hnm rfl hlvC
    (fun a ha => scansJ (nestOccMemo_false_scans (hiArgsNo a ha)))
    (fun d hd => ⟨(hpScope d hd).1, by rw [progHoleKeys_hi]; exact (hpScope d hd).2⟩)
    hwpC hdsWp
    ⟨C₀, cvC₀, caps₀, hf₀, hnmG, hgn⟩ hgm hcov hct hnpc harity hinfF
  rw [← hwEq] at hcont
  exact ⟨hcont, (fun hc => nomatch hc), hst', hsubN, hsubK⟩

/-! ### The unified walk (`nestPos`) -/

theorem nestPos_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {ctx : NestCtx md} (hfind : ctx.find? = env.find?) (hpl : ctx.params.length = ctx.nP)
    {holes0 : List (Expr md)} {ctorss : List (List (ConstantVal md × Nat))} :
    ∀ (fuel : Nat) (prog : List (NestHole md)),
      RecOk X J W env ctx holes0 ctorss (nestPos ops env ctx fuel) prog
  | 0, prog => by
    intro _ dep kb e st k nf st' _ h
    unfold nestPos at h
    exact absurd h (X.throw_ne _ _)
  | fuel + 1, prog => by
    intro hprog dep kb e st k nf st' hst h
    unfold nestPos at h
    simp only at h
    obtain ⟨w, hw, h⟩ := X.bind_ok h
    have hW := hO.whnf env dep e w hP hw
    by_cases hno : (!w.nestOccMemo ctx.names ctx.nP (ctx.hiAt prog.length)) = true
    · simp only [if_pos hno] at h
      have h' := X.pure_ok h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      have hwS := nestOccMemo_false_scans (bang_eq_true_eq_false hno)
      by_cases he : e.nestOccMemo ctx.names ctx.nP (ctx.hiAt prog.length) = true
      · simp only [if_pos he]
        have hS := scansJ (prog := prog) hwS
        exact ⟨.const (Or.inr hW) hS.1 hS.2, fun _ => hwS, hst, fun _ h => h, fun _ h => h⟩
      · simp only [if_neg he]
        have heS := nestOccMemo_false_scans (not_eq_true_eq_false he)
        have hS := scansJ (prog := prog) heS
        exact ⟨.const (Or.inl rfl) hS.1 hS.2, fun _ => heS, hst, fun _ h => h, fun _ h => h⟩
    simp only [if_neg hno] at h
    split at h
    · -- `∀`
      rename_i a b bm
      by_cases haOcc : a.nestOccMemo ctx.names ctx.nP (ctx.hiAt prog.length) = true
      · simp only [if_pos haOcc] at h; exact absurd h (X.throw_bind_ne _ _ _)
      simp only [if_neg haOcc, pure_bind] at h
      obtain ⟨⟨k', nb, st1⟩, hrec, h⟩ := X.bind_ok h
      have h' := X.pure_ok h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      have haS := nestOccMemo_false_scans (not_eq_true_eq_false haOcc)
      have haJ := scansJ (prog := prog) haS
      obtain ⟨hfd, hord, hst1, hsubN1, hsubK1⟩ :=
        nestPos_inv hO hP hfind hpl fuel prog hprog (dep + 1) (kb + 1)
          (b.instantiate1 (.fvar dep a)) st k' nb st1 hst hrec
      refine ⟨.pi hW haJ.1 haJ.2 hfd, fun hko => ?_, hst1, hsubN1, hsubK1⟩
      obtain ⟨hbMf, hbNf⟩ := hord hko
      exact ⟨by simp [Expr.memberFree, haS.1, memberFree_abstract1 dep nb 0 hbMf],
        by simp [Expr.noFvarIn, haS.2, noFvarIn_abstract1 dep nb 0 hbNf]⟩
    · -- heads
      split at h
      · -- hole application
        rename_i i hty hfn
        split at h
        · rename_i hole hha
          split at h
          · rename_i hcond
            have h' := X.pure_ok h
            simp only [Prod.mk.injEq] at h'
            obtain ⟨rfl, rfl, rfl⟩ := h'
            obtain ⟨hargsNo, harity⟩ := Bool.and_eq_true _ _ |>.mp hcond
            obtain ⟨hle, hmemK⟩ := nestHoleAt_keys hpl hha
            have hwEq : w = Expr.mkAppN (.fvar i hty) w.getAppArgs := by
              rw [← hfn]; exact (Expr.mkAppN_getApp w).symm
            have hW' : W env dep e (Expr.mkAppN (.fvar i hty) w.getAppArgs) := by
              rw [← hwEq]; exact hW
            have harityEq : w.getAppArgs.length + hole.key.ds.length =
                (match env.find? hole.key.cname with
                 | some (.indInfo cv _) => cv.type.piBinders.1.length
                 | _ => 0) := by
              have := beq_iff_eq.mp harity
              unfold nestArity at this; rw [hfind] at this; exact this
            have hhole := PosFieldRunJ.hole (W := W) (J := J) (ctx := posCtxOf ctx)
              (rootImgs := rootHoleImgs ctx.names ctx.lps ctx.params)
              (inTbl := (· ∈ st.ctorNfs.toList))
              (holeKeys := progHoleKeys ctx prog) (holeImgs := progHoleImgs ctx prog)
              hW' hle hmemK harityEq
              (fun a ha => scansJ_of_not (List.all_eq_true.mp hargsNo a ha))
            rw [← hwEq] at hhole
            refine ⟨hhole, fun hord => ?_, hst, fun _ h => h, fun _ h => h⟩
            revert hord
            split
            · split <;> exact fun hc => nomatch hc
            · exact fun hc => nomatch hc
          · exact absurd h (X.throw_ne _ _)
        · exact absurd h (X.throw_ne _ _)
      · -- container application
        rename_i n us hfn
        by_cases hmem : ctx.names.contains n = true
        · simp only [if_pos hmem] at h; exact absurd h (X.throw_bind_ne _ _ _)
        simp only [if_neg hmem, pure_bind] at h
        obtain ⟨⟨k', st1⟩, hcont, h⟩ := X.bind_ok h
        have h' := X.pure_ok h
        simp only [Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl, rfl⟩ := h'
        obtain ⟨hpos, hne, hst1, hsubN1, hsubK1⟩ := nestCont_inv hO hP hfind
          (fun prog' => nestPos_inv hO hP hfind hpl fuel prog') hW hfn
          (not_eq_true_eq_false hmem) hprog hst hcont
        exact ⟨hpos, fun hk => absurd hk hne, hst1, hsubN1, hsubK1⟩
      · exact absurd h (X.throw_ne _ _)

/-! ### The root frame and the outside seeds -/

theorem nestRoot_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {ctx : NestCtx md} (hfind : ctx.find? = env.find?) (hpl : ctx.params.length = ctx.nP)
    {holes0 : List (Expr md)} {ctorss : List (List (ConstantVal md × Nat))} :
    ∀ {css : List (List (ConstantVal md × Nat))} {st : NestState md}
      {outs : List (List (List NestFieldKind × Expr md))} {st' : NestState md},
      (∀ cs ∈ css, cs ∈ ctorss) →
      StInv J W env ctx holes0 ctorss st →
      nestRoot ops env ctx holes0 css st = X.ok (outs, st') →
      outs.length = css.length ∧ StInv J W env ctx holes0 ctorss st' ∧
      (∀ e ∈ st.ctorNfs.toList, e ∈ st'.ctorNfs.toList) ∧
      ∀ (mi : Nat) (cs : List (ConstantVal md × Nat)) (os : List (List NestFieldKind × Expr md)),
        css[mi]? = some cs → outs[mi]? = some os →
        os.length = cs.length ∧
        ∀ (ci : Nat) (c : ConstantVal md × Nat) (o : List NestFieldKind × Expr md),
          cs[ci]? = some c → os[ci]? = some o →
          ∃ crest tyC sC ords nds idx hty resArgs,
            WalkedJ J W env ctx (· ∈ st'.ctorNfs.toList) [] (ctx.lps.map .param) ctx.params
              ctx.names holes0 c crest tyC sC ords nds idx hty resArgs ∧
            nds.length = c.2 ∧
            o.2 = closeTelescope nds (ctx.hiAt 0) (Expr.mkAppN (.fvar idx hty) resArgs)
  | [], st, outs, st', _, hst, h => by
    unfold nestRoot at h
    have h' := X.pure_ok h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨rfl, hst, fun _ h => h, fun _ _ _ hc => nomatch hc⟩
  | cs :: css, st, outs, st', hsub, hst, h => by
    unfold nestRoot at h
    obtain ⟨⟨o, st1⟩, hc1, h⟩ := X.bind_ok h
    obtain ⟨⟨os, st2⟩, hrest, h⟩ := X.bind_ok h
    have h' := X.pure_ok h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    have hfr : ∀ c ∈ cs, NestFrameOk env ctx holes0 ctorss [] (ctx.lps.map .param) ctx.params
        ctx.names holes0 c := fun c hc =>
      Or.inl ⟨rfl, rfl, rfl, rfl, rfl, cs, hsub cs List.mem_cons_self, hc⟩
    obtain ⟨hl1, hst1, hsubN1, _, _, hall1'⟩ := nestCtors_inv hO hP (prog := []) rfl
      (rec := fun crest => nestPos ops env ctx (whnfWalkFuel crest))
      (fun crest => nestPos_inv hO hP hfind hpl (whnfWalkFuel crest) []) .nil hfr hst hc1
    obtain ⟨hlR, hst2, hsubN2, hallR⟩ :=
      nestRoot_inv hO hP hfind hpl (fun cs' hcs' => hsub cs' (List.mem_cons_of_mem _ hcs'))
        hst1 hrest
    refine ⟨by simp [hlR], hst2, fun e he => hsubN2 e (hsubN1 e he), fun mi cs' os' hcs hos => ?_⟩
    cases mi with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hcs hos
      subst hcs; subst hos
      refine ⟨hl1, fun ci c o hc ho => ?_⟩
      obtain ⟨crest, tyC, sC, ords, nds, idx, hty, resArgs, hw1, hnl, ho2⟩ := hall1' ci c o hc ho
      exact ⟨crest, tyC, sC, ords, nds, idx, hty, resArgs, hw1.monoTbl hsubN2, hnl, ho2⟩
    | succ mi' =>
      simp only [List.getElem?_cons_succ] at hcs hos
      exact hallR mi' cs' os' hcs hos

/-- **`nestSeeds` preserves the walk-state invariant, grows `ctorNfs` monotonically, and
records every seed key in `st'.keys` with its validated parameter bounds.** -/
theorem nestSeeds_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {ctx : NestCtx md} (hfind : ctx.find? = env.find?) (hpl : ctx.params.length = ctx.nP)
    {holes0 : List (Expr md)} {ctorss : List (List (ConstantVal md × Nat))} :
    ∀ {seeds : List (NestKey md × Nat)} {st st' : NestState md},
      StInv J W env ctx holes0 ctorss st →
      nestSeeds ops env ctx seeds st = X.ok st' →
      StInv J W env ctx holes0 ctorss st' ∧
      (∀ e ∈ st.ctorNfs.toList, e ∈ st'.ctorNfs.toList) ∧
      (∀ key ∈ st.keys.toList, key ∈ st'.keys.toList) ∧
      ∀ s ∈ seeds,
        (∀ d ∈ s.1.ds, d.bvarB = 0 ∧ d.fvarB ≤ ctx.hiAt 0 ∧ d.memberFree ctx.names = true) ∧
        s.1 ∈ st'.keys.toList
  | [], st, st', hst, h => by
    unfold nestSeeds at h
    obtain rfl := X.pure_ok h
    exact ⟨hst, fun _ h => h, fun _ h => h, fun _ hs => nomatch hs⟩
  | (key, nPc) :: ks, st, st', hst, h => by
    unfold nestSeeds at h
    simp only at h
    by_cases hdsOk : (key.ds.all (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt 0) &&
        key.ds.all (fun x => x.memberFree ctx.names)) = true
    case neg => simp only [hdsOk, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
    simp only [hdsOk, ↓reduceIte, pure_bind] at h
    obtain ⟨hbf, hmf⟩ := Bool.and_eq_true _ _ |>.mp hdsOk
    have hdsProp : ∀ d ∈ key.ds, d.bvarB = 0 ∧ d.fvarB ≤ ctx.hiAt 0 ∧
        d.memberFree ctx.names = true := fun d hd => by
      have h1 := List.all_eq_true.mp hbf d hd
      have h2 := List.all_eq_true.mp hmf d hd
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      exact ⟨h1.1, h1.2, h2⟩
    obtain ⟨⟨nI, cty⟩, hinst, h⟩ := X.bind_ok h
    obtain ⟨⟨k1, st1⟩, hck, h⟩ := X.bind_ok h
    obtain ⟨hst1, hsubN1, hsubK1, hself1, _⟩ :=
      nestContKey_inv hO hP hfind (fun prog' => nestPos_inv hO hP hfind hpl _ prog')
        (prog := []) (n := key.cname) (us := key.lvls) (ds := key.ds)
        (fun d hd => ⟨(hdsProp d hd).1, (hdsProp d hd).2.1⟩) hinst .nil hst hck
    obtain ⟨hst2, hsubN2, hsubK2, hallR⟩ := nestSeeds_inv hO hP hfind hpl hst1 h
    refine ⟨hst2, fun e he => hsubN2 e (hsubN1 e he), fun k hk => hsubK2 k (hsubK1 k hk),
      fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact ⟨hdsProp, hsubK2 _ (hself1 fun d hd => (hdsProp d hd).2.1)⟩
    · exact hallR s hs'

/-! ## Section 4: `checkBlockPositivity` -/

private theorem zip_map_fst_snd {α β : Type} :
    ∀ (xs : List (α × β)), (xs.map Prod.fst).zip (xs.map Prod.snd) = xs
  | [] => rfl
  | _ :: rest => congrArg (_ :: ·) (zip_map_fst_snd rest)

theorem checkAbsCtorSorts_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {ctx : NestCtx md} :
    ∀ {cs : List (ConstantVal md × Nat)} {os : List (List NestFieldKind × Expr md)},
      checkAbsCtorSorts ops env ctx cs os = X.ok () →
      ∀ (ci : Nat) (c : ConstantVal md × Nat) (o : List NestFieldKind × Expr md),
        cs[ci]? = some c → os[ci]? = some o →
        ∃ xqAbs absSorts,
          openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some xqAbs ∧
          BlockFieldSortsJ J env (Level.isEquiv ctx.sort .zero == some true) ctx.sort
            (ctx.hiAt 0) xqAbs.1 [] c.2 absSorts false
  | [], _, _, _, _, _, hc, _ => nomatch hc
  | _ :: _, [], _, _, _, _, _, ho => nomatch ho
  | c :: cs, o :: os, h, ci, c', o', hc, ho => by
    unfold checkAbsCtorSorts at h
    split at h
    case isFalse => exact absurd h (X.throw_bind_ne _ _ _)
    obtain ⟨xq, hxq, h⟩ := X.bind_ok h
    have hxq' := X.unwrapOr_ok hxq
    obtain ⟨sorts, hsorts, hrest⟩ := X.bind_ok h
    cases ci with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc ho
      subst hc; subst ho
      exact ⟨xq, sorts, hxq', (Level.isEquiv_zero_beq_true ctx.sort) ▸ checkStructFieldSortsI_inv_false hO hP hsorts⟩
    | succ ci' =>
      simp only [List.getElem?_cons_succ] at hc ho
      exact checkAbsCtorSorts_inv hO hP hrest ci' c' o' hc ho

theorem checkAbsCtorSortsAll_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {ctx : NestCtx md} :
    ∀ {css : List (List (ConstantVal md × Nat))}
      {oss : List (List (List NestFieldKind × Expr md))},
      checkAbsCtorSortsAll ops env ctx css oss = X.ok () →
      ∀ (mi : Nat) (cs : List (ConstantVal md × Nat)) (os : List (List NestFieldKind × Expr md)),
        css[mi]? = some cs → oss[mi]? = some os →
        ∀ (ci : Nat) (c : ConstantVal md × Nat) (o : List NestFieldKind × Expr md),
          cs[ci]? = some c → os[ci]? = some o →
          ∃ xqAbs absSorts,
            openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some xqAbs ∧
            BlockFieldSortsJ J env (Level.isEquiv ctx.sort .zero == some true) ctx.sort
              (ctx.hiAt 0) xqAbs.1 [] c.2 absSorts false
  | [], _, _, _, _, _, hcs, _ => nomatch hcs
  | _ :: _, [], _, _, _, _, _, hos => nomatch hos
  | cs :: css, os :: oss, h, mi, cs', os', hcs, hos => by
    unfold checkAbsCtorSortsAll at h
    obtain ⟨u, hu, hrest⟩ := X.bind_ok h
    cases u
    cases mi with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hcs hos
      subst hcs; subst hos
      exact checkAbsCtorSorts_inv hO hP hu
    | succ mi' =>
      simp only [List.getElem?_cons_succ] at hcs hos
      exact checkAbsCtorSortsAll_inv hO hP hrest mi' cs' os' hcs hos

/-- **Inversion of `checkBlockPositivity`**: the walk context, Gate G2 on raw and
annotated constructors, the root `ctors_pos` facts (exactly as in
`DeclUniformProof.ctors_pos`, at `posCtxOf ctx = ⟨p.memberNames, p.nP, p.nIdxs,
p.resSort⟩`), and the walk-state invariant on the returned state. -/
theorem checkBlockPositivity_inv (hO : OpsPackW X ops J W P) {env₁ : Env md} (hP : P env₁)
    {p : BlockParts md} {cvTas : List (ConstantVal md)}
    {ctorsAs : List (List (ConstantVal md × Nat))}
    {kinds : List (List (List NestFieldKind))} {nfs : List (List (Expr md))}
    {pos : NestState md}
    (h : checkBlockPositivity ops env₁ env₁.find? p cvTas ctorsAs = X.ok (kinds, nfs, pos)) :
    ∃ (ctx : NestCtx md) (holes : List (Expr md)),
      blockNestCtx p.toBlockShape cvTas env₁.find? = X.ok (ctx, holes) ∧
      ctx = p.toBlockShape.nestCtx ctx.params env₁.find? ∧
      ctx.find? = env₁.find? ∧ ctx.params.length = ctx.nP ∧
      (∀ ms ∈ p.members, ∀ c ∈ ms.ctors, nestUniformOk ctx c.1 = true) ∧
      (∀ cs ∈ ctorsAs, ∀ c ∈ cs, nestUniformOk ctx c.1 = true) ∧
      (∀ (mi : Nat) (csA : List (ConstantVal md × Nat)), ctorsAs[mi]? = some csA →
        ∀ (ci : Nat) (cA : ConstantVal md × Nat), csA[ci]? = some cA →
        ∃ openedCur tyC sC ords domNfs idx hty resArgs,
          nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
            (cA.1.type.instantiateLevelParams cA.1.levelParams (ctx.lps.map .param)) =
              some openedCur ∧
          J.infer env₁ (posCtxOf ctx).hi openedCur tyC ∧
          J.sort env₁ (posCtxOf ctx).hi tyC sC ∧
          PosTeleRunJ J W env₁ (posCtxOf ctx)
            (rootHoleImgs ctx.names ctx.lps ctx.params) (· ∈ pos.ctorNfs.toList)
            ((posCtxOf ctx).names.map (·, (posCtxOf ctx).nP))
            (rootHoleImgs ctx.names ctx.lps ctx.params)
            (posCtxOf ctx).hi cA.2 0 openedCur ords domNfs idx hty resArgs ∧
          (∀ d ∈ domNfs, d.memberFree ctx.names = true) ∧
          (∀ r ∈ resArgs, r.memberFree ctx.names = true) ∧
          (∃ (absBms : List BinderMeta) (xqAbs : List (Expr md) × Expr md) (absSorts : List Level),
            absBms.length = cA.2 ∧
            openPisAtFvars cA.2
              (Ix.Kernel.closeTelescope (domNfs.zip absBms) (posCtxOf ctx).hi
                (Expr.mkAppN (.fvar idx hty) resArgs))
              (posCtxOf ctx).hi = some xqAbs ∧
            BlockFieldSortsJ J env₁ (Level.isEquiv ctx.sort .zero == some true) ctx.sort
              (posCtxOf ctx).hi xqAbs.1 [] cA.2 absSorts false)) ∧
      StInv J W env₁ ctx holes ctorsAs pos ∧
      ∃ outs : List (List (List NestFieldKind × Expr md)),
        outs.length = ctorsAs.length ∧
        kinds = outs.map (·.map (·.1)) ∧ nfs = outs.map (·.map (·.2)) := by
  unfold checkBlockPositivity at h
  obtain ⟨⟨ctx, holes⟩, hctx, h⟩ := X.bind_ok h
  simp only at h
  obtain ⟨u1, hu1, h⟩ := X.bind_ok h
  obtain ⟨u2, hu2, h⟩ := X.bind_ok h
  obtain ⟨⟨outs, st⟩, hroot, h⟩ := X.bind_ok h
  obtain ⟨u3, hu3, h⟩ := X.bind_ok h
  have h' := X.pure_ok h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl, rfl⟩ := h'
  cases u1; cases u2; cases u3
  obtain ⟨cvTa0, rest, _, hpq, hce, _⟩ := blockNestCtx_inv hctx
  have hfind : ctx.find? = env₁.find? := by rw [hce]; rfl
  have hpl : ctx.params.length = ctx.nP := by
    rw [posOpenPis_length hpq, hce]; rfl
  have hraw := nestUniform_inv hu1
  have hann := nestUniform_inv hu2
  obtain ⟨hlen, hst, _, hall⟩ := nestRoot_inv hO hP hfind hpl (fun _ h => h) stInv_empty hroot
  have habs := checkAbsCtorSortsAll_inv hO hP hu3
  refine ⟨ctx, holes, hctx, hce, hfind, hpl,
    fun ms hms c hc => hraw ms.ctors (List.mem_map_of_mem hms) c hc, hann, ?_, hst,
    outs, hlen, rfl, rfl⟩
  intro mi csA hcs ci cA hc
  have hmi : mi < outs.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hcs).1
  have hos : outs[mi]? = some outs[mi] := List.getElem?_eq_getElem hmi
  obtain ⟨hlO, hallO⟩ := hall mi csA outs[mi] hcs hos
  have hci : ci < outs[mi].length := by rw [hlO]; exact (List.getElem?_eq_some_iff.mp hc).1
  have ho : outs[mi][ci]? = some outs[mi][ci] := List.getElem?_eq_getElem hci
  obtain ⟨crest, tyC, sC, ords, nds, idx, hty, resArgs,
    ⟨hcr, hinf, hsr, hpt, hdm, hrm⟩, hnl, ho2⟩ := hallO ci cA outs[mi][ci] hc ho
  obtain ⟨xqAbs, absSorts, hop, hbfs⟩ := habs mi csA outs[mi] hcs hos ci cA outs[mi][ci] hc ho
  rw [ho2, ← zip_map_fst_snd nds] at hop
  have hhi0 : ctx.hiAt 0 = (posCtxOf ctx).hi := hiAt_nil_eq ctx
  rw [hiAt_nil_eq] at hinf hsr hpt
  rw [hhi0] at hop hbfs
  rw [progHoleKeys_nil, progHoleImgs_nil] at hpt
  exact ⟨crest, tyC, sC, ords, nds.map Prod.fst, idx, hty, resArgs, hcr, hinf, hsr, hpt, hdm, hrm,
    nds.map Prod.snd, xqAbs, absSorts, by rw [List.length_map, hnl], hop, hbfs⟩

end Walk

end Ix.Kernel.BlockRun
