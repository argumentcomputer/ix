import IxVM_A_Refinement.Ordinary.ExtractCtors
import IxVM_A_Refinement.Ordinary.ExtractFormers
import IxVM_A_Refinement.Ordinary.WireBlock
import IxVM_A_Refinement.Ordinary.ElimDeclared
import IxVM_A_Refinement.Levels.Spec

/-! # Discharging the constructor-stage bridge hypotheses

Discharges the residual hypotheses of `ExtractCtors.checkBlockCtors_of_check_modeled_ctors`
and `ExtractCtors.extract_field_sorts_of_check_field_universes`:

1. `hLevels : IxVM.Consistency.Levels` — discharged unconditionally via
   `IxVM.Refinement.Levels.levels`.
2. `hnoPropLarge : isProp = true → large = false` — discharged unconditionally from
   `DeclaredElimination` (via `Level.isNeverZero`).
3. `ModeledMemberCtorLoads` (plus the raw constructor well-formedness side conditions
   `hlps_ctors`, `hlbd_ctors`, `hfv_ctors`, `hrawLp_ctors`, `hnF_lt`) — discharged from
   `Declared.ReadsBlock`, `LoadedReads.RunStore`, and the observed
   `KernelCheck::check_modeled_ctors` call.
4. Constructor parameter agreement and field universes — unwinds
   `KernelModeled::check_modeled_ctor_guards` to extract per-constructor
   `KernelCheck::check_param_agreement` and `KernelCheck::check_field_universes` calls:
   - `Decl.StructDomsShared` → `SharedStructDomsJ rulesJ` unconditionally for all `nP : Nat`,
     yielding `SumCtorRunJ rulesJ` and `SumCtorsRunJ rulesJ` unconditionally for all `nP : Nat`.
   - For `checkBlockCtors` (which calls `checkDeclCtor` → `checkStructDomsAt` and therefore
     accepts `StructDomsJ` only, not `SharedStructDomsJ`), `StructDomsJ` is discharged
     unconditionally for `nP ≤ 1` or when the first `nP - 1` parameter domains match
     syntactically; for arbitrary `nP ≥ 2` it reduces to a single narrow `SharedStructDomsJ →
     StructDomsJ` bridge (or generalizing `checkBlockCtors` in `DeclBlockRunJ` to accept
     `StructDomsJ ∨ SharedStructDomsJ`, matching `BlockIndsRunJ` and `SumCtorRunJ`). -/

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (W KExpr KLevel KKey addrTy ixAddr kciEnum)
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model
open Ix.Kernel.Inductives.Gate (BlockFacts IndRecord CtorRecord indPins ctorPins ctorsPins recordPins)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 120000

/-! ## Section 1: Discharging `hLevels` and `hnoPropLarge` -/

/-- Level-comparison soundness (`IxVM.Consistency.Levels`), discharged unconditionally. -/
theorem ctors_levels_sound : IxVM.Consistency.Levels :=
  IxVM.Refinement.Levels.levels

/-- Any level with `isNeverZero = true` evaluates strictly above `0` at every assignment. -/
theorem level_eval_ne_zero_of_isNeverZero : ∀ (u : Level),
    u.isNeverZero = true → ∀ φ : LevelParam → Nat, Level.eval φ u ≠ 0
  | .zero, h, _ => nomatch h
  | .succ _, _, _ => Nat.succ_ne_zero _
  | .param _, h, _ => nomatch h
  | .max a b, h, φ => by
    simp only [Level.isNeverZero, Bool.or_eq_true] at h
    simp only [Level.eval]
    rcases h with ha | hb
    · have := level_eval_ne_zero_of_isNeverZero a ha φ; omega
    · have := level_eval_ne_zero_of_isNeverZero b hb φ; omega
  | .imax a b, h, φ => by
    simp only [Level.isNeverZero] at h
    have hb := level_eval_ne_zero_of_isNeverZero b h φ
    simp only [Level.eval]
    split
    · next h0 => exact absurd h0 hb
    · omega

/-- If `isProp` reflects `Level.isEquiv resSort .zero` and `large = true` implies
`resSort.isNeverZero = true`, then `isProp = true → large = false`. -/
theorem noPropLarge_of_isNeverZero {resSort : Level} {isProp large : Bool}
    (hisProp : isProp = (Level.isEquiv resSort .zero == some true))
    (hlarge : large = true → resSort.isNeverZero = true) :
    isProp = true → large = false := by
  intro hisT
  cases hlg : large with
  | false => rfl
  | true =>
    have hnz := hlarge hlg
    have hne := level_eval_ne_zero_of_isNeverZero resSort hnz (fun _ => 0)
    have hzero := Decl.eval_zero_of_isEquiv_zero (hisProp ▸ hisT) (fun _ => 0)
    exact absurd hzero hne

/-- `DeclaredElimination` discharges `isProp = true → large = false` whenever `large = (delta == 1)`
and `resSort` agrees semantically with member 0's result sort `u`. -/
theorem noPropLarge_of_declaredElimination {data : List Declared.Member}
    {es : List Declared.Eliminator} {resSort : Level} {isProp large : Bool}
    (helim : DeclaredElimination data es)
    (hisProp : isProp = (Level.isEquiv resSort .zero == some true))
    (hmatch : ∀ m u delta, data[0]? = some m →
      EndsAt (m.raw.params + m.raw.indices) m.type u →
      (delta == (1 : Nat)) = u.isNeverZero →
      large = (delta == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ resSort = Level.eval φ u) :
    isProp = true → large = false := by
  obtain ⟨m, u, delta, hm0, _, _, hends, hchoice, _⟩ := helim
  obtain ⟨hl, hev⟩ := hmatch m u delta hm0 hends hchoice
  intro hisT
  cases hlg : large with
  | false => rfl
  | true =>
    have hnz : u.isNeverZero = true := by
      rw [← hchoice, ← hl, hlg]
    have hne := level_eval_ne_zero_of_isNeverZero u hnz (fun _ => 0)
    have hzero := Decl.eval_zero_of_isEquiv_zero (hisProp ▸ hisT) (fun _ => 0)
    rw [hev (fun _ => 0)] at hzero
    exact absurd hzero hne

/-- Variant of `noPropLarge_of_declaredElimination` using `resSort.isNeverZero = u.isNeverZero`
(matching `ExtractRecsAndTables.blockLargeElimAllowed_of_declaredElim`). -/
theorem noPropLarge_of_declaredElimination_isNeverZero {data : List Declared.Member}
    {es : List Declared.Eliminator} {resSort : Level} {isProp large : Bool}
    (helim : DeclaredElimination data es)
    (hisProp : isProp = (Level.isEquiv resSort .zero == some true))
    (hmatch : ∀ m u delta, data[0]? = some m →
      EndsAt (m.raw.params + m.raw.indices) m.type u →
      (delta == (1 : Nat)) = u.isNeverZero →
      large = (delta == 1) ∧ resSort.isNeverZero = u.isNeverZero) :
    isProp = true → large = false := by
  obtain ⟨m, u, delta, hm0, _, _, hends, hchoice, _⟩ := helim
  obtain ⟨hl, hr⟩ := hmatch m u delta hm0 hends hchoice
  exact noPropLarge_of_isNeverZero hisProp (fun hlg => by rw [hr, ← hchoice, ← hl, hlg])

/-- Unconditional `extract_field_sorts_of_check_field_universes` with `hLevels` discharged by
`IxVM.Refinement.Levels.levels` and `hnoPropLarge` discharged by `DeclaredElimination`. -/
theorem extract_field_sorts_of_declaredElim
    {cS : Core.ScopedCtx} {Tkey : KKey} {lps : List LevelParam} {nP nIdx nF : Nat}
    {resSort ind_lvl : KLevel} {isProp large : Bool}
    {cvC cvCa : ConstantVal .anon} {hRet h_fu h_fu' : Heap F}
    {pcty rc_fu pcty_fu pind r_fu : SourceValue F} {cs_fu : List (Call F)}
    {crest : KExpr} {fvsP xFvs idxArgs : List KExpr}
    {data : List Declared.Member} {es : List Declared.Eliminator}
    (helim : DeclaredElimination data es)
    (hmatch : ∀ m u delta, data[0]? = some m →
      EndsAt (m.raw.params + m.raw.indices) m.type u →
      (delta == (1 : Nat)) = u.isNeverZero →
      large = (delta == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ resSort = Level.eval φ u)
    (hex : ModeledCtorExtracted cS.env Tkey lps nP nIdx cvC nF cvCa hRet pcty)
    (hnP_lt : nP < 144115188075855872)
    (hlveq : Core.LvEq resSort ind_lvl)
    (hisProp : isProp = (Level.isEquiv resSort .zero == some true))
    (hopP : openPisAtFvars nP cvCa.type 0 = some (fvsP, crest))
    (hopF : openPisAtFvars nF crest nP =
      some (xFvs, Expr.mkAppN (.const Tkey (lps.map .param)) (fvsP ++ idxArgs)))
    (hopAll : openPisAtFvars (nP + nF) cvCa.type 0 =
      some (fvsP ++ xFvs, Expr.mkAppN (.const Tkey (lps.map .param)) (fvsP ++ idxArgs)))
    (hrc : Core.RCRep cS.t cS.lim h_fu rc_fu)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.CoreGood cS cs_fu)
    (hpind : KernelLevels.RepKLevel h_fu ind_lvl pind)
    (hcty : Core.Tm cS.κ 0 (fun _ => default) h_fu 0 cvCa.type pcty_fu)
    (hnt : Decl.NoTopLetSpine (nP + nF) h_fu pcty_fu)
    (ev_fu : ObsFn W "KernelCheck::check_field_universes"
      [rc_fu, pcty_fu, .field (nP : F), pind] h_fu r_fu h_fu' cs_fu) :
    ∃ sorts : List Level,
      FieldSortsJ rulesJ cS.env isProp large resSort nP xFvs idxArgs nF sorts :=
  extract_field_sorts_of_check_field_universes ctors_levels_sound hex hnP_lt hlveq hisProp
    (noPropLarge_of_declaredElimination helim hisProp hmatch)
    hopP hopF hopAll hrc hef hlf hgood hpind hcty hnt ev_fu

/-! ## Section 2: Discharging `ModeledMemberCtorLoads` from `Declared.ReadsBlock` -/

private theorem indPins_at {f : BlockFacts} :
    ∀ {rs : List IndRecord} {is : List Nat},
      indPins f rs is = .ok →
      ∀ {i : Nat} {r : IndRecord}, rs[i]? = some r →
        r.isUnsafe = false ∧ r.lvls = f.nLvls ∧ r.params = f.nP
  | [], _, _, _, _, h => by simp at h
  | r₀ :: rs, [], hok, _, _, _ => by simp [indPins] at hok
  | r₀ :: rs, idx₀ :: is, hok, i, r, hget => by
    unfold indPins at hok
    split at hok; · cases hok
    rename_i hsafe
    split at hok; · cases hok
    rename_i hlvls
    split at hok; · cases hok
    rename_i hparams
    split at hok; · cases hok
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      exact ⟨Bool.eq_false_iff.mpr hsafe, by simpa [bne_iff_ne] using hlvls,
        by simpa [bne_iff_ne] using hparams⟩
    | succ i' =>
      exact indPins_at hok hget

private theorem ctorPins_at {f : BlockFacts} :
    ∀ {start : Nat} {cs : List (CtorRecord .anon)},
      ctorPins f start cs = .ok →
      ∀ {j : Nat} {c : CtorRecord .anon}, cs[j]? = some c →
        c.isUnsafe = false ∧ c.lvls = f.nLvls ∧ c.cidx = start + j ∧ c.params = f.nP
  | _, [], _, _, _, h => by simp at h
  | start, c₀ :: cs, hok, j, c, hget => by
    unfold ctorPins at hok
    split at hok; · cases hok
    rename_i hsafe
    split at hok; · cases hok
    rename_i hlvls
    split at hok; · cases hok
    rename_i hcidx
    split at hok; · cases hok
    rename_i hparams
    split at hok; · cases hok
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact Bool.eq_false_iff.mpr hsafe
      · simpa [bne_iff_ne] using hlvls
      · simpa [bne_iff_ne, Nat.add_zero] using hcidx
      · simpa [bne_iff_ne] using hparams
    | succ j' =>
      have hrest := ctorPins_at hok (j := j') hget
      rw [show start + 1 + j' = start + (j' + 1) by omega] at hrest
      exact hrest

private theorem ctorsPins_at {f : BlockFacts} :
    ∀ {css : List (List (CtorRecord .anon))},
      ctorsPins f css = .ok →
      ∀ {i : Nat} {cs : List (CtorRecord .anon)}, css[i]? = some cs →
        ctorPins f 0 cs = .ok
  | [], _, _, _, h => by simp at h
  | cs₀ :: css, hok, i, cs, hget => by
    unfold ctorsPins at hok
    cases h0 : ctorPins f 0 cs₀ with
    | ok =>
      rw [h0] at hok
      simp only [Ix.Kernel.Inductives.Gate.Verdict.andThen] at hok
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        exact h0
      | succ i' =>
        exact ctorsPins_at hok hget
    | reject _ => rw [h0] at hok; cases hok
    | decline _ => rw [h0] at hok; cases hok

private theorem recordPins_ind_ctors {f : BlockFacts} {inds : List IndRecord}
    {ctors : List (List (CtorRecord .anon))} {recs : List Ix.Kernel.Inductives.Gate.RecRecord}
    (hok : recordPins f inds ctors recs = .ok) :
    indPins f inds f.memberIdx = .ok ∧ ctorsPins f ctors = .ok := by
  unfold recordPins at hok
  split at hok; · cases hok
  cases hi : indPins f inds f.memberIdx with
  | ok =>
    rw [hi] at hok
    simp only [Ix.Kernel.Inductives.Gate.Verdict.andThen] at hok
    cases hc : ctorsPins f ctors with
    | ok => exact ⟨rfl, rfl⟩
    | reject _ => rw [hc] at hok; cases hok
    | decline _ => rw [hc] at hok; cases hok
  | reject _ => rw [hi] at hok; cases hok
  | decline _ => rw [hi] at hok; cases hok

private theorem list_mapM_option_at {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ys.length = xs.length ∧
      ∀ {j : Nat} {x : α} {y : β}, xs[j]? = some x → ys[j]? = some y → f x = some y
  | [], [], _ => ⟨rfl, fun h _ => by simp at h⟩
  | [], _ :: _, h => by simp [List.mapM_nil] at h
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    simp only [bind, Option.bind, pure] at h
    cases hfx : f x with
    | none => rw [hfx] at h; cases h
    | some y =>
      rw [hfx] at h
      dsimp only at h
      cases hrest : xs.mapM f with
      | none => rw [hrest] at h; cases h
      | some ys' =>
        rw [hrest] at h
        injection h with hy
        subst hy
        obtain ⟨hlen, hat⟩ := list_mapM_option_at hrest
        refine ⟨by simp [hlen], fun {j} {a} {b} ha hb => ?_⟩
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
          subst ha hb
          exact hfx
        | succ j' =>
          exact hat ha hb

private theorem canonBinderAnn_eq_ctor {src : Ixon.Constant} {nl : Nat} {root : F}
    {e : Ixon.Expr} {E_rd E' : Expr .anon}
    {tree : Ingress.BinderTreeData} {plan : List Core.KLevel}
    (built : Ingress.BinderTreeBuilt (Ingress.binderLeavesData src.binders.toList) tree)
    (planned : Ingress.binderRootPlan tree src.sharing.toList root e = some plan)
    (hap : Ingress.applyBinderTrace
      (fun level => Core.bmeta (Ingress.invPosLevel (List.range nl) level))
      E_rd plan = some (E', [])) :
    canonBinderAnn src nl root e E_rd = some E' := by
  classical
  have hex : ∃ t, Ingress.BinderTreeBuilt (Ingress.binderLeavesData src.binders.toList) t :=
    ⟨tree, built⟩
  unfold canonBinderAnn
  rw [dite_eq_left hex]
  have htree : Classical.choose hex = tree := (Classical.choose_spec hex).unique built
  rw [htree, planned]
  show (Ingress.applyBinderTrace
    (fun level => Core.bmeta (Ingress.invPosLevel (List.range nl) level))
    E_rd plan).map Prod.fst = some E'
  rw [hap]
  rfl

private theorem declaredMembers_length {t : RoleTable} {env : Ixon.Env} {owner : _root_.Address}
    {c : Ixon.Constant} {ms : Array Ixon.MutConst} {i : Nat}
    {inds : List Ixon.Inductive} {rows : List (List (CtorRecord .anon))}
    {members : List Declared.Member}
    (h : Declared.DeclaredMembers t env owner c ms i inds rows members) :
    members.length = inds.length ∧ rows.length = inds.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

private theorem traversal_at {calls : List (Call F)} {ind : Ixon.Inductive}
    {b₀ : Bytes.Address} {xrc xni xblk : SourceValue F} {k : Nat}
    (hnc : ind.ctors.size < 72057594037927936) :
    ∀ (rem c : Nat), c + rem = ind.ctors.size →
      ∀ {h : Heap F}, Bytes.RepAddressRef addrTy h b₀ xblk →
        Traversal calls ind xrc xni xblk k c h →
        ∀ j, c ≤ j → j < ind.ctors.size →
          ∃ h_j ptr ty blk i' nf m cs before after output checks pre post result sub,
            Bytes.RepAddressRef addrTy h_j b₀ xblk ∧
            (∀ cl ∈ cs, cl ∈ calls) ∧
            ObsFn W "Ingress::get_ci_cprj" [xblk, .field (k : F), .field (j : F)] h_j ptr m cs ∧
            loadValue m ptr = .ok (.construct kciEnum "Ctor"
              [.field (ind.lvls.toNat : F), ty, blk, i', .field (j : F),
                .field (ind.params.toNat : F), nf, .field 0]) ∧
            Heap.Extends m before ∧
            ObsFn W "KernelCheck::check_ctor_return_type"
              [ty, .field (ind.params.toNat : F), xni, nf, .field (ind.lvls.toNat : F),
                xblk, .field (k : F)] before output after checks ∧
            Heap.Extends m pre ∧
            (⟨"KernelCheck::validate_expr_well_scoped",
              [ty, .field 0, .field (ind.lvls.toNat : F)], pre⟩ : Call F) ∈ calls ∧
            ObsFn W "KernelCheck::validate_expr_well_scoped"
              [ty, .field 0, .field (ind.lvls.toNat : F)] pre result post sub
  | 0, c, hcr, _, _, _, j, hcj, hjn => by omega
  | rem + 1, c, hcr, h, hbp, htr, j, hcj, hjn => by
    obtain ⟨ptr, ty, blk, i', nf, m, cs, before, after, output, checks, next,
      hsub, hload, hld, hmbef, ⟨pre, post, result, sub, hmpre, hmem, hval⟩,
      hevret, htail, hrest⟩ := htr.cons (by omega) hnc
    by_cases hjc : j = c
    · subst hjc
      exact ⟨h, ptr, ty, blk, i', nf, m, cs, before, after, output, checks, pre, post, result, sub,
        hbp, hsub, hload, hld, hmbef, hevret, hmpre, hmem, hval⟩
    · have ext : Heap.Extends h next :=
        hload.heap_extends.trans (hmbef.trans (hevret.heap_extends.trans htail))
      exact traversal_at hnc rem (c + 1) (by omega)
        (Bytes.repAddressRef_heapMono₂ addrTy ext hbp) hrest j (by omega) hjn

/-- Any `RawTmExact` expression whose raw syntax satisfies `CtorSpine m raw` has
`NoTopLetSpine m` on that heap. -/
theorem noTopLetSpine_of_rawTmExact_ctorSpine {κ : _root_.Address → KKey}
    {d : Nat} {Γ : Nat → KExpr} :
    ∀ {m k : Nat} {raw e : KExpr} {pe : SourceValue F} {h : Heap F},
      CtorSpine m raw →
      Decl.RawTmExact κ d Γ h k raw e pe →
      Decl.NoTopLetSpine m h pe
  | _, _, _, _, _, _, .const, htm => by
    cases htm with
    | const cell _ _ => exact .zero cell (by decide)
  | _, _, _, _, _, _, .app, htm => by
    cases htm with
    | app cell _ _ => exact .zero cell (by decide)
  | _, _, _, _, _, _, .pi rest, htm => by
    cases htm with
    | forallE cell _ hb _ => exact .succ cell (noTopLetSpine_of_rawTmExact_ctorSpine rest hb)

private theorem get_ci_cprj_to_valRepExact {cS : Core.ScopedCtx} [cS.TableKeyed]
    {calls cs : List (Call F)} {b₀ : Bytes.Address} {idx j : Nat}
    {source : Ixon.Constant} {members : Array Ixon.MutConst}
    {ind : Ixon.Inductive} {ct : Ixon.Constructor}
    {rawType : KExpr} {bp ptr : SourceValue F} {h h' : Heap F}
    (ht : cS.t.check = .ok ())
    (hstore : LoadedReads.RunStore calls cS.E)
    (hbd : Bounded calls)
    (hrec : recordOf cS.E (ixAddr b₀) = some source)
    (hshape : source.info = .muts members)
    (hidx_lt : idx < 72057594037927936)
    (hj_lt : j < 72057594037927936)
    (hatInd : members.toList[idx]? = some (.indc ind))
    (hatCt : ind.ctors.toList[j]? = some ct)
    (hreadCt : (exprReader cS.t (fun x => cS.E.blobs.get? x) source id
      (blockSelf cS.t (ixAddr b₀) members)).read ct.typ = .ok rawType)
    (hlbd : rawType.looseBVarsBounded 0 = true)
    (hrawLp : rawType.allLevelParamsDefined (List.range ct.lvls.toNat) = true)
    (hunsafe : ct.isUnsafe = false)
    (hcidx : ct.cidx.toNat = j)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hbp : Bytes.RepAddressRef addrTy h b₀ bp)
    (ev : ObsFn W "Ingress::get_ci_cprj" [bp, .field (idx : F), .field (j : F)] h ptr h' cs) :
    ∃ (cvCa : ConstantVal .anon) (cty cblk : SourceValue F) (rawSyn : KExpr),
      loadValue h' ptr = .ok (.construct kciEnum "Ctor"
        [.field (ct.lvls.toNat : F), cty, cblk, .field (idx : F), .field (j : F),
          .field (ct.params.toNat : F), .field (ct.fields.toNat : F), .field 0]) ∧
      ValStored cvCa ⟨cS.κ (Core.cprjAddr (ixAddr b₀) idx j), List.range ct.lvls.toNat, rawType⟩ ∧
      Decl.ValRepExact cS.κ h' (.field (ct.lvls.toNat : F)) cty cvCa ∧
      (∀ d Γ, Decl.RawTmExact cS.κ d Γ h' 0 rawSyn cvCa.type cty) ∧
      rawSyn.eraseMeta = rawType.eraseMeta ∧
      canonBinderAnn source ct.lvls.toNat
        (((Ingress.mutsRootOffset members.toList idx : Nat) : F) + 1 + (j : F)) ct.typ rawType =
        some cvCa.type ∧
      ct.fields.toNat < 72057594037927936 := by
  obtain ⟨_, _, _, bytes, src', ms', ind', ct', blobs, value, hhB, haB, hdeB, -, hms',
    hind', hct', hhp, hld, hraw, tree, plan, built, planned, hlev⟩ :=
    Ingress.get_ci_cprj_origin_spec (RomBound.bounded_mono hbd hsub) hbp ev
  have hrecAt : Ix.Cert.recordAt cS.E (ixAddr b₀) = some source := by
    rwa [← hstore.recordOf_eq_recordAt]
  have hsrcEq : src' = source :=
    hstore.record_eq hrecAt (Core.hashed_mono hsub hhB) haB hdeB
  subst src'
  have hmsEq : ms' = members := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hshape)
  subst ms'
  have hvalIdx : ZMod.val (idx : F) = idx := Ingress.val_cast_u56_ing hidx_lt
  have hvalJ : ZMod.val (j : F) = j := Ingress.val_cast_u56_ing hj_lt
  rw [hvalIdx, hatInd] at hind'
  injection hind' with hi_mc; injection hi_mc with hi_eq; subst ind'
  rw [hvalJ, hatCt] at hct'
  injection hct' with hct_eq; subst ct'
  have hblobReads : ∀ a bs, (a, bs) ∈ blobs → cS.E.blobs.get? a = some bs := by
    intro a bs hmem
    obtain ⟨hh, ha⟩ := hhp (a, bs) hmem
    have hb := hstore.blobs bs (Core.hashed_mono hsub hh)
    rwa [ha] at hb
  have hκ : cS.κ = Core.keyOf cS.t := cS.κ_eq
  have hres : ∀ a, Core.Resolved (cS.κ a) := fun a => by rw [hκ]; infer_instance
  obtain ⟨hcnlBound, _, _, hnfBound, _, cty, cblk, _, _, _, hvalEq, hrawTy⟩ := hraw
  rw [hvalEq] at hld hlev
  obtain ⟨_, tyPtr', _, hcit_eq, hbinderLvls⟩ := hlev
  simp only [kciEnum, Value.construct.injEq, List.cons.injEq] at hcit_eq
  have htyPtrEq : tyPtr' = cty := hcit_eq.2.2.2.1.symm
  subst tyPtr'
  have htyped : (Ix.Kernel.Reader.MemberReader.mk' (readCtx cS.t (fun x => cS.E.blobs.get? x))
      source (Ix.Kernel.Reader.recParam (List.range ct.lvls.toNat))
      (blockSelf cS.t (ixAddr b₀) members)).read ct.typ = .ok rawType := by
    rw [Assembly.recParam_range]
    exact hreadCt
  obtain ⟨hecx, htbl⟩ := Ingress.memberReader_mk'_eq (readCtx cS.t (fun x => cS.E.blobs.get? x))
    source (Ix.Kernel.Reader.recParam (List.range ct.lvls.toNat))
    (blockSelf cS.t (ixAddr b₀) members)
  unfold Ix.Kernel.Reader.MemberReader.read at htyped
  rw [hecx, htbl, ← List.take_length (l := source.sharing.toList)] at htyped
  obtain ⟨rawSyn, E', hAnn, hRawTm, hTrace, hRawTrace⟩ :=
    hrawTy.toRawTmExactTrace (κ := cS.κ) (ps := List.range ct.lvls.toNat)
      (by simp) (by simpa using hcnlBound) rfl (by simp)
      (fun a k hk => by rw [hκ]; exact LoadedReads.readCtx_keyAt_inv ht (fun x => cS.E.blobs.get? x) a k hk)
      (fun i a m k hi hs hm => by rw [hκ]; exact LoadedReads.blockSelf_key cS.t (ixAddr b₀) members i a m k hi hs hm)
      hblobReads (Nat.le_refl _) (Nat.min_le_right _ _) htyped hlbd hrawLp
  let cvCa : ConstantVal .anon :=
    ⟨cS.κ (Core.cprjAddr (ixAddr b₀) idx j), List.range ct.lvls.toNat, E'⟩
  have hvs : ValStored cvCa ⟨cS.κ (Core.cprjAddr (ixAddr b₀) idx j), List.range ct.lvls.toNat, rawType⟩ :=
    ⟨rfl, rfl, hAnn⟩
  have hvalRep : Decl.ValRepExact cS.κ h' (.field (ct.lvls.toNat : F)) cty cvCa := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [cvCa]
    · simpa [cvCa] using hcnlBound
    · simp [cvCa]
    · intro d Γ; exact (hRawTm d Γ).toTmExact
  have hRawTm' : ∀ d Γ, Decl.RawTmExact cS.κ d Γ h' 0 rawSyn cvCa.type cty := by
    intro d Γ
    simpa only [cvCa, posOf_range_eq] using hRawTm d Γ
  have hErase : rawSyn.eraseMeta = rawType.eraseMeta :=
    Ingress.applyRawBinderTrace_eraseMeta rawType (hRawTrace plan hbinderLvls [])
  have hap : Ingress.applyBinderTrace
      (fun level => Core.bmeta (Ingress.invPosLevel (List.range ct.lvls.toNat) level))
      rawType plan = some (E', []) := by
    simpa using hTrace plan hbinderLvls []
  rw [hvalIdx, hcidx, hunsafe] at hld
  have hcanon : canonBinderAnn source ct.lvls.toNat
      (((Ingress.mutsRootOffset members.toList idx : Nat) : F) + 1 + (j : F)) ct.typ rawType =
      some cvCa.type := by
    rw [hvalIdx] at planned
    exact canonBinderAnn_eq_ctor built planned hap
  exact ⟨cvCa, cty, cblk, rawSyn, hld, hvs, hvalRep, hRawTm', hErase, hcanon, by omega⟩

/-- Every constructor's annotated type in `ctorsAs` equals the canonical binder annotation
from the block record `(src, ms)` at its root offset. -/
def CtorCanonAlignedAt (E₀ : Ixon.Env) (B : _root_.Address)
    (data : List Declared.Member) (ctorsAs : List (List (ConstantVal .anon × Nat))) : Prop :=
  ∀ src ms, Ix.Cert.recordAt E₀ B = some src → src.info = .muts ms →
    ∀ i (hi : i < data.length) (hiC : i < ctorsAs.length) (ind : Ixon.Inductive),
      ms[i]? = some (.indc ind) →
      ∀ j (hj : j < (data[i]'hi).shape.ctors.length) (hjC : j < (ctorsAs[i]'hiC).length)
        (ct : Ixon.Constructor),
        ind.ctors[j]? = some ct →
        canonBinderAnn src ct.lvls.toNat
          (((Ingress.mutsRootOffset ms.toList i : Nat) : F) + 1 + (j : F))
          ct.typ ((data[i]'hi).shape.ctors[j]'hj).1.type =
          some ((ctorsAs[i]'hiC)[j]'hjC).1.type

/-- Discharge `ModeledMemberCtorLoads` (and the raw constructor side conditions
`hlps_ctors`, `hlbd_ctors`, `hfv_ctors`, `hrawLp_ctors`, `hnF_lt`, plus canonical binder
annotation alignment) for member `idx` from `Declared.ReadsBlock`, `LoadedReads.RunStore`,
and the observed `KernelCheck::check_modeled_ctors` call. -/
theorem modeledMemberCtorLoads_of_readsBlock
    {cS : Core.ScopedCtx} [cS.TableKeyed]
    {calls cs : List (Call F)} {b₀ bRec : ByteAddr} {ptrBlk rc blockArg r : SourceValue F}
    {start stop : Heap F}
    {data : List Declared.Member} {es : List Declared.Eliminator}
    {idx nP nl : Nat} {mem : Declared.Member}
    (ht : cS.t.check = .ok ())
    (hstore : LoadedReads.RunStore calls cS.E)
    (hbd : Bounded calls)
    (hread : Declared.ReadsBlock calls cS.t cS.E b₀ bRec ptrBlk data es)
    (hidx_lt : idx < 72057594037927936)
    (hmem : data[idx]? = some mem)
    (hnP : ∀ m0, data[0]? = some m0 → nP = m0.raw.params)
    (hnl : ∀ m0, data[0]? = some m0 → nl = m0.raw.lvls)
    (hnc_lt : mem.shape.ctors.length < 72057594037927936)
    (hbp : Bytes.RepAddressRef addrTy start b₀ blockArg)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (ev : ObsFn W "KernelCheck::check_modeled_ctors"
      [rc, .field (nP : F), .field (mem.shape.nIdx : F), .field (mem.shape.ctors.length : F),
        .field (nl : F), blockArg, .field (idx : F), .field 0, .field 0] start r stop cs) :
    ∃ ctorsA : List (ConstantVal .anon × Nat),
      ModeledMemberCtorLoads cS.κ b₀ (idx : F) nP calls mem.shape.ctors ctorsA ∧
      (∀ src ms, Ix.Cert.recordAt cS.E (ixAddr b₀) = some src → src.info = .muts ms →
        ∀ ind, ms[idx]? = some (.indc ind) →
        ∀ j (hj : j < mem.shape.ctors.length) (hjA : j < ctorsA.length) (ct : Ixon.Constructor),
          ind.ctors[j]? = some ct →
          canonBinderAnn src ct.lvls.toNat
            (((Ingress.mutsRootOffset ms.toList idx : Nat) : F) + 1 + (j : F))
            ct.typ (mem.shape.ctors[j]'hj).1.type =
            some (ctorsA[j]'hjA).1.type) ∧
      (∀ j < mem.shape.ctors.length, ∀ c, mem.shape.ctors[j]? = some c →
        ∀ (bp ptr : SourceValue F) (h h' : Heap F) (cs_c : List (Call F)),
          (∀ cl ∈ cs_c, cl ∈ calls) →
          Bytes.RepAddressRef addrTy h b₀ bp →
          ObsFn W "Ingress::get_ci_cprj" [bp, .field (idx : F), .field (j : F)] h ptr h' cs_c →
          ∀ nl' cty' cblk' mi' sl' cnp' cnf' uns',
            loadValue h' ptr = .ok (.construct kciEnum "Ctor"
              [nl', cty', cblk', mi', sl', cnp', cnf', uns']) →
            Decl.NoTopLetSpine (nP + c.2) h' cty') ∧
      (∀ c ∈ mem.shape.ctors, c.1.levelParams = List.range nl) ∧
      (∀ c ∈ mem.shape.ctors, c.1.type.looseBVarsBounded 0 = true) ∧
      (∀ c ∈ mem.shape.ctors, c.1.type.hasFvar = false) ∧
      (∀ c ∈ mem.shape.ctors, c.1.type.allLevelParamsDefined c.1.levelParams = true) ∧
      (∀ c ∈ mem.shape.ctors, c.2 < 72057594037927936) := by
  classical
  obtain ⟨source, members, first, inds, _, _, _, _, _, _, rows,
    hrec, hshape, hfirstAt, horder, _, _, _, _, _, _, _, _, _, _,
    hdecl, _, _, _, hrecordsEq, hpins⟩ := hread
  rw [hrecordsEq] at hpins
  obtain ⟨hindPins, hctorsPins⟩ := recordPins_ind_ctors hpins
  obtain ⟨hdataLen, _⟩ := declaredMembers_length hdecl
  have hidx_data : idx < data.length := (List.getElem?_eq_some_iff.mp hmem).1
  have hidx_inds : idx < inds.length := by omega
  let ind := inds[idx]'hidx_inds
  have hatIndList : inds[idx]? = some ind := List.getElem?_eq_getElem hidx_inds
  obtain ⟨indTy, xs, hmemForm, _, hmapM⟩ := hdecl.atMember hatIndList
  rw [Nat.zero_add] at hmemForm
  have hmemEq : mem = Declared.fromRecord cS.t (ixAddr b₀) idx ind indTy xs :=
    Option.some.inj (hmem.symm.trans hmemForm)
  subst hmemEq
  have hfirstInd0 : inds[0]? = some first := by
    rw [← Array.getElem?_toList, horder, List.getElem?_map] at hfirstAt
    obtain ⟨i0, hi0, heq0⟩ := Option.map_eq_some_iff.mp hfirstAt
    rw [Ixon.MutConst.indc.inj heq0] at hi0
    exact hi0
  obtain ⟨_, _, hm0Form, _, _⟩ := hdecl.atMember hfirstInd0
  have hnP_eq : nP = first.params.toNat := by
    have h0 := hnP _ hm0Form
    simpa [Declared.fromRecord, Ix.Kernel.Reader.indRecordOf] using h0
  have hnl_eq : nl = first.lvls.toNat := by
    have h0 := hnl _ hm0Form
    simpa [Declared.fromRecord, Ix.Kernel.Reader.indRecordOf] using h0
  have hindPin : (Ix.Kernel.Reader.indRecordOf ind).isUnsafe = false ∧
      (Ix.Kernel.Reader.indRecordOf ind).lvls = first.lvls.toNat ∧
      (Ix.Kernel.Reader.indRecordOf ind).params = first.params.toNat := by
    have hget : (inds.map Ix.Kernel.Reader.indRecordOf)[idx]? =
        some (Ix.Kernel.Reader.indRecordOf ind) := by
      rw [List.getElem?_map, hatIndList]; rfl
    simpa [wireFacts] using indPins_at hindPins hget
  have hindParams : ind.params.toNat = nP := hindPin.2.2.trans hnP_eq.symm
  have hindLvls : ind.lvls.toNat = nl := hindPin.2.1.trans hnl_eq.symm
  have hatMembers : members.toList[idx]? = some (.indc ind) := by
    rw [horder, List.getElem?_map, hatIndList]; rfl
  have hrowsAt : rows[idx]? = some xs := by
    have hraw := hdecl.rawRows.2
    have hget : (data.map fun m => m.ctors.map Declared.FieldRow.raw)[idx]? = some xs := by
      rw [List.getElem?_map, hmemForm]
      simp [Declared.fromRecord, Declared.fieldRows, Function.comp_def]
    rwa [hraw] at hget
  have hctorPinsIdx : ctorPins (wireFacts first inds (classShapesAt _) _) 0 xs = .ok :=
    ctorsPins_at hctorsPins hrowsAt
  obtain ⟨hxsLen, hmapMAt⟩ := list_mapM_option_at hmapM
  have hctorsLen : (Declared.fromRecord cS.t (ixAddr b₀) idx ind indTy xs).shape.ctors.length =
      xs.length := by
    simp [Declared.fromRecord, Declared.Member.shape, Declared.fieldRows]
  have hindCtorsLen : ind.ctors.size = xs.length := by
    rw [← Array.length_toList, ← hxsLen]
  have hnc_ind : ind.ctors.size < 72057594037927936 := by omega
  have htrav : Traversal calls ind rc (.field (ind.indices.toNat : F)) blockArg idx 0 start := by
    refine ⟨r, stop, cs, hsub, ?_⟩
    rw [hindParams, hindLvls, hindCtorsLen]
    simpa [Declared.fromRecord, Declared.Member.shape, Declared.fieldRows,
      Ix.Kernel.Reader.indRecordOf] using ev
  -- Per-constructor extraction
  have hperCtor : ∀ j (hj : j < xs.length),
      ∃ (ct : Ixon.Constructor) (x : CtorRecord .anon) (cvCa : ConstantVal .anon),
        ind.ctors.toList[j]? = some ct ∧
        xs[j]? = some x ∧
        x = Ix.Kernel.Reader.ctorRecordOf ct x.type ∧
        (exprReader cS.t (fun a => cS.E.blobs.get? a) source id
          (blockSelf cS.t (ixAddr b₀) members)).read ct.typ = .ok x.type ∧
        ct.isUnsafe = false ∧
        ct.lvls.toNat = nl ∧
        ct.cidx.toNat = j ∧
        ct.params.toNat = nP ∧
        ct.fields.toNat < 72057594037927936 ∧
        x.type.looseBVarsBounded 0 = true ∧
        x.type.hasFvar = false ∧
        x.type.allLevelParamsDefined (List.range nl) = true ∧
        ValStored cvCa ⟨cS.κ (Core.cprjAddr (ixAddr b₀) idx j), List.range nl, x.type⟩ ∧
        CtorSpine (nP + ct.fields.toNat) x.type ∧
        canonBinderAnn source nl
          (((Ingress.mutsRootOffset members.toList idx : Nat) : F) + 1 + (j : F)) ct.typ x.type =
          some cvCa.type := by
    intro j hj
    have hj_ct : j < ind.ctors.toList.length := by omega
    let ct := ind.ctors.toList[j]'hj_ct
    have hatCt : ind.ctors.toList[j]? = some ct := List.getElem?_eq_getElem hj_ct
    let x := xs[j]'hj
    have hatX : xs[j]? = some x := List.getElem?_eq_getElem hj
    have hwire := hmapMAt hatCt hatX
    unfold ctorWireAt at hwire
    cases hreadCt : (exprReader cS.t (fun a => cS.E.blobs.get? a) source id
        (blockSelf cS.t (ixAddr b₀) members)).read ct.typ with
    | error _ => rw [hreadCt] at hwire; simp [Except.toOption] at hwire
    | ok rawTy =>
      rw [hreadCt] at hwire
      simp only [Except.toOption, Option.map_some, Option.some.injEq] at hwire
      have hx_type : x.type = rawTy := by rw [← hwire]; rfl
      have hreadX : (exprReader cS.t (fun a => cS.E.blobs.get? a) source id
          (blockSelf cS.t (ixAddr b₀) members)).read ct.typ = .ok x.type := by
        rw [hx_type]; exact hreadCt
      obtain ⟨hsafe, hlvls, hcidx, hparams⟩ := ctorPins_at hctorPinsIdx hatX
      rw [← hwire] at hsafe hlvls hcidx hparams
      simp only [Ix.Kernel.Reader.ctorRecordOf, wireFacts, Nat.zero_add] at hsafe hlvls hcidx hparams
      have hlvls' : ct.lvls.toNat = nl := hlvls.trans hnl_eq.symm
      have hparams' : ct.params.toNat = nP := hparams.trans hnP_eq.symm
      obtain ⟨h_j, ptr, ty, blk, i', nf, m, cs_j, before, after, output, checks, pre, post, result, sub,
        hbp_j, hsub_j, hload_j, hld_j, hmbef, hevret, hmpre, hmem_j, hval_j⟩ :=
        traversal_at hnc_ind ind.ctors.size 0 (Nat.zero_add _) hbp htrav j (Nat.zero_le j) (by omega)
      -- Extract well-scopedness from `validate_expr_well_scoped`
      obtain ⟨_, _, _, bytes, src', ms', ind', ct', blobs, value, hhB, haB, hdeB, -, hms',
        hind', hct', hhp, hld', hraw, _, _, _, _, _⟩ :=
        Ingress.get_ci_cprj_origin_spec (RomBound.bounded_mono hbd hsub_j) hbp_j hload_j
      have hrecAt : Ix.Cert.recordAt cS.E (ixAddr b₀) = some source := by
        rwa [← hstore.recordOf_eq_recordAt]
      have hsrcEq : src' = source :=
        hstore.record_eq hrecAt (Core.hashed_mono hsub_j hhB) haB hdeB
      subst src'
      have hmsEq : ms' = members := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hshape)
      subst ms'
      have hvalIdx : ZMod.val (idx : F) = idx := Ingress.val_cast_u56_ing hidx_lt
      have hvalJ : ZMod.val (j : F) = j := Ingress.val_cast_u56_ing (by omega)
      rw [hvalIdx, hatMembers] at hind'
      injection hind' with hi_mc; injection hi_mc with hi_eq; subst ind'
      rw [hvalJ, hatCt] at hct'
      injection hct' with hct_eq; subst ct'
      obtain ⟨hcnlBound, _, hcnpBound, hcnfBound, _, tyPtr, _, _, _, _, hvalEq, hrawTy⟩ := hraw
      rw [hvalEq] at hld'
      rw [hld'] at hld_j
      injection hld_j with hval; injection hval with _ _ hargs
      injection hargs with _ hargs; injection hargs with htyArg hargs
      injection hargs with _ hargs; injection hargs with _ hargs
      injection hargs with _ hargs; injection hargs with _ hargs
      injection hargs with hnfArg _
      subst htyArg hnfArg
      rw [hindLvls, ← hlvls'] at hval_j hmem_j
      obtain ⟨_, hlbd, hrawLp⟩ :=
        Assembly.validate_expr_well_scoped_spec hbd hcnlBound hrawTy hmpre hreadX hval_j hmem_j
      have hfv : x.type.hasFvar = false := exprReader_hasFvar_false hreadX
      obtain ⟨cvCa, cty', _, rawSyn, hld_ex, hvs, _, hRawTm, hErase, hcanon, hnfLt⟩ :=
        get_ci_cprj_to_valRepExact ht hstore hbd hrec hshape hidx_lt (by omega)
          hatMembers hatCt hreadX hlbd hrawLp hsafe hcidx hsub_j hbp_j hload_j
      rw [hld_ex] at hld'
      injection hld' with hv'; injection hv' with _ _ hargs'
      injection hargs' with _ hargs'; injection hargs' with htyEq' _
      subst cty'
      rw [hindParams, ← hparams'] at hevret
      have hSpineSyn : CtorSpine (ct.params.toNat + ct.fields.toNat) rawSyn :=
        returned_spine (by omega) ((hRawTm 0 (fun _ => default)).mono hmbef) hevret
      have hSpine : CtorSpine (nP + ct.fields.toNat) x.type := by
        rw [← hparams']
        exact CtorSpine.restore (hErase ▸ hSpineSyn.erase)
      rw [hlvls'] at hrawLp hvs hcanon
      exact ⟨ct, x, cvCa, hatCt, hatX, by rw [← hwire]; rfl, hreadX,
        hsafe, hlvls', hcidx, hparams', hnfLt, hlbd, hfv, hrawLp, hvs, hSpine, hcanon⟩
  -- Build `ctorsA` by choosing the canonical `cvCa` at each slot `j < xs.length`
  let ctorsA : List (ConstantVal .anon × Nat) :=
    (List.finRange xs.length).map fun j =>
      let h := hperCtor j.1 j.2
      let ct := Classical.choose h
      let x := Classical.choose (Classical.choose_spec h)
      let cvCa := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      (cvCa, x.fields)
  have hctorsAt : ∀ j (hj : j < xs.length),
      (Declared.fromRecord cS.t (ixAddr b₀) idx ind indTy xs).shape.ctors[j]? =
        some (Declared.FieldRow.cv ⟨keyOf cS.t (ctorAddr (ixAddr b₀) idx (xs[j]'hj).cidx), xs[j]'hj⟩,
          (xs[j]'hj).fields) := by
    intro j hj
    simp [Declared.fromRecord, Declared.Member.shape, Declared.fieldRows, List.getElem?_eq_getElem hj]
  have hloads : ModeledMemberCtorLoads cS.κ b₀ (idx : F) nP calls
      (Declared.fromRecord cS.t (ixAddr b₀) idx ind indTy xs).shape.ctors ctorsA := by
    refine ⟨by simp [ctorsA, hctorsLen], ?_⟩
    intro j hj
    have hj_xs : j < xs.length := by omega
    have hp := hperCtor j hj_xs
    let ct := Classical.choose hp
    let x := Classical.choose (Classical.choose_spec hp)
    let cvCa := Classical.choose (Classical.choose_spec (Classical.choose_spec hp))
    obtain ⟨hatCt, hatX, hxEq, hreadCt, hsafe, hlvls, hcidx, hparams, _, hlbd, _, hrawLp, hvs, _, hcanon⟩ :=
      show ind.ctors.toList[j]? = some ct ∧
        xs[j]? = some x ∧
        x = Ix.Kernel.Reader.ctorRecordOf ct x.type ∧
        (exprReader cS.t (fun a => cS.E.blobs.get? a) source id
          (blockSelf cS.t (ixAddr b₀) members)).read ct.typ = .ok x.type ∧
        ct.isUnsafe = false ∧
        ct.lvls.toNat = nl ∧
        ct.cidx.toNat = j ∧
        ct.params.toNat = nP ∧
        ct.fields.toNat < 72057594037927936 ∧
        x.type.looseBVarsBounded 0 = true ∧
        x.type.hasFvar = false ∧
        x.type.allLevelParamsDefined (List.range nl) = true ∧
        ValStored cvCa ⟨cS.κ (Core.cprjAddr (ixAddr b₀) idx j), List.range nl, x.type⟩ ∧
        CtorSpine (nP + ct.fields.toNat) x.type ∧
        canonBinderAnn source nl
          (((Ingress.mutsRootOffset members.toList idx : Nat) : F) + 1 + (j : F)) ct.typ x.type =
          some cvCa.type from
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp))
    have hxAt : xs[j]'hj_xs = x := Option.some.inj ((List.getElem?_eq_getElem hj_xs).symm.trans hatX)
    have hcAt := hctorsAt j hj_xs
    rw [hxAt] at hcAt
    have hcaAt : ctorsA[j]? = some (cvCa, x.fields) := by
      rw [List.getElem?_eq_getElem (by simp [ctorsA]; exact hj_xs)]
      simp only [ctorsA, List.getElem_map, List.getElem_finRange]
      rfl
    have hcvEq : Declared.FieldRow.cv ⟨keyOf cS.t (ctorAddr (ixAddr b₀) idx x.cidx), x⟩ =
        ⟨cS.κ (Core.cprjAddr (ixAddr b₀) idx j), List.range nl, x.type⟩ := by
      have hκ : cS.κ = Core.keyOf cS.t := cS.κ_eq
      have hx_cidx : x.cidx = j := by rw [hxEq]; exact hcidx
      have hx_lvls : x.lvls = nl := by rw [hxEq]; exact hlvls
      rw [Declared.FieldRow.cv, hκ, LoadedReads.ctorAddr_eq_cprjAddr, hx_cidx, hx_lvls]
      rfl
    refine ⟨_, cvCa, hcAt, hcaAt, hcvEq ▸ hvs, ?_⟩
    intro bp ptr h h' cs_call hsub_call hbp_call ev_call
    obtain ⟨cvCa', cty, cblk, _, hld', hvs', hvalRep', _, _, hcanon', _⟩ :=
      get_ci_cprj_to_valRepExact ht hstore hbd hrec hshape hidx_lt (by omega)
        hatMembers hatCt hreadCt hlbd (hlvls ▸ hrawLp) hsafe hcidx
        hsub_call hbp_call ev_call
    have hcanon'' : canonBinderAnn source nl
        (((Ingress.mutsRootOffset members.toList idx : Nat) : F) + 1 + (j : F)) ct.typ x.type =
        some cvCa'.type := hlvls ▸ hcanon'
    have hvs'' : ValStored cvCa' ⟨cS.κ (Core.cprjAddr (ixAddr b₀) idx j), List.range nl, x.type⟩ :=
      hlvls ▸ hvs'
    have htyEq : cvCa'.type = cvCa.type := Option.some.inj (hcanon''.symm.trans hcanon)
    have hcvCaEq : cvCa' = cvCa := by
      have hn : cvCa'.name = cvCa.name := hvs''.1.trans hvs.1.symm
      have hl : cvCa'.levelParams = cvCa.levelParams := hvs''.2.1.trans hvs.2.1.symm
      exact match cvCa', cvCa, hn, hl, htyEq with
        | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
    rw [hcvCaEq] at hvalRep'
    refine ⟨.field (ct.lvls.toNat : F), cty, cblk, .field (ct.params.toNat : F),
      .field (ct.fields.toNat : F), hld', hvalRep', ?_, ?_⟩
    · rw [hparams]
    · show Value.field (ct.fields.toNat : F) = Value.field (x.fields : F)
      rw [hxEq]; rfl
  refine ⟨ctorsA, hloads, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro src' ms' hrec' hshape' ind' hmsIdx' j hj hjA ct' hct'
    have hrecAt : Ix.Cert.recordAt cS.E (ixAddr b₀) = some source := by
      rwa [← hstore.recordOf_eq_recordAt]
    have hsrcEq : src' = source := Option.some.inj (hrec'.symm.trans hrecAt)
    subst src'
    have hmsEq : ms' = members := Ixon.ConstantInfo.muts.inj (hshape'.symm.trans hshape)
    subst ms'
    have hmsIdx : members[idx]? = some (.indc ind) := by
      rwa [← Array.getElem?_toList]
    have hindEq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hmsIdx'.symm.trans hmsIdx))
    subst ind'
    have hj_xs : j < xs.length := by omega
    have hp := hperCtor j hj_xs
    let ct := Classical.choose hp
    let x := Classical.choose (Classical.choose_spec hp)
    let cvCa := Classical.choose (Classical.choose_spec (Classical.choose_spec hp))
    obtain ⟨hatCt, hatX, _, _, _, hlvls, _, _, _, _, _, _, _, _, hcanon⟩ :=
      show ind.ctors.toList[j]? = some ct ∧
        xs[j]? = some x ∧
        x = Ix.Kernel.Reader.ctorRecordOf ct x.type ∧
        (exprReader cS.t (fun a => cS.E.blobs.get? a) source id
          (blockSelf cS.t (ixAddr b₀) members)).read ct.typ = .ok x.type ∧
        ct.isUnsafe = false ∧
        ct.lvls.toNat = nl ∧
        ct.cidx.toNat = j ∧
        ct.params.toNat = nP ∧
        ct.fields.toNat < 72057594037927936 ∧
        x.type.looseBVarsBounded 0 = true ∧
        x.type.hasFvar = false ∧
        x.type.allLevelParamsDefined (List.range nl) = true ∧
        ValStored cvCa ⟨cS.κ (Core.cprjAddr (ixAddr b₀) idx j), List.range nl, x.type⟩ ∧
        CtorSpine (nP + ct.fields.toNat) x.type ∧
        canonBinderAnn source nl
          (((Ingress.mutsRootOffset members.toList idx : Nat) : F) + 1 + (j : F)) ct.typ x.type =
          some cvCa.type from
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp))
    have hctEq : ct' = ct :=
      Option.some.inj ((by rw [Array.getElem?_toList]; exact hct' : ind.ctors.toList[j]? = some ct').symm.trans hatCt)
    subst ct'
    have hxAt : xs[j]'hj_xs = x := Option.some.inj ((List.getElem?_eq_getElem hj_xs).symm.trans hatX)
    have hcAt := hctorsAt j hj_xs
    rw [hxAt] at hcAt
    have hrawTyEq : ((Declared.fromRecord cS.t (ixAddr b₀) idx ind indTy xs).shape.ctors[j]'hj).1.type = x.type := by
      have h1 := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hcAt)
      rw [h1]; rfl
    have hcvCaEq : (ctorsA[j]'hjA).1 = cvCa := by
      simp only [ctorsA, List.getElem_map, List.getElem_finRange]
      rfl
    rw [hrawTyEq, hcvCaEq, hlvls]
    exact hcanon
  · intro j hj c hc bp ptr h h' cs_c hsub_c hbp_c ev_c nl' cty' cblk' mi' sl' cnp' cnf' uns' hld_c
    have hj_xs : j < xs.length := by omega
    obtain ⟨ct, x, _, hatCt, hatX, hxEq, hreadCt, hsafe, hlvls, hcidx, _, _, hlbd, _, hrawLp, _, hSpine, _⟩ :=
      hperCtor j hj_xs
    have hxAt : xs[j]'hj_xs = x := Option.some.inj ((List.getElem?_eq_getElem hj_xs).symm.trans hatX)
    have hcAt := hctorsAt j hj_xs
    rw [hxAt] at hcAt
    have hcEq := Option.some.inj (hc.symm.trans hcAt)
    subst hcEq
    obtain ⟨_, cty, _, rawSyn, hld', _, _, hRawTm, hErase, _, _⟩ :=
      get_ci_cprj_to_valRepExact ht hstore hbd hrec hshape hidx_lt (by omega)
        hatMembers hatCt hreadCt hlbd (hlvls ▸ hrawLp) hsafe hcidx
        hsub_c hbp_c ev_c
    rw [hld'] at hld_c
    injection hld_c with hv; injection hv with _ _ hargs
    injection hargs with _ hargs; injection hargs with hctyEq _
    subst hctyEq
    have hSpineSyn : CtorSpine (nP + ct.fields.toNat) rawSyn :=
      CtorSpine.restore (hErase.symm ▸ hSpine.erase)
    have hnfEq : x.fields = ct.fields.toNat := by rw [hxEq]; rfl
    show Decl.NoTopLetSpine (nP + x.fields) h' cty
    rw [hnfEq]
    exact noTopLetSpine_of_rawTmExact_ctorSpine hSpineSyn (hRawTm 0 (fun _ => default))
  · intro c hc
    obtain ⟨j, hget⟩ := List.mem_iff_getElem?.mp hc
    have hj := (List.getElem?_eq_some_iff.mp hget).1
    have hj_xs : j < xs.length := by omega
    obtain ⟨ct, x, _, _, hatX, hxEq, _, _, hlvls, _, _, _, _, _, _, _, _, _⟩ := hperCtor j hj_xs
    have hxAt : xs[j]'hj_xs = x := Option.some.inj ((List.getElem?_eq_getElem hj_xs).symm.trans hatX)
    have hcAt := hctorsAt j hj_xs
    rw [hxAt] at hcAt
    have hcEq := Option.some.inj (hget.symm.trans hcAt)
    subst hcEq
    rw [Declared.FieldRow.cv, hxEq]; simp [Ix.Kernel.Reader.ctorRecordOf, hlvls]
  · intro c hc
    obtain ⟨j, hget⟩ := List.mem_iff_getElem?.mp hc
    have hj := (List.getElem?_eq_some_iff.mp hget).1
    have hj_xs : j < xs.length := by omega
    obtain ⟨ct, x, _, _, hatX, _, _, _, _, _, _, _, hlbd, _, _, _, _, _⟩ := hperCtor j hj_xs
    have hxAt : xs[j]'hj_xs = x := Option.some.inj ((List.getElem?_eq_getElem hj_xs).symm.trans hatX)
    have hcAt := hctorsAt j hj_xs
    rw [hxAt] at hcAt
    have hcEq := Option.some.inj (hget.symm.trans hcAt)
    subst hcEq
    exact hlbd
  · intro c hc
    obtain ⟨j, hget⟩ := List.mem_iff_getElem?.mp hc
    have hj := (List.getElem?_eq_some_iff.mp hget).1
    have hj_xs : j < xs.length := by omega
    obtain ⟨ct, x, _, _, hatX, _, _, _, _, _, _, _, _, hfv, _, _, _, _⟩ := hperCtor j hj_xs
    have hxAt : xs[j]'hj_xs = x := Option.some.inj ((List.getElem?_eq_getElem hj_xs).symm.trans hatX)
    have hcAt := hctorsAt j hj_xs
    rw [hxAt] at hcAt
    have hcEq := Option.some.inj (hget.symm.trans hcAt)
    subst hcEq
    exact hfv
  · intro c hc
    obtain ⟨j, hget⟩ := List.mem_iff_getElem?.mp hc
    have hj := (List.getElem?_eq_some_iff.mp hget).1
    have hj_xs : j < xs.length := by omega
    obtain ⟨ct, x, _, _, hatX, hxEq, _, _, hlvls, _, _, _, _, _, hrawLp, _, _, _⟩ := hperCtor j hj_xs
    have hxAt : xs[j]'hj_xs = x := Option.some.inj ((List.getElem?_eq_getElem hj_xs).symm.trans hatX)
    have hcAt := hctorsAt j hj_xs
    rw [hxAt] at hcAt
    have hcEq := Option.some.inj (hget.symm.trans hcAt)
    subst hcEq
    have hl : x.lvls = nl := by rw [hxEq]; exact hlvls
    show x.type.allLevelParamsDefined (List.range x.lvls) = true
    rw [hl]; exact hrawLp
  · intro c hc
    obtain ⟨j, hget⟩ := List.mem_iff_getElem?.mp hc
    have hj := (List.getElem?_eq_some_iff.mp hget).1
    have hj_xs : j < xs.length := by omega
    obtain ⟨ct, x, _, _, hatX, hxEq, _, _, _, _, _, hnfLt, _, _, _, _, _, _⟩ := hperCtor j hj_xs
    have hxAt : xs[j]'hj_xs = x := Option.some.inj ((List.getElem?_eq_getElem hj_xs).symm.trans hatX)
    have hcAt := hctorsAt j hj_xs
    rw [hxAt] at hcAt
    have hcEq := Option.some.inj (hget.symm.trans hcAt)
    subst hcEq
    show x.fields < 72057594037927936
    rw [hxEq]; exact hnfLt

/-! ## Section 3: Parameter agreement (`StructDomsShared` → `SharedStructDomsJ` / `StructDomsJ`) -/

/-- From an observed `KernelCheck::check_param_agreement` call between former `cvTa.type` and
constructor `cvCa.type`, extract `SharedStructDomsJ rulesJ cS.env fvsP tfvs nP` unconditionally
for all `nP : Nat`. -/
theorem sharedStructDomsJ_of_check_param_agreement {cS : Core.ScopedCtx} [cS.TableKeyed]
    {nP : Nat} {ta tb : KExpr} {fvsP tfvs : List KExpr} {crest trest : KExpr}
    {tbs cbs : List (KExpr × BinderMeta)} {tbody cbody : KExpr}
    {rc pta ptb paOut : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hnP_lt : nP < 72057594037927936)
    (hrc : Core.RCRep cS.t cS.lim h rc)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.CoreGood cS cs)
    (hta : Decl.TmExact cS.κ 0 (fun _ => default) h 0 ta pta)
    (htb : Decl.TmExact cS.κ 0 (fun _ => default) h 0 tb ptb)
    (ev : ObsFn W "KernelCheck::check_param_agreement"
      [rc, pta, ptb, .field (nP : F)] h paOut h' cs)
    (hopT : openPisAtFvars nP ta 0 = some (tfvs, trest))
    (hopC : openPisAtFvars nP tb 0 = some (fvsP, crest))
    (hstT : ta.stripPis nP = some (tbs, tbody))
    (hstC : tb.stripPis nP = some (cbs, cbody))
    (hclosed : tb.hasFvar = false) :
    SharedStructDomsJ rulesJ cS.env fvsP tfvs nP := by
  have hshared : Decl.StructDomsShared cS.env ta tb nP :=
    Decl.check_param_agreement_scoped_spec (c := cS) (by omega) hrc hef hlf.toScopedLoadBase
      (Core.ScopedCoreFacts.fires ⟨hef, hlf⟩) hgood hta.toTm htb.toTm ev
  exact hshared.toSharedPins hopT hopC hstT hstC hclosed

/-- For `nP = 0`, `StructDomsJ` holds vacuously. -/
theorem structDomsJ_zero {env : Env .anon} {fvsP tfvs : List KExpr} :
    StructDomsJ rulesJ env 0 fvsP (tfvs.map Expr.fvarTypeD) 0 := by
  intro i hi
  exact absurd hi (Nat.not_lt_zero i)

/-- For `nP = 1`, `Decl.StructDomsShared` unconditionally implies `StructDomsJ`. -/
theorem structDomsJ_of_structDomsShared_one {env : Env .anon} {ta tb : KExpr}
    {fvsP tfvs : List KExpr} {crest trest : KExpr}
    (hshared : Decl.StructDomsShared env ta tb 1)
    (hopT : openPisAtFvars 1 ta 0 = some (tfvs, trest))
    (hopC : openPisAtFvars 1 tb 0 = some (fvsP, crest)) :
    StructDomsJ rulesJ env 0 fvsP (tfvs.map Expr.fvarTypeD) 1 := by
  have hpa := paramsAgree_of_structDomsShared_one hshared
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  have hlenC : fvsP.length = 1 := Decl.openPisAtFvars_len 1 hopC
  have hlenT : tfvs.length = 1 := Decl.openPisAtFvars_len 1 hopT
  have hde := hpa tfvs trest fvsP crest hopT hopC 0 (by omega) (by omega)
  refine ⟨fvsP[0]'(by omega), (tfvs[0]'(by omega)).fvarTypeD,
    List.getElem?_eq_getElem (by omega), ?_, hde⟩
  rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]
  rfl

/-- For `nP ≤ 1`, `Decl.StructDomsShared` unconditionally implies `StructDomsJ`. -/
theorem structDomsJ_of_structDomsShared_le_one {env : Env .anon} {nP : Nat} {ta tb : KExpr}
    {fvsP tfvs : List KExpr} {crest trest : KExpr}
    (hle : nP ≤ 1)
    (hshared : Decl.StructDomsShared env ta tb nP)
    (hopT : openPisAtFvars nP ta 0 = some (tfvs, trest))
    (hopC : openPisAtFvars nP tb 0 = some (fvsP, crest)) :
    StructDomsJ rulesJ env 0 fvsP (tfvs.map Expr.fvarTypeD) nP := by
  match nP, hle with
  | 0, _ => exact structDomsJ_zero
  | 1, _ => exact structDomsJ_of_structDomsShared_one hshared hopT hopC

/-- When the first `nP - 1` parameter domains match syntactically, `Decl.StructDomsShared`
unconditionally implies `StructDomsJ` for any `nP : Nat`. -/
theorem structDomsJ_of_structDomsShared_samePrefix {env : Env .anon} {nP : Nat} {ta tb : KExpr}
    {fvsP tfvs : List KExpr} {crest trest : KExpr}
    {tbs cbs : List (KExpr × BinderMeta)} {tbody cbody : KExpr}
    (hshared : Decl.StructDomsShared env ta tb nP)
    (hopT : openPisAtFvars nP ta 0 = some (tfvs, trest))
    (hopC : openPisAtFvars nP tb 0 = some (fvsP, crest))
    (hstT : ta.stripPis nP = some (tbs, tbody))
    (hstC : tb.stripPis nP = some (cbs, cbody))
    (hpre : ∀ i < nP - 1, (cbs.getD i default).1 = (tbs.getD i default).1) :
    StructDomsJ rulesJ env 0 fvsP (tfvs.map Expr.fvarTypeD) nP := by
  have hpa := paramsAgree_of_structDomsShared_samePrefix hshared hstT hstC hpre
  have hlenC : fvsP.length = nP := Decl.openPisAtFvars_len nP hopC
  have hlenT : tfvs.length = nP := Decl.openPisAtFvars_len nP hopT
  intro i hi
  have hde := hpa tfvs trest fvsP crest hopT hopC i (by omega) (by omega)
  refine ⟨fvsP[i]'(by omega), (tfvs[i]'(by omega)).fvarTypeD,
    List.getElem?_eq_getElem (by omega), ?_, by simpa only [Nat.zero_add] using hde⟩
  rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]
  rfl

/-! ## Section 4: Unwinding `KernelModeled::check_modeled_ctor_guards` and unconditional `SumCtorsRunJ` -/

/-- One constructor slot of `KernelModeled::check_modeled_ctor_guards`: its `get_ci_cprj` load,
`check_param_agreement`, and `check_field_universes` calls. -/
structure ModeledCtorGuardRun (block : Bytes.Address) (indIndex ctorIndex : F)
    (params : Nat) (rc indTy lvl0 : SourceValue F) (start : Heap F)
    (calls : List (Call F)) where
  blockArg : SourceValue F
  ptr : SourceValue F
  before : Heap F
  after : Heap F
  loadCalls : List (Call F)
  nl : SourceValue F
  cty : SourceValue F
  parent : SourceValue F
  member : SourceValue F
  slot : SourceValue F
  numParams : SourceValue F
  numFields : SourceValue F
  unsafeFlag : SourceValue F
  fromStart : Heap.Extends start before
  loaded : ObsFn W "Ingress::get_ci_cprj" [blockArg, .field indIndex, .field ctorIndex]
    before ptr after loadCalls
  blockRep : Bytes.RepAddressRef addrTy before block blockArg
  tag : loadValue after ptr = .ok (.construct kciEnum "Ctor"
    [nl, cty, parent, member, slot, numParams, numFields, unsafeFlag])
  loadSubset : ∀ cl ∈ loadCalls, cl ∈ calls
  paBefore : Heap F
  afterToPa : Heap.Extends after paBefore
  paOut : SourceValue F
  paAfter : Heap F
  paCalls : List (Call F)
  paRun : ObsFn W "KernelCheck::check_param_agreement"
    [rc, indTy, cty, .field (params : F)] paBefore paOut paAfter paCalls
  paSubset : ∀ cl ∈ paCalls, cl ∈ calls
  fuOut : SourceValue F
  fuAfter : Heap F
  fuCalls : List (Call F)
  fuRun : ObsFn W "KernelCheck::check_field_universes"
    [rc, cty, .field (params : F), lvl0] paAfter fuOut fuAfter fuCalls
  fuSubset : ∀ cl ∈ fuCalls, cl ∈ calls

/-- Unwind `KernelModeled::check_modeled_ctor_guards` to a `ModeledCtorGuardRun` for every
constructor slot `k ≤ j < n`. -/
theorem modeled_ctor_guard_runs {b : Bytes.Address} {n params : Nat} {i : F}
    (hn : n < 72057594037927936) {calls : List (Call F)}
    {rc members nl indTy lvl0 isUnsafe : SourceValue F} {start : Heap F} :
    ∀ (m k : Nat) {blockArg r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      m + k = n → Heap.Extends start h → (∀ cl ∈ cs, cl ∈ calls) →
      Bytes.RepAddressRef addrTy h b blockArg →
      ObsFn W "KernelModeled::check_modeled_ctor_guards"
        [rc, blockArg, .field i, .field (n : F), .field (k : F), members, nl,
          .field (params : F), indTy, lvl0, isUnsafe] h r h' cs →
      ∀ j, k ≤ j → j < n →
        Nonempty (ModeledCtorGuardRun b i (j : F) params rc indTy lvl0 start calls) := by
  intro m
  induction m with
  | zero =>
    intro k _ _ _ _ _ hmk _ _ _ _ j hkj hjn
    omega
  | succ m ih =>
    intro k blockArg r h h' cs hmk hst hsub hbp ev j hkj hjn
    have d0 := ObsFn.function_inv (s := IxVM_A.source)
      IxVM_A.KernelModeled.check_modeled_ctor_guards.lookup
      (by simp [IxVM_A.KernelModeled.check_modeled_ctor_guards, ControlLower.hasControl]) ev
    simp only [IxVM_A.KernelModeled.check_modeled_ctor_guards] at d0
    obtain ⟨vSub, mSub, _, _, cSub, cArm, dSub, selSub, dArm, hc0⟩ := d0.matchValue_inv
    obtain ⟨vl, vr, mL, _, _, dL, dR, opSub, hcSub⟩ := dSub.binary_inv
    obtain ⟨ll, hmL, rfl⟩ := dL.var_inv; cases ll; subst mL
    obtain ⟨lr, hmR, rfl⟩ := dR.var_inv; cases lr; subst mSub
    have hvSub : vSub = .field (((n - k : Nat) : F)) := by
      simpa using Decl.evalBinOp_sub_nat (by omega : k ≤ n) opSub
    -- Arm 1: 0 => () (impossible since k < n)
    rcases selectArm_cons_inv selSub with ⟨mt0, rfl⟩ | ⟨_, selSub⟩
    · rw [hvSub, matchPattern_literal] at mt0
      split at mt0
      · next heq =>
        have hv0 : (.field (((n - k : Nat) : F)) : SourceValue F) = .field ((0 : Nat) : F) := by
          simpa using congrArg (fun x : F => (Value.field x : SourceValue F)) heq.symm
        have := Decl.nat_eq_of_field_eq_bounded (by omega) (by decide) hv0
        omega
      · cases mt0
    -- Arm 2: _ => match (*(Ingress::get_ci_cprj(block_addr, ind_idx, cidx)))
    rcases selectArm_cons_inv selSub with ⟨mtW, rfl⟩ | ⟨_, selSub⟩
    · obtain rfl := matchPattern_wildcard_inv mtW
      obtain ⟨vCi, mCi, _, _, cCi, cCiArm, dCi, selCi, dCiArm, hc1⟩ := dArm.matchValue_inv
      obtain ⟨pCi, dpCi, ldCi⟩ := dCi.load_inv
      obtain ⟨vsCi, mCiArgs, _, csCi, aCi, evCi, hcCi⟩ := dpCi.call_inv
      rw [instanceName_plain_some] at evCi
      obtain ⟨_, _, mC1, _, _, rfl, dC1, aC1, hcC1⟩ := aCi.cons_inv
      obtain ⟨lC1, hmC1, rfl⟩ := dC1.var_inv; cases lC1; subst mC1
      obtain ⟨_, _, mC2, _, _, rfl, dC2, aC2, hcC2⟩ := aC1.cons_inv
      obtain ⟨lC2, hmC2, rfl⟩ := dC2.var_inv; cases lC2; subst mC2
      obtain ⟨_, _, mC3, _, _, rfl, dC3, aC3, hcC3⟩ := aC2.cons_inv
      obtain ⟨lC3, hmC3, rfl⟩ := dC3.var_inv; cases lC3; subst mC3
      obtain ⟨rfl, hmC4, hcC4⟩ := aC3.nil_inv; subst mCiArgs
      -- Single arm: KConstantInfo::Ctor(_, cty, _, _, _, _, _, _)
      rcases selectArm_cons_inv selCi with ⟨mtCtor, rfl⟩ | ⟨_, selCi⟩
      · obtain ⟨vsCtor, hvCtor, -, mlCtor⟩ := matchPattern_construct_inv mtCtor
        rw [Obs.Names.n11677430323439928978] at hvCtor
        subst hvCtor
        obtain ⟨xnl, _, _, _, rfl, mt1, ml1, rfl⟩ := matchListWith_cons_inv mlCtor
        obtain rfl := matchPattern_wildcard_inv mt1
        obtain ⟨xcty, _, _, _, rfl, mt2, ml2, rfl⟩ := matchListWith_cons_inv ml1
        obtain rfl := matchPattern_bind_inv mt2
        obtain ⟨xpar, _, _, _, rfl, mt3, ml3, rfl⟩ := matchListWith_cons_inv ml2
        obtain rfl := matchPattern_wildcard_inv mt3
        obtain ⟨xmem, _, _, _, rfl, mt4, ml4, rfl⟩ := matchListWith_cons_inv ml3
        obtain rfl := matchPattern_wildcard_inv mt4
        obtain ⟨xslot, _, _, _, rfl, mt5, ml5, rfl⟩ := matchListWith_cons_inv ml4
        obtain rfl := matchPattern_wildcard_inv mt5
        obtain ⟨xnp, _, _, _, rfl, mt6, ml6, rfl⟩ := matchListWith_cons_inv ml5
        obtain rfl := matchPattern_wildcard_inv mt6
        obtain ⟨xnf, _, _, _, rfl, mt7, ml7, rfl⟩ := matchListWith_cons_inv ml6
        obtain rfl := matchPattern_wildcard_inv mt7
        obtain ⟨xuns, _, _, _, rfl, mt8, ml8, rfl⟩ := matchListWith_cons_inv ml7
        obtain rfl := matchPattern_wildcard_inv mt8
        obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml8
        -- 1. check_uniform_occs(...)
        obtain ⟨_, mUni, _, cUni, cSeq1, dUni, mtUni, dSeq1, hc2⟩ := dCiArm.letValue_inv
        obtain rfl := matchPattern_wildcard_inv mtUni
        have extUni : Heap.Extends mCi mUni := dUni.heap_extends
        -- 2. KernelCheck::check_param_agreement(rc, ind_ty, cty, np)
        obtain ⟨vPa, mPa, _, cPa, cSeq2, dPa, mtPa, dSeq2, hc3⟩ := dSeq1.letValue_inv
        obtain rfl := matchPattern_wildcard_inv mtPa
        obtain ⟨vsPa, mPaArgs, _, csPa, aPa, evPa, hcPa⟩ := dPa.call_inv
        rw [instanceName_plain_some] at evPa
        obtain ⟨_, _, mP1, _, _, rfl, dP1, aP1, hcP1⟩ := aPa.cons_inv
        obtain ⟨lP1, hmP1, rfl⟩ := dP1.var_inv; cases lP1; subst mP1
        obtain ⟨_, _, mP2, _, _, rfl, dP2, aP2, hcP2⟩ := aP1.cons_inv
        obtain ⟨lP2, hmP2, rfl⟩ := dP2.var_inv; cases lP2; subst mP2
        obtain ⟨_, _, mP3, _, _, rfl, dP3, aP3, hcP3⟩ := aP2.cons_inv
        obtain ⟨lP3, hmP3, rfl⟩ := dP3.var_inv; cases lP3; subst mP3
        obtain ⟨_, _, mP4, _, _, rfl, dP4, aP4, hcP4⟩ := aP3.cons_inv
        obtain ⟨lP4, hmP4, rfl⟩ := dP4.var_inv; cases lP4; subst mP4
        obtain ⟨rfl, hmP5, hcP5⟩ := aP4.nil_inv; subst mPaArgs
        -- 3. KernelCheck::check_field_universes(rc, cty, np, lvl0)
        obtain ⟨vFu, mFu, _, cFu, cSeq3, dFu, mtFu, dSeq3, hc4⟩ := dSeq2.letValue_inv
        obtain rfl := matchPattern_wildcard_inv mtFu
        obtain ⟨vsFu, mFuArgs, _, csFu, aFu, evFu, hcFu⟩ := dFu.call_inv
        rw [instanceName_plain_some] at evFu
        obtain ⟨_, _, mF1, _, _, rfl, dF1, aF1, hcF1⟩ := aFu.cons_inv
        obtain ⟨lF1, hmF1, rfl⟩ := dF1.var_inv; cases lF1; subst mF1
        obtain ⟨_, _, mF2, _, _, rfl, dF2, aF2, hcF2⟩ := aF1.cons_inv
        obtain ⟨lF2, hmF2, rfl⟩ := dF2.var_inv; cases lF2; subst mF2
        obtain ⟨_, _, mF3, _, _, rfl, dF3, aF3, hcF3⟩ := aF2.cons_inv
        obtain ⟨lF3, hmF3, rfl⟩ := dF3.var_inv; cases lF3; subst mF3
        obtain ⟨_, _, mF4, _, _, rfl, dF4, aF4, hcF4⟩ := aF3.cons_inv
        obtain ⟨lF4, hmF4, rfl⟩ := dF4.var_inv; cases lF4; subst mF4
        obtain ⟨rfl, hmF5, hcF5⟩ := aF4.nil_inv; subst mFuArgs
        -- 4. match is_unsafe { ... }
        obtain ⟨_, mPos, _, cPos, cSeq4, dPos, mtPos, dSeq4, hc5⟩ := dSeq3.letValue_inv
        obtain rfl := matchPattern_wildcard_inv mtPos
        have extPos : Heap.Extends mFu mPos := dPos.heap_extends
        -- 5. recursive call check_modeled_ctor_guards(..., cidx + 1, ...)
        obtain ⟨vsRec, mRecArgs, _, csRec, aRec, evRec, hcRec⟩ := dSeq4.call_inv
        rw [instanceName_plain_some] at evRec
        obtain ⟨_, _, mR1, _, _, rfl, dR1, aR1, hcR1⟩ := aRec.cons_inv
        obtain ⟨lR1, hmR1, rfl⟩ := dR1.var_inv; cases lR1; subst mR1
        obtain ⟨_, _, mR2, _, _, rfl, dR2, aR2, hcR2⟩ := aR1.cons_inv
        obtain ⟨lR2, hmR2, rfl⟩ := dR2.var_inv; cases lR2; subst mR2
        obtain ⟨_, _, mR3, _, _, rfl, dR3, aR3, hcR3⟩ := aR2.cons_inv
        obtain ⟨lR3, hmR3, rfl⟩ := dR3.var_inv; cases lR3; subst mR3
        obtain ⟨_, _, mR4, _, _, rfl, dR4, aR4, hcR4⟩ := aR3.cons_inv
        obtain ⟨lR4, hmR4, rfl⟩ := dR4.var_inv; cases lR4; subst mR4
        obtain ⟨vK1, _, mR5, _, _, rfl, dR5, aR5, hcR5⟩ := aR4.cons_inv
        obtain ⟨_, _, mR5L, _, _, dR5L, dR5R, opAdd, hcR5Add⟩ := dR5.binary_inv
        obtain ⟨lR5L, hmR5L, rfl⟩ := dR5L.var_inv; cases lR5L; subst mR5L
        obtain ⟨rfl, hmR5R, rfl⟩ := dR5R.literal_inv; subst mR5
        obtain rfl := binop_add_one_nat opAdd
        obtain ⟨_, _, mR6, _, _, rfl, dR6, aR6, hcR6⟩ := aR5.cons_inv
        obtain ⟨lR6, hmR6, rfl⟩ := dR6.var_inv; cases lR6; subst mR6
        obtain ⟨_, _, mR7, _, _, rfl, dR7, aR7, hcR7⟩ := aR6.cons_inv
        obtain ⟨lR7, hmR7, rfl⟩ := dR7.var_inv; cases lR7; subst mR7
        obtain ⟨_, _, mR8, _, _, rfl, dR8, aR8, hcR8⟩ := aR7.cons_inv
        obtain ⟨lR8, hmR8, rfl⟩ := dR8.var_inv; cases lR8; subst mR8
        obtain ⟨_, _, mR9, _, _, rfl, dR9, aR9, hcR9⟩ := aR8.cons_inv
        obtain ⟨lR9, hmR9, rfl⟩ := dR9.var_inv; cases lR9; subst mR9
        obtain ⟨_, _, mR10, _, _, rfl, dR10, aR10, hcR10⟩ := aR9.cons_inv
        obtain ⟨lR10, hmR10, rfl⟩ := dR10.var_inv; cases lR10; subst mR10
        obtain ⟨_, _, mR11, _, _, rfl, dR11, aR11, hcR11⟩ := aR10.cons_inv
        obtain ⟨lR11, hmR11, rfl⟩ := dR11.var_inv; cases lR11; subst mR11
        obtain ⟨rfl, hmR12, hcR12⟩ := aR11.nil_inv; subst mRecArgs
        have hSubCi : ∀ cl ∈ csCi, cl ∈ calls := fun cl hcl =>
          hsub cl (by rw [hc0, hc1, hcCi, hcC1, hcC2, hcC3, hcC4]; simp [hcl])
        have hSubPa : ∀ cl ∈ csPa, cl ∈ calls := fun cl hcl =>
          hsub cl (by rw [hc0, hc1, hc2, hc3, hcPa, hcP1, hcP2, hcP3, hcP4, hcP5]; simp [hcl])
        have hSubFu : ∀ cl ∈ csFu, cl ∈ calls := fun cl hcl =>
          hsub cl (by rw [hc0, hc1, hc2, hc3, hc4, hcFu, hcF1, hcF2, hcF3, hcF4, hcF5]; simp [hcl])
        have hSubRec : ∀ cl ∈ csRec, cl ∈ calls := fun cl hcl =>
          hsub cl (by
            rw [hc0, hc1, hc2, hc3, hc4, hc5, hcRec, hcR1, hcR2, hcR3, hcR4, hcR5,
              hcR6, hcR7, hcR8, hcR9, hcR10, hcR11, hcR12]
            simp [hcl])
        by_cases hjk : j = k
        · subst hjk
          exact ⟨{
            blockArg := blockArg, ptr := pCi, before := h, after := mCi, loadCalls := csCi
            nl := xnl, cty := xcty, parent := xpar, member := xmem, slot := xslot
            numParams := xnp, numFields := xnf, unsafeFlag := xuns
            fromStart := hst, loaded := evCi, blockRep := hbp, tag := ldCi
            loadSubset := hSubCi
            paBefore := mUni, afterToPa := extUni
            paOut := vPa, paAfter := mPa, paCalls := csPa, paRun := evPa, paSubset := hSubPa
            fuOut := vFu, fuAfter := mFu, fuCalls := csFu, fuRun := evFu, fuSubset := hSubFu
          }⟩
        · have extNext : Heap.Extends h mPos :=
            evCi.heap_extends.trans (extUni.trans (evPa.heap_extends.trans (evFu.heap_extends.trans extPos)))
          exact ih (k + 1) (by omega) (hst.trans extNext) hSubRec
            (Bytes.repAddressRef_heapMono₂ addrTy extNext hbp) evRec j (by omega) hjn
      · cases selCi
    · cases selSub

private theorem openPisAtFvars_mem_fvar' :
    ∀ (n : Nat) {e : Expr .anon} {d : Nat} {fvs : List (Expr .anon)} {o : Expr .anon},
      openPisAtFvars n e d = some (fvs, o) →
      ∀ x ∈ fvs, ∃ q ty, x = .fvar q ty
  | 0, _, _, _, _, hop => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    rw [← hop.1]; intro _ hx; exact nomatch hx
  | n + 1, e, d, fvs, o, hop => by
    cases e with
    | forallE dom bd bm =>
      simp only [openPisAtFvars] at hop
      cases h1 : openPisAtFvars n (bd.instantiate1 (.fvar d dom)) (d + 1) with
      | none => rw [h1] at hop; cases hop
      | some p =>
        rw [h1] at hop
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        rw [← hop.1]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨d, dom, rfl⟩
        · exact openPisAtFvars_mem_fvar' n h1 x hx'
    | _ => simp [openPisAtFvars] at hop

/-- **Unconditional single-constructor `SumCtorRunJ rulesJ`** for all `nP : Nat`, discharging:
- `hLevels` via `IxVM.Refinement.Levels.levels`,
- `hnoPropLarge` via `DeclaredElimination`,
- parameter agreement via `SharedStructDomsJ rulesJ` (`Decl.check_param_agreement_scoped_spec` +
  `Decl.StructDomsShared.toSharedPins`),
- field sorts via `extract_field_sorts_of_declaredElim`, and
- `constsResolve` at `env₀ = cS.env` from `cvCa.type.constsResolve cS.env`. -/
theorem sumCtorRunJ_of_extracted_and_guard {cS : Core.ScopedCtx} [cS.TableKeyed]
    {b₀ : Bytes.Address} {i : F} {j nP nIdx nF : Nat}
    {Tkey : KKey} {lps : List LevelParam}
    {resSort ind_lvl : KLevel} {isProp large : Bool}
    {cvC cvTa cvCa : ConstantVal .anon}
    {hRet : Heap F} {pcty : SourceValue F}
    {rc indTy lvl0 : SourceValue F} {start : Heap F} {calls : List (Call F)}
    {data : List Declared.Member} {es : List Declared.Eliminator}
    (hex : ModeledCtorExtracted cS.env Tkey lps nP nIdx cvC nF cvCa hRet pcty)
    (guard : ModeledCtorGuardRun b₀ i (j : F) nP rc indTy lvl0 start calls)
    (helim : DeclaredElimination data es)
    (hmatch : ∀ m u delta, data[0]? = some m →
      EndsAt (m.raw.params + m.raw.indices) m.type u →
      (delta == (1 : Nat)) = u.isNeverZero →
      large = (delta == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ resSort = Level.eval φ u)
    (hnP_lt : nP < 72057594037927936)
    (hlps : lps = List.range lps.length)
    (hlps_ca : cvCa.levelParams = lps)
    (hlveq : Core.LvEq resSort ind_lvl)
    (hisProp : isProp = (Level.isEquiv resSort .zero == some true))
    (hrc : Core.RCRep cS.t cS.lim start rc)
    (hIndTy : Decl.TmExact cS.κ 0 (fun _ => default) start 0 cvTa.type indTy)
    (hLvl0 : KernelLevels.RepKLevel start ind_lvl lvl0)
    (hValGuard : Decl.ValRepExact cS.κ guard.after guard.nl guard.cty cvCa)
    (hNoTopGuard : Decl.NoTopLetSpine (nP + nF) guard.after guard.cty)
    (hTaStrip : ∃ tbs tbody, cvTa.type.stripPis nP = some (tbs, tbody))
    (hTaOpen : ∃ tfvs trest, openPisAtFvars nP cvTa.type 0 = some (tfvs, trest))
    (hCaClosed : cvCa.type.hasFvar = false)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.Good cS.toCtx calls)
    (hall : ∀ cl, cS.allowed cl) :
    ∃ sorts : List Level,
      SumCtorRunJ rulesJ cS.env cS.env Tkey lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts := by
  obtain ⟨fvsP, crest, xFvs, idxArgs, hopP, hopF, hopAll, hidxLen⟩ := hex.openRes
  obtain ⟨cbsAll, esAll, hstripAll, _⟩ := hex.strip
  obtain ⟨cbsP, cbodyP, _, hstripP, _⟩ := stripPis_split nP nF hstripAll
  obtain ⟨tfvs, trest, hopT⟩ := hTaOpen
  obtain ⟨tbs, tbody, hstT⟩ := hTaStrip
  have hlps_ca_range : cvCa.levelParams = List.range lps.length := hlps_ca.trans hlps
  have extStartPa : Heap.Extends start guard.paBefore :=
    guard.fromStart.trans (guard.loaded.heap_extends.trans guard.afterToPa)
  have htmCtyPa : Decl.TmExact cS.κ 0 (fun _ => default) guard.paBefore 0 cvCa.type guard.cty := by
    have h0 := (hValGuard.2.2.2 0 (fun _ => default)).mono guard.afterToPa
    rwa [hlps_ca_range, Decl.posOf_range] at h0
  have hgPa : Core.CoreGood cS guard.paCalls :=
    Core.CoreGood.ofRaw (hgood.sub guard.paSubset) (fun cl _ => hall cl)
  have hshared : SharedStructDomsJ rulesJ cS.env fvsP tfvs nP :=
    sharedStructDomsJ_of_check_param_agreement hnP_lt (hrc.mono extStartPa) hef hlf hgPa
      (hIndTy.mono extStartPa) htmCtyPa guard.paRun hopT hopP hstT hstripP hCaClosed
  have extPaFu : Heap.Extends guard.paBefore guard.paAfter := guard.paRun.heap_extends
  have htmCtyFu : Decl.TmExact cS.κ 0 (fun _ => default) guard.paAfter 0 cvCa.type guard.cty :=
    htmCtyPa.mono extPaFu
  have hntFu : Decl.NoTopLetSpine (nP + nF) guard.paAfter guard.cty :=
    hNoTopGuard.mono (guard.afterToPa.trans extPaFu)
  have hgFu : Core.CoreGood cS guard.fuCalls :=
    Core.CoreGood.ofRaw (hgood.sub guard.fuSubset) (fun cl _ => hall cl)
  obtain ⟨sorts, hfs⟩ := extract_field_sorts_of_declaredElim helim hmatch hex (by omega) hlveq hisProp
    hopP hopF hopAll (hrc.mono (extStartPa.trans extPaFu)) hef hlf hgFu
    (KernelLevels.repKLevel_heapMono₂ (extStartPa.trans extPaFu) hLvl0)
    htmCtyFu.toTm hntFu guard.fuRun
  have hcr : cvCa.type.constsResolve cS.env = true := hex.cvRun.2.2.2.2.2.2.2.2.1
  have hcrestRes : crest.constsResolve cS.env = true :=
    (openPisAtFvars_constsResolve nP hcr hopP).2
  obtain ⟨hxRes, hresidRes⟩ := openPisAtFvars_constsResolve nF hcrestRes hopF
  have hxDomRes : ∀ x ∈ xFvs, x.fvarTypeD.constsResolve cS.env = true := by
    intro x hx
    obtain ⟨q, ty, rfl⟩ := openPisAtFvars_mem_fvar' nF hopF x hx
    simpa [Expr.fvarTypeD, Expr.constsResolve] using hxRes (.fvar q ty) hx
  have hidxRes : ∀ e ∈ idxArgs, e.constsResolve cS.env = true := by
    intro e he
    apply Expr.constsResolve_of_mem_getAppArgs _ e hresidRes
    rw [Expr.getAppArgs_mkAppN]
    simp [Expr.getAppArgs, he]
  refine ⟨sorts, ⟨cvCa, ⟨cvCa.type, hex.cvRun, hex.cvEq⟩, Or.inl rfl⟩, hex.strip,
    fvsP, crest, tfvs, trest, xFvs, idxArgs, hopP, hopT, Or.inr hshared, hopF, hidxLen,
    hxDomRes, hidxRes, hfs⟩

/-- **Unconditional per-member `SumCtorsRunJ rulesJ`** for all `nP : Nat`, discharging
`ModeledMemberCtorLoads`, `hLevels`, `hnoPropLarge`, parameter agreement (`SharedStructDomsJ`),
field sorts (`FieldSortsJ`), and all raw constructor side conditions from `Declared.ReadsBlock`,
`DeclaredElimination`, `KernelCheck::check_modeled_ctors`, and
`KernelModeled::check_modeled_ctor_guards`. -/
theorem sumCtorsRunJ_of_readsBlock_and_guards
    {cS : Core.ScopedCtx} [cS.TableKeyed]
    {calls csCtors csGuards : List (Call F)} {b₀ bRec : ByteAddr}
    {ptrBlk rcCtors blockArgCtors rCtors : SourceValue F} {startCtors stopCtors : Heap F}
    {rcGuards blockArgGuards membersArg nlArg indTy lvl0 isUnsafe rGuards : SourceValue F}
    {startGuards stopGuards : Heap F}
    {data : List Declared.Member} {es : List Declared.Eliminator}
    {idx nP nl : Nat} {mem : Declared.Member}
    {resSort ind_lvl : KLevel} {isProp large : Bool} {cvTa : ConstantVal .anon}
    (ht : cS.t.check = .ok ())
    (hstore : LoadedReads.RunStore calls cS.E)
    (hread : Declared.ReadsBlock calls cS.t cS.E b₀ bRec ptrBlk data es)
    (helim : DeclaredElimination data es)
    (hmatch : ∀ m u delta, data[0]? = some m →
      EndsAt (m.raw.params + m.raw.indices) m.type u →
      (delta == (1 : Nat)) = u.isNeverZero →
      large = (delta == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ resSort = Level.eval φ u)
    (hidx_lt : idx < 72057594037927936)
    (hmem : data[idx]? = some mem)
    (hkey : cS.κ (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name)
    (hnP : ∀ m0, data[0]? = some m0 → nP = m0.raw.params)
    (hnl : ∀ m0, data[0]? = some m0 → nl = m0.raw.lvls)
    (hnl_lt : nl < 4294967296)
    (hnP_lt : nP < 72057594037927936)
    (hnIdx_lt : mem.shape.nIdx < 72057594037927936)
    (hnc_lt : mem.shape.ctors.length < 72057594037927936)
    (hlveq : Core.LvEq resSort ind_lvl)
    (hisProp : isProp = (Level.isEquiv resSort .zero == some true))
    (hfresh_ctors : ∀ c ∈ mem.shape.ctors, cS.env.find? c.1.name = none)
    (hbasis_ctors : ∀ c ∈ mem.shape.ctors, reservedBasisNames.contains c.1.name = false)
    (hshape_ctors : ∀ c ∈ mem.shape.ctors, c.1.name.isProjFnShape = false)
    (hrcCtors : Core.RCRep cS.t cS.lim startCtors rcCtors)
    (hbpCtors : Bytes.RepAddressRef addrTy startCtors b₀ blockArgCtors)
    (hsubCtors : ∀ cl ∈ csCtors, cl ∈ calls)
    (evCtors : ObsFn W "KernelCheck::check_modeled_ctors"
      [rcCtors, .field (nP : F), .field (mem.shape.nIdx : F), .field (mem.shape.ctors.length : F),
        .field (nl : F), blockArgCtors, .field (idx : F), .field 0, .field 0]
      startCtors rCtors stopCtors csCtors)
    (hrcGuards : Core.RCRep cS.t cS.lim startGuards rcGuards)
    (hbpGuards : Bytes.RepAddressRef addrTy startGuards b₀ blockArgGuards)
    (hIndTy : Decl.TmExact cS.κ 0 (fun _ => default) startGuards 0 cvTa.type indTy)
    (hLvl0 : KernelLevels.RepKLevel startGuards ind_lvl lvl0)
    (hTaStrip : ∃ tbs tbody, cvTa.type.stripPis nP = some (tbs, tbody))
    (hTaOpen : ∃ tfvs trest, openPisAtFvars nP cvTa.type 0 = some (tfvs, trest))
    (hsubGuards : ∀ cl ∈ csGuards, cl ∈ calls)
    (evGuards : ObsFn W "KernelModeled::check_modeled_ctor_guards"
      [rcGuards, blockArgGuards, .field (idx : F), .field (mem.shape.ctors.length : F), .field 0,
        membersArg, nlArg, .field (nP : F), indTy, lvl0, isUnsafe]
      startGuards rGuards stopGuards csGuards)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.Good cS.toCtx calls)
    (hall : ∀ cl, cS.allowed cl) :
    ∃ (ctorsA : List (ConstantVal .anon × Nat)) (sortss : List (List Level)),
      SumCtorsRunJ rulesJ cS.env cS.env mem.shape.cvT.name (List.range nl) nP mem.shape.nIdx
        resSort isProp large cvTa mem.shape.ctors ctorsA sortss := by
  classical
  obtain ⟨ctorsA, hloads, _, hnoTopLoads, hlpsC, hlbdC, hfvC, hrawLpC, hnFC⟩ :=
    modeledMemberCtorLoads_of_readsBlock ht hstore hgood.2 hread hidx_lt hmem hnP hnl hnc_lt
      hbpCtors hsubCtors evCtors
  have hkey' : cS.κ (Core.iprjAddr (ixAddr b₀) (ZMod.val (idx : F))) = mem.shape.cvT.name := by
    rwa [Ingress.val_cast_u56_ing hidx_lt]
  have hexAll := extract_member_ctors_of_check_modeled_ctors (cS := cS) (b₀ := b₀)
    (i := (idx : F)) (Tkey := mem.shape.cvT.name) (lps := List.range nl)
    hkey' (by simp) (by simpa using hnl_lt) hnP_lt hnIdx_lt hnc_lt hnFC hloads
    hlpsC hlbdC hfvC hrawLpC hfresh_ctors hbasis_ctors hshape_ctors
    hrcCtors hbpCtors hef hlf hgood hall hsubCtors
    (by simpa [List.length_range] using evCtors)
  have hguards := modeled_ctor_guard_runs (b := b₀) (n := mem.shape.ctors.length) (params := nP)
    (i := (idx : F)) hnc_lt (calls := calls) (rc := rcGuards) (members := membersArg)
    (nl := nlArg) (indTy := indTy) (lvl0 := lvl0) (isUnsafe := isUnsafe) (start := startGuards)
    mem.shape.ctors.length 0 (Nat.add_zero _) (Heap.Extends.refl startGuards)
    hsubGuards hbpGuards evGuards
  have hperSort : ∀ j (hj : j < mem.shape.ctors.length),
      ∃ c cvCa sorts,
        mem.shape.ctors[j]? = some c ∧
        ctorsA[j]? = some (cvCa, c.2) ∧
        SumCtorRunJ rulesJ cS.env cS.env mem.shape.cvT.name (List.range nl) nP mem.shape.nIdx
          resSort isProp large c.1 c.2 cvTa cvCa sorts := by
    intro j hj
    obtain ⟨c, cvCa, hRet, pcty, hc, hcA, hex⟩ := hexAll j hj
    obtain ⟨c', cvCa', hc', hcA', hvs, hload⟩ := hloads.2 j hj
    have hcEq : c' = c := Option.some.inj (hc'.symm.trans hc)
    subst c'
    have hcAEq : cvCa' = cvCa := (Prod.mk.inj (Option.some.inj (hcA'.symm.trans hcA))).1
    subst cvCa'
    obtain ⟨guard⟩ := hguards j (Nat.zero_le j) hj
    obtain ⟨nl', cty', cblk', cnp', cnf', hld', hv', _, _⟩ :=
      hload guard.blockArg guard.ptr guard.before guard.after guard.loadCalls
        guard.loadSubset guard.blockRep guard.loaded
    have htag := guard.tag
    rw [hld'] at htag
    injection htag with hval; injection hval with _ _ hxs
    injection hxs with hnl_eq hxs; injection hxs with hcty_eq _
    rw [hnl_eq, hcty_eq] at hv'
    have hc_mem : c ∈ mem.shape.ctors := List.mem_of_getElem? hc
    have hCaClosed : cvCa.type.hasFvar = false :=
      Decl.annotates_hasFvar_false hvs.2.2 (hfvC c hc_mem)
    have hlps_ca : cvCa.levelParams = List.range nl :=
      hvs.2.1.trans (hlpsC c hc_mem)
    have hntGuard : Decl.NoTopLetSpine (nP + c.2) guard.after guard.cty :=
      hnoTopLoads j hj c hc guard.blockArg guard.ptr guard.before guard.after guard.loadCalls
        guard.loadSubset guard.blockRep guard.loaded _ _ _ _ _ _ _ _ guard.tag
    obtain ⟨sorts, hsum⟩ := sumCtorRunJ_of_extracted_and_guard hex guard helim hmatch
      hnP_lt (by simp) hlps_ca hlveq hisProp hrcGuards hIndTy hLvl0 hv' hntGuard
      hTaStrip hTaOpen hCaClosed hef hlf hgood hall
    exact ⟨c, cvCa, sorts, hc, hcA, hsum⟩
  let sortss : List (List Level) :=
    (List.finRange mem.shape.ctors.length).map fun j =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hperSort j.1 j.2)))
  refine ⟨ctorsA, sortss, hloads.1, by simp [sortss], ?_⟩
  intro j c cA hc hcA
  have hj : j < mem.shape.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
  have hp := hperSort j hj
  let c₀ := Classical.choose hp
  let cvCa₀ := Classical.choose (Classical.choose_spec hp)
  let sorts₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hp))
  obtain ⟨hc₀, hcA₀, hsum₀⟩ :=
    show mem.shape.ctors[j]? = some c₀ ∧
      ctorsA[j]? = some (cvCa₀, c₀.2) ∧
      SumCtorRunJ rulesJ cS.env cS.env mem.shape.cvT.name (List.range nl) nP mem.shape.nIdx
        resSort isProp large c₀.1 c₀.2 cvTa cvCa₀ sorts₀ from
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp))
  have hcEq : c₀ = c := Option.some.inj (hc₀.symm.trans hc)
  have hcAEq : (cvCa₀, c₀.2) = cA := Option.some.inj (hcA₀.symm.trans hcA)
  have hsAt : sortss[j]? = some sorts₀ := by
    rw [List.getElem?_eq_getElem (by simp [sortss]; exact hj)]
    simp only [sortss, List.getElem_map, List.getElem_finRange]
    rfl
  rw [← hcAEq, hcEq]
  exact ⟨rfl, sorts₀, hsAt, hcEq ▸ hsum₀⟩

/-! ## Section 5: Discharging `checkBlockCtors` (noting the `StructDomsJ` vs `SharedStructDomsJ` gap)

`checkBlockCtors` (`IxCK/Kernel/Inductives/BlockInstall.lean:273`) calls `checkDeclCtor`, which
calls `checkStructDomsAt` and therefore requires `StructDomsJ` (definitional equality on each
constructor's own opened fvars) rather than `SharedStructDomsJ`. In contrast, `BlockIndsRunJ`
and `SumCtorRunJ` already accept `StructDomsJ ∨ SharedStructDomsJ`.

Below we discharge EVERY other hypothesis of `ExtractCtors.checkDeclCtors_of_check_modeled_ctors`
and `ExtractCtors.checkBlockCtors_of_check_modeled_ctors` from `Declared.ReadsBlock`,
`DeclaredElimination`, `KernelCheck::check_modeled_ctors`, `KernelModeled::check_modeled_ctor_guards`,
and `IxVM.Refinement.Levels.levels`, leaving only:
- `OracleTables` pinning at `cS.env`, and
- for `nP ≥ 2`: a `StructDomsShared → StructDomsJ` bridge (automatically discharged when `nP ≤ 1`!). -/

/-- Per-member `checkDeclCtors (oracleOps T)` discharged from `Declared.ReadsBlock`,
`DeclaredElimination`, `check_modeled_ctors`, `check_modeled_ctor_guards`, and
`IxVM.Refinement.Levels.levels`, parameterized by `OracleTables` pinning and (for `nP ≥ 2`)
a `Decl.StructDomsShared → StructDomsJ` bridge. -/
theorem checkDeclCtors_of_readsBlock_and_guards
    {T : OracleTables} {cS : Core.ScopedCtx} [cS.TableKeyed]
    {calls csCtors csGuards : List (Call F)} {b₀ bRec : ByteAddr}
    {ptrBlk rcCtors blockArgCtors rCtors : SourceValue F} {startCtors stopCtors : Heap F}
    {rcGuards blockArgGuards membersArg nlArg indTy lvl0 isUnsafe rGuards : SourceValue F}
    {startGuards stopGuards : Heap F}
    {data : List Declared.Member} {es : List Declared.Eliminator}
    {idx nP nl : Nat} {mem : Declared.Member}
    {resSort ind_lvl : KLevel} {isProp large : Bool} {cvTa : ConstantVal .anon}
    (ht : cS.t.check = .ok ())
    (hstore : LoadedReads.RunStore calls cS.E)
    (hread : Declared.ReadsBlock calls cS.t cS.E b₀ bRec ptrBlk data es)
    (helim : DeclaredElimination data es)
    (hmatch : ∀ m u delta, data[0]? = some m →
      EndsAt (m.raw.params + m.raw.indices) m.type u →
      (delta == (1 : Nat)) = u.isNeverZero →
      large = (delta == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ resSort = Level.eval φ u)
    (hidx_lt : idx < 72057594037927936)
    (hmem : data[idx]? = some mem)
    (hkey : cS.κ (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name)
    (hnP : ∀ m0, data[0]? = some m0 → nP = m0.raw.params)
    (hnl : ∀ m0, data[0]? = some m0 → nl = m0.raw.lvls)
    (hnl_lt : nl < 4294967296)
    (hnP_lt : nP < 72057594037927936)
    (hnIdx_lt : mem.shape.nIdx < 72057594037927936)
    (hnc_lt : mem.shape.ctors.length < 72057594037927936)
    (hlveq : Core.LvEq resSort ind_lvl)
    (hisProp : isProp = (Level.isEquiv resSort .zero == some true))
    (hfresh_ctors : ∀ c ∈ mem.shape.ctors, cS.env.find? c.1.name = none)
    (hbasis_ctors : ∀ c ∈ mem.shape.ctors, reservedBasisNames.contains c.1.name = false)
    (hshape_ctors : ∀ c ∈ mem.shape.ctors, c.1.name.isProjFnShape = false)
    (hrcCtors : Core.RCRep cS.t cS.lim startCtors rcCtors)
    (hbpCtors : Bytes.RepAddressRef addrTy startCtors b₀ blockArgCtors)
    (hsubCtors : ∀ cl ∈ csCtors, cl ∈ calls)
    (evCtors : ObsFn W "KernelCheck::check_modeled_ctors"
      [rcCtors, .field (nP : F), .field (mem.shape.nIdx : F), .field (mem.shape.ctors.length : F),
        .field (nl : F), blockArgCtors, .field (idx : F), .field 0, .field 0]
      startCtors rCtors stopCtors csCtors)
    (hrcGuards : Core.RCRep cS.t cS.lim startGuards rcGuards)
    (hbpGuards : Bytes.RepAddressRef addrTy startGuards b₀ blockArgGuards)
    (hIndTy : Decl.TmExact cS.κ 0 (fun _ => default) startGuards 0 cvTa.type indTy)
    (hLvl0 : KernelLevels.RepKLevel startGuards ind_lvl lvl0)
    (hTaOpen : ∃ tfvs trest, openPisAtFvars nP cvTa.type 0 = some (tfvs, trest))
    (hsubGuards : ∀ cl ∈ csGuards, cl ∈ calls)
    (evGuards : ObsFn W "KernelModeled::check_modeled_ctor_guards"
      [rcGuards, blockArgGuards, .field (idx : F), .field (mem.shape.ctors.length : F), .field 0,
        membersArg, nlArg, .field (nP : F), indTy, lvl0, isUnsafe]
      startGuards rGuards stopGuards csGuards)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.Good cS.toCtx calls)
    (hall : ∀ cl, cS.allowed cl)
    (hDomsBridge : ∀ {tb fvsP crest tfvs trest},
      Decl.StructDomsShared cS.env cvTa.type tb nP →
      openPisAtFvars nP cvTa.type 0 = some (tfvs, trest) →
      openPisAtFvars nP tb 0 = some (fvsP, crest) →
      StructDomsJ rulesJ cS.env 0 fvsP (tfvs.map Expr.fvarTypeD) nP)
    (hPin : ∀ (c : ConstantVal .anon × Nat) (cvCa : ConstantVal .anon) (sorts : List Level),
      c ∈ mem.shape.ctors →
      ValStored cvCa c.1 →
      (∃ sty₀ u₀, Infer cS.env .full 0 cvCa.type sty₀ ∧ Red cS.env 0 sty₀ (.sort u₀)) →
      T.ann cS.env 0 c.1.type = some cvCa.type ∧
      (∃ stype, T.inf cS.env 0 cvCa.type = some stype ∧ ∃ u, rulesJ.sort cS.env 0 stype u) ∧
      ∀ fvsP crest xFvs idxArgs,
        openPisAtFvars nP cvCa.type 0 = some (fvsP, crest) →
        openPisAtFvars c.2 crest nP =
          some (xFvs, Expr.mkAppN (.const mem.shape.cvT.name ((List.range nl).map .param)) (fvsP ++ idxArgs)) →
        FieldSortsJ rulesJ cS.env isProp large resSort nP xFvs idxArgs c.2 sorts →
        ∀ k < c.2, ∀ fv u, xFvs[k]? = some fv → sorts[k]? = some u →
          ∃ ty, T.inf cS.env (nP + k) fv.fvarTypeD = some ty ∧
            T.srt cS.env (nP + k) ty = some u) :
    ∃ (ctorsA : List (ConstantVal .anon × Nat)) (sortss : List (List Level)),
      (∀ j < mem.shape.ctors.length, ∃ c cvCa sorts,
        mem.shape.ctors[j]? = some c ∧
        ctorsA[j]? = some (cvCa, c.2) ∧
        sortss[j]? = some sorts ∧
        CtorOracleSpec T cS.env cS.env mem.shape.cvT.name (List.range nl) nP mem.shape.nIdx
          resSort isProp large c.1 c.2 cvTa cvCa sorts) ∧
      checkDeclCtors (oracleOps T) cS.env cS.env mem.shape.cvT.name (List.range nl) nP
        mem.shape.nIdx resSort isProp large cvTa mem.shape.ctors = .ok (ctorsA, sortss) := by
  classical
  obtain ⟨ctorsA, hloads, _, hnoTopLoads, hlpsC, hlbdC, hfvC, hrawLpC, hnFC⟩ :=
    modeledMemberCtorLoads_of_readsBlock ht hstore hgood.2 hread hidx_lt hmem hnP hnl hnc_lt
      hbpCtors hsubCtors evCtors
  have hkey' : cS.κ (Core.iprjAddr (ixAddr b₀) (ZMod.val (idx : F))) = mem.shape.cvT.name := by
    rwa [Ingress.val_cast_u56_ing hidx_lt]
  have hexAll := extract_member_ctors_of_check_modeled_ctors (cS := cS) (b₀ := b₀)
    (i := (idx : F)) (Tkey := mem.shape.cvT.name) (lps := List.range nl)
    hkey' (by simp) (by simpa using hnl_lt) hnP_lt hnIdx_lt hnc_lt hnFC hloads
    hlpsC hlbdC hfvC hrawLpC hfresh_ctors hbasis_ctors hshape_ctors
    hrcCtors hbpCtors hef hlf hgood hall hsubCtors
    (by simpa [List.length_range] using evCtors)
  have hguards := modeled_ctor_guard_runs (b := b₀) (n := mem.shape.ctors.length) (params := nP)
    (i := (idx : F)) hnc_lt (calls := calls) (rc := rcGuards) (members := membersArg)
    (nl := nlArg) (indTy := indTy) (lvl0 := lvl0) (isUnsafe := isUnsafe) (start := startGuards)
    mem.shape.ctors.length 0 (Nat.add_zero _) (Heap.Extends.refl startGuards)
    hsubGuards hbpGuards evGuards
  have hperSort : ∀ j (hj : j < mem.shape.ctors.length),
      ∃ c cvCa sorts,
        mem.shape.ctors[j]? = some c ∧
        ctorsA[j]? = some (cvCa, c.2) ∧
        ValStored cvCa c.1 ∧
        (∃ sty₀ u₀, Infer cS.env .full 0 cvCa.type sty₀ ∧ Red cS.env 0 sty₀ (.sort u₀)) ∧
        Decl.StructDomsShared cS.env cvTa.type cvCa.type nP ∧
        ∀ fvsP crest xFvs idxArgs,
          openPisAtFvars nP cvCa.type 0 = some (fvsP, crest) →
          openPisAtFvars c.2 crest nP =
            some (xFvs, Expr.mkAppN (.const mem.shape.cvT.name ((List.range nl).map .param)) (fvsP ++ idxArgs)) →
          FieldSortsJ rulesJ cS.env isProp large resSort nP xFvs idxArgs c.2 sorts := by
    intro j hj
    obtain ⟨c, cvCa, hRet, pcty, hc, hcA, hex⟩ := hexAll j hj
    obtain ⟨c', cvCa', hc', hcA', hvs, hload⟩ := hloads.2 j hj
    have hcEq : c' = c := Option.some.inj (hc'.symm.trans hc)
    subst c'
    have hcAEq : cvCa' = cvCa := (Prod.mk.inj (Option.some.inj (hcA'.symm.trans hcA))).1
    subst cvCa'
    obtain ⟨guard⟩ := hguards j (Nat.zero_le j) hj
    obtain ⟨nl', cty', cblk', cnp', cnf', hld', hv', _, _⟩ :=
      hload guard.blockArg guard.ptr guard.before guard.after guard.loadCalls
        guard.loadSubset guard.blockRep guard.loaded
    have htag := guard.tag
    rw [hld'] at htag
    injection htag with hval; injection hval with _ _ hxs
    injection hxs with hnl_eq hxs; injection hxs with hcty_eq _
    rw [hnl_eq, hcty_eq] at hv'
    have hc_mem : c ∈ mem.shape.ctors := List.mem_of_getElem? hc
    have hlps_ca : cvCa.levelParams = List.range nl := hvs.2.1.trans (hlpsC c hc_mem)
    have extStartPa : Heap.Extends startGuards guard.paBefore :=
      guard.fromStart.trans (guard.loaded.heap_extends.trans guard.afterToPa)
    have htmCtyPa : Decl.TmExact cS.κ 0 (fun _ => default) guard.paBefore 0 cvCa.type guard.cty := by
      have h0 := (hv'.2.2.2 0 (fun _ => default)).mono guard.afterToPa
      rwa [hlps_ca, Decl.posOf_range] at h0
    have hgPa : Core.CoreGood cS guard.paCalls :=
      Core.CoreGood.ofRaw (hgood.sub guard.paSubset) (fun cl _ => hall cl)
    have hshared : Decl.StructDomsShared cS.env cvTa.type cvCa.type nP :=
      Decl.check_param_agreement_scoped_spec (c := cS) (by omega) (hrcGuards.mono extStartPa)
        hef hlf.toScopedLoadBase (Core.ScopedCoreFacts.fires ⟨hef, hlf⟩) hgPa
        (hIndTy.mono extStartPa).toTm htmCtyPa.toTm guard.paRun
    obtain ⟨fvsP₀, crest₀, xFvs₀, idxArgs₀, hopP₀, hopF₀, hopAll₀, _⟩ := hex.openRes
    obtain ⟨_, _, hstripAll, _⟩ := hex.strip
    have extPaFu : Heap.Extends guard.paBefore guard.paAfter := guard.paRun.heap_extends
    have htmCtyFu : Decl.TmExact cS.κ 0 (fun _ => default) guard.paAfter 0 cvCa.type guard.cty :=
      htmCtyPa.mono extPaFu
    have hntFu : Decl.NoTopLetSpine (nP + c.2) guard.paAfter guard.cty :=
      (hnoTopLoads j hj c hc guard.blockArg guard.ptr guard.before guard.after guard.loadCalls
        guard.loadSubset guard.blockRep guard.loaded _ _ _ _ _ _ _ _ guard.tag).mono
        (guard.afterToPa.trans extPaFu)
    have hgFu : Core.CoreGood cS guard.fuCalls :=
      Core.CoreGood.ofRaw (hgood.sub guard.fuSubset) (fun cl _ => hall cl)
    obtain ⟨sorts, hfs₀⟩ := extract_field_sorts_of_declaredElim helim hmatch hex (by omega) hlveq hisProp
      hopP₀ hopF₀ hopAll₀ (hrcGuards.mono (extStartPa.trans extPaFu)) hef hlf hgFu
      (KernelLevels.repKLevel_heapMono₂ (extStartPa.trans extPaFu) hLvl0)
      htmCtyFu.toTm hntFu guard.fuRun
    refine ⟨c, cvCa, sorts, hc, hcA, hvs, hex.sortWitness, hshared, ?_⟩
    intro fvsP crest xFvs idxArgs hopP hopF
    have h1 := Option.some.inj (hopP.symm.trans hopP₀)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    have h2 := Option.some.inj (hopF.symm.trans hopF₀)
    obtain ⟨rfl, hmk⟩ := Prod.mk.inj h2
    have hargsEq : fvsP ++ idxArgs = fvsP ++ idxArgs₀ := by
      have hga := congrArg Expr.getAppArgs hmk
      simp only [Expr.getAppArgs_mkAppN, Expr.getAppArgs, List.nil_append] at hga
      exact hga
    have hidxEq : idxArgs = idxArgs₀ := List.append_cancel_left hargsEq
    subst hidxEq
    exact hfs₀
  let sortss : List (List Level) :=
    (List.finRange mem.shape.ctors.length).map fun j =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hperSort j.1 j.2)))
  refine ⟨ctorsA, sortss, ?_⟩
  refine checkDeclCtors_of_check_modeled_ctors (T := T) (cS := cS) (b₀ := b₀) (i := (idx : F))
    (Tkey := mem.shape.cvT.name) (lps := List.range nl) (resSort := resSort)
    (isProp := isProp) (large := large) (cvTa := cvTa)
    hkey' (by simp) (by simpa using hnl_lt) hnP_lt hnIdx_lt hnc_lt hnFC (by simp [sortss])
    hloads hlpsC hlbdC hfvC hrawLpC hfresh_ctors hbasis_ctors hshape_ctors
    hrcCtors hbpCtors hef hlf hgood hall hsubCtors
    (by simpa [List.length_range] using evCtors) ?_
  intro j hj c cvCa sorts hc hcA hs
  have hp := hperSort j hj
  let c₀ := Classical.choose hp
  let cvCa₀ := Classical.choose (Classical.choose_spec hp)
  let sorts₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hp))
  obtain ⟨hc₀, hcA₀, hvs₀, hsortW₀, hshared₀, hfs₀⟩ :=
    show mem.shape.ctors[j]? = some c₀ ∧
      ctorsA[j]? = some (cvCa₀, c₀.2) ∧
      ValStored cvCa₀ c₀.1 ∧
      (∃ sty₀ u₀, Infer cS.env .full 0 cvCa₀.type sty₀ ∧ Red cS.env 0 sty₀ (.sort u₀)) ∧
      Decl.StructDomsShared cS.env cvTa.type cvCa₀.type nP ∧
      ∀ fvsP crest xFvs idxArgs,
        openPisAtFvars nP cvCa₀.type 0 = some (fvsP, crest) →
        openPisAtFvars c₀.2 crest nP =
          some (xFvs, Expr.mkAppN (.const mem.shape.cvT.name ((List.range nl).map .param)) (fvsP ++ idxArgs)) →
        FieldSortsJ rulesJ cS.env isProp large resSort nP xFvs idxArgs c₀.2 sorts₀ from
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp))
  have hcEq : c₀ = c := Option.some.inj (hc₀.symm.trans hc)
  have hcAEq : cvCa₀ = cvCa := (Prod.mk.inj (Option.some.inj (hcA₀.symm.trans hcA))).1
  have hsAt : sortss[j]? = some sorts₀ := by
    rw [List.getElem?_eq_getElem (by simp [sortss]; exact hj)]
    simp only [sortss, List.getElem_map, List.getElem_finRange]
    rfl
  have hsEq : sorts₀ = sorts := Option.some.inj (hsAt.symm.trans hs)
  rw [hcEq] at hvs₀ hfs₀
  rw [hcAEq] at hvs₀ hsortW₀ hshared₀ hfs₀
  rw [hsEq] at hfs₀
  obtain ⟨hpinAnn, hpinInf, hpinFields⟩ :=
    hPin c cvCa sorts (List.mem_of_getElem? hc) hvs₀ hsortW₀
  refine ⟨hpinAnn, hpinInf, ?_⟩
  intro fvsP crest xFvs idxArgs hopP hopF _
  obtain ⟨tfvs, trest, hopT⟩ := hTaOpen
  have hfs := hfs₀ fvsP crest xFvs idxArgs hopP hopF
  exact ⟨⟨tfvs, trest, hopT, hDomsBridge hshared₀ hopT hopP⟩, hfs,
    hpinFields fvsP crest xFvs idxArgs hopP hopF hfs⟩

/-- Unconditional `nP ≤ 1` specialization of `checkDeclCtors_of_readsBlock_and_guards`:
`StructDomsJ` is discharged directly from `Decl.StructDomsShared` with no `hDomsBridge`. -/
theorem checkDeclCtors_of_readsBlock_and_guards_le_one
    {T : OracleTables} {cS : Core.ScopedCtx} [cS.TableKeyed]
    {calls csCtors csGuards : List (Call F)} {b₀ bRec : ByteAddr}
    {ptrBlk rcCtors blockArgCtors rCtors : SourceValue F} {startCtors stopCtors : Heap F}
    {rcGuards blockArgGuards membersArg nlArg indTy lvl0 isUnsafe rGuards : SourceValue F}
    {startGuards stopGuards : Heap F}
    {data : List Declared.Member} {es : List Declared.Eliminator}
    {idx nP nl : Nat} {mem : Declared.Member}
    {resSort ind_lvl : KLevel} {isProp large : Bool} {cvTa : ConstantVal .anon}
    (hle : nP ≤ 1)
    (ht : cS.t.check = .ok ())
    (hstore : LoadedReads.RunStore calls cS.E)
    (hread : Declared.ReadsBlock calls cS.t cS.E b₀ bRec ptrBlk data es)
    (helim : DeclaredElimination data es)
    (hmatch : ∀ m u delta, data[0]? = some m →
      EndsAt (m.raw.params + m.raw.indices) m.type u →
      (delta == (1 : Nat)) = u.isNeverZero →
      large = (delta == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ resSort = Level.eval φ u)
    (hidx_lt : idx < 72057594037927936)
    (hmem : data[idx]? = some mem)
    (hkey : cS.κ (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name)
    (hnP : ∀ m0, data[0]? = some m0 → nP = m0.raw.params)
    (hnl : ∀ m0, data[0]? = some m0 → nl = m0.raw.lvls)
    (hnl_lt : nl < 4294967296)
    (hnIdx_lt : mem.shape.nIdx < 72057594037927936)
    (hnc_lt : mem.shape.ctors.length < 72057594037927936)
    (hlveq : Core.LvEq resSort ind_lvl)
    (hisProp : isProp = (Level.isEquiv resSort .zero == some true))
    (hfresh_ctors : ∀ c ∈ mem.shape.ctors, cS.env.find? c.1.name = none)
    (hbasis_ctors : ∀ c ∈ mem.shape.ctors, reservedBasisNames.contains c.1.name = false)
    (hshape_ctors : ∀ c ∈ mem.shape.ctors, c.1.name.isProjFnShape = false)
    (hrcCtors : Core.RCRep cS.t cS.lim startCtors rcCtors)
    (hbpCtors : Bytes.RepAddressRef addrTy startCtors b₀ blockArgCtors)
    (hsubCtors : ∀ cl ∈ csCtors, cl ∈ calls)
    (evCtors : ObsFn W "KernelCheck::check_modeled_ctors"
      [rcCtors, .field (nP : F), .field (mem.shape.nIdx : F), .field (mem.shape.ctors.length : F),
        .field (nl : F), blockArgCtors, .field (idx : F), .field 0, .field 0]
      startCtors rCtors stopCtors csCtors)
    (hrcGuards : Core.RCRep cS.t cS.lim startGuards rcGuards)
    (hbpGuards : Bytes.RepAddressRef addrTy startGuards b₀ blockArgGuards)
    (hIndTy : Decl.TmExact cS.κ 0 (fun _ => default) startGuards 0 cvTa.type indTy)
    (hLvl0 : KernelLevels.RepKLevel startGuards ind_lvl lvl0)
    (hTaOpen : ∃ tfvs trest, openPisAtFvars nP cvTa.type 0 = some (tfvs, trest))
    (hsubGuards : ∀ cl ∈ csGuards, cl ∈ calls)
    (evGuards : ObsFn W "KernelModeled::check_modeled_ctor_guards"
      [rcGuards, blockArgGuards, .field (idx : F), .field (mem.shape.ctors.length : F), .field 0,
        membersArg, nlArg, .field (nP : F), indTy, lvl0, isUnsafe]
      startGuards rGuards stopGuards csGuards)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.Good cS.toCtx calls)
    (hall : ∀ cl, cS.allowed cl)
    (hPin : ∀ (c : ConstantVal .anon × Nat) (cvCa : ConstantVal .anon) (sorts : List Level),
      c ∈ mem.shape.ctors →
      ValStored cvCa c.1 →
      (∃ sty₀ u₀, Infer cS.env .full 0 cvCa.type sty₀ ∧ Red cS.env 0 sty₀ (.sort u₀)) →
      T.ann cS.env 0 c.1.type = some cvCa.type ∧
      (∃ stype, T.inf cS.env 0 cvCa.type = some stype ∧ ∃ u, rulesJ.sort cS.env 0 stype u) ∧
      ∀ fvsP crest xFvs idxArgs,
        openPisAtFvars nP cvCa.type 0 = some (fvsP, crest) →
        openPisAtFvars c.2 crest nP =
          some (xFvs, Expr.mkAppN (.const mem.shape.cvT.name ((List.range nl).map .param)) (fvsP ++ idxArgs)) →
        FieldSortsJ rulesJ cS.env isProp large resSort nP xFvs idxArgs c.2 sorts →
        ∀ k < c.2, ∀ fv u, xFvs[k]? = some fv → sorts[k]? = some u →
          ∃ ty, T.inf cS.env (nP + k) fv.fvarTypeD = some ty ∧
            T.srt cS.env (nP + k) ty = some u) :
    ∃ (ctorsA : List (ConstantVal .anon × Nat)) (sortss : List (List Level)),
      (∀ j < mem.shape.ctors.length, ∃ c cvCa sorts,
        mem.shape.ctors[j]? = some c ∧
        ctorsA[j]? = some (cvCa, c.2) ∧
        sortss[j]? = some sorts ∧
        CtorOracleSpec T cS.env cS.env mem.shape.cvT.name (List.range nl) nP mem.shape.nIdx
          resSort isProp large c.1 c.2 cvTa cvCa sorts) ∧
      checkDeclCtors (oracleOps T) cS.env cS.env mem.shape.cvT.name (List.range nl) nP
        mem.shape.nIdx resSort isProp large cvTa mem.shape.ctors = .ok (ctorsA, sortss) :=
  checkDeclCtors_of_readsBlock_and_guards ht hstore hread helim hmatch hidx_lt hmem hkey
    hnP hnl hnl_lt (by omega) hnIdx_lt hnc_lt hlveq hisProp
    hfresh_ctors hbasis_ctors hshape_ctors hrcCtors hbpCtors hsubCtors evCtors
    hrcGuards hbpGuards hIndTy hLvl0 hTaOpen hsubGuards evGuards hef hlf hgood hall
    (fun hsh hopT hopC => structDomsJ_of_structDomsShared_le_one hle hsh hopT hopC) hPin

/-- Block-level `checkBlockCtors (oracleOps T)` discharged from `Declared.ReadsBlock`,
`DeclaredElimination`, per-member `KernelCheck::check_modeled_ctors` and
`KernelModeled::check_modeled_ctor_guards` calls, and `IxVM.Refinement.Levels.levels`.
Parameterized by `OracleTables` pinning and (for `p.nP ≥ 2`) a `Decl.StructDomsShared →
StructDomsJ` bridge (because `checkBlockCtors` calls `checkStructDomsAt` and requires
`StructDomsJ` rather than `SharedStructDomsJ`). -/
theorem checkBlockCtors_of_readsBlock_and_guards
    {T : OracleTables} {cS : Core.ScopedCtx} [cS.TableKeyed]
    {calls : List (Call F)} {b₀ bRec : ByteAddr} {ptrBlk : SourceValue F}
    {data : List Declared.Member} {es : List Declared.Eliminator}
    {p : BlockParts .anon} {cvTas : List (ConstantVal .anon)} {nl : Nat}
    {ind_lvl : KLevel}
    (ht : cS.t.check = .ok ())
    (hstore : LoadedReads.RunStore calls cS.E)
    (hread : Declared.ReadsBlock calls cS.t cS.E b₀ bRec ptrBlk data es)
    (helim : DeclaredElimination data es)
    (hmatch : ∀ m u delta, data[0]? = some m →
      EndsAt (m.raw.params + m.raw.indices) m.type u →
      (delta == (1 : Nat)) = u.isNeverZero →
      p.large = (delta == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ p.resSort = Level.eval φ u)
    (hpMembers : p.members = data.map Declared.Member.shape)
    (hpLps : p.lps = List.range nl)
    (hnl_lt : nl < 4294967296)
    (hnP : ∀ m0, data[0]? = some m0 → p.nP = m0.raw.params)
    (hnl : ∀ m0, data[0]? = some m0 → nl = m0.raw.lvls)
    (hnP_lt : p.nP < 72057594037927936)
    (hlenT : cvTas.length = p.members.length)
    (hlveq : Core.LvEq p.resSort ind_lvl)
    (hisProp : p.isProp = (Level.isEquiv p.resSort .zero == some true))
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.Good cS.toCtx calls)
    (hall : ∀ cl, cS.allowed cl)
    (hDomsBridge : ∀ {ta tb fvsP crest tfvs trest},
      Decl.StructDomsShared cS.env ta tb p.nP →
      openPisAtFvars p.nP ta 0 = some (tfvs, trest) →
      openPisAtFvars p.nP tb 0 = some (fvsP, crest) →
      StructDomsJ rulesJ cS.env 0 fvsP (tfvs.map Expr.fvarTypeD) p.nP)
    (hmembers : ∀ idx < p.members.length,
      ∃ (mem : Declared.Member) (cvTa : ConstantVal .anon)
        (rcCtors blockArgCtors rCtors : SourceValue F) (startCtors stopCtors : Heap F)
        (csCtors : List (Call F))
        (rcGuards blockArgGuards membersArg nlArg indTy lvl0 isUnsafe rGuards : SourceValue F)
        (startGuards stopGuards : Heap F) (csGuards : List (Call F)),
        data[idx]? = some mem ∧
        cvTas[idx]? = some cvTa ∧
        idx < 72057594037927936 ∧
        cS.κ (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name ∧
        mem.shape.nIdx < 72057594037927936 ∧
        mem.shape.ctors.length < 72057594037927936 ∧
        (∀ c ∈ mem.shape.ctors, cS.env.find? c.1.name = none) ∧
        (∀ c ∈ mem.shape.ctors, reservedBasisNames.contains c.1.name = false) ∧
        (∀ c ∈ mem.shape.ctors, c.1.name.isProjFnShape = false) ∧
        Core.RCRep cS.t cS.lim startCtors rcCtors ∧
        Bytes.RepAddressRef addrTy startCtors b₀ blockArgCtors ∧
        (∀ cl ∈ csCtors, cl ∈ calls) ∧
        ObsFn W "KernelCheck::check_modeled_ctors"
          [rcCtors, .field (p.nP : F), .field (mem.shape.nIdx : F), .field (mem.shape.ctors.length : F),
            .field (nl : F), blockArgCtors, .field (idx : F), .field 0, .field 0]
          startCtors rCtors stopCtors csCtors ∧
        Core.RCRep cS.t cS.lim startGuards rcGuards ∧
        Bytes.RepAddressRef addrTy startGuards b₀ blockArgGuards ∧
        Decl.TmExact cS.κ 0 (fun _ => default) startGuards 0 cvTa.type indTy ∧
        KernelLevels.RepKLevel startGuards ind_lvl lvl0 ∧
        (∃ tfvs trest, openPisAtFvars p.nP cvTa.type 0 = some (tfvs, trest)) ∧
        (∀ cl ∈ csGuards, cl ∈ calls) ∧
        ObsFn W "KernelModeled::check_modeled_ctor_guards"
          [rcGuards, blockArgGuards, .field (idx : F), .field (mem.shape.ctors.length : F), .field 0,
            membersArg, nlArg, .field (p.nP : F), indTy, lvl0, isUnsafe]
          startGuards rGuards stopGuards csGuards ∧
        (∀ (c : ConstantVal .anon × Nat) (cvCa : ConstantVal .anon) (sorts : List Level),
          c ∈ mem.shape.ctors →
          ValStored cvCa c.1 →
          (∃ sty₀ u₀, Infer cS.env .full 0 cvCa.type sty₀ ∧ Red cS.env 0 sty₀ (.sort u₀)) →
          T.ann cS.env 0 c.1.type = some cvCa.type ∧
          (∃ stype, T.inf cS.env 0 cvCa.type = some stype ∧ ∃ u, rulesJ.sort cS.env 0 stype u) ∧
          ∀ fvsP crest xFvs idxArgs,
            openPisAtFvars p.nP cvCa.type 0 = some (fvsP, crest) →
            openPisAtFvars c.2 crest p.nP =
              some (xFvs, Expr.mkAppN (.const mem.shape.cvT.name ((List.range nl).map .param)) (fvsP ++ idxArgs)) →
            FieldSortsJ rulesJ cS.env p.isProp p.large p.resSort p.nP xFvs idxArgs c.2 sorts →
            ∀ k < c.2, ∀ fv u, xFvs[k]? = some fv → sorts[k]? = some u →
              ∃ ty, T.inf cS.env (p.nP + k) fv.fvarTypeD = some ty ∧
                T.srt cS.env (p.nP + k) ty = some u)) :
    ∃ (ctorsAs : List (List (ConstantVal .anon × Nat))) (sortsss : List (List (List Level))),
      checkBlockCtors (oracleOps T) cS.env cS.env p.toBlockShape (p.members.zip cvTas) =
        .ok (ctorsAs, sortsss) := by
  classical
  have hperMem : ∀ idx (hidx : idx < p.members.length),
      ∃ (ms : MemberShape .anon) (cvTa : ConstantVal .anon)
        (ctorsA : List (ConstantVal .anon × Nat)) (sortss : List (List Level)),
        p.members[idx]? = some ms ∧
        cvTas[idx]? = some cvTa ∧
        ctorsA.length = ms.ctors.length ∧
        sortss.length = ms.ctors.length ∧
        ∀ j < ms.ctors.length,
          ∃ c cvCa sorts,
            ms.ctors[j]? = some c ∧
            ctorsA[j]? = some (cvCa, c.2) ∧
            sortss[j]? = some sorts ∧
            CtorOracleSpec T cS.env cS.env ms.cvT.name p.lps p.nP ms.nIdx
              p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts := by
    intro idx hidx
    obtain ⟨mem, cvTa, rcCtors, blockArgCtors, rCtors, startCtors, stopCtors, csCtors,
      rcGuards, blockArgGuards, membersArg, nlArg, indTy, lvl0, isUnsafe, rGuards,
      startGuards, stopGuards, csGuards,
      hmem, hcvTa, hidxLt, hkey, hnIdx, hncLt, hfresh, hbasis, hshape,
      hrcC, hbpC, hsubC, evC, hrcG, hbpG, hIndTy, hLvl0, hTaOpen, hsubG, evG, hPin⟩ :=
      hmembers idx hidx
    obtain ⟨ctorsA, sortss, hspecs, hdeclOk⟩ :=
      checkDeclCtors_of_readsBlock_and_guards (T := T) (cS := cS) ht hstore hread helim hmatch
        hidxLt hmem hkey hnP hnl hnl_lt hnP_lt hnIdx hncLt hlveq hisProp
        hfresh hbasis hshape hrcC hbpC hsubC evC hrcG hbpG hIndTy hLvl0 hTaOpen
        hsubG evG hef hlf hgood hall (fun hsh hopT hopC => hDomsBridge hsh hopT hopC) hPin
    have hmsAt : p.members[idx]? = some mem.shape := by
      rw [hpMembers, List.getElem?_map, hmem]; rfl
    have hlenA : ctorsA.length = mem.shape.ctors.length := by
      have hinv := Ix.Kernel.checkDeclCtors_invAt hdeclOk
      exact hinv.1
    have hlenS : sortss.length = mem.shape.ctors.length := by
      have hinv := Ix.Kernel.checkDeclCtors_invAt hdeclOk
      exact hinv.2.1
    refine ⟨mem.shape, cvTa, ctorsA, sortss, hmsAt, hcvTa, hlenA, hlenS, ?_⟩
    rw [hpLps]
    exact hspecs
  let ctorsAs : List (List (ConstantVal .anon × Nat)) :=
    (List.finRange p.members.length).map fun i =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hperMem i.1 i.2)))
  let sortsss : List (List (List Level)) :=
    (List.finRange p.members.length).map fun i =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hperMem i.1 i.2))))
  refine ⟨ctorsAs, sortsss, checkBlockCtors_oracleOps hlenT (by simp [ctorsAs]) (by simp [sortsss]) ?_⟩
  intro idx hidx
  have hp := hperMem idx hidx
  let ms := Classical.choose hp
  let cvTa := Classical.choose (Classical.choose_spec hp)
  let ctorsA := Classical.choose (Classical.choose_spec (Classical.choose_spec hp))
  let sortss := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp)))
  obtain ⟨hms, hcvTa, hlenA, hlenS, hspecs⟩ :=
    show p.members[idx]? = some ms ∧
      cvTas[idx]? = some cvTa ∧
      ctorsA.length = ms.ctors.length ∧
      sortss.length = ms.ctors.length ∧
      ∀ j < ms.ctors.length,
        ∃ c cvCa sorts,
          ms.ctors[j]? = some c ∧
          ctorsA[j]? = some (cvCa, c.2) ∧
          sortss[j]? = some sorts ∧
          CtorOracleSpec T cS.env cS.env ms.cvT.name p.lps p.nP ms.nIdx
            p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts from
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp)))
  have hcAsAt : ctorsAs[idx]? = some ctorsA := by
    rw [List.getElem?_eq_getElem (by simp [ctorsAs]; exact hidx)]
    simp only [ctorsAs, List.getElem_map, List.getElem_finRange]
    rfl
  have hsSsAt : sortsss[idx]? = some sortss := by
    rw [List.getElem?_eq_getElem (by simp [sortsss]; exact hidx)]
    simp only [sortsss, List.getElem_map, List.getElem_finRange]
    rfl
  exact ⟨ms, cvTa, ctorsA, sortss, hms, hcvTa, hcAsAt, hsSsAt, hlenA, hlenS, hspecs⟩

/-- Unconditional `p.nP ≤ 1` specialization of `checkBlockCtors_of_readsBlock_and_guards`:
discharges `StructDomsJ` directly from `Decl.StructDomsShared` with no `hDomsBridge`. -/
theorem checkBlockCtors_of_readsBlock_and_guards_le_one
    {T : OracleTables} {cS : Core.ScopedCtx} [cS.TableKeyed]
    {calls : List (Call F)} {b₀ bRec : ByteAddr} {ptrBlk : SourceValue F}
    {data : List Declared.Member} {es : List Declared.Eliminator}
    {p : BlockParts .anon} {cvTas : List (ConstantVal .anon)} {nl : Nat}
    {ind_lvl : KLevel}
    (hle : p.nP ≤ 1)
    (ht : cS.t.check = .ok ())
    (hstore : LoadedReads.RunStore calls cS.E)
    (hread : Declared.ReadsBlock calls cS.t cS.E b₀ bRec ptrBlk data es)
    (helim : DeclaredElimination data es)
    (hmatch : ∀ m u delta, data[0]? = some m →
      EndsAt (m.raw.params + m.raw.indices) m.type u →
      (delta == (1 : Nat)) = u.isNeverZero →
      p.large = (delta == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ p.resSort = Level.eval φ u)
    (hpMembers : p.members = data.map Declared.Member.shape)
    (hpLps : p.lps = List.range nl)
    (hnl_lt : nl < 4294967296)
    (hnP : ∀ m0, data[0]? = some m0 → p.nP = m0.raw.params)
    (hnl : ∀ m0, data[0]? = some m0 → nl = m0.raw.lvls)
    (hlenT : cvTas.length = p.members.length)
    (hlveq : Core.LvEq p.resSort ind_lvl)
    (hisProp : p.isProp = (Level.isEquiv p.resSort .zero == some true))
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.Good cS.toCtx calls)
    (hall : ∀ cl, cS.allowed cl)
    (hmembers : ∀ idx < p.members.length,
      ∃ (mem : Declared.Member) (cvTa : ConstantVal .anon)
        (rcCtors blockArgCtors rCtors : SourceValue F) (startCtors stopCtors : Heap F)
        (csCtors : List (Call F))
        (rcGuards blockArgGuards membersArg nlArg indTy lvl0 isUnsafe rGuards : SourceValue F)
        (startGuards stopGuards : Heap F) (csGuards : List (Call F)),
        data[idx]? = some mem ∧
        cvTas[idx]? = some cvTa ∧
        idx < 72057594037927936 ∧
        cS.κ (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name ∧
        mem.shape.nIdx < 72057594037927936 ∧
        mem.shape.ctors.length < 72057594037927936 ∧
        (∀ c ∈ mem.shape.ctors, cS.env.find? c.1.name = none) ∧
        (∀ c ∈ mem.shape.ctors, reservedBasisNames.contains c.1.name = false) ∧
        (∀ c ∈ mem.shape.ctors, c.1.name.isProjFnShape = false) ∧
        Core.RCRep cS.t cS.lim startCtors rcCtors ∧
        Bytes.RepAddressRef addrTy startCtors b₀ blockArgCtors ∧
        (∀ cl ∈ csCtors, cl ∈ calls) ∧
        ObsFn W "KernelCheck::check_modeled_ctors"
          [rcCtors, .field (p.nP : F), .field (mem.shape.nIdx : F), .field (mem.shape.ctors.length : F),
            .field (nl : F), blockArgCtors, .field (idx : F), .field 0, .field 0]
          startCtors rCtors stopCtors csCtors ∧
        Core.RCRep cS.t cS.lim startGuards rcGuards ∧
        Bytes.RepAddressRef addrTy startGuards b₀ blockArgGuards ∧
        Decl.TmExact cS.κ 0 (fun _ => default) startGuards 0 cvTa.type indTy ∧
        KernelLevels.RepKLevel startGuards ind_lvl lvl0 ∧
        (∃ tfvs trest, openPisAtFvars p.nP cvTa.type 0 = some (tfvs, trest)) ∧
        (∀ cl ∈ csGuards, cl ∈ calls) ∧
        ObsFn W "KernelModeled::check_modeled_ctor_guards"
          [rcGuards, blockArgGuards, .field (idx : F), .field (mem.shape.ctors.length : F), .field 0,
            membersArg, nlArg, .field (p.nP : F), indTy, lvl0, isUnsafe]
          startGuards rGuards stopGuards csGuards ∧
        (∀ (c : ConstantVal .anon × Nat) (cvCa : ConstantVal .anon) (sorts : List Level),
          c ∈ mem.shape.ctors →
          ValStored cvCa c.1 →
          (∃ sty₀ u₀, Infer cS.env .full 0 cvCa.type sty₀ ∧ Red cS.env 0 sty₀ (.sort u₀)) →
          T.ann cS.env 0 c.1.type = some cvCa.type ∧
          (∃ stype, T.inf cS.env 0 cvCa.type = some stype ∧ ∃ u, rulesJ.sort cS.env 0 stype u) ∧
          ∀ fvsP crest xFvs idxArgs,
            openPisAtFvars p.nP cvCa.type 0 = some (fvsP, crest) →
            openPisAtFvars c.2 crest p.nP =
              some (xFvs, Expr.mkAppN (.const mem.shape.cvT.name ((List.range nl).map .param)) (fvsP ++ idxArgs)) →
            FieldSortsJ rulesJ cS.env p.isProp p.large p.resSort p.nP xFvs idxArgs c.2 sorts →
            ∀ k < c.2, ∀ fv u, xFvs[k]? = some fv → sorts[k]? = some u →
              ∃ ty, T.inf cS.env (p.nP + k) fv.fvarTypeD = some ty ∧
                T.srt cS.env (p.nP + k) ty = some u)) :
    ∃ (ctorsAs : List (List (ConstantVal .anon × Nat))) (sortsss : List (List (List Level))),
      checkBlockCtors (oracleOps T) cS.env cS.env p.toBlockShape (p.members.zip cvTas) =
        .ok (ctorsAs, sortsss) :=
  checkBlockCtors_of_readsBlock_and_guards ht hstore hread helim hmatch hpMembers hpLps hnl_lt
    hnP hnl (by omega) hlenT hlveq hisProp hef hlf hgood hall
    (fun hsh hopT hopC => structDomsJ_of_structDomsShared_le_one hle hsh hopT hopC) hmembers

/-! ## Section 6: Unconditional `DeclCtorsRunJ` and `BlockCtorsRunJ` for all `nP : Nat` -/

/-- **Unconditional per-member `DeclCtorsRunJ rulesJ`** for all `nP : Nat`
(no `hDomsBridge`, no oracle pinning), discharging `SharedStructDomsJ` via
`sharedStructDomsJ_of_check_param_agreement` on the `Or.inr` branch of `DeclCtorRunJ`. -/
theorem declCtorsRunJ_of_readsBlock_and_guards
    {cS : Core.ScopedCtx} [cS.TableKeyed]
    {calls csCtors csGuards : List (Call F)} {b₀ bRec : ByteAddr}
    {ptrBlk rcCtors blockArgCtors rCtors : SourceValue F} {startCtors stopCtors : Heap F}
    {rcGuards blockArgGuards membersArg nlArg indTy lvl0 isUnsafe rGuards : SourceValue F}
    {startGuards stopGuards : Heap F}
    {data : List Declared.Member} {es : List Declared.Eliminator}
    {idx nP nl : Nat} {mem : Declared.Member}
    {resSort ind_lvl : KLevel} {isProp large : Bool} {cvTa : ConstantVal .anon}
    (ht : cS.t.check = .ok ())
    (hstore : LoadedReads.RunStore calls cS.E)
    (hread : Declared.ReadsBlock calls cS.t cS.E b₀ bRec ptrBlk data es)
    (helim : DeclaredElimination data es)
    (hmatch : ∀ m u delta, data[0]? = some m →
      EndsAt (m.raw.params + m.raw.indices) m.type u →
      (delta == (1 : Nat)) = u.isNeverZero →
      large = (delta == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ resSort = Level.eval φ u)
    (hidx_lt : idx < 72057594037927936)
    (hmem : data[idx]? = some mem)
    (hkey : cS.κ (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name)
    (hnP : ∀ m0, data[0]? = some m0 → nP = m0.raw.params)
    (hnl : ∀ m0, data[0]? = some m0 → nl = m0.raw.lvls)
    (hnl_lt : nl < 4294967296)
    (hnP_lt : nP < 72057594037927936)
    (hnIdx_lt : mem.shape.nIdx < 72057594037927936)
    (hnc_lt : mem.shape.ctors.length < 72057594037927936)
    (hlveq : Core.LvEq resSort ind_lvl)
    (hisProp : isProp = (Level.isEquiv resSort .zero == some true))
    (hfresh_ctors : ∀ c ∈ mem.shape.ctors, cS.env.find? c.1.name = none)
    (hbasis_ctors : ∀ c ∈ mem.shape.ctors, reservedBasisNames.contains c.1.name = false)
    (hshape_ctors : ∀ c ∈ mem.shape.ctors, c.1.name.isProjFnShape = false)
    (hrcCtors : Core.RCRep cS.t cS.lim startCtors rcCtors)
    (hbpCtors : Bytes.RepAddressRef addrTy startCtors b₀ blockArgCtors)
    (hsubCtors : ∀ cl ∈ csCtors, cl ∈ calls)
    (evCtors : ObsFn W "KernelCheck::check_modeled_ctors"
      [rcCtors, .field (nP : F), .field (mem.shape.nIdx : F), .field (mem.shape.ctors.length : F),
        .field (nl : F), blockArgCtors, .field (idx : F), .field 0, .field 0]
      startCtors rCtors stopCtors csCtors)
    (hrcGuards : Core.RCRep cS.t cS.lim startGuards rcGuards)
    (hbpGuards : Bytes.RepAddressRef addrTy startGuards b₀ blockArgGuards)
    (hIndTy : Decl.TmExact cS.κ 0 (fun _ => default) startGuards 0 cvTa.type indTy)
    (hLvl0 : KernelLevels.RepKLevel startGuards ind_lvl lvl0)
    (hTaOpen : ∃ tfvs trest, openPisAtFvars nP cvTa.type 0 = some (tfvs, trest))
    (hsubGuards : ∀ cl ∈ csGuards, cl ∈ calls)
    (evGuards : ObsFn W "KernelModeled::check_modeled_ctor_guards"
      [rcGuards, blockArgGuards, .field (idx : F), .field (mem.shape.ctors.length : F), .field 0,
        membersArg, nlArg, .field (nP : F), indTy, lvl0, isUnsafe]
      startGuards rGuards stopGuards csGuards)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.Good cS.toCtx calls)
    (hall : ∀ cl, cS.allowed cl) :
    ∃ (ctorsA : List (ConstantVal .anon × Nat)) (sortss : List (List Level)),
      ctorsA.length = mem.shape.ctors.length ∧
      sortss.length = mem.shape.ctors.length ∧
      (∀ src ms, Ix.Cert.recordAt cS.E (ixAddr b₀) = some src → src.info = .muts ms →
        ∀ ind, ms[idx]? = some (.indc ind) →
        ∀ j (hj : j < mem.shape.ctors.length) (hjA : j < ctorsA.length) (ct : Ixon.Constructor),
          ind.ctors[j]? = some ct →
          canonBinderAnn src ct.lvls.toNat
            (((Ingress.mutsRootOffset ms.toList idx : Nat) : F) + 1 + (j : F))
            ct.typ (mem.shape.ctors[j]'hj).1.type =
            some (ctorsA[j]'hjA).1.type) ∧
      (∀ j < mem.shape.ctors.length, ∃ c cvCa sorts,
        mem.shape.ctors[j]? = some c ∧
        ctorsA[j]? = some (cvCa, c.2) ∧
        sortss[j]? = some sorts ∧
        CtorSpecJ cS.env cS.env mem.shape.cvT.name (List.range nl) nP mem.shape.nIdx
          resSort isProp large c.1 c.2 cvTa cvCa sorts) ∧
      DeclCtorsRunJ rulesJ cS.env cS.env mem.shape.cvT.name (List.range nl) nP
        mem.shape.nIdx resSort isProp large cvTa mem.shape.ctors ctorsA sortss := by
  classical
  obtain ⟨ctorsA, hloads, hcanonMem, hnoTopLoads, hlpsC, hlbdC, hfvC, hrawLpC, hnFC⟩ :=
    modeledMemberCtorLoads_of_readsBlock ht hstore hgood.2 hread hidx_lt hmem hnP hnl hnc_lt
      hbpCtors hsubCtors evCtors
  have hkey' : cS.κ (Core.iprjAddr (ixAddr b₀) (ZMod.val (idx : F))) = mem.shape.cvT.name := by
    rwa [Ingress.val_cast_u56_ing hidx_lt]
  have hexAll := extract_member_ctors_of_check_modeled_ctors (cS := cS) (b₀ := b₀)
    (i := (idx : F)) (Tkey := mem.shape.cvT.name) (lps := List.range nl)
    hkey' (by simp) (by simpa using hnl_lt) hnP_lt hnIdx_lt hnc_lt hnFC hloads
    hlpsC hlbdC hfvC hrawLpC hfresh_ctors hbasis_ctors hshape_ctors
    hrcCtors hbpCtors hef hlf hgood hall hsubCtors
    (by simpa [List.length_range] using evCtors)
  have hguards := modeled_ctor_guard_runs (b := b₀) (n := mem.shape.ctors.length) (params := nP)
    (i := (idx : F)) hnc_lt (calls := calls) (rc := rcGuards) (members := membersArg)
    (nl := nlArg) (indTy := indTy) (lvl0 := lvl0) (isUnsafe := isUnsafe) (start := startGuards)
    mem.shape.ctors.length 0 (Nat.add_zero _) (Heap.Extends.refl startGuards)
    hsubGuards hbpGuards evGuards
  obtain ⟨tfvs₀, trest₀, hopT₀⟩ := hTaOpen
  obtain ⟨tbs₀, tbody₀, hstT₀, -⟩ := Ix.Kernel.Verify.openPisAtFvars_stripPis nP hopT₀
  have hperSpec : ∀ j (hj : j < mem.shape.ctors.length),
      ∃ c cvCa sorts,
        mem.shape.ctors[j]? = some c ∧
        ctorsA[j]? = some (cvCa, c.2) ∧
        CtorSpecJ cS.env cS.env mem.shape.cvT.name (List.range nl) nP mem.shape.nIdx
          resSort isProp large c.1 c.2 cvTa cvCa sorts := by
    intro j hj
    obtain ⟨c, cvCa, hRet, pcty, hc, hcA, hex⟩ := hexAll j hj
    obtain ⟨c', cvCa', hc', hcA', hvs, hload⟩ := hloads.2 j hj
    have hcEq : c' = c := Option.some.inj (hc'.symm.trans hc)
    subst c'
    have hcAEq : cvCa' = cvCa := (Prod.mk.inj (Option.some.inj (hcA'.symm.trans hcA))).1
    subst cvCa'
    obtain ⟨guard⟩ := hguards j (Nat.zero_le j) hj
    obtain ⟨nl', cty', cblk', cnp', cnf', hld', hv', _, _⟩ :=
      hload guard.blockArg guard.ptr guard.before guard.after guard.loadCalls
        guard.loadSubset guard.blockRep guard.loaded
    have htag := guard.tag
    rw [hld'] at htag
    injection htag with hval; injection hval with _ _ hxs
    injection hxs with hnl_eq hxs; injection hxs with hcty_eq _
    rw [hnl_eq, hcty_eq] at hv'
    have hc_mem : c ∈ mem.shape.ctors := List.mem_of_getElem? hc
    have hCaClosed : cvCa.type.hasFvar = false :=
      Decl.annotates_hasFvar_false hvs.2.2 (hfvC c hc_mem)
    have hlps_ca : cvCa.levelParams = List.range nl := hvs.2.1.trans (hlpsC c hc_mem)
    obtain ⟨fvsP₀, crest₀, xFvs₀, idxArgs₀, hopP₀, hopF₀, hopAll₀, hidxLen₀⟩ := hex.openRes
    obtain ⟨cbsAll, esAll, hstripAll, _⟩ := hex.strip
    obtain ⟨cbsP, cbodyP, _, hstripP, _⟩ := stripPis_split nP c.2 hstripAll
    have extStartPa : Heap.Extends startGuards guard.paBefore :=
      guard.fromStart.trans (guard.loaded.heap_extends.trans guard.afterToPa)
    have htmCtyPa : Decl.TmExact cS.κ 0 (fun _ => default) guard.paBefore 0 cvCa.type guard.cty := by
      have h0 := (hv'.2.2.2 0 (fun _ => default)).mono guard.afterToPa
      rwa [hlps_ca, Decl.posOf_range] at h0
    have hgPa : Core.CoreGood cS guard.paCalls :=
      Core.CoreGood.ofRaw (hgood.sub guard.paSubset) (fun cl _ => hall cl)
    have hsharedJ : SharedStructDomsJ rulesJ cS.env fvsP₀ tfvs₀ nP :=
      sharedStructDomsJ_of_check_param_agreement hnP_lt (hrcGuards.mono extStartPa) hef hlf hgPa
        (hIndTy.mono extStartPa) htmCtyPa guard.paRun hopT₀ hopP₀ hstT₀ hstripP hCaClosed
    have extPaFu : Heap.Extends guard.paBefore guard.paAfter := guard.paRun.heap_extends
    have htmCtyFu : Decl.TmExact cS.κ 0 (fun _ => default) guard.paAfter 0 cvCa.type guard.cty :=
      htmCtyPa.mono extPaFu
    have hntFu : Decl.NoTopLetSpine (nP + c.2) guard.paAfter guard.cty :=
      (hnoTopLoads j hj c hc guard.blockArg guard.ptr guard.before guard.after guard.loadCalls
        guard.loadSubset guard.blockRep guard.loaded _ _ _ _ _ _ _ _ guard.tag).mono
        (guard.afterToPa.trans extPaFu)
    have hgFu : Core.CoreGood cS guard.fuCalls :=
      Core.CoreGood.ofRaw (hgood.sub guard.fuSubset) (fun cl _ => hall cl)
    obtain ⟨sorts, hfs₀⟩ := extract_field_sorts_of_declaredElim helim hmatch hex (by omega) hlveq hisProp
      hopP₀ hopF₀ hopAll₀ (hrcGuards.mono (extStartPa.trans extPaFu)) hef hlf hgFu
      (KernelLevels.repKLevel_heapMono₂ (extStartPa.trans extPaFu) hLvl0)
      htmCtyFu.toTm hntFu guard.fuRun
    refine ⟨c, cvCa, sorts, hc, hcA,
      CtorSpecJ.ofSameEnv hex.cvRun hex.cvEq hex.strip
        ⟨fvsP₀, crest₀, tfvs₀, trest₀, xFvs₀, idxArgs₀, hopP₀, hopT₀, Or.inr hsharedJ,
          hopF₀, hidxLen₀, hfs₀⟩⟩
  let sortss : List (List Level) :=
    (List.finRange mem.shape.ctors.length).map fun j =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hperSpec j.1 j.2)))
  have hspecs : ∀ j < mem.shape.ctors.length, ∃ c cvCa sorts,
      mem.shape.ctors[j]? = some c ∧
      ctorsA[j]? = some (cvCa, c.2) ∧
      sortss[j]? = some sorts ∧
      CtorSpecJ cS.env cS.env mem.shape.cvT.name (List.range nl) nP mem.shape.nIdx
        resSort isProp large c.1 c.2 cvTa cvCa sorts := by
    intro j hj
    have hp := hperSpec j hj
    let c₀ := Classical.choose hp
    let cvCa₀ := Classical.choose (Classical.choose_spec hp)
    let sorts₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hp))
    obtain ⟨hc₀, hcA₀, hspec₀⟩ :=
      show mem.shape.ctors[j]? = some c₀ ∧
        ctorsA[j]? = some (cvCa₀, c₀.2) ∧
        CtorSpecJ cS.env cS.env mem.shape.cvT.name (List.range nl) nP mem.shape.nIdx
          resSort isProp large c₀.1 c₀.2 cvTa cvCa₀ sorts₀ from
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp))
    have hsAt : sortss[j]? = some sorts₀ := by
      rw [List.getElem?_eq_getElem (by simp [sortss]; exact hj)]
      simp only [sortss, List.getElem_map, List.getElem_finRange]
      rfl
    exact ⟨c₀, cvCa₀, sorts₀, hc₀, hcA₀, hsAt, hspec₀⟩
  exact ⟨ctorsA, sortss, hloads.1, by simp [sortss], hcanonMem, hspecs,
    declCtorsRunJ_rulesJ hloads.1 (by simp [sortss]) hspecs⟩

/-- **Unconditional block-level `BlockCtorsRunJ rulesJ`** for all `p.nP : Nat`
(no `hDomsBridge`, no oracle pinning), discharging `SharedStructDomsJ` via
`sharedStructDomsJ_of_check_param_agreement` on the `Or.inr` branch of `DeclCtorRunJ`, and
returning `CtorCanonAlignedAt` for all constructors. -/
theorem blockCtorsRunJ_of_readsBlock_and_guards
    {cS : Core.ScopedCtx} [cS.TableKeyed]
    {calls : List (Call F)} {b₀ bRec : ByteAddr} {ptrBlk : SourceValue F}
    {data : List Declared.Member} {es : List Declared.Eliminator}
    {p : BlockParts .anon} {cvTas : List (ConstantVal .anon)} {nl : Nat}
    {ind_lvl : KLevel}
    (ht : cS.t.check = .ok ())
    (hstore : LoadedReads.RunStore calls cS.E)
    (hread : Declared.ReadsBlock calls cS.t cS.E b₀ bRec ptrBlk data es)
    (helim : DeclaredElimination data es)
    (hmatch : ∀ m u delta, data[0]? = some m →
      EndsAt (m.raw.params + m.raw.indices) m.type u →
      (delta == (1 : Nat)) = u.isNeverZero →
      p.large = (delta == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ p.resSort = Level.eval φ u)
    (hpMembers : p.members = data.map Declared.Member.shape)
    (hpLps : p.lps = List.range nl)
    (hnl_lt : nl < 4294967296)
    (hnP : ∀ m0, data[0]? = some m0 → p.nP = m0.raw.params)
    (hnl : ∀ m0, data[0]? = some m0 → nl = m0.raw.lvls)
    (hnP_lt : p.nP < 72057594037927936)
    (hlenT : cvTas.length = p.members.length)
    (hlveq : Core.LvEq p.resSort ind_lvl)
    (hisProp : p.isProp = (Level.isEquiv p.resSort .zero == some true))
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.Good cS.toCtx calls)
    (hall : ∀ cl, cS.allowed cl)
    (hmembers : ∀ idx < p.members.length,
      ∃ (mem : Declared.Member) (cvTa : ConstantVal .anon)
        (rcCtors blockArgCtors rCtors : SourceValue F) (startCtors stopCtors : Heap F)
        (csCtors : List (Call F))
        (rcGuards blockArgGuards membersArg nlArg indTy lvl0 isUnsafe rGuards : SourceValue F)
        (startGuards stopGuards : Heap F) (csGuards : List (Call F)),
        data[idx]? = some mem ∧
        cvTas[idx]? = some cvTa ∧
        idx < 72057594037927936 ∧
        cS.κ (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name ∧
        mem.shape.nIdx < 72057594037927936 ∧
        mem.shape.ctors.length < 72057594037927936 ∧
        (∀ c ∈ mem.shape.ctors, cS.env.find? c.1.name = none) ∧
        (∀ c ∈ mem.shape.ctors, reservedBasisNames.contains c.1.name = false) ∧
        (∀ c ∈ mem.shape.ctors, c.1.name.isProjFnShape = false) ∧
        Core.RCRep cS.t cS.lim startCtors rcCtors ∧
        Bytes.RepAddressRef addrTy startCtors b₀ blockArgCtors ∧
        (∀ cl ∈ csCtors, cl ∈ calls) ∧
        ObsFn W "KernelCheck::check_modeled_ctors"
          [rcCtors, .field (p.nP : F), .field (mem.shape.nIdx : F), .field (mem.shape.ctors.length : F),
            .field (nl : F), blockArgCtors, .field (idx : F), .field 0, .field 0]
          startCtors rCtors stopCtors csCtors ∧
        Core.RCRep cS.t cS.lim startGuards rcGuards ∧
        Bytes.RepAddressRef addrTy startGuards b₀ blockArgGuards ∧
        Decl.TmExact cS.κ 0 (fun _ => default) startGuards 0 cvTa.type indTy ∧
        KernelLevels.RepKLevel startGuards ind_lvl lvl0 ∧
        (∃ tfvs trest, openPisAtFvars p.nP cvTa.type 0 = some (tfvs, trest)) ∧
        (∀ cl ∈ csGuards, cl ∈ calls) ∧
        ObsFn W "KernelModeled::check_modeled_ctor_guards"
          [rcGuards, blockArgGuards, .field (idx : F), .field (mem.shape.ctors.length : F), .field 0,
            membersArg, nlArg, .field (p.nP : F), indTy, lvl0, isUnsafe]
          startGuards rGuards stopGuards csGuards) :
    ∃ (ctorsAs : List (List (ConstantVal .anon × Nat))) (sortsss : List (List (List Level))),
      BlockCtorsRunJ rulesJ cS.env cS.env p.toBlockShape (p.members.zip cvTas)
        ctorsAs sortsss ∧
      CtorCanonAlignedAt cS.E (ixAddr b₀) data ctorsAs := by
  classical
  have hperMem : ∀ idx (hidx : idx < p.members.length),
      ∃ (ms : MemberShape .anon) (cvTa : ConstantVal .anon)
        (ctorsA : List (ConstantVal .anon × Nat)) (sortss : List (List Level)),
        p.members[idx]? = some ms ∧
        cvTas[idx]? = some cvTa ∧
        ctorsA.length = ms.ctors.length ∧
        sortss.length = ms.ctors.length ∧
        (∀ src ms', Ix.Cert.recordAt cS.E (ixAddr b₀) = some src → src.info = .muts ms' →
          ∀ ind, ms'[idx]? = some (.indc ind) →
          ∀ j (hj : j < ms.ctors.length) (hjA : j < ctorsA.length) (ct : Ixon.Constructor),
            ind.ctors[j]? = some ct →
            canonBinderAnn src ct.lvls.toNat
              (((Ingress.mutsRootOffset ms'.toList idx : Nat) : F) + 1 + (j : F))
              ct.typ (ms.ctors[j]'hj).1.type =
              some (ctorsA[j]'hjA).1.type) ∧
        ∀ j < ms.ctors.length,
          ∃ c cvCa sorts,
            ms.ctors[j]? = some c ∧
            ctorsA[j]? = some (cvCa, c.2) ∧
            sortss[j]? = some sorts ∧
            CtorSpecJ cS.env cS.env ms.cvT.name p.lps p.nP ms.nIdx
              p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts := by
    intro idx hidx
    obtain ⟨mem, cvTa, rcCtors, blockArgCtors, rCtors, startCtors, stopCtors, csCtors,
      rcGuards, blockArgGuards, membersArg, nlArg, indTy, lvl0, isUnsafe, rGuards,
      startGuards, stopGuards, csGuards,
      hmem, hcvTa, hidxLt, hkey, hnIdx, hncLt, hfresh, hbasis, hshape,
      hrcC, hbpC, hsubC, evC, hrcG, hbpG, hIndTy, hLvl0, hTaOpen, hsubG, evG⟩ :=
      hmembers idx hidx
    obtain ⟨ctorsA, sortss, hlenA, hlenS, hcanonM, hspecs, _⟩ :=
      declCtorsRunJ_of_readsBlock_and_guards (cS := cS) ht hstore hread helim hmatch
        hidxLt hmem hkey hnP hnl hnl_lt hnP_lt hnIdx hncLt hlveq hisProp
        hfresh hbasis hshape hrcC hbpC hsubC evC hrcG hbpG hIndTy hLvl0 hTaOpen
        hsubG evG hef hlf hgood hall
    have hmsAt : p.members[idx]? = some mem.shape := by
      rw [hpMembers, List.getElem?_map, hmem]; rfl
    refine ⟨mem.shape, cvTa, ctorsA, sortss, hmsAt, hcvTa, hlenA, hlenS, hcanonM, ?_⟩
    rw [hpLps]
    exact hspecs
  let ctorsAs : List (List (ConstantVal .anon × Nat)) :=
    (List.finRange p.members.length).map fun i =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hperMem i.1 i.2)))
  let sortsss : List (List (List Level)) :=
    (List.finRange p.members.length).map fun i =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hperMem i.1 i.2))))
  refine ⟨ctorsAs, sortsss, blockCtorsRunJ_rulesJ hlenT (by simp [ctorsAs]) (by simp [sortsss]) ?_, ?_⟩
  · intro idx hidx
    have hp := hperMem idx hidx
    let ms := Classical.choose hp
    let cvTa := Classical.choose (Classical.choose_spec hp)
    let ctorsA := Classical.choose (Classical.choose_spec (Classical.choose_spec hp))
    let sortss := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp)))
    obtain ⟨hms, hcvTa, hlenA, hlenS, _, hspecs⟩ :=
      show p.members[idx]? = some ms ∧
        cvTas[idx]? = some cvTa ∧
        ctorsA.length = ms.ctors.length ∧
        sortss.length = ms.ctors.length ∧
        (∀ src ms', Ix.Cert.recordAt cS.E (ixAddr b₀) = some src → src.info = .muts ms' →
          ∀ ind, ms'[idx]? = some (.indc ind) →
          ∀ j (hj : j < ms.ctors.length) (hjA : j < ctorsA.length) (ct : Ixon.Constructor),
            ind.ctors[j]? = some ct →
            canonBinderAnn src ct.lvls.toNat
              (((Ingress.mutsRootOffset ms'.toList idx : Nat) : F) + 1 + (j : F))
              ct.typ (ms.ctors[j]'hj).1.type =
              some (ctorsA[j]'hjA).1.type) ∧
        ∀ j < ms.ctors.length,
          ∃ c cvCa sorts,
            ms.ctors[j]? = some c ∧
            ctorsA[j]? = some (cvCa, c.2) ∧
            sortss[j]? = some sorts ∧
            CtorSpecJ cS.env cS.env ms.cvT.name p.lps p.nP ms.nIdx
              p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts from
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp)))
    have hcAsAt : ctorsAs[idx]? = some ctorsA := by
      rw [List.getElem?_eq_getElem (by simp [ctorsAs]; exact hidx)]
      simp only [ctorsAs, List.getElem_map, List.getElem_finRange]
      rfl
    have hsSsAt : sortsss[idx]? = some sortss := by
      rw [List.getElem?_eq_getElem (by simp [sortsss]; exact hidx)]
      simp only [sortsss, List.getElem_map, List.getElem_finRange]
      rfl
    exact ⟨ms, cvTa, ctorsA, sortss, hms, hcvTa, hcAsAt, hsSsAt, hlenA, hlenS, hspecs⟩
  · intro src ms' hrec' hshape' idx hiD hiC ind hmsIdx j hj hjC ct hctJ
    have hidx : idx < p.members.length := by rw [hpMembers, List.length_map]; exact hiD
    have hp := hperMem idx hidx
    let ms := Classical.choose hp
    let cvTa := Classical.choose (Classical.choose_spec hp)
    let ctorsA := Classical.choose (Classical.choose_spec (Classical.choose_spec hp))
    let sortss := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp)))
    obtain ⟨hms, _, _, _, hcanonM, _⟩ :=
      show p.members[idx]? = some ms ∧
        cvTas[idx]? = some cvTa ∧
        ctorsA.length = ms.ctors.length ∧
        sortss.length = ms.ctors.length ∧
        (∀ src ms', Ix.Cert.recordAt cS.E (ixAddr b₀) = some src → src.info = .muts ms' →
          ∀ ind, ms'[idx]? = some (.indc ind) →
          ∀ j (hj : j < ms.ctors.length) (hjA : j < ctorsA.length) (ct : Ixon.Constructor),
            ind.ctors[j]? = some ct →
            canonBinderAnn src ct.lvls.toNat
              (((Ingress.mutsRootOffset ms'.toList idx : Nat) : F) + 1 + (j : F))
              ct.typ (ms.ctors[j]'hj).1.type =
              some (ctorsA[j]'hjA).1.type) ∧
        ∀ j < ms.ctors.length,
          ∃ c cvCa sorts,
            ms.ctors[j]? = some c ∧
            ctorsA[j]? = some (cvCa, c.2) ∧
            sortss[j]? = some sorts ∧
            CtorSpecJ cS.env cS.env ms.cvT.name p.lps p.nP ms.nIdx
              p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts from
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp)))
    have hmsEq : ms = (data[idx]'hiD).shape := by
      have h1 : p.members[idx]? = some (data[idx]'hiD).shape := by
        rw [hpMembers, List.getElem?_map, List.getElem?_eq_getElem hiD]; rfl
      exact Option.some.inj (hms.symm.trans h1)
    have hcsEq : ctorsAs[idx]'hiC = ctorsA := by
      simp only [ctorsAs, List.getElem_map, List.getElem_finRange]
      rfl
    have hjM : j < ms.ctors.length := hmsEq ▸ hj
    have hjA : j < ctorsA.length := hcsEq ▸ hjC
    have h1 := hcanonM src ms' hrec' hshape' ind hmsIdx j hjM hjA ct hctJ
    simpa only [hmsEq, hcsEq] using h1

#guard_kernel_axioms IxVM_A.Ordinary.ctors_levels_sound
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.level_eval_ne_zero_of_isNeverZero
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.noPropLarge_of_isNeverZero
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.noPropLarge_of_declaredElimination
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.noPropLarge_of_declaredElimination_isNeverZero
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_field_sorts_of_declaredElim
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.modeledMemberCtorLoads_of_readsBlock
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.noTopLetSpine_of_rawTmExact_ctorSpine
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.sharedStructDomsJ_of_check_param_agreement
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.structDomsJ_zero
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.structDomsJ_of_structDomsShared_one
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.structDomsJ_of_structDomsShared_le_one
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.structDomsJ_of_structDomsShared_samePrefix
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.modeled_ctor_guard_runs
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.sumCtorRunJ_of_extracted_and_guard
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.sumCtorsRunJ_of_readsBlock_and_guards
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkDeclCtors_of_readsBlock_and_guards
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkDeclCtors_of_readsBlock_and_guards_le_one
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockCtors_of_readsBlock_and_guards
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockCtors_of_readsBlock_and_guards_le_one
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.declCtorsRunJ_of_readsBlock_and_guards
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockCtorsRunJ_of_readsBlock_and_guards
  [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
