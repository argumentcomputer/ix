module

public import IxCK.Kernel.Verify.Inductives.PosDerivFun
public import IxCK.Kernel.Verify.Inductives.PosNodes
public import IxCK.Kernel.Verify.Inductives.NestScope
import IxCK.Kernel.Verify.Inductives.NestContInv
public import IxCK.Kernel.Verify.Inductives.PositivityInv
public import IxCK.Kernel.Verify.Inductives.HoleImg
import IxCK.Kernel.Verify.Cached.Erase
import IxCK.Kernel.Verify.InstLevels
import IxCK.Kernel.Verify.Inductives.DirectInv
import IxCK.Kernel.Verify.Denote.IndFrame

public section

/-!
# The positivity run, inverted ONCE into the derivation

`nestPos_deriv`: a successful run of the positivity function (any fuel,
any `ops` whose whnf keeps terms well scoped) yields the derivation
`PosD` of its input, and a successful seed pass (`nestSeeds`) the
derivation of every seed's frame.  This file is the only place that reads the
run: its cache and its fuel stay here.

The derivation is over the run's own judgements (`opsJ ops`: a relation is a
successful run of the record's function) and carries the run's table of
walked constructor normal forms as its record (`PosD … (· ∈ tbl)`): every
frame constructor the derivation walks has its normal form in the table the
run recorded.  The run's tables only grow (`TblGrows`), so a derivation built
at one state moves to every later one (`PosD.tblMono`).

The run's state carries the invariant `DerivCache`: every cached
instantiation below the frame holes has a frame derivation at the EMPTY
frame stack, recorded in the state's table — the premise of the
derivation's `contHit` rule.  The run's well-scopedness (`ProgScoped`,
`WScoped` of each walked term) is threaded alongside, because a cache hit's
frame was derived under the frames of its first walk.
-/

-- the throw-branch closers are tried at every split; some are unused
set_option linter.unusedSimpArgs false

namespace Ix.Kernel

variable {md : Mode}

open Expr
open Ix.Kernel.Semantics (Judgements runJ)

/-- **The judgements of a checker-operations record**: each relation is a
successful run of the record's function. At the pure instantiation it is the
kernel's run package (`opsJ_fueledOps`). -/
@[expose] def opsJ (ops : CheckerOps md (CheckM md)) : Judgements md where
  annot env d e e' := ops.annotate env d e = .ok e'
  infer env d e t := ops.inferType env d e = .ok t
  defeq env d a b := ops.isDefEq env d a b = .ok true
  sort env d t u := ops.ensureSort env d t = .ok u
  isZero u := Level.isEquiv u .zero = some true
  thmValue value _ := value
  whnf env d e w := ops.whnf env d e = .ok w

theorem opsJ_fueledOps (mode : CheckMode) (F : Nat) :
    opsJ (fueledOps (md := md) mode F) = runJ mode F := rfl

/-- The run's `whnf` is a function. -/
theorem whnfFun_opsJ (ops : CheckerOps md (CheckM md)) : WhnfFun (opsJ ops) := by
  intro env d e w w' h h'
  change ops.whnf env d e = .ok w at h
  change ops.whnf env d e = .ok w' at h'
  rw [h] at h'
  exact Except.ok.inj h'

/-- A derivation recorded in a table is recorded in every larger one. -/
theorem PosD.tblMono {J : Judgements md} {env : Env md} {ctx : NestCtx md}
    {tbl tbl' : List (NestCtorNf md)} (hs : ∀ e ∈ tbl, e ∈ tbl') {j : PosJ md}
    {ts : List (PosTree md)} (h : PosD J env ctx (· ∈ tbl) j ts) :
    PosD J env ctx (· ∈ tbl') j ts :=
  PosD.map id id id hs h

variable {ops : CheckerOps md (CheckM md)} {env : (Env md)} {ctx : (NestCtx md)}

/-! ## The run's invariant -/

/-- **A cached instantiation, derived and recorded**: its frame, at the
EMPTY frame stack, with the key's container in the frame's group, the
derivation's record the table `tbl`. -/
@[expose] def KeyDR (ops : CheckerOps md (CheckM md)) (env : Env md) (ctx : NestCtx md)
    (tbl : List (NestCtorNf md)) (key : NestKey md) : Prop :=
  ∃ grp ts, PosD (opsJ ops) env ctx (· ∈ tbl) (.frame [] key.lvls key.ds grp) ts ∧
    key.cname ∈ grp.map (·.1)

theorem KeyDR.mono {tbl tbl' : List (NestCtorNf md)} (hs : ∀ e ∈ tbl, e ∈ tbl')
    {key : NestKey md} (h : KeyDR ops env ctx tbl key) : KeyDR ops env ctx tbl' key := by
  obtain ⟨grp, ts, hd, hm⟩ := h
  exact ⟨grp, ts, hd.tblMono hs, hm⟩

/-- **The run's state invariant**: every cached instantiation whose
parameters lie below the frame holes is derived. -/
@[expose] def DerivCache (ops : CheckerOps md (CheckM md)) (env : (Env md)) (ctx : (NestCtx md))
    (st : (NestState md)) : Prop :=
  ∀ ki ∈ st.keys.toList, (∀ x ∈ ki.ds, x.fvarB ≤ ctx.hiAt 0) →
    KeyDR ops env ctx st.ctorNfs.toList ki

theorem derivCache_empty : DerivCache ops env ctx {} :=
  fun _ h => by simp at h

/-- The invariant survives a state that only records more constructors. -/
theorem DerivCache.grow {st st' : (NestState md)} (h : DerivCache ops env ctx st)
    (hk : st'.keys = st.keys)
    (hc : ∀ e ∈ st.ctorNfs.toList, e ∈ st'.ctorNfs.toList) : DerivCache ops env ctx st' :=
  fun ki hki hfv => (h ki (hk ▸ hki) hfv).mono hc

/-- The run from `st` to `st'` recorded constructors only on top. -/
@[expose] def TblGrows (st st' : NestState md) : Prop :=
  ∃ newC : List (NestCtorNf md), st'.ctorNfs.toList = st.ctorNfs.toList ++ newC

theorem TblGrows.refl_of {st st' : NestState md} (hc : st'.ctorNfs = st.ctorNfs) :
    TblGrows st st' :=
  ⟨[], by simp [hc]⟩

theorem TblGrows.sub {st st' : NestState md} (h : TblGrows st st') :
    ∀ e ∈ st.ctorNfs.toList, e ∈ st'.ctorNfs.toList := by
  obtain ⟨l, hl⟩ := h
  intro e he; rw [hl]; exact List.mem_append_left _ he

theorem TblGrows.trans {st st₁ st₂ : NestState md} (h₁ : TblGrows st st₁)
    (h₂ : TblGrows st₁ st₂) : TblGrows st st₂ := by
  obtain ⟨c₁, f₁⟩ := h₁
  obtain ⟨c₂, f₂⟩ := h₂
  exact ⟨c₁ ++ c₂, by rw [f₂, f₁, List.append_assoc]⟩

/-- **The inversion's claim about a walk function** (the positivity
function, or its recursive call one fuel lower). -/
@[expose] def RunDeriv (ops : CheckerOps md (CheckM md)) (env : (Env md)) (ctx : (NestCtx md))
    (rec : List (NestHole md) → Nat → Nat → (Expr md) → (NestState md) →
      CheckM md (NestFieldKind × (Expr md) × (NestState md))) :
    Prop :=
  ∀ (prog : List (NestHole md)) (dep kb : Nat) (e : (Expr md)) (st : (NestState md))
    (k : NestFieldKind) (nf : (Expr md)) (st' : (NestState md)),
    rec prog dep kb e st = .ok (k, nf, st') →
    ctx.hiAt prog.length ≤ dep → WScoped dep e → ProgScoped ctx prog →
    DerivCache ops env ctx st →
    DerivCache ops env ctx st' ∧ TblGrows st st' ∧
      ∃ ts, PosD (opsJ ops) env ctx (· ∈ st'.ctorNfs.toList) (.field prog dep kb e k nf) ts

/-! ## Scoping -/

/-- The frames grown by a frame's new entries stay well scoped. -/
theorem ProgScoped.push {prog : List (NestHole md)} (hsc : ProgScoped ctx prog) {us : List Level}
    {ds : List (Expr md)} (hds : ∀ x ∈ ds, WScoped (ctx.hiAt prog.length) x)
    (grp : List (Key md × (Expr md))) :
    ProgScoped ctx ((grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog) := by
  intro i hk h x hx
  have hle : ctx.hiAt prog.length ≤
      ctx.hiAt ((grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog).length := by
    simp only [NestCtx.hiAt, List.length_append]; omega
  rw [List.reverse_append, List.reverse_reverse] at h
  rcases Nat.lt_or_ge i prog.reverse.length with hi | hi
  · rw [List.getElem?_append_left hi] at h
    exact WScoped.mono hle (hsc i hk h x hx)
  · rw [List.getElem?_append_right hi] at h
    obtain ⟨p, -, rfl⟩ : ∃ p ∈ grp, hk = { key := ⟨p.1, us, ds⟩, base := ctx.hiAt prog.length } := by
      have := List.mem_of_getElem? h
      simp only [grpNews, List.mem_map] at this
      obtain ⟨p, hp, rfl⟩ := this
      exact ⟨p, hp, rfl⟩
    exact WScoped.mono hle (hds x hx)

theorem grpNews_mapIdx (us : List Level) (ds : List (Expr md)) (hi : Nat) (grp : List (Key md × (Expr md))) :
    (grp.mapIdx fun _ (c, _) => ({ key := ⟨c, us, ds⟩, base := hi } : (NestHole md)))
      = grpNews us ds hi grp := by
  apply List.ext_getElem (by simp [grpNews])
  intro i h₁ h₂
  simp [grpNews]

/-- A frame's hole is one of the group's variables. -/
theorem grpHoles_hole {hi : Nat} {grp : List (Key md × (Expr md))} {x : (Expr md)}
    (h : x ∈ grpHoles hi grp) :
    ∃ i, ∃ hi' : i < grp.length, x = .fvar (hi + i) grp[i].2 := by
  obtain ⟨i, hi', he⟩ := List.getElem_of_mem h
  have hi'' : i < grp.length := by simpa [grpHoles] using hi'
  refine ⟨i, hi'', ?_⟩
  rw [← he]
  simp [grpHoles, List.getElem_mapIdx]

/-- `NestInstTypeOk` preserves well-scopedness of the instantiated former. -/
theorem nestInstTypeOk_wscoped (hc : NestCtxOk ctx) {hi d : Nat} {key : (NestKey md)} {nI : Nat}
    {cty : (Expr md)} (h : NestInstTypeOk ctx hi key nI cty)
    (hds : ∀ x ∈ key.ds, WScoped d x) : WScoped d cty := by
  obtain ⟨cvC, caps, hf, -, -, hcty, -⟩ := h
  refine wscoped_instPisWith hds (WScoped.of_not_hasFvar ?_) hcty
  rw [Ix.Kernel.Expr.hasFvar_instantiateLevelParams]
  exact hc _ _ hf

/-- The container's type former at the key (its hole's type) is well
scoped where the key's parameters are. -/
theorem nestInstType_wscoped (hc : NestCtxOk ctx) {hi d : Nat} {key : (NestKey md)} {nI : Nat}
    {cty : (Expr md)} (h : nestInstType (m := CheckM md) ctx hi key = .ok (nI, cty))
    (hds : ∀ x ∈ key.ds, WScoped d x) : WScoped d cty :=
  nestInstTypeOk_wscoped hc (nestInstTypeAt_ok defaultEqLvl_sound (by rwa [← nestInstType_eq_at])) hds

/-- The pure group listing's constructors come from its containers. -/
theorem groupCtors_mem {nPc : Nat} :
    ∀ {cs : List (Key md)} {ctors : List ((ConstantVal md) × Nat)}, groupCtors ctx nPc cs = some ctors →
      ∀ x ∈ ctors, ∃ c ∈ cs, ∃ nP' L, nestContainer ctx c = some (nP', L) ∧ x ∈ L
  | [], ctors, h, x, hx => by
    simp only [groupCtors, Option.some.injEq] at h; subst h; exact nomatch hx
  | c :: cs, ctors, h, x, hx => by
    simp only [groupCtors] at h
    split at h
    · rename_i nP' L hq
      split at h
      · obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨c, List.mem_cons_self, nP', L, hq, hx⟩
        · obtain ⟨c', hc', rest'⟩ := groupCtors_mem hr x hx
          exact ⟨c', List.mem_cons_of_mem _ hc', rest'⟩
      · exact nomatch h
    · exact nomatch h

/-- **The pure group listing**: its constructors are its containers',
and every container's constructors are listed (at the frame's parameter
count, or none). -/
theorem groupCtors_spec {nPc : Nat} :
    ∀ {cs : List (Key md)} {ctors : List ((ConstantVal md) × Nat)}, groupCtors ctx nPc cs = some ctors →
      (∀ x ∈ ctors, ∃ c ∈ cs, ∃ nP' L, nestContainer ctx c = some (nP', L) ∧
          (nP' = nPc ∨ L = []) ∧ x ∈ L) ∧
        ∀ c ∈ cs, ∃ nP' L, nestContainer ctx c = some (nP', L) ∧
          (nP' = nPc ∨ L = []) ∧ ∀ x ∈ L, x ∈ ctors
  | [], ctors, h => by
    simp only [groupCtors, Option.some.injEq] at h; subst h
    exact ⟨fun _ hx => (nomatch hx), fun _ hc => (nomatch hc)⟩
  | c :: cs, ctors, h => by
    simp only [groupCtors] at h
    split at h
    · rename_i nP' L hq
      split at h
      · rename_i hok
        have hok' : nP' = nPc ∨ L = [] := by
          simp only [Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at hok; exact hok
        obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hin, hall⟩ := groupCtors_spec hr
        refine ⟨fun x hx => ?_, fun c' hc' => ?_⟩
        · rcases List.mem_append.mp hx with hx | hx
          · exact ⟨c, List.mem_cons_self, nP', L, hq, hok', hx⟩
          · obtain ⟨c', hc', rest'⟩ := hin x hx
            exact ⟨c', List.mem_cons_of_mem _ hc', rest'⟩
        · rcases List.mem_cons.mp hc' with rfl | hc'
          · exact ⟨nP', L, hq, hok', fun x hx => List.mem_append_left _ hx⟩
          · obtain ⟨nP'', L', h1, h2, h3⟩ := hall c' hc'
            exact ⟨nP'', L', h1, h2, fun x hx => List.mem_append_right _ (h3 x hx)⟩
      · exact nomatch h
    · exact nomatch h

/-! ## The telescope -/

section Tele

variable {rec : List (NestHole md) → Nat → Nat → (Expr md) → (NestState md) → CheckM md (NestFieldKind × (Expr md) × (NestState md))}

/-- **The telescope walk, derived.** -/
theorem nestFields_deriv (hrec : RunDeriv ops env ctx rec)
    {prog : List (NestHole md)} {base : Nat}
    {err : CheckError md} (hhi : ctx.hiAt prog.length ≤ base) (hsc : ProgScoped ctx prog) :
    ∀ (nF j : Nat) (cur : (Expr md)) (st : (NestState md)) (ks : List NestFieldKind)
      (nds : List ((Expr md) × BinderMeta)) (res : (Expr md)) (st' : (NestState md)),
      nestFields rec prog base err nF j cur st = .ok (ks, nds, res, st') →
      WScoped (base + j) cur → DerivCache ops env ctx st →
      DerivCache ops env ctx st' ∧ TblGrows st st' ∧
        ∃ ts, PosD (opsJ ops) env ctx (· ∈ st'.ctorNfs.toList)
          (.tele prog base nF j cur ks nds res) ts := by
  intro nF
  induction nF with
  | zero =>
    intro j cur st ks nds res st' h _ hI
    simp only [nestFields, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨hI, TblGrows.refl_of rfl, [], .teleNil⟩
  | succ nF ih =>
    intro j cur st ks nds res st' h hws hI
    unfold nestFields at h
    split at h
    · rename_i a b bm
      simp only [bind, Except.bind] at h
      split at h
      · simp at h
      rename_i r₁ hr₁
      obtain ⟨k₁, nd₁, st₁⟩ := r₁
      simp only at h
      simp only [WScoped] at hws
      obtain ⟨hI₁, hn₁, ts₁, h₁⟩ :=
        hrec prog (base + j) 0 a st k₁ nd₁ st₁ hr₁ (by omega) hws.1 hsc hI
      split at h
      · simp at h
      rename_i r₂ hr₂
      obtain ⟨ks₂, nds₂, res₂, st₂⟩ := r₂
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have hws' : WScoped (base + (j + 1)) (b.instantiate1 (.fvar (base + j) a)) := by
        rw [show base + (j + 1) = base + j + 1 by omega]
        exact WScoped.instantiate1 hws.1 0 hws.2
      obtain ⟨hI₂, hn₂, ts₂, h₂⟩ := ih (j + 1) _ st₁ ks₂ nds₂ res₂ st₂ hr₂ hws' hI₁
      exact ⟨hI₂, hn₁.trans hn₂, ts₁ ++ ts₂, .teleCons (h₁.tblMono hn₂.sub) h₂⟩
    · simp at h

end Tele

/-! ## Small facts -/

theorem posD_nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: as => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨fun h => ?_, posD_nodup_eraseDups _⟩
    rw [List.mem_eraseDups, List.mem_filter] at h
    simp at h
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have := List.length_filter_le (fun b => !b == a) as
  omega

/-- A frame's group grown by named containers (parameterized), inverted. -/
theorem nestGrowGroupAt_inv' {eqLvl : Level → Level → CheckM md Bool}
    {hi : Nat} {us : List Level} {ds : List (Expr md)} :
    ∀ (cs : List (Key md)) (grp grp' : List (Key md × (Expr md))),
      nestGrowGroupAt eqLvl ctx hi us ds cs grp = .ok grp' →
      ∃ ext, grp' = grp ++ ext ∧ ext.map (·.1) = cs ∧
        ∀ p ∈ ext, ∃ nI, nestInstTypeAt eqLvl ctx hi ⟨p.1, us, ds⟩ = .ok (nI, p.2)
  | [], grp, grp', h => by
    simp only [nestGrowGroupAt, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨[], by simp, rfl, fun _ hp => nomatch hp⟩
  | c :: cs, grp, grp', h => by
    simp only [nestGrowGroupAt, bind, Except.bind] at h
    split at h
    · simp at h
    rename_i q hq
    obtain ⟨nI, cty⟩ := q
    obtain ⟨ext, rfl, hmap, hall⟩ := nestGrowGroupAt_inv' cs _ grp' h
    refine ⟨(c, cty) :: ext, by simp, by simp [hmap], fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨nI, hq⟩
    · exact hall p hp

/-- A frame's group grown by named containers, inverted. -/
theorem nestGrowGroup_inv' {hi : Nat} {us : List Level} {ds : List (Expr md)} :
    ∀ (cs : List (Key md)) (grp grp' : List (Key md × (Expr md))),
      nestGrowGroup (m := CheckM md) ctx hi us ds cs grp = .ok grp' →
      ∃ ext, grp' = grp ++ ext ∧ ext.map (·.1) = cs ∧
        ∀ p ∈ ext, ∃ nI, nestInstType (m := CheckM md) ctx hi ⟨p.1, us, ds⟩ = .ok (nI, p.2) :=
  fun cs grp grp' h => by
    rw [nestGrowGroup_eq_at] at h
    exact nestGrowGroupAt_inv' cs grp grp' h

/-! ## The frame -/

section Frame

variable {rec : List (NestHole md) → Nat → Nat → (Expr md) → (NestState md) → CheckM md (NestFieldKind × (Expr md) × (NestState md))}

/-- **A constructor's walk, as the run output it**: the constructor
`cA`, instantiated as the frame instantiates it (`crest`), has a derived
telescope whose kinds and normal form (closed over the fields) are the
run's output `o`, U4 and the result's checks, the derivation's record
the table `tbl`, and its own normal form's entry in `tbl`. -/
@[expose] def CtorOut (ops : CheckerOps md (CheckM md)) (env : (Env md)) (ctx : (NestCtx md))
    (tbl : List (NestCtorNf md)) (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md))
    (names : List (Key md)) (holes : List (Expr md)) (cA : (ConstantVal md) × Nat)
    (o : List NestFieldKind × (Expr md)) : Prop :=
  ∃ crest nds cur ts, nestCrest names us ds holes
      (cA.1.type.instantiateLevelParams cA.1.levelParams us) = some crest ∧
    (∃ ty, ops.inferType env hi crest = .ok ty) ∧
    PosD (opsJ ops) env ctx (· ∈ tbl) (.tele prog hi cA.2 0 crest o.1 nds cur) ts ∧
    o.2 = closeTelescope nds hi cur ∧
    ((List.range cA.2).any fun i => o.1.getD i .ordinary != .ordinary &&
      structUsedLater (closeTelescope nds hi cur) 0 i) = false ∧
    nestResHead cur = true ∧
    cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP hi) = true ∧
    nestCtorNf ctx prog hi us ds cA.1 nds cur ∈ tbl

theorem CtorOut.mono {tbl tbl' : List (NestCtorNf md)} (hs : ∀ e ∈ tbl, e ∈ tbl')
    {prog : List (NestHole md)} {hi : Nat} {us : List Level} {ds : List (Expr md)}
    {names : List (Key md)} {holes : List (Expr md)} {cA : (ConstantVal md) × Nat}
    {o : List NestFieldKind × (Expr md)} (h : CtorOut ops env ctx tbl prog hi us ds names holes cA o) :
    CtorOut ops env ctx tbl' prog hi us ds names holes cA o := by
  obtain ⟨crest, nds, cur, ts, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨crest, nds, cur, ts, h1, h2, h3.tblMono hs, h4, h5, h6, h7, hs _ h8⟩

/-- **A frame's constructors, derived** — the root frame's and every
container frame's: the constructor list derived (its record the run's
final table), and every constructor's output (`CtorOut`). -/
theorem nestCtors_deriv
    {recC : (Expr md) → List (NestHole md) → Nat → Nat → (Expr md) → (NestState md) →
      CheckM md (NestFieldKind × (Expr md) × (NestState md))}
    (hrec : ∀ x, RunDeriv ops env ctx (recC x))
    {prog : List (NestHole md)} {hi : Nat}
    {us : List Level} {ds : List (Expr md)} {names : List (Key md)} {holes : List (Expr md)}
    (hhi : ctx.hiAt prog.length = hi) (hsc : ProgScoped ctx prog)
    (hds : ∀ x ∈ ds, WScoped hi x) (hholes : ∀ x ∈ holes, WScoped hi x)
    (hlen : names.length ≤ holes.length) :
    ∀ (cs : List ((ConstantVal md) × Nat)) (st : (NestState md)) (os : List (List NestFieldKind × (Expr md)))
      (st' : (NestState md)), (∀ x ∈ cs, x.1.type.hasFvar = false) →
      nestCtors ctx ops env recC prog hi us ds names holes cs st = .ok (os, st') →
      DerivCache ops env ctx st →
      DerivCache ops env ctx st' ∧ TblGrows st st' ∧
        ∃ ts, PosD (opsJ ops) env ctx (· ∈ st'.ctorNfs.toList)
          (.ctors prog hi us ds names holes cs) ts ∧
        os.length = cs.length ∧
        ∀ (j : Nat) (cA : (ConstantVal md) × Nat), cs[j]? = some cA → ∃ o, os[j]? = some o ∧
          CtorOut ops env ctx st'.ctorNfs.toList prog hi us ds names holes cA o := by
  intro cs
  induction cs with
  | nil =>
    intro st os st' _ h hI
    simp only [nestCtors, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hI, TblGrows.refl_of rfl, [], .ctorsNil, rfl, fun _ _ hj => by simp at hj⟩
  | cons x cs ih =>
    intro st os st' hcl h hI
    obtain ⟨cv, nF⟩ := x
    simp only [nestCtors, bind, Except.bind] at h
    have hnd : LevelParam.nodup cv.levelParams = true := by
      rcases hb : LevelParam.nodup cv.levelParams
      · simp [hb, throw, throwThe, MonadExceptOf.throw] at h
      · rfl
    rw [if_pos hnd] at h
    split at h
    · simp at h
    rename_i crest hcrest
    have hcrest' := unwrapOr_ok hcrest
    split at h
    · simp at h
    rename_i ty hty
    split at h
    · simp at h
    rename_i sv hsv
    split at h
    · simp at h
    rename_i r hr
    obtain ⟨ks, nds, cur, st₁⟩ := r
    have hws : WScoped (hi + 0) crest := by
      refine WScoped_nestCrest ?_ hlen
        (fun x hx => (List.mem_append.mp hx).elim (hds x) (hholes x)) hcrest'
      rw [Ix.Kernel.Expr.hasFvar_instantiateLevelParams]
      exact hcl _ List.mem_cons_self
    obtain ⟨hI₁, hn₁, ts₁, h₁⟩ :=
      nestFields_deriv (hrec crest) (by omega) hsc nF 0 crest st ks nds cur st₁ hr hws hI
    dsimp only at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    rename_i hu4
    split at h
    · rename_i hok
      split at h
      · simp at h
      rename_i r₂ hr₂
      obtain ⟨os₂, st₂⟩ := r₂
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hI₁' : DerivCache ops env ctx
          { st₁ with ctorNfs := (st₁.ctorNfs.push (nestCtorNf ctx prog hi us ds cv nds cur)) } :=
        hI₁.grow rfl fun e he => by
          show e ∈ (st₁.ctorNfs.push _).toList
          rw [Array.toList_push]; exact List.mem_append_left _ he
      obtain ⟨hI', hn₂, ts₂, h₂, hlen₂, hout₂⟩ :=
        ih _ os₂ st₂ (fun x hx => hcl x (List.mem_cons_of_mem _ hx)) hr₂ hI₁'
      have hn₁' : TblGrows st
          { st₁ with ctorNfs := (st₁.ctorNfs.push (nestCtorNf ctx prog hi us ds cv nds cur)) } :=
        hn₁.trans ⟨[nestCtorNf ctx prog hi us ds cv nds cur], Array.toList_push⟩
      have hu4' : ((List.range nF).any fun i => ks.getD i .ordinary != .ordinary &&
          structUsedLater (closeTelescope nds hi cur) 0 i) = false := by simpa using hu4
      simp only [Bool.and_eq_true] at hok
      have hsub₂ : ∀ e ∈ ({ st₁ with ctorNfs := (st₁.ctorNfs.push
          (nestCtorNf ctx prog hi us ds cv nds cur)) } : (NestState md)).ctorNfs.toList,
          e ∈ st₂.ctorNfs.toList := hn₂.sub
      have hent : nestCtorNf ctx prog hi us ds cv nds cur ∈ st₂.ctorNfs.toList :=
        hsub₂ _ (by simp)
      have h₁' : PosD (opsJ ops) env ctx (· ∈ st₂.ctorNfs.toList)
          (.tele prog hi nF 0 crest ks nds cur) ts₁ :=
        h₁.tblMono fun e he => hsub₂ _ (by simp [he])
      refine ⟨hI', hn₁'.trans hn₂, ts₁ ++ ts₂,
        .ctorsCons hnd hcrest' hty hsv h₁' hu4' hok.1 hok.2 h₂ hent, by simp [hlen₂],
        fun j cA hj => ?_⟩
      · cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          exact ⟨_, rfl, crest, nds, cur, ts₁, hcrest', ⟨ty, hty⟩, h₁', rfl, hu4', hok.1, hok.2,
            hent⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at hj ⊢
          exact hout₂ j cA hj
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- **A frame's constructor listing.** -/
theorem nestGroupCtors_deriv {nPc : Nat} :
    ∀ (cs : List (Key md)) (ctors : List ((ConstantVal md) × Nat)),
      nestGroupCtors (m := CheckM md) ctx nPc cs = .ok ctors → groupCtors ctx nPc cs = some ctors
  | [], ctors, h => by
    simp only [nestGroupCtors, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | c :: cs, ctors, h => by
    simp only [nestGroupCtors, bind, Except.bind] at h
    split at h
    · simp at h
    rename_i q hq
    have hq' := unwrapOr_ok hq
    have hres : nestCtorsResolved ctx.find? c = true := by
      cases hc' : nestCtorsResolved ctx.find? c
      · simp [hc', throw, throwThe, MonadExceptOf.throw] at h
      · rfl
    simp only [hres, ↓reduceIte] at h
    obtain ⟨nP', L⟩ := q
    dsimp only at h
    split at h
    · rename_i hok
      split at h
      · simp at h
      rename_i rest hr
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have hg := nestGroupCtors_deriv cs rest hr
      simp only [groupCtors, hq']
      rw [if_pos (by simpa using hok), hg]
      rfl
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- The frame's group-mates are distinct from each other and from the
container. -/
theorem nestFrameMates_nodup (C : Key md) : (C :: nestFrameMates ctx C).Nodup := by
  refine List.nodup_cons.mpr ⟨fun h => ?_, ((posD_nodup_eraseDups _).filter _)⟩
  simp [nestFrameMates, List.mem_filter] at h

/-- A frame's group-mate is a member of the container's recorded block. -/
theorem mem_nestFrameMates {C c : Key md} (h : c ∈ nestFrameMates ctx C) :
    c ∈ nestBlockOf ctx C ∧ c ≠ C := by
  simp only [nestFrameMates, List.mem_filter, List.mem_eraseDups, bne_iff_ne, ne_eq] at h
  exact h

/-- **A container frame, derived**: the state invariant is kept and the
frame is derived (the group's facts are the `frame` rule's). -/
theorem nestFrame_deriv (hctx : NestCtxOk ctx) (hrec : RunDeriv ops env ctx rec)
    {prog : List (NestHole md)} {hi : Nat} {us : List Level} {ds : List (Expr md)}
    (hhi : ctx.hiAt prog.length = hi) (hsc : ProgScoped ctx prog)
    (hds : ∀ x ∈ ds, WScoped hi x) {grp : List (Key md × (Expr md))} {st st' : (NestState md)}
    (hne : grp ≠ [])
    (hhd : ctx.names.contains (grp.headD default).1 = false ∧ (grp.headD default).1 ≠ quotName)
    (hhdC : ∃ L, nestContainer ctx (grp.headD default).1 = some (ds.length, L))
    (hnd : (grp.map (·.1)).Nodup)
    (hinst : ∀ p ∈ grp, ∃ nI, NestInstTypeOk ctx hi ⟨p.1, us, ds⟩ nI p.2)
    (hblk : ∀ p ∈ grp.tail, (nestBlockOf ctx (grp.headD default).1).contains p.1 = true)
    (hgrp : grp.map (·.1) = (grp.headD default).1 :: nestFrameMates ctx (grp.headD default).1)
    (h : nestFrame ctx ops env rec prog hi us ds ds.length grp st = .ok st')
    (hI : DerivCache ops env ctx st) :
    DerivCache ops env ctx st' ∧ TblGrows st st' ∧
      ∃ ts, PosD (opsJ ops) env ctx (· ∈ st'.ctorNfs.toList) (.frame prog us ds grp) ts := by
  simp only [nestFrame, bind, Except.bind] at h
  split at h
  · simp at h
  rename_i kty hkty
  split at h
  · simp at h
  rename_i ctors hgc
  have hgc' := nestGroupCtors_deriv _ ctors hgc
  split at h
  · simp at h
  rename_i v' hv'
  obtain ⟨os, st₂⟩ := v'
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hwc' : nestCtors ctx ops env (fun _ => rec)
      ((grpNews us ds hi grp).reverse ++ prog) (hi + grp.length) us ds (grp.map (·.1))
      (grpHoles hi grp) ctors st = .ok (os, st₂) := by
    rw [← grpNews_mapIdx]; exact hv'
  have hlenN : ((grpNews us ds hi grp).reverse ++ prog).length = grp.length + prog.length := by
    simp [grpNews]
  have hhi' : ctx.hiAt ((grpNews us ds hi grp).reverse ++ prog).length = hi + grp.length := by
    rw [hlenN, ← hhi]; simp only [NestCtx.hiAt]; omega
  have hsc' : ProgScoped ctx ((grpNews us ds hi grp).reverse ++ prog) := by
    subst hhi; exact hsc.push hds grp
  have hsub : ∀ x ∈ grpHoles hi grp, WScoped (hi + grp.length) x := by
    intro x hx
    obtain ⟨i, hi', rfl⟩ := grpHoles_hole hx
    obtain ⟨nI, hnI⟩ := hinst _ (List.getElem_mem hi')
    simp only [WScoped]
    exact ⟨by omega, WScoped.mono (by omega) (nestInstTypeOk_wscoped hctx hnI hds)⟩
  have hcl : ∀ x ∈ ctors, x.1.type.hasFvar = false := by
    intro x hx
    obtain ⟨c, -, nP', L, hL, hxL⟩ := groupCtors_mem hgc' x hx
    obtain ⟨n, nPc, hmem⟩ := nestContainer_mem hL x hxL
    exact hctx _ _ hmem
  obtain ⟨hI₂, hn₂, ts, hw', -⟩ := nestCtors_deriv (fun _ => hrec) hhi' hsc'
    (fun x hx => WScoped.mono (by omega) (hds x hx)) hsub (by simp [grpHoles]) ctors st os st₂
    hcl hwc' hI
  subst hhi
  exact ⟨hI₂, hn₂, ts, .frame hne hhd hhdC hnd hinst hblk hgrp hgc' ⟨kty, hkty⟩ hw'⟩

/-- **Accepting the group keeps the invariant**: every key it adds is
one of the group's. -/
theorem nestAcceptGroup_mem {us : List Level} {ds : List (Expr md)} :
    ∀ (grp : List (Key md × (Expr md))) (keys : Array (NestKey md)) (k : (NestKey md)),
      k ∈ (nestAcceptGroup us ds grp keys).toList → k ∈ keys.toList ∨ ∃ p ∈ grp, k = ⟨p.1, us, ds⟩
  | [], keys, k, h => .inl h
  | (c, ty) :: rest, keys, k, h => by
    unfold nestAcceptGroup at h
    rcases nestAcceptGroup_mem rest _ k h with h | ⟨p, hp, rfl⟩
    · split at h
      · exact .inl (by assumption)
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact .inl h
        · exact .inr ⟨(c, ty), List.mem_cons_self, rfl⟩
    · exact .inr ⟨p, List.mem_cons_of_mem _ hp, rfl⟩

/-- **A new (or re-walked) instantiation, derived**: its frame, under the
current frames, the container at the frame's head, the container's
whole recorded block its group. -/
theorem nestContNewAt_deriv {eqLvl : Level → Level → CheckM md Bool} (heq : EqLvlSound eqLvl)
    (hctx : NestCtxOk ctx) (hrec : RunDeriv ops env ctx rec)
    {prog : List (NestHole md)} (hsc : ProgScoped ctx prog) {kb : Nat} {n : Key md} {us : List Level}
    (hnm : ctx.names.contains n = false) (hquot : n ≠ quotName)
    {ds : List (Expr md)} (hds : ∀ x ∈ ds, WScoped (ctx.hiAt prog.length) x) {nPc : Nat}
    (hnPc : ds.length = nPc) (hq : ∃ L, nestContainer ctx n = some (nPc, L)) {nI : Nat}
    {cty : (Expr md)}
    (hnI : NestInstTypeOk ctx (ctx.hiAt prog.length) ⟨n, us, ds⟩ nI cty)
    {st : (NestState md)} {k : NestFieldKind} {st' : (NestState md)}
    (h : nestContNewAt eqLvl ctx ops env rec prog kb n us ds nPc cty st = .ok (k, st'))
    (hI : DerivCache ops env ctx st) :
    DerivCache ops env ctx st' ∧ TblGrows st st' ∧ k = .nested (kb != 0) ∧ ∃ nI cty grp,
      NestInstTypeOk ctx (ctx.hiAt (nestWalkStack ctx prog ds).length) ⟨n, us, ds⟩ nI cty ∧
      grp.head? = some (n, cty) ∧
      ∃ ts, PosD (opsJ ops) env ctx (· ∈ st'.ctorNfs.toList)
        (.frame (nestWalkStack ctx prog ds) us ds grp) ts := by
  subst hnPc
  have hscw : ProgScoped ctx (nestWalkStack ctx prog ds) := by
    unfold nestWalkStack; split
    · exact ProgScoped.nil
    · exact hsc
  have hdsw : ∀ x ∈ ds, WScoped (ctx.hiAt (nestWalkStack ctx prog ds).length) x := by
    unfold nestWalkStack; split
    · rename_i hfree
      intro x hx
      exact WScoped.of_fvarsBelow (hds x hx)
        (Expr.fvarB_le (by simpa using List.all_eq_true.mp hfree x hx))
    · exact hds
  have hroot : (∀ x ∈ ds, x.fvarB ≤ ctx.hiAt 0) → nestWalkStack ctx prog ds = [] := by
    intro hfree
    unfold nestWalkStack
    rw [if_pos (List.all_eq_true.mpr fun x hx => by simpa using hfree x hx)]
  have hni : NestInstTypeOk ctx (ctx.hiAt (nestWalkStack ctx prog ds).length)
      ⟨n, us, ds⟩ nI cty := by
    refine hnI.mono_hi ?_
    unfold nestWalkStack; split <;> simp [NestCtx.hiAt]
  simp only [nestContNewAt, bind, Except.bind] at h
  split at h
  · simp at h
  rename_i grp' hgrow
  obtain ⟨ext, rfl, hmap, hext⟩ := nestGrowGroupAt_inv' _ _ _ hgrow
  split at h
  · simp at h
  rename_i st₁ hfr
  have hmap' : (((n, cty) :: ext).map (·.1)) = n :: nestFrameMates ctx n := by
    simp [hmap]
  obtain ⟨hI₁, hnF, tsF, hframe⟩ := nestFrame_deriv (grp := [(n, cty)] ++ ext) hctx hrec rfl hscw hdsw
    (by simp) ⟨hnm, hquot⟩ hq (by simpa [hmap'] using nestFrameMates_nodup (ctx := ctx) n)
    (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨nI, hni⟩
      · obtain ⟨nI', hnI'⟩ := hext p hp
        exact ⟨nI', nestInstTypeAt_ok heq hnI'⟩)
    (fun p hp => by
      have hp' : p.1 ∈ nestFrameMates ctx n := by
        rw [← hmap]; exact List.mem_map_of_mem (by simpa using hp)
      simpa using (mem_nestFrameMates hp').1)
    (by simpa using hmap') hfr hI
  have hkey : ∀ p ∈ (n, cty) :: ext, (∀ x ∈ ds, x.fvarB ≤ ctx.hiAt 0) →
      KeyDR ops env ctx st₁.ctorNfs.toList ⟨p.1, us, ds⟩ :=
    fun p hp hfree => ⟨_, tsF, by rw [← hroot hfree]; exact hframe, List.mem_map_of_mem hp⟩
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨fun ki hki hfv => ?_, hnF.trans (TblGrows.refl_of rfl), rfl, nI, cty, _, hni, rfl,
    tsF, hframe⟩
  dsimp only at hki
  split at hki
  · rcases nestAcceptGroup_mem _ _ ki hki with hki | ⟨p, hp, rfl⟩
    · exact hI₁ ki hki hfv
    · exact hkey p hp hfv
  · exact hI₁ ki hki hfv

/-- A walked instantiation: at its occurrence's frames, or — below every
frame hole — at the empty stack. -/
theorem contNew_split {prog : List (NestHole md)} {n : Key md} {us : List Level} {ds : List (Expr md)}
    {st' : (NestState md)}
    (hr : ∃ nI cty grp,
      NestInstTypeOk ctx (ctx.hiAt (nestWalkStack ctx prog ds).length) ⟨n, us, ds⟩ nI cty ∧
      grp.head? = some (n, cty) ∧
      ∃ ts, PosD (opsJ ops) env ctx (· ∈ st'.ctorNfs.toList)
        (.frame (nestWalkStack ctx prog ds) us ds grp) ts) :
    (∃ nI cty grp,
      NestInstTypeOk ctx (ctx.hiAt prog.length) ⟨n, us, ds⟩ nI cty ∧
      grp.head? = some (n, cty) ∧
      ∃ ts, PosD (opsJ ops) env ctx (· ∈ st'.ctorNfs.toList) (.frame prog us ds grp) ts) ∨
    ((∀ x ∈ ds, x.fvarB ≤ ctx.hiAt 0) ∧ ∃ grp ts,
      PosD (opsJ ops) env ctx (· ∈ st'.ctorNfs.toList) (.frame [] us ds grp) ts ∧
        n ∈ grp.map (·.1)) := by
  obtain ⟨nI, cty, grp, hnI, hhead, ts, hfr⟩ := hr
  unfold nestWalkStack at hnI hfr
  split at hnI
  · rename_i hfree
    rw [if_pos hfree] at hfr
    refine Or.inr ⟨fun x hx => by simpa using List.all_eq_true.mp hfree x hx, grp, ts, hfr, ?_⟩
    cases grp with
    | nil => simp at hhead
    | cons p ps =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact List.mem_cons_self
  · rename_i hfree
    rw [if_neg hfree] at hfr
    exact Or.inl ⟨nI, cty, grp, hnI, hhead, ts, hfr⟩

/-- **The instantiation met, derived** (parameterized). -/
theorem nestContKeyAt_deriv {eqLvl : Level → Level → CheckM md Bool} (heq : EqLvlSound eqLvl)
    (hctx : NestCtxOk ctx) (hrec : RunDeriv ops env ctx rec)
    {prog : List (NestHole md)} (hsc : ProgScoped ctx prog) {kb : Nat} {n : Key md} {us : List Level}
    (hnm : ctx.names.contains n = false) (hquot : n ≠ quotName)
    {ds : List (Expr md)} (hds : ∀ x ∈ ds, WScoped (ctx.hiAt prog.length) x) {nPc : Nat}
    (hnPc : ds.length = nPc) (hq : ∃ L, nestContainer ctx n = some (nPc, L)) {nI : Nat}
    {cty : (Expr md)}
    (hnI : NestInstTypeOk ctx (ctx.hiAt prog.length) ⟨n, us, ds⟩ nI cty)
    {st : (NestState md)} {k : NestFieldKind} {st' : (NestState md)}
    (h : nestContKeyAt eqLvl ctx ops env rec prog kb n us ds nPc cty st = .ok (k, st'))
    (hI : DerivCache ops env ctx st) :
    DerivCache ops env ctx st' ∧ TblGrows st st' ∧ k = .nested (kb != 0) ∧
      ((∃ nI cty grp,
        NestInstTypeOk ctx (ctx.hiAt prog.length) ⟨n, us, ds⟩ nI cty ∧
        grp.head? = some (n, cty) ∧
        ∃ ts, PosD (opsJ ops) env ctx (· ∈ st'.ctorNfs.toList) (.frame prog us ds grp) ts) ∨
       ((∀ x ∈ ds, x.fvarB ≤ ctx.hiAt 0) ∧ ∃ grp ts,
          PosD (opsJ ops) env ctx (· ∈ st'.ctorNfs.toList) (.frame [] us ds grp) ts ∧
            n ∈ grp.map (·.1))) := by
  subst hnPc
  unfold nestContKeyAt at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · split at h
    · rename_i hhit
      simp only [Bool.and_eq_true, Array.contains_iff_mem] at hhit
      obtain ⟨hfree, hmemK⟩ := hhit
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hfree' : ∀ x ∈ ds, x.fvarB ≤ ctx.hiAt 0 := by simpa using hfree
      obtain ⟨grp, ts, hfr, hmem⟩ := hI _ (Array.mem_toList_iff.mpr hmemK) hfree'
      exact ⟨hI, TblGrows.refl_of rfl, rfl, Or.inr ⟨hfree', grp, ts, hfr, hmem⟩⟩
    · obtain ⟨hI', hn, hk, hr⟩ := nestContNewAt_deriv heq hctx hrec hsc hnm hquot hds rfl hq hnI h hI
      exact ⟨hI', hn, hk, contNew_split hr⟩

end Frame

/-! ## THE INVERSION -/

/-- **THE ONE INVERSION OF THE PARAMETERIZED POSITIVITY RUN.** -/
theorem nestPosAt_deriv {eqLvl : Level → Level → CheckM md Bool} (heq : EqLvlSound eqLvl)
    (hctx : NestCtxOk ctx) (hroot : NestRootOk ctx)
    (hwsc : ∀ dep e w, ops.whnf env dep e = .ok w → WScoped dep e → WScoped dep w) :
    ∀ fuel, RunDeriv ops env ctx (nestPosAt eqLvl ops env ctx fuel)
  | 0 => by
    intro prog dep kb e st k nf st' hrun
    simp [nestPosAt, throw, throwThe, MonadExceptOf.throw] at hrun
  | fuel + 1 => by
    have ih := nestPosAt_deriv heq hctx hroot hwsc fuel
    intro prog dep kb e st k nf st' hrun hhi hws hsc hI
    rw [nestPosAt] at hrun
    cases hw : ops.whnf env dep e with
    | error err => simp [hw, bind, Except.bind] at hrun
    | ok w =>
      simp only [hw, bind, Except.bind] at hrun
      have hwsw := hwsc dep e w hw hws
      by_cases hocc : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false
      · rw [if_pos (by simpa using hocc)] at hrun
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl, rfl⟩ := hrun
        exact ⟨hI, TblGrows.refl_of rfl, _, .const hw hocc⟩
      have hocc' : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true := by simpa using hocc
      rw [if_neg (by simpa using hocc)] at hrun
      split at hrun
      · rename_i a b bm
        by_cases ha : a.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true
        · rw [if_pos ha] at hrun
          simp [throw, throwThe, MonadExceptOf.throw] at hrun
        rw [if_neg ha] at hrun
        split at hrun
        · simp at hrun
        rename_i v hv
        obtain ⟨k₁, nb, st₁⟩ := v
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl, rfl⟩ := hrun
        simp only [WScoped] at hwsw
        obtain ⟨hI', hn, ts, hb⟩ := ih prog (dep + 1) (kb + 1) _ st k₁ nb _ hv (by omega)
          (WScoped.instantiate1 hwsw.1 0 hwsw.2) hsc hI
        exact ⟨hI', hn, ts, .pi hw hocc' (by simpa using ha) hb⟩
      · split at hrun
        · rename_i i ty hfn
          split at hrun
          · rename_i hk hhk
            obtain ⟨hlo, hhi'⟩ := nestHoleAt_some hhk
            by_cases hc : ((w.getAppArgs.all fun x =>
                  !Expr.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) x) &&
                (w.getAppArgs.length + hk.key.ds.length == nestArity ctx hk.key.cname)) = true
            · rw [if_pos hc] at hrun
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
              obtain ⟨rfl, rfl, rfl⟩ := hrun
              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
                Bool.not_eq_eq_eq_not, Bool.not_true] at hc
              obtain ⟨hfree, har⟩ := hc
              refine ⟨hI, TblGrows.refl_of rfl, [], ?_⟩
              by_cases hlt : i < ctx.hiAt 0
              · rw [if_pos hlt]
                obtain rfl := nestHoleAt_root hhk hlt
                obtain ⟨hPl, -, hAr⟩ := hroot
                dsimp only at har
                have ht : i - ctx.nP < ctx.names.length := by
                  simp only [NestCtx.hiAt] at hlt; omega
                rw [hAr _ ht, hPl] at har
                have hd := PosD.hole (J := opsJ ops) (R := (· ∈ st.ctorNfs.toList)) (kb := kb) hw hocc' hfn hlo hlt (by omega) hfree
                by_cases hkb : kb = 0
                · subst hkb; exact hd
                · have : (kb == 0) = false := by simpa using hkb
                  simp only [this, hkb, if_false, Bool.false_eq_true] at hd ⊢
                  exact hd
              · rw [if_neg hlt]
                have hge : ctx.hiAt 0 ≤ i := by omega
                exact .frameHole hw hocc' hfn hge hhi' (nestHoleAt_frame hhk hge) hfree har
            · rw [if_neg hc] at hrun
              simp [throw, throwThe, MonadExceptOf.throw] at hrun
          · simp [throw, throwThe, MonadExceptOf.throw] at hrun
        · rename_i n us hfn
          by_cases hnm : ctx.names.contains n = true
          · rw [if_pos hnm] at hrun
            simp [throw, throwThe, MonadExceptOf.throw] at hrun
          rw [if_neg hnm] at hrun
          split at hrun
          · simp at hrun
          rename_i v hv
          obtain ⟨k₁, st₁⟩ := v
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl, rfl⟩ := hrun
          obtain ⟨nPc, L, hq, hle, hidxfree, hnq, hdsok, nI, cty, hnI0, hlen, hkey⟩ :=
            nestContAt_inv hv
          have hnI := nestInstTypeAt_ok heq hnI0
          have hdsok' : ∀ x ∈ w.getAppArgs.take nPc, x.bvarB = 0 ∧ x.fvarB ≤ ctx.hiAt prog.length := by
            simpa using hdsok
          have hdsw : ∀ x ∈ w.getAppArgs.take nPc, WScoped (ctx.hiAt prog.length) x := fun x hx =>
            WScoped.of_fvarsBelow (Expr.WScoped.getAppArgs hwsw x (List.mem_of_mem_take hx))
              (Expr.fvarB_le (hdsok' x hx).2)
          have hdl : (w.getAppArgs.take nPc).length = nPc := by rw [List.length_take]; omega
          obtain ⟨hI', hn, hk, hcase⟩ := nestContKeyAt_deriv heq hctx ih hsc (by simpa using hnm) hnq
            hdsw hdl ⟨L, hq⟩ hnI hkey hI
          refine ⟨hI', hn, ?_⟩
          rw [hk]
          have hidx' : ∀ x ∈ w.getAppArgs.drop nPc,
              x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false := by simpa using hidxfree
          rcases hcase with ⟨nI', cty', grp, hnI', hhead, ts, hfr⟩ |
            ⟨hfree, grp, ts, hfr, hmem⟩
          · obtain ⟨rfl, rfl⟩ := hnI.unique hnI'
            exact ⟨_, .contNew hw hocc' hfn (by simpa using hnm) hq hlen hnq hidx' hdsok' hdsw
              hnI hhead hsc hfr⟩
          · exact ⟨_, .contHit hw hocc' hfn (by simpa using hnm) hq hlen hnq hidx'
              (fun x hx => ⟨(hdsok' x hx).1, hfree x hx⟩)
              (fun x hx => WScoped.of_fvarsBelow (hdsw x hx) (Expr.fvarB_le (hfree x hx)))
              hnI hmem hfr⟩
        · simp [throw, throwThe, MonadExceptOf.throw] at hrun

/-- **THE ONE INVERSION OF THE POSITIVITY RUN.** -/
theorem nestPos_deriv (hctx : NestCtxOk ctx) (hroot : NestRootOk ctx)
    (hwsc : ∀ dep e w, ops.whnf env dep e = .ok w → WScoped dep e → WScoped dep w) :
    ∀ fuel, RunDeriv ops env ctx (nestPos ops env ctx fuel) :=
  fun fuel prog dep kb e st k nf st' hrun => by
    rw [nestPos_eq_at] at hrun
    exact nestPosAt_deriv defaultEqLvl_sound hctx hroot hwsc fuel prog dep kb e st k nf st' hrun

/-! ## The root frame -/

/-- **The parameterized root frame, derived.** -/
theorem nestRootAt_deriv {eqLvl : Level → Level → CheckM md Bool} (heq : EqLvlSound eqLvl)
    {rootFuel : Expr md → Nat}
    (hctx : NestCtxOk ctx) (hroot : NestRootOk ctx)
    (hwsc : ∀ dep e w, ops.whnf env dep e = .ok w → WScoped dep e → WScoped dep w)
    {holes : List (Expr md)} (hh : nestHoles ctx = some holes)
    (hpar : ∀ x ∈ ctx.params, WScoped (ctx.hiAt 0) x) :
    ∀ (css : List (List ((ConstantVal md) × Nat))) (st : (NestState md))
      (outs : List (List (List NestFieldKind × (Expr md)))) (st' : (NestState md)),
      nestRootAt eqLvl rootFuel ops env ctx holes css st = .ok (outs, st') →
      (∀ cs ∈ css, ∀ x ∈ cs, x.1.type.hasFvar = false) → DerivCache ops env ctx st →
      DerivCache ops env ctx st' ∧ (∃ l, st'.ctorNfs.toList = st.ctorNfs.toList ++ l) ∧
      ∀ (c : Nat) (cs : List ((ConstantVal md) × Nat)), css[c]? = some cs → ∃ os ts,
        outs[c]? = some os ∧
        PosD (opsJ ops) env ctx (· ∈ st'.ctorNfs.toList)
          (.ctors [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params ctx.names holes cs) ts ∧
        ∀ (j : Nat) (cA : (ConstantVal md) × Nat), cs[j]? = some cA → ∃ o, os[j]? = some o ∧
          CtorOut ops env ctx st'.ctorNfs.toList [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params
            ctx.names holes cA o
  | [], st, outs, st', h, _, hI => by
    simp only [nestRootAt, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hI, ⟨[], by simp⟩, fun _ _ hc => by simp at hc⟩
  | cs₀ :: css, st, outs, st', h, hcl, hI => by
    simp only [nestRootAt, bind, Except.bind] at h
    split at h
    · simp at h
    rename_i r₁ hr₁
    obtain ⟨o, st₁⟩ := r₁
    simp only at h
    split at h
    · simp at h
    rename_i r₂ hr₂
    obtain ⟨os₂, st₂⟩ := r₂
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    subst h₁ h₂
    have hparN : ∀ x ∈ ctx.params, WScoped ctx.nP x := by
      intro x hx
      obtain ⟨i, ty, rfl, hi⟩ := hroot.2.1 x hx
      have := hpar _ hx
      simp only [WScoped] at this ⊢
      exact ⟨hi, this.2⟩
    have hsub : ∀ x ∈ holes, WScoped (ctx.hiAt 0) x := fun x hx =>
      (nestHoles_ok hctx hparN hh x hx).1
    have hlenH : ctx.names.length ≤ holes.length := by
      rw [nestHoles_length hh]; exact Nat.le_refl _
    obtain ⟨hI₁, ⟨l₁, hl₁⟩, ts₁, hd₁, -, hout₁⟩ :=
      nestCtors_deriv (fun x => nestPosAt_deriv heq hctx hroot hwsc (rootFuel x)) (prog := []) rfl
        ProgScoped.nil hpar hsub hlenH
        cs₀ st o st₁ (hcl cs₀ List.mem_cons_self) hr₁ hI
    obtain ⟨hI₂, ⟨l₂, hl₂⟩, hall₂⟩ :=
      nestRootAt_deriv heq hctx hroot hwsc hh hpar css st₁ os₂ st₂ hr₂
        (fun cs hcs => hcl cs (List.mem_cons_of_mem _ hcs)) hI₁
    have hsub₂ : ∀ e ∈ st₁.ctorNfs.toList, e ∈ st₂.ctorNfs.toList := fun e he => by
      rw [hl₂]; exact List.mem_append_left _ he
    refine ⟨hI₂, ⟨l₁ ++ l₂, by rw [hl₂, hl₁, List.append_assoc]⟩, fun c cs hc => ?_⟩
    cases c with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      exact ⟨o, ts₁, rfl, hd₁.tblMono hsub₂,
        fun j cA hj => by
          obtain ⟨o', ho', hco⟩ := hout₁ j cA hj
          exact ⟨o', ho', hco.mono hsub₂⟩⟩
    | succ c =>
      simp only [List.getElem?_cons_succ] at hc ⊢
      exact hall₂ c cs hc

/-- **The root frame, derived.** -/
theorem nestRoot_deriv (hctx : NestCtxOk ctx) (hroot : NestRootOk ctx)
    (hwsc : ∀ dep e w, ops.whnf env dep e = .ok w → WScoped dep e → WScoped dep w)
    {holes : List (Expr md)} (hh : nestHoles ctx = some holes)
    (hpar : ∀ x ∈ ctx.params, WScoped (ctx.hiAt 0) x) :
    ∀ (css : List (List ((ConstantVal md) × Nat))) (st : (NestState md))
      (outs : List (List (List NestFieldKind × (Expr md)))) (st' : (NestState md)),
      nestRoot ops env ctx holes css st = .ok (outs, st') →
      (∀ cs ∈ css, ∀ x ∈ cs, x.1.type.hasFvar = false) → DerivCache ops env ctx st →
      DerivCache ops env ctx st' ∧ (∃ l, st'.ctorNfs.toList = st.ctorNfs.toList ++ l) ∧
      ∀ (c : Nat) (cs : List ((ConstantVal md) × Nat)), css[c]? = some cs → ∃ os ts,
        outs[c]? = some os ∧
        PosD (opsJ ops) env ctx (· ∈ st'.ctorNfs.toList)
          (.ctors [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params ctx.names holes cs) ts ∧
        ∀ (j : Nat) (cA : (ConstantVal md) × Nat), cs[j]? = some cA → ∃ o, os[j]? = some o ∧
          CtorOut ops env ctx st'.ctorNfs.toList [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params
            ctx.names holes cA o :=
  fun css st outs st' h => by
    rw [nestRoot_eq_at] at h
    exact nestRootAt_deriv defaultEqLvl_sound hctx hroot hwsc hh hpar css st outs st' h

/-! ## The seeds -/

/-- **A seed's facts** (`nestSeedOf` at a class stage (b) resolved): no
member and not `Quot`, a stored container at the seed's parameter count,
its parameters' leaves the canonical variables' (`SeedLeaves`) and well
scoped at the walk's depth. -/
@[expose] def SeedOk (ctx : (NestCtx md)) (s : (NestKey md) × Nat) : Prop :=
  ctx.names.contains s.1.cname = false ∧ s.1.cname ≠ quotName ∧
    (∃ L, nestContainer ctx s.1.cname = some (s.2, L)) ∧ s.1.ds.length = s.2 ∧
    (∀ x ∈ s.1.ds, SeedLeaves ctx x ∧ WScoped (ctx.hiAt 0) x) ∧
    ∀ x ∈ s.1.ds, x.bvarB = 0 ∧ x.fvarB ≤ ctx.hiAt 0

/-- **The parameterized seeds, derived.** -/
theorem nestSeedsAt_deriv {eqLvl : Level → Level → CheckM md Bool} (heq : EqLvlSound eqLvl)
    {seedFuel : NestKey md → Nat}
    (hctx : NestCtxOk ctx) (hroot : NestRootOk ctx)
    (hwsc : ∀ dep e w, ops.whnf env dep e = .ok w → WScoped dep e → WScoped dep w) :
    ∀ (ks : List ((NestKey md) × Nat)) (st st' : (NestState md)),
      nestSeedsAt eqLvl seedFuel ops env ctx ks st = .ok st' →
      (∀ s ∈ ks, SeedOk ctx s) → DerivCache ops env ctx st →
      DerivCache ops env ctx st' ∧
        (∀ s ∈ ks, ∃ grp ts, PosD (opsJ ops) env ctx (· ∈ st'.ctorNfs.toList) (.seed s.1)
          [.node [] [] s.1 grp ts] ∧ s.1.cname ∈ grp.map (·.1)) ∧
        ∃ l, st'.ctorNfs.toList = st.ctorNfs.toList ++ l
  | [], st, st', h, _, hI => by
    simp only [nestSeedsAt, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨hI, fun _ hs => by simp at hs, [], by simp⟩
  | (key, nPc) :: ks, st, st', h, hok, hI => by
    obtain ⟨n, us, ds⟩ := key
    simp only [nestSeedsAt, bind, Except.bind] at h
    split at h
    · simp at h
    rename_i ni hni
    obtain ⟨nI, cty⟩ := ni
    split at h
    · simp at h
    rename_i r hr
    obtain ⟨k₁, st₁⟩ := r
    obtain ⟨hnm, hquot, ⟨L, hC⟩, hlen, hds, hchk'⟩ := hok (⟨n, us, ds⟩, nPc) List.mem_cons_self
    obtain ⟨hI₁, ⟨l₁, hl₁⟩, -, hcase⟩ := nestContKeyAt_deriv heq hctx
      (nestPosAt_deriv heq hctx hroot hwsc _) ProgScoped.nil
      hnm hquot (fun x hx => (hds x hx).2) hlen ⟨L, hC⟩ (nestInstTypeAt_ok heq hni) hr hI
    have hC' : nestContainer ctx n = some (ds.length, L) := by rw [hlen]; exact hC
    have hseed : ∃ grp ts, PosD (opsJ ops) env ctx (· ∈ st₁.ctorNfs.toList) (.seed ⟨n, us, ds⟩)
        [.node [] [] ⟨n, us, ds⟩ grp ts] ∧ n ∈ grp.map (·.1) := by
      rcases hcase with ⟨nI, cty, grp, -, hhead, ts, hfr⟩ | ⟨-, grp, ts, hfr, hmem⟩
      · have hmem : n ∈ grp.map (·.1) := by
          cases grp with
          | nil => simp at hhead
          | cons p ps =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            subst hhead
            exact List.mem_cons_self
        exact ⟨grp, ts, .seed hnm hquot hC' hchk' (fun x hx => (hds x hx).2)
          (fun x hx => (hds x hx).1) hmem hfr, hmem⟩
      · exact ⟨grp, ts, .seed hnm hquot hC' hchk' (fun x hx => (hds x hx).2)
          (fun x hx => (hds x hx).1) hmem hfr, hmem⟩
    obtain ⟨grp, ts, hD, hmem⟩ := hseed
    obtain ⟨hI₂, hall₂, ⟨l₂, hl₂⟩⟩ :=
      nestSeedsAt_deriv heq hctx hroot hwsc ks st₁ st' h
        (fun s hs => hok s (List.mem_cons_of_mem _ hs)) hI₁
    have hsub : ∀ e ∈ st₁.ctorNfs.toList, e ∈ st'.ctorNfs.toList := fun e he => by
      rw [hl₂]; exact List.mem_append_left _ he
    refine ⟨hI₂, fun s hs => ?_, ⟨l₁ ++ l₂, by rw [hl₂, hl₁, List.append_assoc]⟩⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨grp, ts, hD.tblMono hsub, hmem⟩
    · exact hall₂ s hs

/-- **The seeds, derived.** -/
theorem nestSeeds_deriv (hctx : NestCtxOk ctx) (hroot : NestRootOk ctx)
    (hwsc : ∀ dep e w, ops.whnf env dep e = .ok w → WScoped dep e → WScoped dep w) :
    ∀ (ks : List ((NestKey md) × Nat)) (st st' : (NestState md)), nestSeeds ops env ctx ks st = .ok st' →
      (∀ s ∈ ks, SeedOk ctx s) → DerivCache ops env ctx st →
      DerivCache ops env ctx st' ∧
        (∀ s ∈ ks, ∃ grp ts, PosD (opsJ ops) env ctx (· ∈ st'.ctorNfs.toList) (.seed s.1)
          [.node [] [] s.1 grp ts] ∧ s.1.cname ∈ grp.map (·.1)) ∧
        ∃ l, st'.ctorNfs.toList = st.ctorNfs.toList ++ l :=
  fun ks st st' h => by
    rw [nestSeeds_eq_at] at h
    exact nestSeedsAt_deriv defaultEqLvl_sound hctx hroot hwsc ks st st' h

/-- The canonical parameters opened off a former read as the root
frame's key (`NestRootOk`), at stored formers of the members' arity. -/
theorem nestRootOk_of_open {ctx : (NestCtx md)} {T rest : (Expr md)}
    (hop : openPisAtFvars ctx.nP T 0 = some (ctx.params, rest)) (hAr : NestArityOk ctx) :
    NestRootOk ctx := by
  refine ⟨Ix.Kernel.Verify.openPisAtFvars_length _ hop, fun x hx => ?_, hAr⟩
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
  obtain ⟨ty, rfl⟩ := openPisAtFvars_index _ _ _ hop i x hi
  have := (List.getElem?_eq_some_iff.mp hi).1
  rw [Ix.Kernel.Verify.openPisAtFvars_length _ hop] at this
  exact ⟨0 + i, ty, rfl, by omega⟩

/-- **The root frame's constructors recorded**, member by member: each
member's constructor list is derived at the root key, its record the table
`tbl`. -/
@[expose] def CtorsRecRoot (ops : CheckerOps md (CheckM md)) (env : (Env md)) (ctx : (NestCtx md))
    (holes : List (Expr md)) (tbl : List (NestCtorNf md))
    (css : List (List ((ConstantVal md) × Nat))) : Prop :=
  ∀ (c : Nat) (cs : List ((ConstantVal md) × Nat)), css[c]? = some cs →
    ∃ ts, PosD (opsJ ops) env ctx (· ∈ tbl)
      (.ctors [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params ctx.names holes cs) ts

theorem CtorsRecRoot.mono {holes : List (Expr md)} {tbl tbl' : List (NestCtorNf md)}
    (hs : ∀ e ∈ tbl, e ∈ tbl') {css : List (List ((ConstantVal md) × Nat))}
    (h : CtorsRecRoot ops env ctx holes tbl css) : CtorsRecRoot ops env ctx holes tbl' css :=
  fun c cs hc => by
    obtain ⟨ts, hd⟩ := h c cs hc
    exact ⟨ts, hd.tblMono hs⟩

/-- The canonical parameters are hole-free readers of themselves: read
back, they are unchanged. -/
theorem params_readback {ctx : (NestCtx md)} (hroot : NestRootOk ctx) (prog : List (NestHole md)) :
    ctx.params.map (·.replaceFVars (nestHoleImg ctx prog)) = ctx.params := by
  refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
  obtain ⟨i, ty, rfl, hi⟩ := hroot.2.1 x hx
  simp only [Expr.replaceFVars, id]
  rw [nestHoleImg_lt_nP (prog := prog) hi]
  rfl

/-- **A member constructor's entry, recorded at the root key**: at a
recorded root frame, a member constructor of
the block's own levels whose member-abstracted crest is derived
(`MemberCtorD`, its record the same table) has its normal form's entry —
at the block's own levels and parameters, read back — in the table. The
run's `whnf` is a function, so the derived telescope's normal form is the
one the root frame recorded. -/
theorem rootEntry_mem {holes : List (Expr md)} {tbl : List (NestCtorNf md)}
    {css : List (List ((ConstantVal md) × Nat))} (hroot : NestRootOk ctx)
    (hrec : CtorsRecRoot ops env ctx holes tbl css) {c : Nat} {cs : List ((ConstantVal md) × Nat)}
    (hc : css[c]? = some cs) {cA : (ConstantVal md) × Nat} (hcA : cA ∈ cs)
    (hlps : cA.1.levelParams = ctx.lps) {crest : (Expr md)}
    (hcr : nestCrest ctx.names (ctx.lps.map .param) ctx.params holes cA.1.type = some crest)
    {ks : List NestFieldKind} {tyN : (Expr md)} {ts : List (PosTree md)}
    (hd : MemberCtorD (opsJ ops) env ctx (· ∈ tbl) cA.2 crest ks tyN ts) :
    (⟨cA.1.name, ctx.lps.map .param, ctx.params, tyN.replaceFVars (nestHoleImg ctx [])⟩ :
      (NestCtorNf md)) ∈ tbl := by
  obtain ⟨nds, cur, htele, rfl, -⟩ := hd
  have hcr' : nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
      (cA.1.type.instantiateLevelParams cA.1.levelParams (ctx.lps.map .param)) = some crest := by
    rw [rootCrest_eq _ _ hlps]; exact hcr
  obtain ⟨ts₀, hctors⟩ := hrec c cs hc
  obtain ⟨ks', nds', cur', ts', htele', h⟩ := posD_ctors_entry hctors cA hcA crest hcr'
  obtain ⟨-, rfl, rfl⟩ := posD_fun (whnfFun_opsJ ops) htele' ks nds cur ts htele
  unfold nestCtorNf at h
  rwa [params_readback hroot []] at h

/-- **The parameterized positivity stage, derived.** -/
theorem checkBlockPositivityAt_deriv {eqLvl : Level → Level → CheckM md Bool} (heq : EqLvlSound eqLvl)
    {rootFuel : Expr md → Nat} {env₁ : (Env md)}
    {find? : Key md → Option (ConstantInfo md)} {p : (BlockParts md)}
    {cvTas : List (ConstantVal md)} {ctorsAs : List (List ((ConstantVal md) × Nat))}
    {kinds : List (List (List NestFieldKind))} {nfs : List (List (Expr md))} {pos : (NestState md)}
    (hwsc : ∀ dep e w, ops.whnf env₁ dep e = .ok w → WScoped dep e → WScoped dep w)
    (h : checkBlockPositivityAt eqLvl rootFuel ops env₁ find? p cvTas ctorsAs
      = .ok (kinds, nfs, pos)) :
    ∃ cvTa0 fvsP rest holes, cvTas.head? = some cvTa0 ∧
      openPisAtFvars p.nP cvTa0.type 0 = some (fvsP, rest) ∧
      nestHoles (p.nestCtx fvsP find?) = some holes ∧
      (NestCtxOk (p.nestCtx fvsP find?) →
        NestArityOk (p.nestCtx fvsP find?) →
        (∀ x ∈ fvsP, WScoped ((p.nestCtx fvsP find?).hiAt 0) x) →
        (∀ (c : Nat) (cs : List ((ConstantVal md) × Nat)), ctorsAs[c]? = some cs →
          ∀ (j : Nat) (cA : (ConstantVal md) × Nat), cs[j]? = some cA → cA.1.type.hasFvar = false) →
        (∀ (c : Nat) (cs : List ((ConstantVal md) × Nat)), ctorsAs[c]? = some cs →
          ∀ cA ∈ cs, cA.1.levelParams = p.lps) →
        (∀ (c : Nat) (cs : List ((ConstantVal md) × Nat)), ctorsAs[c]? = some cs →
          ∀ (j : Nat) (cA : (ConstantVal md) × Nat), cs[j]? = some cA → ∃ crest ks ts,
            nestCrest (p.nestCtx fvsP find?).names (p.lps.map .param) fvsP holes cA.1.type
              = some crest ∧
            MemberCtorD (opsJ ops) env₁ (p.nestCtx fvsP find?) (· ∈ pos.ctorNfs.toList) cA.2 crest
              ks ((nfs.getD c []).getD j default) ts ∧
            (kinds.getD c []).getD j [] = ks) ∧
        CtorsRecRoot ops env₁ (p.nestCtx fvsP find?) holes pos.ctorNfs.toList ctorsAs ∧
        DerivCache ops env₁ (p.nestCtx fvsP find?) pos) := by
  obtain ⟨cvTa0, fvsP, rest, holes, outs, h1, h2, h3, hU, hr, -, rfl, rfl⟩ :=
    checkBlockPositivityAt_inv h
  refine ⟨cvTa0, fvsP, rest, holes, h1, h2, h3, fun hctx hAr hpar hcl hlps => ?_⟩
  have hroot := nestRootOk_of_open (ctx := p.nestCtx fvsP find?) h2 hAr
  obtain ⟨hIM, -, hall⟩ := nestRootAt_deriv heq hctx hroot hwsc h3 hpar ctorsAs {} outs pos hr
    (fun cs hcs x hx => by
      obtain ⟨c, hc⟩ := List.getElem?_of_mem hcs
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
      exact hcl c cs hc j x hj) derivCache_empty
  have hRR : CtorsRecRoot ops env₁ (p.nestCtx fvsP find?) holes pos.ctorNfs.toList
      ctorsAs := fun c cs hc => by
    obtain ⟨os, ts, -, hd, -⟩ := hall c cs hc
    exact ⟨ts, hd⟩
  refine ⟨fun c cs hc j cA hj => ?_, hRR, hIM⟩
  obtain ⟨os, ts, hoc, -, hout⟩ := hall c cs hc
  obtain ⟨o, hoj, crest, nds, cur, ts', hcr, -, hd, ho2, hu4, hres, hidx, -⟩ := hout j cA hj
  rw [rootCrest_eq _ _ (hlps c cs hc cA (List.mem_of_getElem? hj))] at hcr
  refine ⟨crest, o.1, ts', hcr, ⟨nds, cur, hd, ?_, ?_, hres, hidx⟩, ?_⟩
  · rw [outs_getD hoc hoj default]; exact ho2
  · rw [outs_getD hoc hoj default, ho2]; exact hu4
  · exact outs_getD hoc hoj []

/-- **The install's positivity stage, derived.** -/
theorem checkBlockPositivity_deriv {env₁ : (Env md)}
    {find? : Key md → Option (ConstantInfo md)} {p : (BlockParts md)}
    {cvTas : List (ConstantVal md)} {ctorsAs : List (List ((ConstantVal md) × Nat))}
    {kinds : List (List (List NestFieldKind))} {nfs : List (List (Expr md))} {pos : (NestState md)}
    (hwsc : ∀ dep e w, ops.whnf env₁ dep e = .ok w → WScoped dep e → WScoped dep w)
    (h : checkBlockPositivity ops env₁ find? p cvTas ctorsAs = .ok (kinds, nfs, pos)) :
    ∃ cvTa0 fvsP rest holes, cvTas.head? = some cvTa0 ∧
      openPisAtFvars p.nP cvTa0.type 0 = some (fvsP, rest) ∧
      nestHoles (p.nestCtx fvsP find?) = some holes ∧
      (NestCtxOk (p.nestCtx fvsP find?) →
        NestArityOk (p.nestCtx fvsP find?) →
        (∀ x ∈ fvsP, WScoped ((p.nestCtx fvsP find?).hiAt 0) x) →
        (∀ (c : Nat) (cs : List ((ConstantVal md) × Nat)), ctorsAs[c]? = some cs →
          ∀ (j : Nat) (cA : (ConstantVal md) × Nat), cs[j]? = some cA → cA.1.type.hasFvar = false) →
        (∀ (c : Nat) (cs : List ((ConstantVal md) × Nat)), ctorsAs[c]? = some cs →
          ∀ cA ∈ cs, cA.1.levelParams = p.lps) →
        (∀ (c : Nat) (cs : List ((ConstantVal md) × Nat)), ctorsAs[c]? = some cs →
          ∀ (j : Nat) (cA : (ConstantVal md) × Nat), cs[j]? = some cA → ∃ crest ks ts,
            nestCrest (p.nestCtx fvsP find?).names (p.lps.map .param) fvsP holes cA.1.type
              = some crest ∧
            MemberCtorD (opsJ ops) env₁ (p.nestCtx fvsP find?) (· ∈ pos.ctorNfs.toList) cA.2 crest
              ks ((nfs.getD c []).getD j default) ts ∧
            (kinds.getD c []).getD j [] = ks) ∧
        CtorsRecRoot ops env₁ (p.nestCtx fvsP find?) holes pos.ctorNfs.toList ctorsAs ∧
        DerivCache ops env₁ (p.nestCtx fvsP find?) pos) :=
  checkBlockPositivityAt_deriv defaultEqLvl_sound hwsc (by rwa [← checkBlockPositivity_eq_at])

end Ix.Kernel
