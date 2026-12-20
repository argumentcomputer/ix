module

public import IxCK.Kernel.Model.Inductives.BlockRouteStoreRecK
public import IxCK.Kernel.Model.Inductives.BlockRouteStoreInv
public import IxCK.Kernel.Verify.Inductives.StoredRecsInv
public import IxCK.Kernel.Verify.Inductives.GenRecRun
public import IxCK.Kernel.Verify.Inductives.ClassGenScope
public import IxCK.Kernel.Verify.Inductives.RecCheckRun
public import IxCK.Kernel.Verify.Inductives.PositivityInv
public import IxCK.Kernel.Verify.BridgeWfImp
public import IxCK.Kernel.Verify.Denote.IndFrame
public import IxCK.Kernel.Verify.InferLemmas
public import IxCK.Kernel.Verify.Inductives.NestScope

@[expose] public section

/-!
# The uniform route's recursors, at their major premise

Every recursor the uniform inductive route (`BlockRouteJ`) stores fresh is a checked entry of
`checkStoredRecs`: its type is built by `leanRecEq` from the generated type (`LeanBuilt`), and its
rules are `tgtStoredRules` at the generated recursor's class. The generated type
(`classGenRecTy`) is a closed telescope whose major premise domain is the class's family applied
to the class's parameters and then to the index binders' bound variables
(`brm_genRecTy_major`). The family is stored as an inductive, so the build consumes no wrapper
at that domain and keeps its head constant and its bound variables (`brm_built_majorDom`).
Hence (`blockRoute_majorDom_new`) the `plainIdx` and `ctorHead` facts of `RecAt`: past the
rules' parameters the domain's arguments are the index variables, and every rule's constructor
(one of the class's, a member's or the container's) ends in that family.
-/

namespace Ix.Kernel.Model

open Ix.Kernel.Semantics
open Ix.Kernel (Env Key Expr Level LevelParam ConstantInfo ConstantVal RecRule BinderMeta
  TargetMajor ClassGen closeTelescope IndCaps BlockShape MemberShape BlockParts consBlockCtors
  consBlockInds consBlockRecsT tgtStoredRules sumRules targetCtorsOf nestContainer nestCtorEntry
  mkFEnv exceptBind_ok)

variable {md : Ix.Kernel.Mode}

/-! ## Closed telescopes, syntactically -/

/-- The domain of binder `k` of `closeTelescope nds d body`, from binder `k`'s own domain `t`:
the variables `fvar d, …, fvar (d + k - 1)` of the binders before it abstracted. -/
private def brmCloseDom (d : Nat) : Nat → Expr md → Expr md
  | 0, t => t
  | k + 1, t => (brmCloseDom (d + 1) k t).abstract1 d k

private theorem brm_stripPis_abstract1 (x : Nat) :
    ∀ (k c : Nat) {e X Y : Expr md} {bs : List (Expr md × BinderMeta)} {m : BinderMeta},
      e.stripPis k = some (bs, .forallE X Y m) →
      ∃ bs' Y', (e.abstract1 x c).stripPis k = some (bs', .forallE (X.abstract1 x (c + k)) Y' m)
  | 0, c, e, X, Y, bs, m, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨[], Y.abstract1 x (c + 1), rfl⟩
  | k + 1, c, e, X, Y, bs, m, h => by
    cases e with
    | forallE t b bm =>
      simp only [Expr.stripPis] at h
      obtain ⟨⟨bs0, r⟩, h0, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨bs', Y', h'⟩ := brm_stripPis_abstract1 x k (c + 1) h0
      refine ⟨(t.abstract1 x c, bm) :: bs', Y', ?_⟩
      simp only [Expr.abstract1, Expr.stripPis, h', Option.map_some]
      rw [show c + 1 + k = c + (k + 1) by omega]
    | _ => simp [Expr.stripPis] at h

private theorem brm_stripPis_closeTelescope (body : Expr md) :
    ∀ (nds : List (Expr md × BinderMeta)) (d k : Nat) (t : Expr md) (bm : BinderMeta),
      nds[k]? = some (t, bm) →
      ∃ bs Y, (closeTelescope nds d body).stripPis k
        = some (bs, .forallE (brmCloseDom d k t) Y bm)
  | [], _, _, _, _, h => by simp at h
  | (t0, bm0) :: nds, d, 0, t, bm, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], (closeTelescope nds (d + 1) body).abstract1 d 0, rfl⟩
  | (t0, bm0) :: nds, d, k + 1, t, bm, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨bs, Y, h1⟩ := brm_stripPis_closeTelescope body nds (d + 1) k t bm h
    obtain ⟨bs', Y', h2⟩ := brm_stripPis_abstract1 d k 0 h1
    refine ⟨(t0, bm0) :: bs', Y', ?_⟩
    rw [show closeTelescope ((t0, bm0) :: nds) d body
      = .forallE t0 ((closeTelescope nds (d + 1) body).abstract1 d 0) bm0 from rfl]
    rw [Nat.zero_add] at h2
    simp only [Expr.stripPis, h2, Option.map_some]
    rfl

private theorem brmCloseDom_app :
    ∀ (d k : Nat) (f a : Expr md),
      brmCloseDom d k (.app f a) = .app (brmCloseDom d k f) (brmCloseDom d k a)
  | _, 0, _, _ => rfl
  | d, k + 1, f, a => by
    simp only [brmCloseDom, brmCloseDom_app (d + 1) k f a, Expr.abstract1]

private theorem brmCloseDom_mkAppN (d k : Nat) :
    ∀ (args : List (Expr md)) (f : Expr md),
      brmCloseDom d k (Expr.mkAppN f args)
        = Expr.mkAppN (brmCloseDom d k f) (args.map (brmCloseDom d k))
  | [], _ => rfl
  | a :: as, f => by
    simp only [Expr.mkAppN, List.map_cons, brmCloseDom_mkAppN d k as, brmCloseDom_app]

private theorem brmCloseDom_const :
    ∀ (d k : Nat) (n : Key md) (us : List Level), brmCloseDom d k (.const n us) = .const n us
  | _, 0, _, _ => rfl
  | d, k + 1, n, us => by simp only [brmCloseDom, brmCloseDom_const (d + 1) k n us, Expr.abstract1]

private theorem brmCloseDom_fvar_lt :
    ∀ (k d i : Nat) (ty : Expr md), i < d → brmCloseDom d k (.fvar i ty) = .fvar i ty
  | 0, _, _, _, _ => rfl
  | k + 1, d, i, ty, h => by
    simp only [brmCloseDom, brmCloseDom_fvar_lt k (d + 1) i ty (by omega), Expr.abstract1]
    rw [if_neg (by omega)]

private theorem brmCloseDom_fvar :
    ∀ (k d j : Nat) (ty : Expr md), j < k → brmCloseDom d k (.fvar (d + j) ty) = .bvar (k - 1 - j)
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, d, 0, ty, _ => by
    simp only [brmCloseDom, Nat.add_zero, brmCloseDom_fvar_lt k (d + 1) d ty (by omega),
      Expr.abstract1]
    congr 1
  | k + 1, d, j + 1, ty, h => by
    rw [brmCloseDom, show d + (j + 1) = (d + 1) + j by omega,
      brmCloseDom_fvar k (d + 1) j ty (by omega)]
    simp only [Expr.abstract1, Expr.bvar.injEq]
    omega

/-! ## The generated recursor type's major premise -/

/-- **The generated type's major premise domain**, syntactically: past the prefix and the class's
index binders, the class's family at its levels applied to (closed) parameters, then to the index
binders' bound variables. -/
private theorem brm_genRecTy_major {g : ClassGen md} {c : Nat} {gty : Expr md}
    (h : Ix.Kernel.classGenRecTy g c = some gty) :
    ∃ (bs : List (Expr md × BinderMeta)) (Y : Expr md) (m : BinderMeta) (ds' : List (Expr md)),
      ds'.length = (g.cls.getD c default).ds.length ∧
      gty.stripPis (g.pre.length + (g.cls.getD c default).nIdx) = some (bs, .forallE
        (Expr.mkAppN (.const (g.cls.getD c default).ind (g.cls.getD c default).lvls)
          (ds' ++ (List.range (g.cls.getD c default).nIdx).map
            fun i => (Expr.bvar ((g.cls.getD c default).nIdx - 1 - i) : Expr md))) Y m) := by
  unfold Ix.Kernel.classGenRecTy at h
  obtain ⟨⟨ifs, maj⟩, hmaj, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  obtain ⟨ty, body, -, hop, rfl⟩ := Ix.Kernel.ClassGen.major_inv hmaj
  have hl := Ix.Kernel.Verify.openPisAtFvars_length _ hop
  have hidx := Ix.Kernel.openPisAtFvars_index _ _ _ hop
  have hk : (g.pre ++ ifs.map g.binder ++
      [(Expr.mkAppN (.const (g.cls.getD c default).ind (g.cls.getD c default).lvls)
        ((g.cls.getD c default).ds ++ ifs), g.bm)])[g.pre.length + (g.cls.getD c default).nIdx]?
      = some (Expr.mkAppN (.const (g.cls.getD c default).ind (g.cls.getD c default).lvls)
        ((g.cls.getD c default).ds ++ ifs), g.bm) := by
    rw [List.getElem?_append_right (by simp [hl])]
    simp [hl]
  obtain ⟨bs, Y, hs⟩ := brm_stripPis_closeTelescope _ _ 0 _ _ _ hk
  have hmap : ifs.map (brmCloseDom 0 (g.pre.length + (g.cls.getD c default).nIdx))
      = (List.range (g.cls.getD c default).nIdx).map
          fun i => (Expr.bvar ((g.cls.getD c default).nIdx - 1 - i) : Expr md) := by
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    simp only [List.length_map] at h1
    obtain ⟨ty', hx⟩ := hidx i _ (List.getElem?_eq_getElem h1)
    rw [hx, show g.pre.length + i = 0 + (g.pre.length + i) by omega,
      brmCloseDom_fvar _ _ _ _ (by omega)]
    congr 1
    omega
  refine ⟨bs, Y, g.bm, (g.cls.getD c default).ds.map
    (brmCloseDom 0 (g.pre.length + (g.cls.getD c default).nIdx)), by simp, ?_⟩
  rw [hs, brmCloseDom_mkAppN, brmCloseDom_const, List.map_append, hmap]

/-! ## What `leanRecEq` builds, at a major premise -/

private theorem brm_built_stripPis {find? : Key md → Option (ConstantInfo md)}
    {lps : List LevelParam} :
    ∀ (k : Nat) {g t X Y : Expr md} {bs : List (Expr md × BinderMeta)} {m : BinderMeta},
      LeanBuilt find? lps g t → g.stripPis k = some (bs, .forallE X Y m) →
      ∃ (bs' : List (Expr md × BinderMeta)) (X' Y' : Expr md) (m' : BinderMeta),
        t.stripPis k = some (bs', .forallE X' Y' m') ∧
        ∃ a, ConsumesTo find? X a ∧ LeanBuilt find? lps a X'
  | 0, g, t, X, Y, bs, m, hb, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    cases hb with
    | forallE _ hc ha _ => exact ⟨[], _, _, _, rfl, _, hc, ha⟩
  | k + 1, g, t, X, Y, bs, m, hb, h => by
    cases hb with
    | forallE _ _ _ hbody =>
      simp only [Expr.stripPis] at h
      obtain ⟨⟨bs0, r⟩, h0, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨bs', X', Y', m', h', rest⟩ := brm_built_stripPis k hbody h0
      exact ⟨_, X', Y', m', by simp only [Expr.stripPis, h', Option.map_some]; rfl, rest⟩
    | _ => simp [Expr.stripPis] at h

private theorem brm_forall₂_append {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {a : α} {b : β}, Forall₂ R l₁ l₂ → R a b →
      Forall₂ R (l₁ ++ [a]) (l₂ ++ [b])
  | _, _, _, _, .nil, h => .cons h .nil
  | _, _, _, _, .cons h₁ hr, h => .cons h₁ (brm_forall₂_append hr h)

private theorem brm_built_spine {find? : Key md → Option (ConstantInfo md)}
    {lps : List LevelParam} {e e' : Expr md} (h : LeanBuilt find? lps e e') :
    (∀ n us, e.getAppFn = .const n us → ∃ vs, e'.getAppFn = .const n vs) ∧
      Forall₂ (LeanBuilt find? lps) e.getAppArgs e'.getAppArgs := by
  induction h with
  | app hf ha ihf iha =>
    refine ⟨fun n us hn => ihf.1 n us hn, ?_⟩
    simp only [Expr.getAppArgs]
    exact brm_forall₂_append ihf.2 ha
  | const _ =>
    refine ⟨fun n us hn => ?_, .nil⟩
    simp only [Expr.getAppFn, Expr.const.injEq] at hn
    obtain ⟨rfl, -⟩ := hn
    exact ⟨_, rfl⟩
  | _ => exact ⟨fun n us hn => by simp [Expr.getAppFn] at hn, .nil⟩

private theorem brm_forall₂_drop {find? : Key md → Option (ConstantInfo md)}
    {lps : List LevelParam} {xs ys : List (Expr md)} (h : Forall₂ (LeanBuilt find? lps) xs ys) :
    ∀ n, (∀ x ∈ xs.drop n, ∃ i, x = .bvar i) → ys.drop n = xs.drop n := by
  induction h with
  | nil => intro n _; simp
  | @cons x y xs ys hxy hr ih =>
    intro n hb
    cases n with
    | zero =>
      obtain ⟨i, rfl⟩ := hb x (by simp)
      cases hxy
      simp only [List.drop_zero] at hb ⊢
      have := ih 0 (fun z hz => hb z (List.mem_cons_of_mem _ (by simpa using hz)))
      simp only [List.drop_zero] at this
      rw [this]
    | succ n =>
      simp only [List.drop_succ_cons] at hb ⊢
      exact ih n hb

private theorem brm_consumesTo_ind {find? : Key md → Option (ConstantInfo md)} {I : Key md}
    {us : List Level} {args : List (Expr md)} {cvI : ConstantVal md} {capsI : Ix.Kernel.IndCaps md}
    (hI : find? I = some (.indInfo cvI capsI)) {a : Expr md}
    (h : ConsumesTo find? (Expr.mkAppN (.const I us) args) a) :
    a = Expr.mkAppN (.const I us) args := by
  generalize ht : Expr.mkAppN (.const I us) args = t at h
  cases h with
  | refl => rfl
  | step hc _ =>
    exfalso
    rw [← ht] at hc
    unfold Ix.Kernel.Semantics.consumeWrapper at hc
    rw [Ix.Kernel.Expr.getAppFn_mkAppN, Ix.Kernel.Expr.getAppArgs_mkAppN] at hc
    cases args with
    | nil => simp [Expr.getAppFn, Expr.getAppArgs] at hc
    | cons a rest => simp [Expr.getAppFn, Expr.getAppArgs, Ix.Kernel.Semantics.wrapperArity, hI] at hc

/-- **A built type's major premise**, when the generated one's domain is an inductive applied to
parameters and then bound variables: the built domain has the same head constant and the same
trailing bound variables. -/
private theorem brm_built_majorDom {find? : Key md → Option (ConstantInfo md)}
    {lps : List LevelParam} {g t : Expr md} (hb : LeanBuilt find? lps g t) {k : Nat}
    {bs : List (Expr md × BinderMeta)} {I : Key md} {us : List Level} {ds idx : List (Expr md)}
    {Y : Expr md} {m : BinderMeta}
    (hs : g.stripPis k = some (bs, .forallE (Expr.mkAppN (.const I us) (ds ++ idx)) Y m))
    {cvI : ConstantVal md} {capsI : Ix.Kernel.IndCaps md}
    (hI : find? I = some (.indInfo cvI capsI)) (hidx : ∀ x ∈ idx, ∃ i, x = .bvar i) :
    ∃ (bs' : List (Expr md × BinderMeta)) (D B : Expr md) (m' : BinderMeta),
      t.stripPis k = some (bs', .forallE D B m') ∧ (∃ vs, D.getAppFn = .const I vs) ∧
      D.getAppArgs.drop ds.length = idx := by
  obtain ⟨bs', D, B, m', hs', a, hc, ha⟩ := brm_built_stripPis k hb hs
  obtain rfl := brm_consumesTo_ind hI hc
  obtain ⟨hfn, hargs⟩ := brm_built_spine ha
  refine ⟨bs', D, B, m', hs', hfn I us ?_, ?_⟩
  · rw [Ix.Kernel.Expr.getAppFn_mkAppN]; rfl
  · rw [Ix.Kernel.Expr.getAppArgs_mkAppN] at hargs
    have := brm_forall₂_drop hargs ds.length (by
      intro x hx
      simp only [Expr.getAppArgs, List.nil_append, List.drop_left] at hx
      exact hidx x hx)
    rw [this]
    simp [Expr.getAppArgs]

/-! ## The route -/

private theorem brm_checkBlockTables_find_keep {q : BlockShape md} :
    ∀ {l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level) × Level)}
      {X X₂ : Env md}, Ix.Kernel.checkBlockTables (m := Ix.Kernel.CheckM md) q l X = .ok X₂ →
      ∀ {k : Key md} {x : ConstantInfo md}, X.find? k = some x → X₂.find? k = some x
  | [], X, X₂, h => by
    simp only [Ix.Kernel.checkBlockTables, pure, Except.pure, Except.ok.injEq] at h
    exact fun hk => h ▸ hk
  | (ms, ctorsA, sortss, s) :: rest, X, X₂, h => by
    unfold Ix.Kernel.checkBlockTables at h
    obtain ⟨X', hX', h⟩ := exceptBind_ok h
    intro hk
    refine brm_checkBlockTables_find_keep h ?_
    split at hX'
    · split at hX'
      · obtain ⟨bodies, -, -, -, hfresh, rfl⟩ := Ix.Kernel.checkStructProjTable_inv hX'
        exact Ix.Kernel.Env.find?_cons_of_fresh hfresh hk
      · obtain rfl := Except.ok.inj hX'; exact hk
    · obtain rfl := Except.ok.inj hX'; exact hk

private theorem brm_tgtStoredRules_ctorParams {f : Key md → Option (ConstantInfo md)}
    {res : Expr md → Bool} {cv : ConstantVal md} {mI rP : Nat} {M : TargetMajor md}
    {rhss : List (Expr md)} {r : RecRule md} (hr : r ∈ tgtStoredRules f res cv mI rP M rhss) :
    r.ctorParams = M.nPc := by
  have key : ∀ r' ∈ sumRules f cv.name M.nPc mI rP cv.type M.ctors rhss,
      r'.ctorParams = M.nPc := by
    intro r' hr'
    obtain ⟨j, cA, rhs, -, -, rfl⟩ := Ix.Kernel.sumRules_getElem? hr'
    rfl
  unfold Ix.Kernel.tgtStoredRules at hr
  split at hr
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact key r' hr'
  · exact key r hr

/-- **The major premise of every recursor the uniform route stores fresh**: a plain rule's major
premise domain has, past the rule's parameters, the index binders' bound variables as its
arguments (`RecAt.plainIdx`), and every rule's constructor builds the family heading that domain
(`RecAt.ctorHead`). The stored type is built by `leanRecEq` from the generated one, whose major
premise domain is the class's family applied to its parameters and the index variables; the
family is a stored inductive, so the build consumes no wrapper there and keeps its head and its
bound variables. -/
theorem blockRoute_majorDom_new {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} (hB : BlockRouteJ J env block nP env₂) :
    ∀ n cv mI rP rules, env₂.find? n = some (.recInfo cv mI rP rules) → env.find? n = none →
      (∀ r ∈ rules, r.fire = .plain →
        ∃ bs D B m, cv.type.stripPis mI = some (bs, .forallE D B m) ∧
          D.getAppArgs.drop r.ctorParams =
            (List.range (mI - rP)).map fun i => (Expr.bvar (mI - rP - 1 - i) : Expr md)) ∧
      (∀ r ∈ rules, ∀ cvj a b, env₂.find? r.ctor = some (.ctorInfo cvj a b) →
        ∀ bs D B m, cv.type.stripPis mI = some (bs, .forallE D B m) →
          ∀ T us, D.getAppFn = .const T us → ∃ tus, (cvj.type.piResult).getAppFn = .const T tus) := by
  obtain ⟨p₀, -, hnd, hndM, ops, -, eqLvl, heqLvl, -, -, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss,
    ctx, holes, rd, Ms, kinds, nfs, pos, st, isorts, out, out', hInd, hp, hCtors, hctx, hcls, -, -,
    -, -, hRec, hSt, -, hTbl, -⟩ := hB
  subst hp
  obtain ⟨S⟩ := Ix.Kernel.checkBlockRec_run hRec
  have hcvGs := S.hcvGs
  have hrules := S.hrules
  have hpre := S.hpre
  have hMs := S.hMs
  simp only [BlockParts.complete_toBlockShape] at hCtors hctx hcls hRec hSt hTbl
  simp only [BlockParts.complete_toBlockShape] at hcvGs hrules hpre hMs
  obtain ⟨henv₁, ⟨s0, ss, hp₁⟩, hnT, hfT⟩ := blockIndsRunJ_freshAt hInd
  have hmem₁ : p₁.members = p₀.members := by rw [hp₁]; rfl
  have hlenCv : cvTas.length = p₁.members.length := by
    have := congrArg List.length hnT
    simp only [List.length_map] at this
    rw [this, hmem₁]
  obtain ⟨hnames₀, hfC₀⟩ := blockCtorsRunJ_freshAt hCtors
  have hfr : ∀ A ∈ ctorsAs, ∀ cA ∈ A, env₁.find? cA.1.name = none :=
    fun A hA cA hcA => (hfC₀ A hA cA hcA).1
  have hnames : ctorsAs.map (·.map (fun cA => (cA.1.name, cA.2)))
      = p₁.members.map (fun ms => ms.ctors.map (fun c => (c.1.name, c.2))) := by
    have hz : (p₁.members.zip cvTas).map Prod.fst = p₁.members :=
      List.map_fst_zip (Nat.le_of_eq hlenCv.symm)
    calc _ = ((p₁.members.zip cvTas).map Prod.fst).map
            (fun ms => ms.ctors.map (fun c => (c.1.name, c.2))) := by
          rw [hnames₀, List.map_map]; rfl
      _ = _ := by rw [hz]
  have hndAll : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup := by
    have hmap : ctorsAs.map (·.map (·.1.name))
        = p₁.members.map (fun ms => ms.ctors.map (·.1.name)) := by
      have := congrArg (List.map (List.map Prod.fst)) hnames
      simpa [List.map_map, Function.comp_def] using this
    have hall : p₁.allCtors = p₀.allCtors := by
      rw [hp₁]; rfl
    rw [hmap]
    have : p₁.allCtors.map (·.1.name)
        = (p₁.members.map (fun ms => ms.ctors.map (·.1.name))).flatten := by
      rw [Ix.Kernel.BlockShape.allCtors, List.map_flatten, List.map_map]
      rfl
    rw [← this, hall]
    exact hnd
  have hndT : (cvTas.map (·.name)).Nodup := by
    rw [hnT]; exact hndM
  -- the canonical parameters
  have hparl : ctx.params.length = p₁.nP := by
    obtain ⟨cvTa0, fvsP, rest, -, hop, hctxE, -⟩ := Ix.Kernel.blockNestCtx_inv hctx
    rw [hctxE]
    exact Ix.Kernel.Verify.openPisAtFvars_length _ hop
  -- the shared prefix
  have hprel : S.pre.length = p₁.nP + rd.slots.length := by
    unfold Ix.Kernel.ClassGen.prefixBinders at hpre
    obtain ⟨slotBs, hsl, hpre⟩ := Option.bind_eq_some_iff.mp hpre
    simp only [Option.pure_def, Option.some.injEq] at hpre
    rw [← hpre]
    have hsll := Ix.Kernel.option_mapM_length hsl
    simp only [List.length_range] at hsll
    simp only [List.length_append, List.length_map, hsll]
    exact congrArg (· + rd.slots.length) hparl
  -- the base's entries below the constructors are no recursors
  have hnoRec : ∀ k cv mI rP rules, (consBlockCtors p₁.nP ctorsAs env₁).find? k
      = some (.recInfo cv mI rP rules) → env.find? k = some (.recInfo cv mI rP rules) := by
    obtain ⟨AI, hAI, hAIm⟩ := consBlockInds_added p₁ isRec cvTas 0
    obtain ⟨AC, hAC, hACm⟩ := consBlockCtors_added p₁.nP ctorsAs
    have hE : consBlockCtors p₁.nP ctorsAs env₁ = ⟨(AC ++ AI) ++ env.consts⟩ := by
      rw [henv₁, hAC, hAI, List.append_assoc]
    have hQ : StoresNew env ⟨(AC ++ AI) ++ env.consts⟩
        (fun x => ∀ cv mI rP rules, x ≠ .recInfo cv mI rP rules) := by
      refine newSat_append fun c hc => ?_
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨_, -, _, -, rfl⟩ := hACm c hc; exact fun _ _ _ _ h => nomatch h
      · obtain ⟨_, -, _, rfl⟩ := hAIm c hc; exact fun _ _ _ _ h => nomatch h
    intro k cv mI rP rules hf
    rw [hE] at hf
    rcases hQ k _ hf with h0 | h0
    · exact h0
    · exact absurd rfl (h0 cv mI rP rules)
  -- every class: its parameter count, its family stored as an inductive, its constructors
  have hcls' : ∀ M₀ ∈ Ms, M₀.ds.length = M₀.nPc ∧
      (∃ cvI capsI, (consBlockCtors p₁.nP ctorsAs env₁).find? M₀.ind
        = some (.indInfo cvI capsI)) ∧
      ∀ cc ∈ M₀.ctors, (∃ a b, (consBlockCtors p₁.nP ctorsAs env₁).find? cc.1.name
          = some (.ctorInfo cc.1 a b)) ∧
        ∃ us, cc.1.type.piResult.getAppFn = .const M₀.ind us := by
    intro M₀ hM₀
    obtain ⟨mty, hmty⟩ := checkBlockClassesAt_majors hcls M₀ hM₀
    obtain ⟨⟨R⟩, -⟩ := Ix.Kernel.targetMajorOfAt_run heqLvl hmty
    cases R with
    | member I t ms ctorsA hfn ht hms hctors hpar nfs =>
      dsimp only
      have hI : ms.cvT.name = I := by
        obtain ⟨htl, hti, -⟩ := List.findIdx?_eq_some_iff_getElem.mp ht
        simp only [Ix.Kernel.BlockShape.memberNames, List.getElem_map, beq_iff_eq] at hti
        have hmsE : p₁.members[t]'(by simpa [Ix.Kernel.BlockShape.memberNames] using htl) = ms :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hms)
        rw [← hti, hmsE]
      refine ⟨by simp [hparl], ?_, fun cc hcc => ⟨⟨_, _,
        consBlockCtors_find?_mem hndAll (List.mem_of_getElem? hctors) hcc⟩, ?_⟩⟩
      · have hm : I ∈ cvTas.map (·.name) := by
          rw [hnT, ← hmem₁, ← hI]
          exact List.mem_map.mpr ⟨ms, List.mem_of_getElem? hms, rfl⟩
        obtain ⟨cvI, hcvI, hnI⟩ := List.mem_map.mp hm
        obtain ⟨caps, hcaps⟩ := front_consBlockInds_find?_mem (p₁ := p₁) (isRec := isRec) (i := 0)
          (env := env) hndT hcvI
        rw [← henv₁, hnI] at hcaps
        exact ⟨cvI, caps, consBlockCtors_find?_of_base hfr hcaps⟩
      · obtain ⟨mc, hmc, hheads⟩ := blockCtorsRunJ_head hCtors t ctorsA hctors
        obtain ⟨hmc1, -⟩ := List.getElem?_zip_eq_some.mp hmc
        rw [hms] at hmc1
        obtain rfl := Option.some.inj hmc1
        rw [← hI]
        exact hheads cc hcc
    | outside I us₀ nPc nIdx ctors sI hfn ht hnq hct hdsLen hdsSc hment hinst hsort nfs =>
      dsimp only
      unfold targetCtorsOf at hct
      obtain ⟨⟨cvI, capsI, hI⟩, hallC⟩ := nestContainer_entries hct
      simp only [mkFEnv_find?] at hI hallC
      refine ⟨hdsLen, ⟨cvI, capsI, consBlockCtors_find?_of_base hfr hI⟩, fun cc hcc => ?_⟩
      obtain ⟨n', ci, nPx, hn', he⟩ := hallC cc hcc
      obtain ⟨rfl, bs, body, us0, hs, hfn0⟩ := Ix.Kernel.Semantics.nestCtorEntry_some he
      have hname : cc.1.name = n' := Env.find?_name hn'
      subst hname
      refine ⟨⟨_, _, consBlockCtors_find?_of_base hfr hn'⟩, us0, ?_⟩
      rw [piResult_of_stripPis _ hs, piResult_of_getAppFn_const hfn0, hfn0]
  generalize hC : consBlockCtors p₁.nP ctorsAs env₁ = envC at hRec hSt hTbl hnoRec hcls'
  -- the recursors are fresh at `envC`
  have hfR := checkBlockRec_freshAt hRec
  obtain ⟨_, _, _, -, hlr, hlen', hnamesR, hall⟩ := hSt.inv
  have hfR' : ∀ o ∈ out', envC.find? o.1.name = none ∧ o.1.name.isProjFnShape = false := by
    intro o' ho'
    have hmem : o'.1.name ∈ out.map (·.1.name) := by
      rw [← hnamesR]; exact List.mem_map.mpr ⟨o', ho', rfl⟩
    obtain ⟨o, ho, hno⟩ := List.mem_map.mp hmem
    rw [← hno]
    exact hfR o ho
  have hX := EnvExt.consBlockRecsT_base (find? := envC.find?) (res := (·.constsResolve envC))
    (q := p₁) (m := 0) (out := out') (Ix.Kernel.EnvExt.refl envC) hfR'
  have hnew₂ := checkBlockTables_newSat (Q := fun x => ∃ t, x = .projInfo t)
    (fun t => ⟨t, rfl⟩) hTbl
  have hkeep : ∀ {k : Key md} {x : ConstantInfo md}, envC.find? k = some x → env₂.find? k = some x :=
    fun hk => brm_checkBlockTables_find_keep hTbl (hX.find hk)
  intro n cv mI rP rules hf hn0
  have h1 : (consBlockRecsT envC.find? (·.constsResolve envC) p₁ 0 out' envC).find? n
      = some (.recInfo cv mI rP rules) := by
    rcases hnew₂ n _ hf with h1 | ⟨t, ht⟩
    · exact h1
    · exact nomatch ht
  rcases consBlockRecsT_find?_inv h1 with h2 | ⟨j, t, hj, heq⟩
  · rw [hnoRec n cv mI rP rules h2] at hn0
    exact nomatch hn0
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.recInfo.inj heq
  simp only [Nat.zero_add]
  -- the checked entry is built from the generated one
  have hjlt : j < out.length := by
    rw [← hlen']; exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨s, x, -, hx, hacc, -, -, hmaj, -, -⟩ := hall j out[j] (List.getElem?_eq_getElem hjlt)
  rw [hj] at hx
  obtain rfl := Option.some.inj hx
  obtain ⟨-, -, -, sh, l, -, -, hleq, -⟩ := hacc
  have hbuilt := (leanRecEq_built hleq).1
  -- the generated entry
  obtain ⟨hlenG, hallG⟩ := Ix.Kernel.classRecTysOk_run hcvGs
  obtain ⟨hlenO, hallO⟩ := Ix.Kernel.classRecsRulesOk_run hrules
  have hjr : j < p₁.recs.length := by
    have : j < S.cvGs.length := by rw [hlenO] at hjlt; omega
    simpa [hlenG] using this
  obtain ⟨c, cvG, hc, hG, ⟨T⟩⟩ := hallG j p₁.recs[j] (List.getElem?_eq_getElem hjr)
  obtain ⟨rhss, ho, -⟩ := hallO j cvG c hG hc
  rw [List.getElem?_eq_getElem hjlt, Option.some.injEq] at ho
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hcvEq⟩ := Ix.Kernel.classConstOk_inv T.hcv
  have htype : cvG.type = T.gty := by
    have := congrArg ConstantVal.type hcvEq
    simpa using this
  have hrc : p₁.recs.getD j default = p₁.recs[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr, Option.getD_some]
  have hrP : p₁.rulePrefixAt j = S.pre.length := by
    rw [Ix.Kernel.BlockShape.rulePrefixAt, hrc, T.hrP, hprel]
    rfl
  have hmI : p₁.majorIdxAt j = S.pre.length + (S.Ms.getD c default).nIdx := by
    rw [Ix.Kernel.BlockShape.majorIdxAt, hrc, T.hmI, T.hrP, hprel]
    rfl
  have hM : t.2.1 = S.Ms.getD c default := by rw [hmaj, ho]; rfl
  obtain ⟨bsG, YG, mG, ds', hds', hsG⟩ := brm_genRecTy_major T.hgty
  simp only [Ix.Kernel.genRecGen] at hsG hds'
  rw [← hmI, ← htype, ← hM] at hsG
  rw [← hM] at hds'
  rw [ho] at hbuilt
  dsimp only at hbuilt
  -- the class's facts, at a major listing a constructor
  have hMfacts : t.2.1.ctors ≠ [] → t.2.1.ds.length = t.2.1.nPc ∧
      (∃ cvI capsI, envC.find? t.2.1.ind = some (.indInfo cvI capsI)) ∧
      ∀ cc ∈ t.2.1.ctors, (∃ a b, envC.find? cc.1.name = some (.ctorInfo cc.1 a b)) ∧
        ∃ us, cc.1.type.piResult.getAppFn = .const t.2.1.ind us := by
    intro hne
    rw [hM] at hne ⊢
    obtain ⟨hlenN, hallN⟩ := Ix.Kernel.classesNfs_run hMs
    cases hMc : S.Ms[c]? with
    | none =>
      rw [List.getD_eq_getElem?_getD, hMc] at hne
      exact absurd rfl hne
    | some M' =>
      have hcl : c < Ms.length := by rw [← hlenN]; exact (List.getElem?_eq_some_iff.mp hMc).1
      obtain ⟨nfs', hnfs, -⟩ := hallN c Ms[c] (List.getElem?_eq_getElem hcl)
      rw [List.getD_eq_getElem?_getD, hnfs, Option.getD_some]
      exact hcls' Ms[c] (List.getElem_mem hcl)
  have hidxB : ∀ x ∈ (List.range t.2.1.nIdx).map
      (fun i => (Expr.bvar (t.2.1.nIdx - 1 - i) : Expr md)), ∃ i, x = .bvar i := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, rfl⟩
  have hmr : p₁.majorIdxAt j - p₁.rulePrefixAt j = t.2.1.nIdx := by
    rw [hmI, hrP, hM]; omega
  refine ⟨fun r hr _ => ?_, fun r hr cvj a b hcj bs D B m hs T us hD => ?_⟩
  · obtain ⟨-, cc, hcc, -⟩ := tgtStoredRules_mem hr
    obtain ⟨hdsl, ⟨cvI, capsI, hI⟩, -⟩ := hMfacts (List.ne_nil_of_mem hcc)
    obtain ⟨bs', D', B', m', hs', -, hdrop⟩ := brm_built_majorDom hbuilt hsG hI hidxB
    refine ⟨bs', D', B', m', hs', ?_⟩
    rw [brm_tgtStoredRules_ctorParams hr, ← hdsl, ← hds', hdrop, hmr]
  · obtain ⟨-, cc, hcc, hrc⟩ := tgtStoredRules_mem hr
    obtain ⟨-, ⟨cvI, capsI, hI⟩, hctors⟩ := hMfacts (List.ne_nil_of_mem hcc)
    obtain ⟨bs', D', B', m', hs', ⟨vs, hfn⟩, -⟩ := brm_built_majorDom hbuilt hsG hI hidxB
    rw [hs'] at hs
    simp only [Option.some.injEq, Prod.mk.injEq, Expr.forallE.injEq] at hs
    obtain ⟨-, rfl, -, -⟩ := hs
    rw [hfn] at hD
    obtain ⟨rfl, -⟩ := Expr.const.inj hD
    obtain ⟨⟨a', b', hcc'⟩, us', hhead⟩ := hctors cc hcc
    have h3 := hkeep hcc'
    rw [← hrc, hcj] at h3
    obtain ⟨rfl, -, -⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj h3)
    exact ⟨us', hhead⟩

end Ix.Kernel.Model
