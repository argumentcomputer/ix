import IxVM_A_Refinement.Ordinary.PosAugWhnf
import IxVM_A_Refinement.Ordinary.ScopedLiftInstances
import IxVM_A_Refinement.Ordinary.CtorTelescope
import IxVM_A_Refinement.Core.Steps.Whnf
import IxCK.Kernel.Verify.Inductives.StructBody

/-! # Stage 3 Positivity & Classes Glue (`Stage3PosGlue`)

Closes gap **G4** from the ordinary-A audit by proving the five Stage 3 side-condition bridges:

1. **`BlockPeerMeta`** (Section 1): from `BlockIndsRunJ` + `Declared.ReadsBlock` +
   `LoadedReads.RunStore` + `blockNestCtx`, matching `caddr_is_peer` and `get_ci` on block
   members in `env₁ = consBlockInds p₁ isRec cvTas 0 cS.env`.
2. **`MemberInertEnv env₁ ctx.names`** (Section 2): from `BlockIndsRunJ` + `StoreClosed env` +
   `StoreInv env` + freshness of block members + builtin disjointness (`reservedBasisNames` /
   `NonAuxKey` / fresh-in-`env`).
3. **`structUsedLater = false` and `nestResHead = true`** (Section 3): from `CtorTelescope`
   (`check_ctor_return_type`), `UniformOccsTrace` (`check_uniform_occs`), and `FieldsPosOk`
   telescope structure.
4. **`ClassMajorOk` for both member classes and outside auxiliary classes** (Section 4): from
   `AuxClassesTrace` + `AuxCtorsTrace` + `PosAugWhnf.contKeyOk_at_seedFuel`.
5. **`PosHeadRed` extraction** (Section 5): shows that any `Red` / `KernelWhnf::whnf` derivation
   that avoids the reflection/rescue rules (`NoReflRescue`) yields a `PosHeadRed env₁` derivation,
   and extends `hwhnfRed_pres_free` / `PosHeadRed` over `quot`, `rescueK`, `rescueEta`, and
   member-free `eqProof`/`defEqClosed`.
-/

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (W KExpr KKey KLevel addrTy addrListEnum ixAddr iprjAddr ScopedCtx)
open IxVM.Refinement.Obs
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 120000

/-! ## Section 1: `BlockPeerMeta` from `BlockIndsRunJ` + `Declared.ReadsBlock` + `LoadedReads.RunStore` -/

/-- Extract `ctx.names = p₁.memberNames`, `ctx.nP = p₁.nP`, and `ctx.find? = env₁.find?` from
`blockNestCtx (m := CheckM .anon) p₁ cvTas env₁.find? = .ok (ctx, holes)`. -/
theorem blockNestCtx_fields {p₁ : BlockShape .anon} {cvTas : List (ConstantVal .anon)}
    {env₁ : Env .anon} {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    (hctx : blockNestCtx (m := CheckM .anon) p₁ cvTas env₁.find? = .ok (ctx, holes)) :
    ctx.names = p₁.memberNames ∧
    ctx.nP = p₁.nP ∧
    ctx.lps = p₁.lps ∧
    ctx.sort = p₁.resSort ∧
    ctx.find? = env₁.find? := by
  unfold blockNestCtx at hctx
  cases hhd : cvTas.head? with
  | none => simp [hhd, unwrapOr, bind, Except.bind] at hctx
  | some cv0 =>
    rw [hhd] at hctx
    simp only [unwrapOr, bind, Except.bind, pure, Except.pure] at hctx
    cases hop : openPisAtFvars p₁.nP cv0.type 0 with
    | none => simp [hop] at hctx
    | some pq =>
      rw [hop] at hctx
      simp only at hctx
      cases hh : nestHoles (p₁.nestCtx pq.1 env₁.find?) with
      | none => simp [hh] at hctx
      | some hs =>
        rw [hh] at hctx
        simp only [Except.ok.injEq, Prod.mk.injEq] at hctx
        obtain ⟨rfl, rfl⟩ := hctx
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `stripPis` of `n` binders yields a body whose `piBinders.1.length` adds `n` to the
original expression's `piBinders.1.length`. -/
theorem piBinders_length_of_stripPis :
    ∀ {n : Nat} {e body : Expr .anon} {bs : List (Expr .anon × BinderMeta)},
      e.stripPis n = some (bs, body) →
      e.piBinders.1.length = n + body.piBinders.1.length
  | 0, e, body, bs, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2, Nat.zero_add]
  | n + 1, .forallE d b bm, body, bs, h => by
    simp only [Expr.stripPis] at h
    obtain ⟨⟨rest, tail⟩, hrest, hprod⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj hprod
    have ih := piBinders_length_of_stripPis hrest
    simp only [Expr.piBinders, List.length_cons]
    omega
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    simp [Expr.stripPis] at h

/-- When `e.stripPis n = some (bs, .sort u)`, `e.piBinders.1.length = n`. -/
theorem piBinders_length_of_stripPis_sort {n : Nat} {e : Expr .anon} {u : Level}
    {bs : List (Expr .anon × BinderMeta)}
    (h : e.stripPis n = some (bs, .sort u)) :
    e.piBinders.1.length = n := by
  have hlen := piBinders_length_of_stripPis h
  simpa [Expr.piBinders] using hlen

/-- **G4.1 (`BlockPeerMeta`)**: constructs `BlockPeerMeta (liftScopedCtx cS env₁) ctx b₀`
from `BlockIndsRunJ`, `Declared.ReadsBlock`, `LoadedReads.RunStore`, and `blockNestCtx`. -/
theorem blockPeerMeta_of_blockIndsRunJ
    {cS : Core.ScopedCtx} [cS.TableKeyed]
    {calls : List (Call F)} {b₀ bRec : Bytes.Address} {ptr : SV}
    {data : List Declared.Member} {es : List Declared.Eliminator}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon} {isRec : Bool}
    {env₁ : Env .anon} {cvTas : List (ConstantVal .anon)}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    (hInd : BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁)
    (hreads : Declared.ReadsBlock calls cS.t cS.E b₀ bRec ptr data es)
    (hstore : LoadedReads.RunStore calls cS.E)
    (hnd : p₀.memberNames.Nodup)
    (hctx : blockNestCtx (m := CheckM .anon) p₁ cvTas env₁.find? = .ok (ctx, holes))
    (hdataMem : data.map Declared.Member.key = p₁.memberNames)
    (hdataRaw : ∀ j (hj : j < data.length),
      (data[j]'hj).raw.params = p₁.nP ∧
      ∀ ms, p₁.members[j]? = some ms → (data[j]'hj).raw.indices = ms.nIdx)
    (hsmall : ∀ ms ∈ p₁.members, p₁.nP + ms.nIdx < 18446744069414584321)
    (hprojRec : ∀ j < p₁.memberNames.length,
      ∃ cm : Ixon.Constant, Ix.Cert.recordAt cS.E (iprjAddr (ixAddr b₀) j) = some cm ∧
        cm.info = .iPrj ⟨j.toUInt64, ixAddr b₀⟩ ∧
        Ingress.ConstantTablesValid cm)
    (hmemLt : p₁.memberNames.length < UInt64.size)
    (hprojUnique : ∀ (a : Bytes.Address) (cm : Ixon.Constant) (m : Nat),
      m < p₁.memberNames.length →
      Ix.Cert.recordAt cS.E (ixAddr a) = some cm →
      Ingress.ConstantTablesValid cm →
      cm.info = .iPrj ⟨m.toUInt64, ixAddr b₀⟩ →
      ixAddr a = iprjAddr (ixAddr b₀) m) :
    BlockPeerMeta (liftScopedCtx cS env₁) ctx b₀ := by
  obtain ⟨hctxNames, hctxNP, _, _, hctxFind⟩ := blockNestCtx_fields hctx
  obtain ⟨henv₁, -, hnT, -⟩ := blockIndsRunJ_freshAt hInd
  obtain ⟨hlenCv, hmem₁, hnP₁, _, hform⟩ := front_blockIndsRunJ_formers hInd
  obtain ⟨source, members, first, inds, _, _, _, _, _, _, rows,
    howner, hmuts, _, horder, _, _, _, _, _, _, _, _, _, _, hdeclMem, _, _, _, hrecsEq, _⟩ := hreads
  have hndCv : (cvTas.map (·.name)).Nodup := by rw [hnT]; exact hnd
  have hlenMembers : p₁.members.length = p₀.members.length := by
    have := congrArg List.length hmem₁; simpa using this
  have hlenNames : p₁.memberNames.length = p₁.members.length := by
    simp [BlockShape.memberNames]
  have hlenData : data.length = p₁.memberNames.length := by
    have := congrArg List.length hdataMem; simpa using this
  have hlenInds : inds.length = data.length := by
    have hraw := hdeclMem.rawRows.1
    have := congrArg List.length hraw
    simpa using this.symm
  have hlenMuts : members.size = inds.length := by
    have := congrArg List.length horder
    simpa using this
  have hmemKeyAt : ∀ j (hj : j < p₁.memberNames.length),
      p₁.memberNames[j]'hj = cS.κ (iprjAddr (ixAddr b₀) j) ∧
      ∃ ind : Ixon.Inductive,
        members[j]? = some (.indc ind) ∧
        ind.params.toNat = p₁.nP ∧
        ∀ ms, p₁.members[j]? = some ms → ind.indices.toNat = ms.nIdx := by
    intro j hj
    have hjInds : j < inds.length := by omega
    obtain ⟨ind, hind⟩ : ∃ ind, inds[j]? = some ind :=
      ⟨inds[j]'hjInds, List.getElem?_eq_getElem hjInds⟩
    obtain ⟨ty, xs, hdataJ, _, _⟩ := hdeclMem.atMember hind
    simp only [Nat.zero_add] at hdataJ
    have hkeyAt : p₁.memberNames[j]? = some (data[j]'(by omega)).key := by
      have := congrArg (fun l => l[j]?) hdataMem
      rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some] at this
      exact this.symm
    have hdataEq : data[j]'(by omega) = Declared.fromRecord cS.t (ixAddr b₀) j ind ty xs := by
      rw [List.getElem?_eq_getElem (by omega)] at hdataJ
      exact Option.some.inj hdataJ
    have hkeyEq : p₁.memberNames[j]'hj = cS.κ (iprjAddr (ixAddr b₀) j) := by
      rw [List.getElem?_eq_getElem hj] at hkeyAt
      have h1 := Option.some.inj hkeyAt
      rw [h1, hdataEq, Declared.fromRecord, Core.ScopedCtx.κ_eq cS]
      rfl
    have hmutAt : members[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horder, List.getElem?_map, hind, Option.map_some]
    have hrawAt := hdataRaw j (by omega)
    rw [hdataEq, Declared.fromRecord, Ix.Kernel.Reader.indRecordOf] at hrawAt
    refine ⟨hkeyEq, ind, hmutAt, hrawAt.1, ?_⟩
    intro ms hms
    exact hrawAt.2 ms hms
  have hfindMemAt : ∀ j (hj : j < p₁.memberNames.length),
      ∃ cv caps,
        env₁.find? (p₁.memberNames[j]'hj) = some (.indInfo cv caps) ∧
        cv.type.piBinders.1.length = p₁.nP + (p₁.members[j]'(by omega)).nIdx := by
    intro j hj
    have hj0 : j < p₀.members.length := by omega
    obtain ⟨_, cvTa, s, hcvj, _, _, _, _, bs, hstrip⟩ :=
      hform j (p₀.members[j]'hj0) (List.getElem?_eq_getElem hj0)
    have hcvMem : cvTa ∈ cvTas := List.mem_of_getElem? hcvj
    obtain ⟨caps, hfind⟩ := front_consBlockInds_find?_mem (p₁ := p₁) (isRec := isRec) (i := 0)
      (env := cS.env) hndCv hcvMem
    have hnameEq : p₁.memberNames[j]'hj = cvTa.name := by
      have hmapAt := congrArg (fun l => l[j]?) hnT
      rw [List.getElem?_map, hcvj, Option.map_some] at hmapAt
      have hp1 : p₁.memberNames[j]? = some cvTa.name := by
        simpa [BlockShape.memberNames, hmem₁] using hmapAt.symm
      rw [List.getElem?_eq_getElem hj] at hp1
      exact Option.some.inj hp1
    have hnIdxEq : (p₀.members[j]'hj0).nIdx = (p₁.members[j]'(by omega)).nIdx := by
      have h1 := congrArg (fun l => l[j]?) hmem₁
      simp only [List.getElem?_eq_getElem hj0,
        List.getElem?_eq_getElem (by omega : j < p₁.members.length), Option.some.injEq] at h1
      exact congrArg MemberShape.nIdx h1.symm
    refine ⟨cvTa, caps, ?_, ?_⟩
    · rw [hnameEq, henv₁]; exact hfind
    · rw [piBinders_length_of_stripPis_sort hstrip, hnP₁, hnIdxEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `recordAtBytes`
    intro a cm hrec
    have hro := (hstore.recordOf_eq_recordAt a).trans hrec
    unfold IxVM.Consistency.recordOf at hro
    cases hget : cS.E.consts.get? a with
    | none => rw [hget] at hro; cases hro
    | some lc =>
      rw [hget] at hro
      simp only [Option.bind_some] at hro
      cases hde : Ixon.deConstantExact lc.rawBytes with
      | error _ => rw [hde] at hro; cases hro
      | ok c' =>
        rw [hde] at hro
        cases Option.some.inj hro
        exact ⟨lc, hget, hde⟩
  · -- `blockRecord`
    have hrecB : Ix.Cert.recordAt cS.E (ixAddr b₀) = some source := by
      rw [← hstore.recordOf_eq_recordAt]; exact howner
    exact ⟨source, members, hrecB, hmuts, by rw [hctxNames]; omega⟩
  · -- `memRecord`
    intro n hn
    rw [hctxNames] at hn
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hn
    obtain ⟨hkeyEq, _⟩ := hmemKeyAt j hj
    obtain ⟨cv, caps, hfind, _⟩ := hfindMemAt j hj
    obtain ⟨cm, hrec, hinfo, htv⟩ := hprojRec j hj
    have hj64 : j.toUInt64.toNat = j := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_trans hj hmemLt)
    exact ⟨iprjAddr (ixAddr b₀) j, cm, cv, caps, j.toUInt64, hkeyEq, hfind, hrec, hinfo, htv,
      by rw [hctxNames, hj64]; exact hj⟩
  · -- `blockProj`
    intro a cm m hmCtx hrec htv hinfo
    have hm : m < p₁.memberNames.length := by rw [← hctxNames]; exact hmCtx
    have haEq := hprojUnique a cm m hm hrec htv hinfo
    obtain ⟨hkeyEq, ind, hmutAt, hnpEq, hnIdxEq⟩ := hmemKeyAt m hm
    obtain ⟨cv, caps, hfind, hpiLen⟩ := hfindMemAt m hm
    have hrecB : Ix.Cert.recordAt cS.E (ixAddr b₀) = some source := by
      rw [← hstore.recordOf_eq_recordAt]; exact howner
    have hmsAt : p₁.members[m]? = some (p₁.members[m]'(by omega)) :=
      List.getElem?_eq_getElem (by omega)
    have hnameAt : ctx.names[m]'hmCtx = cS.κ (ixAddr a) := by
      have : ctx.names[m]'hmCtx = p₁.memberNames[m]'hm := by simp [hctxNames]
      rw [this, hkeyEq, haEq]
    have harity : ctx.nP + ind.indices.toNat = nestArity ctx (cS.κ (ixAddr a)) := by
      unfold nestArity
      rw [hctxFind, ← hnameAt, show ctx.names[m]'hmCtx = p₁.memberNames[m]'hm by simp [hctxNames],
        hfind]
      dsimp only
      rw [hpiLen, hctxNP, hnIdxEq _ hmsAt]
    have hlt : ctx.nP + ind.indices.toNat < 18446744069414584321 := by
      rw [hctxNP, hnIdxEq _ hmsAt]
      exact hsmall _ (List.getElem_mem (by omega))
    exact ⟨hmCtx, source, members, ind, hnameAt, hrecB, hmuts, hmutAt,
      hnpEq.trans hctxNP.symm, harity, hlt⟩

/-! ## Section 2: `MemberInertEnv env₁ ctx.names` -/

/-- If `e.constsResolve env = true` and every `m ∈ names` is fresh in `env`
(`env.find? m = none`), then `exprMentionsAny names e = false`. -/
theorem exprMentionsAny_false_of_constsResolve_fresh {env : Env .anon} {names : List (Key .anon)}
    (hfresh : ∀ m ∈ names, env.find? m = none) :
    ∀ {e : KExpr}, e.constsResolve env = true → exprMentionsAny names e = false := by
  intro e
  induction e with
  | bvar _ | fvar _ _ | sort _ | lit _ => intro _; rfl
  | const c _ =>
    intro hres
    simp only [Expr.constsResolve, Option.isSome_iff_exists] at hres
    obtain ⟨ci, hfind⟩ := hres
    cases hmem : names.contains c with
    | false => exact hmem
    | true =>
      have hnone := hfresh c (List.contains_iff_mem.mp hmem)
      rw [hfind] at hnone; cases hnone
  | app f a ihf iha =>
    intro hres
    simp only [Expr.constsResolve, Bool.and_eq_true] at hres
    simp only [exprMentionsAny, Bool.or_eq_false_iff]
    exact ⟨ihf hres.1, iha hres.2⟩
  | lam t b _ iht ihb =>
    intro hres
    simp only [Expr.constsResolve, Bool.and_eq_true] at hres
    simp only [exprMentionsAny, Bool.or_eq_false_iff]
    exact ⟨iht hres.1, ihb hres.2⟩
  | forallE t b _ iht ihb =>
    intro hres
    simp only [Expr.constsResolve, Bool.and_eq_true] at hres
    simp only [exprMentionsAny, Bool.or_eq_false_iff]
    exact ⟨iht hres.1, ihb hres.2⟩
  | letE t v b _ iht ihv ihb =>
    intro hres
    simp only [Expr.constsResolve, Bool.and_eq_true] at hres
    simp only [exprMentionsAny, Bool.or_eq_false_iff]
    exact ⟨⟨iht hres.1.1, ihv hres.1.2⟩, ihb hres.2⟩
  | proj _ _ s ihs =>
    intro hres
    simp only [Expr.constsResolve, Bool.and_eq_true] at hres
    exact ihs hres.2

/-- Any lookup in `consBlockInds p₁ isRec cvTas i env` that returns a non-`.indInfo` constant
must come from `env`. -/
theorem consBlockInds_find?_nonInd {p₁ : BlockShape .anon} {isRec : Bool} :
    ∀ (cvTas : List (ConstantVal .anon)) (i : Nat) (env : Env .anon)
      {k : Key .anon} {ci : ConstantInfo .anon},
      (consBlockInds p₁ isRec cvTas i env).find? k = some ci →
      (∀ cv caps, ci ≠ .indInfo cv caps) →
      env.find? k = some ci
  | [], _, _, _, _, hf, _ => hf
  | cv :: rest, i, env, k, ci, hf, hnotInd => by
    simp only [consBlockInds] at hf
    have hprev := consBlockInds_find?_nonInd rest (i + 1) _ hf hnotInd
    simp only [Env.find?, List.find?_cons] at hprev
    change (match cv.name == k with
      | true => some (.indInfo cv (blockCapsAt p₁ i isRec))
      | false => env.find? k) = some ci at hprev
    cases hbeq : (cv.name == k) with
    | true =>
      rw [hbeq] at hprev
      injection hprev with hci
      exact absurd hci.symm (hnotInd _ _)
    | false =>
      rw [hbeq] at hprev
      exact hprev

/-- The 26 builtin head keys in `MemberInertEnv.builtinsDisjoint` are all `.role _` keys. -/
theorem memberInert_builtins_isRole :
    ∀ k ∈ ([natZeroName, natSuccName, natPredName, natAddName,
        boolTrueName, boolFalseName, stringOfListName, listNilName, listConsName,
        charName, charOfNatName] ++ natBinOpNames : List (Key .anon)),
      ∃ r : Role, k = .role r := by
  intro k hk
  simp only [natBinOpNames, natDivModNames, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hk
  rcases hk with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals exact ⟨_, rfl⟩

/-- **G4.2 (`MemberInertEnv env₁ ctx.names`)**: builds `MemberInertEnv env₁ ctx.names` from
`BlockIndsRunJ`, `StoreClosed env`, `Ix.Kernel.Open.StoreInv env`, theorem-value WF on `env`,
`blockNestCtx`, and builtin disjointness (e.g., every member name is either a non-role `.id _`
key or not in the builtin list). -/
theorem memberInertEnv_of_blockIndsRunJ
    {env env₁ : Env .anon} {p₀ : BlockParts .anon} {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    (hInd : BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁)
    (hnd : p₀.memberNames.Nodup)
    (hctx : blockNestCtx (m := CheckM .anon) p₁ cvTas env₁.find? = .ok (ctx, holes))
    (hsClosed : StoreClosed env)
    (hsInv : Ix.Kernel.Open.StoreInv env)
    (hthmWF : ∀ c cv val, env.find? c = some (.thmInfo cv val) →
      val.hasFvar = false ∧ val.constsResolve env = true)
    (hbuiltins : ∀ k ∈ ([natZeroName, natSuccName, natPredName, natAddName,
        boolTrueName, boolFalseName, stringOfListName, listNilName, listConsName,
        charName, charOfNatName] ++ natBinOpNames : List (Key .anon)),
      p₁.memberNames.contains k = false) :
    MemberInertEnv env₁ ctx.names := by
  obtain ⟨hctxNames, -, -, -, -⟩ := blockNestCtx_fields hctx
  obtain ⟨henv₁, -, hnT, hfresh0⟩ := blockIndsRunJ_freshAt hInd
  obtain ⟨_, hmem₁, _, _, _⟩ := front_blockIndsRunJ_formers hInd
  have hndCv : (cvTas.map (·.name)).Nodup := by rw [hnT]; exact hnd
  have hmemNamesEq : p₁.memberNames = cvTas.map (·.name) := by
    rw [hnT]
    simp only [BlockShape.memberNames, hmem₁]
  have hfreshP1 : ∀ m ∈ p₁.memberNames, env.find? m = none := by
    intro m hm
    rw [hmemNamesEq] at hm
    obtain ⟨cv, hcvMem, rfl⟩ := List.mem_map.mp hm
    exact (hfresh0 cv hcvMem).1
  rw [hctxNames]
  refine ⟨?_, ?_, ?_, ?_, hbuiltins⟩
  · -- `memInd`
    intro m hm
    rw [hmemNamesEq] at hm
    obtain ⟨cv, hcvMem, rfl⟩ := List.mem_map.mp hm
    obtain ⟨caps, hfind⟩ := front_consBlockInds_find?_mem (p₁ := p₁) (isRec := isRec) (i := 0)
      (env := env) hndCv hcvMem
    exact ⟨cv, caps, henv₁ ▸ hfind⟩
  · -- `defnFree`
    intro c cv val hint hf
    rw [henv₁] at hf
    have hf0 : env.find? c = some (.defnInfo cv val hint) :=
      consBlockInds_find?_nonInd cvTas 0 env hf (fun _ _ h => by cases h)
    have hcl := hsClosed.defn hf0
    have hwf := hsInv.wf _ (List.mem_of_find?_eq_some hf0)
    have hres : val.constsResolve env = true := (hwf.2.2.2.2.1 cv val hint rfl).2.2.1
    exact ⟨hcl, exprMentionsAny_false_of_constsResolve_fresh hfreshP1 hres⟩
  · -- `thmFree`
    intro c cv val hf
    rw [henv₁] at hf
    have hf0 : env.find? c = some (.thmInfo cv val) :=
      consBlockInds_find?_nonInd cvTas 0 env hf (fun _ _ h => by cases h)
    obtain ⟨hcl, hres⟩ := hthmWF c cv val hf0
    exact ⟨hcl, exprMentionsAny_false_of_constsResolve_fresh hfreshP1 hres⟩
  · -- `recRhsFree`
    intro c cv mI rP rules hf rl hrl
    rw [henv₁] at hf
    have hf0 : env.find? c = some (.recInfo cv mI rP rules) :=
      consBlockInds_find?_nonInd cvTas 0 env hf (fun _ _ h => by cases h)
    have hcl := (hsClosed.rhs hf0 rl hrl).1
    have hwf := hsInv.wf _ (List.mem_of_find?_eq_some hf0)
    have hres : rl.rhs.constsResolve env = true := (hwf.2.2.2.2.2.1 cv mI rP rules rfl rl hrl).2.2.1
    exact ⟨hcl, exprMentionsAny_false_of_constsResolve_fresh hfreshP1 hres⟩

/-- Corollary: if every member name in `p₁.memberNames` is a non-role key (`∀ m ∈ p₁.memberNames,
∀ r, m ≠ .role r`), then `hbuiltins` holds automatically (since all 26 builtin heads are `.role`
keys). -/
theorem builtinsDisjoint_of_nonRole {p₁ : BlockShape .anon}
    (hnonRole : ∀ m ∈ p₁.memberNames, ∀ r : Role, m ≠ .role r) :
    ∀ k ∈ ([natZeroName, natSuccName, natPredName, natAddName,
        boolTrueName, boolFalseName, stringOfListName, listNilName, listConsName,
        charName, charOfNatName] ++ natBinOpNames : List (Key .anon)),
      p₁.memberNames.contains k = false := by
  intro k hk
  obtain ⟨r, rfl⟩ := memberInert_builtins_isRole k hk
  cases hm : p₁.memberNames.contains (.role r) with
  | false => rfl
  | true => exact absurd rfl (hnonRole _ (List.contains_iff_mem.mp hm) r)

/-! ## Section 3: `structUsedLater = false` and `nestResHead = true` -/

/-- Whether `e` has a free occurrence of `.fvar d _` (ignoring type annotations on `.fvar`,
matching `Expr.abstract1`). -/
def exprHasFVar (d : Nat) : KExpr → Bool
  | .bvar _ => false
  | .fvar i _ => i == d
  | .sort _ => false
  | .const _ _ => false
  | .app f a => exprHasFVar d f || exprHasFVar d a
  | .lam t b _ => exprHasFVar d t || exprHasFVar d b
  | .forallE t b _ => exprHasFVar d t || exprHasFVar d b
  | .letE t v b _ => exprHasFVar d t || exprHasFVar d v || exprHasFVar d b
  | .lit _ => false
  | .proj _ _ s => exprHasFVar d s

theorem hasLooseBVar_abstract1_of_false {d : Nat} :
    ∀ (e : KExpr) (k j : Nat),
      e.hasLooseBVar j = false →
      (j = k → exprHasFVar d e = false) →
      (e.abstract1 d k).hasLooseBVar j = false
  | .bvar _, _, _, hb, _ => hb
  | .fvar idx _, k, j, _, hf => by
    simp only [Expr.abstract1]
    split
    · next hEq =>
      subst hEq
      simp only [Expr.hasLooseBVar, beq_eq_false_iff_ne]
      intro hjk
      have := hf hjk
      simp [exprHasFVar] at this
    · rfl
  | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f a, k, j, hb, hf => by
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hb
    simp only [Expr.abstract1, Expr.hasLooseBVar, Bool.or_eq_false_iff]
    exact ⟨hasLooseBVar_abstract1_of_false f k j hb.1
        (fun h => (Bool.or_eq_false_iff.mp (hf h)).1),
      hasLooseBVar_abstract1_of_false a k j hb.2
        (fun h => (Bool.or_eq_false_iff.mp (hf h)).2)⟩
  | .lam t b _, k, j, hb, hf => by
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hb
    simp only [Expr.abstract1, Expr.hasLooseBVar, Bool.or_eq_false_iff]
    exact ⟨hasLooseBVar_abstract1_of_false t k j hb.1
        (fun h => (Bool.or_eq_false_iff.mp (hf h)).1),
      hasLooseBVar_abstract1_of_false b (k + 1) (j + 1) hb.2
        (fun h => (Bool.or_eq_false_iff.mp (hf (Nat.succ.inj h))).2)⟩
  | .forallE t b _, k, j, hb, hf => by
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hb
    simp only [Expr.abstract1, Expr.hasLooseBVar, Bool.or_eq_false_iff]
    exact ⟨hasLooseBVar_abstract1_of_false t k j hb.1
        (fun h => (Bool.or_eq_false_iff.mp (hf h)).1),
      hasLooseBVar_abstract1_of_false b (k + 1) (j + 1) hb.2
        (fun h => (Bool.or_eq_false_iff.mp (hf (Nat.succ.inj h))).2)⟩
  | .letE t v b _, k, j, hb, hf => by
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hb
    simp only [Expr.abstract1, Expr.hasLooseBVar, Bool.or_eq_false_iff]
    exact ⟨⟨hasLooseBVar_abstract1_of_false t k j hb.1.1
        (fun h => (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (hf h)).1).1),
      hasLooseBVar_abstract1_of_false v k j hb.1.2
        (fun h => (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (hf h)).1).2)⟩,
      hasLooseBVar_abstract1_of_false b (k + 1) (j + 1) hb.2
        (fun h => (Bool.or_eq_false_iff.mp (hf (Nat.succ.inj h))).2)⟩
  | .proj _ _ s, k, j, hb, hf =>
    hasLooseBVar_abstract1_of_false s k j hb hf

theorem exprHasFVar_abstract1_false {d x : Nat} :
    ∀ (e : KExpr) (k : Nat),
      exprHasFVar d e = false → exprHasFVar d (e.abstract1 x k) = false
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .fvar _ _, _, hf => by
    simp only [Expr.abstract1]
    split
    · rfl
    · exact hf
  | .app f a, k, hf => by
    simp only [exprHasFVar, Bool.or_eq_false_iff] at hf
    simp only [Expr.abstract1, exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨exprHasFVar_abstract1_false f k hf.1, exprHasFVar_abstract1_false a k hf.2⟩
  | .lam t b _, k, hf => by
    simp only [exprHasFVar, Bool.or_eq_false_iff] at hf
    simp only [Expr.abstract1, exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨exprHasFVar_abstract1_false t k hf.1, exprHasFVar_abstract1_false b (k + 1) hf.2⟩
  | .forallE t b _, k, hf => by
    simp only [exprHasFVar, Bool.or_eq_false_iff] at hf
    simp only [Expr.abstract1, exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨exprHasFVar_abstract1_false t k hf.1, exprHasFVar_abstract1_false b (k + 1) hf.2⟩
  | .letE t v b _, k, hf => by
    simp only [exprHasFVar, Bool.or_eq_false_iff] at hf
    simp only [Expr.abstract1, exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨⟨exprHasFVar_abstract1_false t k hf.1.1, exprHasFVar_abstract1_false v k hf.1.2⟩,
      exprHasFVar_abstract1_false b (k + 1) hf.2⟩
  | .proj _ _ s, k, hf => exprHasFVar_abstract1_false s k hf

theorem hasLooseBVar_false_of_looseBVarsBounded :
    ∀ (e : KExpr) (k j : Nat),
      e.looseBVarsBounded k = true → k ≤ j → e.hasLooseBVar j = false
  | .bvar i, k, j, hb, hle => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
    simp only [Expr.hasLooseBVar, beq_eq_false_iff_ne]
    omega
  | .fvar _ _, _, _, _, _ | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f a, k, j, hb, hle => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff]
    exact ⟨hasLooseBVar_false_of_looseBVarsBounded f k j hb.1 hle,
      hasLooseBVar_false_of_looseBVarsBounded a k j hb.2 hle⟩
  | .lam t b _, k, j, hb, hle => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff]
    exact ⟨hasLooseBVar_false_of_looseBVarsBounded t k j hb.1 hle,
      hasLooseBVar_false_of_looseBVarsBounded b (k + 1) (j + 1) hb.2 (Nat.succ_le_succ hle)⟩
  | .forallE t b _, k, j, hb, hle => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff]
    exact ⟨hasLooseBVar_false_of_looseBVarsBounded t k j hb.1 hle,
      hasLooseBVar_false_of_looseBVarsBounded b (k + 1) (j + 1) hb.2 (Nat.succ_le_succ hle)⟩
  | .letE t v b _, k, j, hb, hle => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff]
    exact ⟨⟨hasLooseBVar_false_of_looseBVarsBounded t k j hb.1.1 hle,
        hasLooseBVar_false_of_looseBVarsBounded v k j hb.1.2 hle⟩,
      hasLooseBVar_false_of_looseBVarsBounded b (k + 1) (j + 1) hb.2 (Nat.succ_le_succ hle)⟩
  | .proj _ _ s, k, j, hb, hle =>
    hasLooseBVar_false_of_looseBVarsBounded s k j hb hle

theorem closeTelescope_hasLooseBVar_false :
    ∀ (nds : List (KExpr × BinderMeta)) (hi : Nat) (cur : KExpr) (j : Nat),
      (∀ p ∈ nds, p.1.looseBVarsBounded 0 = true) →
      cur.looseBVarsBounded 0 = true →
      (closeTelescope nds hi cur).hasLooseBVar j = false
  | [], _, cur, j, _, hcur =>
    hasLooseBVar_false_of_looseBVarsBounded cur 0 j hcur (Nat.zero_le j)
  | (dom, _) :: rest, hi, cur, j, hnds, hcur => by
    simp only [closeTelescope, Expr.hasLooseBVar, Bool.or_eq_false_iff]
    refine ⟨hasLooseBVar_false_of_looseBVarsBounded dom 0 j (hnds _ List.mem_cons_self) (Nat.zero_le j), ?_⟩
    have hrest := closeTelescope_hasLooseBVar_false rest (hi + 1) cur (j + 1)
      (fun p hp => hnds p (List.mem_cons_of_mem _ hp)) hcur
    exact hasLooseBVar_abstract1_of_false _ 0 (j + 1) hrest (fun h => by cases h)

theorem closeTelescope_exprHasFVar_false {d : Nat} :
    ∀ (nds : List (KExpr × BinderMeta)) (hi : Nat) (cur : KExpr),
      (∀ p ∈ nds, exprHasFVar d p.1 = false) →
      exprHasFVar d cur = false →
      exprHasFVar d (closeTelescope nds hi cur) = false
  | [], _, _, _, hcur => hcur
  | (_, _) :: rest, hi, cur, hnds, hcur => by
    simp only [closeTelescope, exprHasFVar, Bool.or_eq_false_iff]
    refine ⟨hnds _ List.mem_cons_self, exprHasFVar_abstract1_false _ 0 ?_⟩
    exact closeTelescope_exprHasFVar_false rest (hi + 1) cur
      (fun p hp => hnds p (List.mem_cons_of_mem _ hp)) hcur

theorem stripPis_abstract1 :
    ∀ (n : Nat) (e : KExpr) (d k : Nat) (bs : List (KExpr × BinderMeta)) (rest : KExpr),
      e.stripPis n = some (bs, rest) →
      ∃ bs', (e.abstract1 d k).stripPis n = some (bs', rest.abstract1 d (k + n))
  | 0, e, d, k, bs, rest, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp [Expr.stripPis]⟩
  | n + 1, .forallE dom body bm, d, k, bs, rest, h => by
    simp only [Expr.stripPis] at h
    obtain ⟨⟨bs0, rest0⟩, h0, hprod⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj hprod
    obtain ⟨bs', h'⟩ := stripPis_abstract1 n body d (k + 1) bs0 rest0 h0
    refine ⟨(dom.abstract1 d k, bm) :: bs', ?_⟩
    simp only [Expr.abstract1, Expr.stripPis, h', Option.map_some, Option.some.injEq, Prod.mk.injEq,
      true_and]
    rw [Nat.add_assoc, Nat.add_comm 1 n]
  | _ + 1, .bvar _, _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, _, h | _ + 1, .sort _, _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, _, h | _ + 1, .app _ _, _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, _, h | _ + 1, .lit _, _, _, _, _, h
  | _ + 1, .proj _ _ _, _, _, _, _, h => by simp [Expr.stripPis] at h

/-- `closeTelescope nds hi cur` has at least `nds.length` leading `∀`-binders, and stripping
`i + 1 ≤ nds.length` binders yields a remainder with `hasLooseBVarB 0 = false` whenever
`cur` and every later domain `nds.drop (i + 1)` are closed at loose bvars `0` and do not
mention `fvar (hi + i)`. -/
theorem stripPis_closeTelescope_succ :
    ∀ (i : Nat) (nds : List (KExpr × BinderMeta)) (hi : Nat) (cur : KExpr),
      i < nds.length →
      (∀ p ∈ nds.drop (i + 1), p.1.looseBVarsBounded 0 = true ∧ exprHasFVar (hi + i) p.1 = false) →
      cur.looseBVarsBounded 0 = true →
      exprHasFVar (hi + i) cur = false →
      ∃ bs rest,
        (closeTelescope nds hi cur).stripPis (i + 1) = some (bs, rest) ∧
        rest.hasLooseBVar 0 = false
  | 0, [], _, _, hiLt, _, _, _ => absurd hiLt (Nat.not_lt_zero _)
  | 0, (dom, bm) :: rest, hi, cur, _, hlater, hcurB, hcurF => by
    simp only [Nat.add_zero, List.drop_succ_cons, List.drop_zero] at hlater hcurF
    refine ⟨[(dom, bm)], (closeTelescope rest (hi + 1) cur).abstract1 hi 0, ?_, ?_⟩
    · simp [closeTelescope, Expr.stripPis]
    · have hctB := closeTelescope_hasLooseBVar_false rest (hi + 1) cur 0
        (fun p hp => (hlater p hp).1) hcurB
      have hctF := closeTelescope_exprHasFVar_false rest (hi + 1) cur
        (fun p hp => (hlater p hp).2) hcurF
      exact hasLooseBVar_abstract1_of_false _ 0 0 hctB (fun _ => hctF)
  | i + 1, [], _, _, hiLt, _, _, _ => absurd hiLt (Nat.not_lt_zero _)
  | i + 1, (dom, bm) :: rest, hi, cur, hiLt, hlater, hcurB, hcurF => by
    have hiRest : i < rest.length := by simp at hiLt; omega
    have hadd : hi + (i + 1) = (hi + 1) + i := by omega
    rw [hadd] at hlater hcurF
    simp only [List.drop_succ_cons] at hlater
    obtain ⟨bs0, rest0, hstrip0, hno0⟩ :=
      stripPis_closeTelescope_succ i rest (hi + 1) cur hiRest hlater hcurB hcurF
    obtain ⟨bs', hstrip'⟩ := stripPis_abstract1 (i + 1) (closeTelescope rest (hi + 1) cur) hi 0
      bs0 rest0 hstrip0
    refine ⟨(dom, bm) :: bs', rest0.abstract1 hi (0 + (i + 1)), ?_, ?_⟩
    · simp [closeTelescope, Expr.stripPis, hstrip']
    · exact hasLooseBVar_abstract1_of_false rest0 (0 + (i + 1)) 0 hno0 (fun h => by cases h)

/-- **G4.3a (`structUsedLater = false` on `closeTelescope`)**: for any field index `i < nds.length`,
if `cur` and every later normalized domain `nds.drop (i + 1)` have no loose bound variables and
do not mention `fvar (hi + i)`, then `structUsedLater (closeTelescope nds hi cur) 0 i = false`. -/
theorem structUsedLater_closeTelescope_false {i : Nat} {nds : List (KExpr × BinderMeta)}
    {hi : Nat} {cur : KExpr} (hiLt : i < nds.length)
    (hlater : ∀ p ∈ nds.drop (i + 1), p.1.looseBVarsBounded 0 = true ∧ exprHasFVar (hi + i) p.1 = false)
    (hcurB : cur.looseBVarsBounded 0 = true)
    (hcurF : exprHasFVar (hi + i) cur = false) :
    structUsedLater (closeTelescope nds hi cur) 0 i = false := by
  obtain ⟨bs, rest, hstrip, hno0⟩ :=
    stripPis_closeTelescope_succ i nds hi cur hiLt hlater hcurB hcurF
  simp only [structUsedLater, Nat.zero_add, hstrip, Expr.hasLooseBVarB_eq, hno0]

/-- `FieldsPosOk` produces `nds` of length `nF`, `ks` of length `nF`, and opens `nF` leading
`∀`-binders of `e` to `res` via `openPisAtFvars`. -/
theorem FieldsPosOk.openPis_and_lengths {eqLvl : Level → Level → CheckM .anon Bool}
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {ctx : NestCtx .anon} {fuel : Nat} {prog : List (NestHole .anon)}
    {active : List (NestKey .anon)} {base nF j : Nat} {e res : KExpr}
    {ks : List NestFieldKind} {nds : List (KExpr × BinderMeta)}
    (h : FieldsPosOk eqLvl ops env ctx fuel prog active base nF j e ks nds res) :
    ks.length = nF ∧ nds.length = nF ∧
      ∃ fvs, openPisAtFvars nF e (base + j) = some (fvs, res) := by
  match h with
  | .nil => exact ⟨rfl, rfl, [], rfl⟩
  | .cons (base := base) (nF := nF) (j := j) (a := a) _ hrest =>
    obtain ⟨hks, hnds, fvs, hop⟩ := hrest.openPis_and_lengths
    rw [show base + (j + 1) = base + j + 1 by omega] at hop
    refine ⟨by simp [hks], by simp [hnds], .fvar (base + j) a :: fvs, ?_⟩
    simp [openPisAtFvars, hop]

/-- **G4.3b (`structUsedLater` loop guard)**: for `FieldsPosOk` with `nF` fields, the order
guard `((List.range nF).any fun i => ks.getD i .ordinary != .ordinary &&
structUsedLater (closeTelescope nds hi cur) 0 i) = false` holds whenever no non-ordinary
field `i` is mentioned by any later normalized domain or by `cur`. -/
theorem fieldOrder_guard_false_of_fieldsPosOk {eqLvl : Level → Level → CheckM .anon Bool}
    {ops : CheckerOps .anon (CheckM .anon)}
    {env : Env .anon} {ctx : NestCtx .anon} {fuel : Nat} {prog : List (NestHole .anon)}
    {active : List (NestKey .anon)} {hi nF : Nat} {crest cur : KExpr}
    {ks : List NestFieldKind} {nds : List (KExpr × BinderMeta)}
    (hfields : FieldsPosOk eqLvl ops env ctx fuel prog active hi nF 0 crest ks nds cur)
    (hcurB : cur.looseBVarsBounded 0 = true)
    (hnonOrd : ∀ i < nF, ks.getD i .ordinary ≠ .ordinary →
      (∀ p ∈ nds.drop (i + 1), p.1.looseBVarsBounded 0 = true ∧ exprHasFVar (hi + i) p.1 = false) ∧
      exprHasFVar (hi + i) cur = false) :
    ((List.range nF).any fun i =>
      ks.getD i .ordinary != .ordinary &&
      structUsedLater (closeTelescope nds hi cur) 0 i) = false := by
  have hndsLen : nds.length = nF := hfields.openPis_and_lengths.2.1
  rw [List.any_eq_false]
  intro i hiMem
  have hiLt : i < nF := List.mem_range.mp hiMem
  by_cases hord : ks.getD i .ordinary = .ordinary
  · rw [hord]; simp
  · obtain ⟨hlater, hcurF⟩ := hnonOrd i hiLt hord
    have hsu := structUsedLater_closeTelescope_false (hndsLen ▸ hiLt) hlater hcurB hcurF
    simp [hsu]

private theorem getAppFn_instantiate1_fvar (v : KExpr) :
    ∀ (e : KExpr) (k : Nat) {h : Nat} {ty : KExpr},
      e.getAppFn = .fvar h ty → (e.instantiate1 v k).getAppFn = .fvar h ty
  | .fvar i t, _, _, _, hfn => by
    simp only [Expr.getAppFn] at hfn
    simpa [Expr.instantiate1, Expr.getAppFn] using hfn
  | .app f a, k, _, _, hfn => by
    simp only [Expr.getAppFn] at hfn
    simp only [Expr.instantiate1, Expr.getAppFn]
    exact getAppFn_instantiate1_fvar v f k hfn
  | .bvar _, _, _, _, hfn | .sort _, _, _, _, hfn | .const _ _, _, _, _, hfn
  | .lam _ _ _, _, _, _, hfn | .forallE _ _ _, _, _, _, hfn | .letE _ _ _ _, _, _, _, hfn
  | .lit _, _, _, _, hfn | .proj _ _ _, _, _, _, hfn => by simp [Expr.getAppFn] at hfn

/-- Opening `n` leading `∀`-binders via `openPisAtFvars` preserves a `.fvar` result head. -/
theorem getAppFn_of_openPisAtFvars_stripPis :
    ∀ {n d : Nat} {e body cur : KExpr} {bs : List (KExpr × BinderMeta)} {fvs : List KExpr}
      {h : Nat} {ty : KExpr},
      e.stripPis n = some (bs, body) →
      openPisAtFvars n e d = some (fvs, cur) →
      body.getAppFn = .fvar h ty →
      cur.getAppFn = .fvar h ty
  | 0, _, e, body, cur, bs, fvs, _, _, hstrip, hop, hfn => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hstrip
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    rw [← hop.2, hstrip.2]; exact hfn
  | n + 1, d, .forallE dom b bm, body, cur, bs, fvs, h, ty, hstrip, hop, hfn => by
    simp only [Expr.stripPis] at hstrip
    obtain ⟨⟨bs0, body0⟩, hstrip0, hprod⟩ := Option.map_eq_some_iff.mp hstrip
    obtain ⟨_, rfl⟩ := Prod.mk.inj hprod
    simp only [openPisAtFvars] at hop
    cases hop0 : openPisAtFvars n (b.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hop0] at hop; cases hop
    | some p =>
      rw [hop0] at hop
      obtain ⟨fvs0, cur0⟩ := p
      simp only [Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨_, rfl⟩ := hop
      have hstripInst : ∀ (m : Nat) (x : KExpr) (v : KExpr) (k : Nat) (bs1 : List (KExpr × BinderMeta)) (r1 : KExpr),
          x.stripPis m = some (bs1, r1) →
          ∃ bs2, (x.instantiate1 v k).stripPis m = some (bs2, r1.instantiate1 v (k + m)) := by
        intro m
        induction m with
        | zero =>
          intro x v k bs1 r1 hs
          simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          exact ⟨[], by simp [Expr.stripPis]⟩
        | succ m ihm =>
          intro x v k bs1 r1 hs
          cases x with
          | forallE d1 b1 bm1 =>
            simp only [Expr.stripPis] at hs
            obtain ⟨⟨bs1', r1'⟩, hs', hp'⟩ := Option.map_eq_some_iff.mp hs
            obtain ⟨_, rfl⟩ := Prod.mk.inj hp'
            obtain ⟨bs2, h2⟩ := ihm b1 v (k + 1) bs1' r1' hs'
            refine ⟨(d1.instantiate1 v k, bm1) :: bs2, ?_⟩
            simp only [Expr.instantiate1, Expr.stripPis, h2, Option.map_some, Option.some.injEq,
              Prod.mk.injEq, true_and]
            rw [Nat.add_assoc, Nat.add_comm 1 m]
          | _ => simp [Expr.stripPis] at hs
      obtain ⟨bs2, hstrip2⟩ := hstripInst n b (.fvar d dom) 0 bs0 body0 hstrip0
      exact getAppFn_of_openPisAtFvars_stripPis hstrip2 hop0
        (getAppFn_instantiate1_fvar (.fvar d dom) body0 (0 + n) hfn)
  | _ + 1, _, .bvar _, _, _, _, _, _, _, hstrip, _, _
  | _ + 1, _, .fvar _ _, _, _, _, _, _, _, hstrip, _, _
  | _ + 1, _, .sort _, _, _, _, _, _, _, hstrip, _, _
  | _ + 1, _, .const _ _, _, _, _, _, _, _, hstrip, _, _
  | _ + 1, _, .app _ _, _, _, _, _, _, _, hstrip, _, _
  | _ + 1, _, .lam _ _ _, _, _, _, _, _, _, hstrip, _, _
  | _ + 1, _, .letE _ _ _ _, _, _, _, _, _, _, hstrip, _, _
  | _ + 1, _, .lit _, _, _, _, _, _, _, hstrip, _, _
  | _ + 1, _, .proj _ _ _, _, _, _, _, _, _, hstrip, _, _ => by
    simp [Expr.stripPis] at hstrip

/-- **G4.3c (`nestResHead cur = true`)**: from `FieldsPosOk` on `crest` whose `nF`-stripped
result body is headed by a hole `.fvar h ty` (as produced by `nestCrest` on a constructor
type whose return head was checked by `KernelCheck::check_ctor_return_type`), `nestResHead cur = true`. -/
theorem nestResHead_of_fieldsPosOk {eqLvl : Level → Level → CheckM .anon Bool}
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {ctx : NestCtx .anon} {fuel : Nat} {prog : List (NestHole .anon)}
    {active : List (NestKey .anon)} {hi nF : Nat} {crest cur : KExpr}
    {ks : List NestFieldKind} {nds : List (KExpr × BinderMeta)}
    {bs : List (KExpr × BinderMeta)} {body : KExpr} {h : Nat} {ty : KExpr}
    (hfields : FieldsPosOk eqLvl ops env ctx fuel prog active hi nF 0 crest ks nds cur)
    (hstrip : crest.stripPis nF = some (bs, body))
    (hhead : body.getAppFn = .fvar h ty) :
    nestResHead cur = true := by
  obtain ⟨_, _, fvs, hop⟩ := hfields.openPis_and_lengths
  rw [Nat.add_zero] at hop
  have hcurFn := getAppFn_of_openPisAtFvars_stripPis hstrip hop hhead
  unfold nestResHead
  rw [hcurFn]

/-! ## Section 4: `ClassMajorOk` (member & outside classes) and outside seed `ContKeyOk` -/

/-- `findIdx? (· == x) = some t` for a `Nodup` list when `xs[t]? = some x`. -/
theorem findIdx?_eq_some_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {t : Nat} {x : α}
    (hnd : xs.Nodup) (hat : xs[t]? = some x) :
    xs.findIdx? (· == x) = some t := by
  have htLt : t < xs.length := by
    cases h : xs[t]? with
    | none => rw [h] at hat; cases hat
    | some _ => exact (List.getElem?_eq_some_iff.mp hat).1
  rw [List.findIdx?_eq_some_iff_findIdx_eq]
  refine ⟨htLt, ?_⟩
  rw [List.findIdx_eq htLt]
  refine ⟨?_, ?_⟩
  · have hget : xs[t]'htLt = x := Option.some.inj ((List.getElem?_eq_getElem htLt).symm.trans hat)
    simp [hget]
  · intro j hj
    have hne : xs[j]'(Nat.lt_trans hj htLt) ≠ xs[t]'htLt := by
      intro heq
      have hfin := (List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨j, Nat.lt_trans hj htLt⟩) (a₂ := ⟨t, htLt⟩) heq
      have := Fin.mk.inj hfin
      omega
    have hget : xs[t]'htLt = x := Option.some.inj ((List.getElem?_eq_getElem htLt).symm.trans hat)
    rw [hget] at hne
    exact beq_false_of_ne hne

/-- `findIdx? (· == x) = none` when `x ∉ xs`. -/
theorem findIdx?_eq_none_of_not_mem {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {x : α} (hnot : x ∉ xs) :
    xs.findIdx? (· == x) = none := by
  rw [List.findIdx?_eq_none_iff]
  intro y hy
  simp only [beq_eq_false_iff_ne]
  intro heq
  subst heq
  exact hnot hy

/-- **G4.4a (`ClassMajorOk` for member classes)**: constructs `ClassMajorOk.member` from
`p₁.memberNames.Nodup`, `p₁.memberNames[t]? = some key.ind`, `ctorsAs.length = p₁.members.length`,
canonical levels, and canonical parameters. -/
theorem classMajorOk_member {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {env₁ : Env .anon} {p₁ : BlockShape .anon}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {params : List (Expr .anon)}
    {key : ClassKey .anon} {t : Nat}
    (hnd : p₁.memberNames.Nodup)
    (hmemAt : p₁.memberNames[t]? = some key.ind)
    (hctorsLen : ctorsAs.length = p₁.members.length)
    (hlvls : key.lvls = p₁.lps.map .param)
    (hds : key.ds.take p₁.nP = params.take p₁.nP) :
    ClassMajorOk eqLvl T env₁ p₁ ctorsAs params key := by
  have htNames : t < p₁.memberNames.length := (List.getElem?_eq_some_iff.mp hmemAt).1
  have htMem : t < p₁.members.length := by simpa [BlockShape.memberNames] using htNames
  have htCtors : t < ctorsAs.length := hctorsLen ▸ htMem
  exact .member
    (findIdx?_eq_some_of_nodup hnd hmemAt)
    (List.getElem?_eq_getElem htMem)
    (List.getElem?_eq_getElem htCtors)
    hlvls hds

/-- **G4.4b (`ClassMajorOk` for outside auxiliary classes)**: constructs `ClassMajorOk.outside`
from an `AuxClassesTrace` witness + semantic level equality + `targetCtorsOf` /
`nestCtorsResolved` + `rulesJ.infer` typing of the parameter arguments and applied former. -/
theorem classMajorOk_outside_of_auxClasses {T : OracleTables} {env₁ : Env .anon}
    {p₁ : BlockShape .anon} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {params : List (Expr .anon)} {key : ClassKey .anon}
    {nPc : Nat} {ctors : List (ConstantVal .anon × Nat)}
    {cvI : ConstantVal .anon} {capsI : IndCaps .anon} {ty : Expr .anon} {sI : Level}
    {rc block paramsV blockLevelV entries : SV} {hAux hAux' : Heap F}
    (_haux : AuxClassesTrace rc block paramsV blockLevelV entries hAux hAux')
    (hnotMem : key.ind ∉ p₁.memberNames)
    (hquot : key.ind ≠ quotName)
    (hctors : targetCtorsOf (mkFEnv env₁) key.ind = some (nPc, ctors))
    (hres : nestCtorsResolved env₁.find? key.ind = true)
    (hlen : (key.ds.take nPc).length = nPc)
    (hscope : ((key.ds.take nPc).all fun x => x.bvarB == 0 && x.fvarB ≤ p₁.nP) = true)
    (hnest : ((key.ds.take nPc).any fun x => x.nestOcc p₁.memberNames 0 0) = true)
    (hfind : env₁.find? key.ind = some (.indInfo cvI capsI))
    (hinst : instPisWith (key.ds.take nPc)
      (cvI.type.instantiateLevelParams cvI.levelParams key.lvls) = some ty)
    (hsort : ty.piBinders.2 = .sort sI)
    (hsem : ∀ φ : LevelParam → Nat, Level.eval φ sI = Level.eval φ p₁.resSort)
    (hpinInf : ∀ x ∈ key.ds.take nPc, ∃ t, rulesJ.infer env₁ p₁.nP x t)
    (happInf : ∃ t, rulesJ.infer env₁ p₁.nP (Expr.mkAppN (.const key.ind key.lvls) (key.ds.take nPc)) t) :
    ClassMajorOk semanticEqLvl T env₁ p₁ ctorsAs params key :=
  .outside (findIdx?_eq_none_of_not_mem hnotMem) hquot hctors hres hlen hscope hnest
    hfind hinst hsort (semanticEqLvl_ok_true hsem) hpinInf happInf

/-- **G4.4c (Combined `ClassMajorOk` over `motiveKeys`)**: discharges `∀ k ∈ motiveKeys,
ClassMajorOk eqLvl T env₁ p₁ ctorsAs params { classKeyCanon params k with ds := ds' }` by splitting
into the member prefix (`t < p₁.k`) and the outside auxiliary suffix (`motiveKeys.drop p₁.k`). -/
theorem classMajorOk_motiveKeys {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {env₁ : Env .anon} {p₁ : BlockShape .anon}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {params : List (Expr .anon)}
    {motiveKeys : List (ClassKey .anon)}
    (hnd : p₁.memberNames.Nodup)
    (hctorsLen : ctorsAs.length = p₁.members.length)
    (hpref : ∀ (t : Nat) (k : ClassKey .anon), t < p₁.k → motiveKeys[t]? = some k →
      p₁.memberNames[t]? = some k.ind)
    (hsuff : ∀ k ∈ motiveKeys.drop p₁.k, k.ind ∉ p₁.memberNames)
    (hmemKey : ∀ (t : Nat) (k : ClassKey .anon) (ds' : List (Expr .anon)),
      t < p₁.k → motiveKeys[t]? = some k →
      (classKeyCanon params k).ds.mapM ((oracleOps T).annotate env₁ p₁.nP) = .ok ds' →
      (classKeyCanon params k).lvls = p₁.lps.map .param ∧
      ds'.take p₁.nP = params.take p₁.nP)
    (hauxKey : ∀ k ∈ motiveKeys.drop p₁.k, ∀ ds' : List (Expr .anon),
      (classKeyCanon params k).ds.mapM ((oracleOps T).annotate env₁ p₁.nP) = .ok ds' →
      k.ind ∉ p₁.memberNames →
      ClassMajorOk eqLvl T env₁ p₁ ctorsAs params { classKeyCanon params k with ds := ds' }) :
    ∀ k ∈ motiveKeys, ∀ ds' : List (Expr .anon),
      (classKeyCanon params k).ds.mapM ((oracleOps T).annotate env₁ p₁.nP) = .ok ds' →
      ClassMajorOk eqLvl T env₁ p₁ ctorsAs params { classKeyCanon params k with ds := ds' } := by
  intro k hk ds' hmap
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hk
  by_cases htk : t < p₁.k
  · have hat : motiveKeys[t]? = some (motiveKeys[t]'ht) := List.getElem?_eq_getElem ht
    have hmemAt := hpref t (motiveKeys[t]'ht) htk hat
    obtain ⟨hlvls, hds⟩ := hmemKey t (motiveKeys[t]'ht) ds' htk hat hmap
    exact classMajorOk_member hnd hmemAt hctorsLen hlvls hds
  · have hmemDrop : motiveKeys[t]'ht ∈ motiveKeys.drop p₁.k := by
      have hsub : t - p₁.k < (motiveKeys.drop p₁.k).length := by simp; omega
      have hget : (motiveKeys.drop p₁.k)[t - p₁.k]'hsub = motiveKeys[t]'ht := by
        simp [Nat.add_sub_cancel' (Nat.le_of_not_lt htk)]
      rw [← hget]
      exact List.getElem_mem hsub
    exact hauxKey _ hmemDrop ds' hmap (hsuff _ hmemDrop)

/-- **G4.4d (Outside seed `ContKeyOk`)**: packages `PosAugWhnf.contKeyOk_of_posRel`
directly into the `houtside` existential for any outside `TargetMajor` `M` (`M.member = none`)
backed by an `AuxCtorsTrace` from `AuxClassesTrace`. -/
theorem outsideSeed_ok_of_auxCtors {T : OracleTables} {cS₁ : Core.ScopedCtx}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)} {M : TargetMajor .anon}
    {cvC : ConstantVal .anon} {capsC : IndCaps .anon} {ty tyInf : Expr .anon} {sL : Level}
    {grp : List (Key .anon × Expr .anon)} {ctors : List (ConstantVal .anon × Nat)}
    {rc block paramsV argsV levelsV levelV ownerV slotV countV jV blocks : SV}
    {calls : List (Call F)} {hStart h h' : Heap F}
    (hef : Core.CoreEnvFacts cS₁.toCtx)
    (hlf : Core.ScopedLoadFacts cS₁)
    (hgood : Core.CoreGood cS₁ calls)
    (hauxCtors : AuxCtorsTrace rc block paramsV argsV levelsV levelV ownerV slotV countV jV h h')
    (hfind : ctx.find? (nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc).1.cname = some (.indInfo cvC capsC))
    (hlvlsLen : (nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc).1.lvls.length = cvC.levelParams.length)
    (hstrip : (cvC.type.stripPis (nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc).1.ds.length).isSome = true)
    (hinst : instPisWith (nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc).1.ds
      (cvC.type.instantiateLevelParams cvC.levelParams
        (nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc).1.lvls) = some ty)
    (hsort : ty.piBinders.2 = .sort sL)
    (hidxFree : ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false)
    (hsem : ∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort)
    (hgrow : let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
      nestGrowGroupAt (m := CheckM .anon) semanticEqLvl ctx (ctx.hiAt (nestWalkStack ctx [] s.1.ds).length)
        s.1.lvls s.1.ds (nestFrameMates ctx s.1.cname) [(s.1.cname, ty)] = .ok grp)
    (hinf : let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
      (oracleOps T).inferType cS₁.env (ctx.hiAt (nestWalkStack ctx [] s.1.ds).length)
        (Expr.mkAppN (.const (grp.headD default).1 s.1.lvls) s.1.ds) = .ok tyInf)
    (hctors : let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
      nestGroupCtors (m := CheckM .anon) ctx s.2 (grp.map (·.1)) = .ok ctors)
    (hb : let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
      ScopedPosAugBridge semanticEqLvl T cS₁ ctx
        ((grp.mapIdx fun _ (c', _) =>
          ({ key := ⟨c', s.1.lvls, s.1.ds⟩,
             base := ctx.hiAt (nestWalkStack ctx [] s.1.ds).length } : NestHole .anon)).reverse
          ++ nestWalkStack ctx [] s.1.ds)
        (grp.map (fun p => ({ cname := p.1, lvls := s.1.lvls, ds := s.1.ds } : NestKey .anon)))
        calls rc blocks hStart (PosRel ctx))
    (hctorTraces : let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
      ∀ c ∈ ctors,
      let prog' := (grp.mapIdx fun _ (c', _) =>
        ({ key := ⟨c', s.1.lvls, s.1.ds⟩,
           base := ctx.hiAt (nestWalkStack ctx [] s.1.ds).length } : NestHole .anon)).reverse
        ++ nestWalkStack ctx [] s.1.ds
      let active' := grp.map (fun p => ({ cname := p.1, lvls := s.1.lvls, ds := s.1.ds } : NestKey .anon))
      let hi' := ctx.hiAt (nestWalkStack ctx [] s.1.ds).length + grp.length
      let holes' := grp.mapIdx fun i (_, ty) => Expr.fvar (ctx.hiAt (nestWalkStack ctx [] s.1.ds).length + i) ty
      LevelParam.nodup c.1.levelParams = true ∧
      ∃ crest' ty' u types tyV hc hc' d_circ Γ ty_raw bs body,
        ∃ _ : PosFieldsTrace calls rc blocks types tyV hc hc',
          Heap.Extends hStart hc ∧
          nestCrest (grp.map (·.1)) s.1.lvls s.1.ds holes'
            (c.1.type.instantiateLevelParams c.1.levelParams s.1.lvls) = some crest' ∧
          (oracleOps T).inferType cS₁.env hi' crest' = .ok ty' ∧
          (oracleOps T).ensureSort cS₁.env hi' ty' = .ok u ∧
          Core.RCRep cS₁.t cS₁.lim hc rc ∧
          Core.TypesRep cS₁.κ Γ hc d_circ types ∧
          Core.GhostScoped Γ d_circ ∧
          Core.Tm cS₁.κ d_circ Γ hc 0 ty_raw tyV ∧
          PosRel ctx d_circ hi' ty_raw crest' ∧
          crest'.stripPis c.2 = some (bs, body) ∧
          ∀ fuel ks nds cur,
            FieldsPosOk semanticEqLvl (oracleOps T) cS₁.env ctx fuel
              prog' active' hi' c.2 0 crest' ks nds cur →
            (((List.range c.2).any fun i =>
              ks.getD i .ordinary != .ordinary &&
              structUsedLater (closeTelescope nds hi' cur) 0 i) = false) ∧
            nestResHead cur = true ∧
            cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP hi') = true) :
    let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
    ∃ cvC capsC ty sL F,
      ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
      s.1.lvls.length = cvC.levelParams.length ∧
      (cvC.type.stripPis s.1.ds.length).isSome = true ∧
      instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
      ty.piBinders.2 = .sort sL ∧
      ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
      (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
      ContKeyOk semanticEqLvl (oracleOps T) cS₁.env ctx F
        [] [] s.1.cname s.1.lvls s.1.ds s.2 ty := by
  obtain ⟨F, hkey⟩ := contKeyOk_of_posRel (eqLvl := semanticEqLvl) (prog := []) (active := [])
    hef hlf hgood hauxCtors rfl hgrow hinf hctors (by simpa using hb) (by simpa using hctorTraces)
  exact ⟨cvC, capsC, ty, sL, F, hfind, hlvlsLen, hstrip, hinst, hsort, hidxFree, hsem, hkey⟩

/-! ## Section 5: `PosHeadRed` extraction from `KernelWhnf::whnf` / `Red` -/

/-- Direct `PosHeadRed` extraction on value nodes of `KernelWhnf::whnf` (`BVar`, `Srt`, `Lam`,
`Forall`, `Lit`): `Obs.«KernelWhnf::whnf».obs` exits immediately with `r = e`, `h' = h`, and
`PosHeadRed.refl`. -/
theorem posHeadRed_of_whnf_value {cS : Core.ScopedCtx} {Γ : Nat → KExpr} {d : Nat}
    {rc types e r : SV} {h h' : Heap F} {cs : List (Call F)} {te : KExpr}
    (hval : (∃ v, loadValue h e = .ok (.construct "KernelTypes::KExprNode" "BVar" [v])) ∨
            (∃ v, loadValue h e = .ok (.construct "KernelTypes::KExprNode" "Srt" [v])) ∨
            (∃ t b bi, loadValue h e = .ok (.construct "KernelTypes::KExprNode" "Lam" [t, b, bi])) ∨
            (∃ t b bi, loadValue h e = .ok (.construct "KernelTypes::KExprNode" "Forall" [t, b, bi])) ∨
            (∃ v, loadValue h e = .ok (.construct "KernelTypes::KExprNode" "Lit" [v])))
    (ev : ObsFn Obs.W "KernelWhnf::whnf" [rc, e, types] h r h' cs)
    (hte : Core.Tm cS.κ d Γ h 0 te e) :
    r = e ∧ h' = h ∧ Core.Tm cS.κ d Γ h' 0 te r ∧ PosHeadRed cS.env d te te := by
  rcases Obs.«KernelWhnf::whnf».obs ev with
    ⟨_, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl, _⟩ |
    ⟨_, _, _, _, rfl, rfl, _⟩ | ⟨_, _, _, _, rfl, rfl, _⟩ |
    ⟨_, _, rfl, rfl, _⟩ |
    ⟨v1, _, _, _, _, _, _, _, ld12, hne30, hne47, hne76, hne105, hne122, _, _, _, _⟩
  · exact ⟨rfl, rfl, hte, .refl⟩
  · exact ⟨rfl, rfl, hte, .refl⟩
  · exact ⟨rfl, rfl, hte, .refl⟩
  · exact ⟨rfl, rfl, hte, .refl⟩
  · exact ⟨rfl, rfl, hte, .refl⟩
  · exfalso
    rcases hval with ⟨v, hl⟩ | ⟨v, hl⟩ | ⟨t, b, bi, hl⟩ | ⟨t, b, bi, hl⟩ | ⟨v, hl⟩
    · rw [ld12] at hl; injection hl with hv; exact hne122 [v] rfl hv
    · rw [ld12] at hl; injection hl with hv; exact hne30 [v] rfl hv
    · rw [ld12] at hl; injection hl with hv; exact hne76 [t, b, bi] rfl hv
    · rw [ld12] at hl; injection hl with hv; exact hne105 [t, b, bi] rfl hv
    · rw [ld12] at hl; injection hl with hv; exact hne47 [v] rfl hv

/-- Explicit side-condition witness for the 5 reflection/rescue constructors of `Red`
(`eqProof`, `defEqClosed`, `rescueK`, `rescueEta`, `rescueAnd`) that lie outside the 20
standard head-reduction constructors of `PosHeadRed`. -/
structure PosHeadRedExtHooks (env : Env .anon) : Prop where
  onEqProof : ∀ {d : Nat} {a b p T ta tb sT : KExpr} {c : KKey} {ua : List Level}
      {u v : Level} {ci : ConstantInfo .anon},
    a.getAppFn = .const c ua →
    env.find? eqName = some ci →
    Infer env .full d p (.app (.app (.app (.const eqName [u]) T) a) b) →
    p.wscopedB d = true → p.looseBVarsBounded 0 = true →
    (∀ l ∈ p.fvarLeaves, l ∈ a.fvarLeaves) →
    Infer env .full d a ta → DefEq env d ta T →
    Infer env .full d b tb → DefEq env d tb T →
    Infer env .full d T sT → Red env d sT (.sort v) →
    (∀ φ : LevelParam → Nat, Level.eval φ v = Level.eval φ u) →
    PosHeadRed env d a b
  onDefEqClosed : ∀ {d : Nat} {a a' b b' ta tb : KExpr},
    isSortOrPi a = false →
    a.hasFvar = false → a.looseBVarsBounded 0 = true →
    b.hasFvar = false → b.looseBVarsBounded 0 = true →
    a'.hasFvar = false → a'.looseBVarsBounded 0 = true →
    b'.hasFvar = false → b'.looseBVarsBounded 0 = true →
    Infer env .full 0 a' ta → Red env 0 a' a →
    Infer env .full 0 b' tb → Red env 0 b' b →
    DefEq env 0 a' b' →
    PosHeadRed env d a b
  onRescueK : ∀ {d : Nat} {major tm tmaj fab tf : KExpr} {recName : KKey}
      {cv : ConstantVal .anon} {mI rP : Nat} {rl : RecRule .anon} {cvj : ConstantVal .anon}
      {cnP cnF : Nat} {T : KKey} {tus ust : List Level} {cvT : ConstantVal .anon}
      {caps : IndCaps .anon},
    env.find? recName = some (.recInfo cv mI rP [rl]) →
    rl.k = true →
    env.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
    (cvj.type.piResult).getAppFn = .const T tus →
    env.find? T = some (.indInfo cvT caps) →
    Infer env .io d major tm → Red env d tm tmaj →
    tmaj.getAppFn = .const T ust →
    cvj.levelParams.length = ust.length →
    cnP ≤ tmaj.getAppArgs.length →
    fab = Expr.mkAppN (.const rl.ctor ust) (tmaj.getAppArgs.take cnP) →
    fab.wscopedB d = true → fab.looseBVarsBounded 0 = true →
    fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true →
    Certs env d false (cvj.type.instantiateLevelParams cvj.levelParams ust)
      (tmaj.getAppArgs.take cnP) →
    Infer env .io d fab tf → DefEq env d tmaj tf →
    DefEq env d fab major →
    PosHeadRed env d major fab
  onRescueEta : ∀ {d : Nat} {major tm tmaj fab : KExpr} {recName : KKey}
      {cv : ConstantVal .anon} {mI rP : Nat} {rl : RecRule .anon} {cvj : ConstantVal .anon}
      {cnP cnF : Nat} {T : KKey} {tus ust : List Level} {cvT : ConstantVal .anon}
      {caps : IndCaps .anon},
    env.find? recName = some (.recInfo cv mI rP [rl]) →
    rl.eta = true →
    env.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
    (cvj.type.piResult).getAppFn = .const T tus →
    env.find? T = some (.indInfo cvT caps) →
    Infer env .io d major tm → Red env d tm tmaj →
    tmaj.getAppFn = .const T ust →
    tmaj.getAppArgs.length = caps.etaParams →
    ust.length = cvT.levelParams.length →
    capsNeverZero cvT.levelParams ust caps = true →
    fab = Expr.mkAppN (.const rl.ctor ust)
      (etaFabArgsE env T ust tmaj.getAppArgs major caps.etaFields) →
    fab.wscopedB d = true → fab.looseBVarsBounded 0 = true →
    fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true →
    Certs env d false (cvj.type.instantiateLevelParams cvj.levelParams ust)
      (etaFabArgsE env T ust tmaj.getAppArgs major caps.etaFields) →
    (towerSlotsAll env T caps.etaFields = false →
      EtaProjCerts env d T ust tmaj.getAppArgs major cvT.levelParams
        (List.range caps.etaFields)) →
    DefEq env d fab major →
    PosHeadRed env d major fab
  onRescueAnd : ∀ {d : Nat} {major tm tmaj fab tf : KExpr} {recName : KKey}
      {cv : ConstantVal .anon} {mI rP : Nat} {rl : RecRule .anon} {cvj : ConstantVal .anon}
      {cnP cnF : Nat} {tus ust : List Level} {cvT : ConstantVal .anon}
      {caps : IndCaps .anon},
    env.find? recName = some (.recInfo cv mI rP [rl]) →
    env.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
    (cvj.type.piResult).getAppFn = .const andName tus →
    env.find? andName = some (.indInfo cvT caps) →
    Infer env .io d major tm → Red env d tm tmaj →
    tmaj.getAppFn = .const andName ust →
    tmaj.getAppArgs.length = cnP →
    cvj.levelParams.length = ust.length →
    AndRescueSlotsSem env rl.ctor cnP ust →
    fab = Expr.mkAppN (.const rl.ctor ust)
      (tmaj.getAppArgs ++ [.proj andName 0 major, .proj andName 1 major]) →
    fab.wscopedB d = true → fab.looseBVarsBounded 0 = true →
    fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true →
    Certs env d false (cvj.type.instantiateLevelParams cvj.levelParams ust)
      (tmaj.getAppArgs ++ [.proj andName 0 major, .proj andName 1 major]) →
    Infer env .io d fab tf → DefEq env d tmaj tf →
    DefEq env d fab major →
    PosHeadRed env d major fab

/-- **G4.5a (`PosHeadRed.ofRed_with`)**: projects any `Ix.Kernel.Rules.Red env d e w` derivation
into `PosHeadRed env d e w`, handling all 20 standard head-reduction constructors natively and
delegating only the 5 reflection/rescue constructors to `PosHeadRedExtHooks`. -/
theorem posHeadRed_of_red_with {env : Env .anon} (hh : PosHeadRedExtHooks env)
    {d : Nat} {e w : KExpr} (hred : Red env d e w) :
    PosHeadRed env d e w := by
  match hred with
  | .refl => exact .refl
  | .trans h1 h2 => exact .trans (posHeadRed_of_red_with hh h1) (posHeadRed_of_red_with hh h2)
  | .appFn h => exact .appFn (posHeadRed_of_red_with hh h)
  | .projArg h => exact .projArg (posHeadRed_of_red_with hh h)
  | .appArg h => exact .appArg (posHeadRed_of_red_with hh h)
  | .betaGate hmb => exact .betaGate hmb
  | .beta hi hd => exact .beta hi hd
  | .delta hu => exact .delta hu
  | .deltaThm hf hl hfv hlb hi hd hit hs hz => exact .deltaThm hf hl hfv hlb hi hd hit hs hz
  | .eqProof hfn hfE hp hwp hbp hlp ha hda hb hdb hT hredT hvu =>
    exact hh.onEqProof hfn hfE hp hwp hbp hlp ha hda hb hdb hT hredT hvu
  | .defEqClosed hsp haf hab hbf hbb ha'f ha'b hb'f hb'b ha hra hb hrb hde =>
    exact hh.onDefEqClosed hsp haf hab hbf hbb ha'f ha'b hb'f hb'b ha hra hb hrb hde
  | .natLit hs => exact .natLit hs
  | .natZeroLit hs => exact .natZeroLit hs
  | .strLit hs => exact .strLit hs
  | .strLitFold hs => exact .strLitFold hs
  | .natSucc hs h hl => exact .natSucc hs (posHeadRed_of_red_with hh h) hl
  | .natPred hs h hl => exact .natPred hs (posHeadRed_of_red_with hh h) hl
  | .natOp hmem hs ha hla hb hlb hr =>
    exact .natOp hmem hs (posHeadRed_of_red_with hh ha) hla (posHeadRed_of_red_with hh hb) hlb hr
  | .natAddSucc hs ha => exact .natAddSucc hs ha
  | .natAddZero hs ha h hl => exact .natAddZero hs ha (posHeadRed_of_red_with hh h) hl
  | .proj hp hfn hi hlen hl hfire hc hcerts => exact .proj hp hfn hi hlen hl hfire hc hcerts
  | .iota hfn hrec hlen hl hm hmfn hc hrl hmlen hfire hlv hpar hc1 hc2 hres hidx =>
    exact .iota hfn hrec hlen hl (posHeadRed_of_red_with hh hm) hmfn hc hrl hmlen hfire hlv hpar hc1 hc2 hres hidx
  | .rescueK hrec hk hc hres hT hinf hredT hfn hl hle hfab hwf hlb hfl hcert hinfF hde1 hde2 =>
    exact hh.onRescueK hrec hk hc hres hT hinf hredT hfn hl hle hfab hwf hlb hfl hcert hinfF hde1 hde2
  | .rescueEta hrec heta hc hres hT hinf hredT hfn hlen hl hnz hfab hwf hlb hfl hcert hproj hde =>
    exact hh.onRescueEta hrec heta hc hres hT hinf hredT hfn hlen hl hnz hfab hwf hlb hfl hcert hproj hde
  | .rescueAnd hrec hc hres hT hinf hredT hfn hlen hl hslots hfab hwf hlb hfl hcert hinfF hde1 hde2 =>
    exact hh.onRescueAnd hrec hc hres hT hinf hredT hfn hlen hl hslots hfab hwf hlb hfl hcert hinfF hde1 hde2

/-- **G4.5b (`posHeadRed_of_scoped_whnf`)**: extracts a `PosHeadRed cS.env d te te'` derivation
directly from an observed `KernelWhnf::whnf` call via `Decl.scoped_core_whnf` and
`posHeadRed_of_red_with`. -/
theorem posHeadRed_of_scoped_whnf {cS : Core.ScopedCtx} {Γ : Nat → KExpr} {d : Nat}
    {rc types e r : SV} {h h' : Heap F} {te : KExpr}
    (hrc : Core.RCRep cS.t cS.lim h rc)
    (hty : Core.TypesRep cS.κ Γ h d types)
    (hsc : Core.GhostScoped Γ d)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hh : PosHeadRedExtHooks cS.env)
    (hobs : ObsCoreGood cS "KernelWhnf::whnf" [rc, e, types] h r h')
    (hte : Core.Tm cS.κ d Γ h 0 te e) :
    ∃ te', Core.Tm cS.κ d Γ h' 0 te' r ∧ PosHeadRed cS.env d te te' := by
  obtain ⟨te', htm', hred⟩ := scoped_whnf_rulesJ hrc hty hsc hef hlf hobs hte
  exact ⟨te', htm', posHeadRed_of_red_with hh hred⟩

/-- **G4.5c (Stage 3 WHNF transport glue)**: combines `MemberInertEnv cS.env ctx.names`
(from Section 2), `StoreClosed cS.env`, and `PosHeadRedExtHooks cS.env` to discharge both:
1. Member-free WHNF transport (`exprMentionsAny ctx.names e_raw = false → ...`) via
   `PosAugWhnf.hwhnfRed_pres_free` + `hwhnfRed_lift_free_oracle`;
2. Mentioning WHNF transport (`PosRelExact ctx e_raw e_nest → ...`) via
   `PosAugWhnf.whnfTransportMentioning_oracle`. -/
theorem stage3_whnf_transport_of_hooks {T : OracleTables} {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon}
    (hsClosed : StoreClosed cS.env)
    (hin : MemberInertEnv cS.env ctx.names)
    (hh : PosHeadRedExtHooks cS.env)
    (hpinFree : ∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
      rulesJ.whnf cS.env d_circ e_raw w_raw →
      exprMentionsAny ctx.names e_raw = false →
      e_nest = e_raw.renFV (posLiftRen ctx) →
      T.wh cS.env dep e_nest = some (w_raw.renFV (posLiftRen ctx)))
    (hpinMent : ∀ {d_circ dep : Nat} {w_raw e_nest w_nest : KExpr},
      rulesJ.whnf cS.env dep e_nest w_nest →
      PosRel ctx d_circ dep w_raw w_nest →
      T.wh cS.env dep e_nest = some w_nest) :
    (∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
      rulesJ.whnf cS.env d_circ e_raw w_raw →
      exprMentionsAny ctx.names e_raw = false →
      PosRel ctx d_circ dep e_raw e_nest →
      e_nest = e_raw.renFV (posLiftRen ctx) →
      ∃ w_nest, (oracleOps T).whnf cS.env dep e_nest = .ok w_nest ∧
        PosRel ctx d_circ dep w_raw w_nest) ∧
    (∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
      PosTargetCerts cS.env ctx d_circ dep →
      ctx.nP ≤ d_circ →
      d_circ + ctx.names.length = dep →
      rulesJ.whnf cS.env d_circ e_raw w_raw →
      PosRelExact ctx e_raw e_nest →
      ∃ w_nest, (oracleOps T).whnf cS.env dep e_nest = .ok w_nest ∧
        PosRel ctx d_circ dep w_raw w_nest) := by
  refine ⟨?_, ?_⟩
  · intro d_circ dep e_raw w_raw e_nest hred hfree hrel heq
    have hphr := posHeadRed_of_red_with hh hred
    have ⟨hwFree, _, _⟩ := hwhnfRed_pres_free hsClosed hin hrel heq hfree hphr
    exact hwhnfRed_lift_free_oracle hrel hwFree (hpinFree hred hfree heq)
  · intro d_circ dep e_raw w_raw e_nest hcerts hnp hdep hred hrel
    have hphr := posHeadRed_of_red_with hh hred
    exact whnfTransportMentioning_oracle hin hcerts hnp hdep hrel hphr
      (fun w_nest hr hrel' => hpinMent (w_raw := w_raw) hr hrel')

/-! ## Section 6: Axiom guards -/

#guard_kernel_axioms IxVM_A.Ordinary.blockNestCtx_fields
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.piBinders_length_of_stripPis
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.piBinders_length_of_stripPis_sort
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockPeerMeta_of_blockIndsRunJ
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.exprMentionsAny_false_of_constsResolve_fresh
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.consBlockInds_find?_nonInd
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.memberInert_builtins_isRole
  [propext]
#guard_kernel_axioms IxVM_A.Ordinary.memberInertEnv_of_blockIndsRunJ
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.builtinsDisjoint_of_nonRole
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hasLooseBVar_abstract1_of_false
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.exprHasFVar_abstract1_false
  [propext]
#guard_kernel_axioms IxVM_A.Ordinary.hasLooseBVar_false_of_looseBVarsBounded
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.closeTelescope_hasLooseBVar_false
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.closeTelescope_exprHasFVar_false
  [propext]
#guard_kernel_axioms IxVM_A.Ordinary.stripPis_abstract1
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stripPis_closeTelescope_succ
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.structUsedLater_closeTelescope_false
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.FieldsPosOk.openPis_and_lengths
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.fieldOrder_guard_false_of_fieldsPosOk
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.getAppFn_of_openPisAtFvars_stripPis
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.nestResHead_of_fieldsPosOk
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.findIdx?_eq_some_of_nodup
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.findIdx?_eq_none_of_not_mem
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classMajorOk_member
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classMajorOk_outside_of_auxClasses
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classMajorOk_motiveKeys
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.outsideSeed_ok_of_auxCtors
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.posHeadRed_of_whnf_value
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.posHeadRed_of_red_with
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.posHeadRed_of_scoped_whnf
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage3_whnf_transport_of_hooks
  [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
