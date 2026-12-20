import IxVM_A_Refinement.Ordinary.OrdinaryStageHooks
import IxVM_A_Refinement.Ordinary.Stage12Closure
import IxVM_A_Refinement.Ordinary.Stage3Closure
import IxVM_A_Refinement.Ordinary.Stage4Closure

/-! # Closed Stage-Hook Assembly (`OrdinaryStageHooksClosed`)

Wires `Stage12Closure`, `Stage3Closure`, and `Stage4Closure` into the `OrdinaryStageHooks`
family-step pipeline to eliminate residual obligations across Item 7, Stage 1/2, Stage 3, and
Stage 4. -/

universe u

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 120000

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Core (W KExpr KKey KLevel addrTy addrListEnum ixAddr ScopedCtx)
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList)
open IxVM.Refinement.Typing
open IxVM.Refinement.Decl.Uniform
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model
open Ix.Kernel.Inductives.Gate (CtorRecord)
open Declared (Member Eliminator FieldRow)

/-! ## Section 1: Item 7 Closures (`husedRecLogic` & `hauxTargetAgree`) -/

private theorem hasFvar_false_of_annot_zero_cl {env : Env .anon} {e e' : Expr .anon}
    (h : rulesJ.annot env 0 e e') (hfv : e.hasFvar = false) : e'.hasFvar = false := by
  have h1 : ∀ (x : Expr .anon), x.WScoped 0 ↔ x.hasFvar = false := by
    intro x
    induction x with
    | bvar _ | sort _ | const _ _ | lit _ => simp [Expr.WScoped, Expr.hasFvar]
    | fvar _ _ => simp [Expr.WScoped, Expr.hasFvar]
    | app f a ihf iha => simp [Expr.WScoped, Expr.hasFvar, ihf, iha]
    | lam t b _ iht ihb | forallE t b _ iht ihb => simp [Expr.WScoped, Expr.hasFvar, iht, ihb]
    | letE t v b _ iht ihv ihb => simp [Expr.WScoped, Expr.hasFvar, iht, ihv, ihb, and_assoc]
    | proj _ _ s ihs => simp [Expr.WScoped, Expr.hasFvar, ihs]
  exact (h1 e').mp (Ix.Kernel.Model.annot_wscoped h ((h1 e).mpr hfv))

private theorem heap_extends_snoc_cl {h h' : Heap F} {v : SV}
    (heq : h' = h ++ [v]) : Heap.Extends h h' := by
  subst heq
  exact ⟨[v], rfl⟩

private theorem clearLim_cl {t : RoleTable} {bAddr : _root_.Address} {lim : Option Nat}
    {rc clean : SV} {h m : Heap F} {cs : List (Call F)}
    (context : Claim.RCLimRep t bAddr lim h rc)
    (strip : ObsFn W "KernelRoles::role_ctx_without_axioms" [rc] h clean m cs) :
    clean = rc := by
  obtain ⟨_, _, ⟨_, _, _, ld⟩ | ⟨_, ld⟩⟩ := context.cases
  all_goals
    cases Obs.«KernelRoles::role_ctx_without_axioms».obs strip <;> first
      | assumption
      | rename_i last; simp_all

/-- **Item 7a closure (`husedRecLogic`)**: discharges `∀ x, UsedRef E₀ rb x → ¬ OutsideLogicAt E₀ x`
directly from `OrdinaryGateTrace`, `LoadedReads.RunStore`, and covered-role safety `hcovSafe`,
by unwinding `KernelModeled::check_family_refs` from `htrace.obsFam` and invoking
`Stage4Closure.usedRecLogic_of_check_family_refs`. -/
theorem usedRecLogic_of_ordinaryGateTrace
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {lim : Option Nat}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hS : LoadedReads.RunStore calls E₀)
    (hcovSafe : ∀ x, Claim.CoveredAt t lim x → ¬ OutsideLogicAt E₀ x) :
    ∀ x, Typing.UsedRef E₀ rb x → ¬ OutsideLogicAt E₀ x := by
  match Obs.«KernelModeled::check_family».obs htrace.obsFam with
  | .run (m_iqndlvvs := m_preSeg) (m_datanwab := m_postSeg) (m_rxbgpaux := m_refs)
      (cs_ssgrvicb := csRefs)
      (ev_spdgszmw := obsClean) (ev_yqjbwijz := obsOrder) (ev_tffdhkaf := obsLoad)
      (ev601 := obsLenMembers) (ev634 := obsIndcCount) (ev664 := obsNparams)
      (ev_fhwfbkbu := obsOrigAddrs) (ev_srfmazjk := obsNoTypeRole)
      (ev_khhwlndz := obsBlockElim) (ev_gewhgzoi := obsOriginals)
      (ev_yqufphbw := obsFamilyRecs) (ev_sxtmabtd := obsFlatBlock)
      (ev_pwnldugi := obsNestedAux) (ev_wgrdxpxq := obsLenFlat)
      (ev_dowjzuoi := obsLt1) (ev_qpbvzkmv := obsLenRecs)
      (ev_ursqbimm := obsNoRole) (ev_dhyobyei := obsFirst)
      (hm_vjnynkbf := allocNilLvl) (ev_hfldupyl := obsBlockLevel)
      (hm_mpzffpar := allocNilParams) (ev_jklmnquz := obsPeelParams)
      (sg_amvlpzzv := segClasses) (ev_vyyljjue := obsLenClasses)
      (ev_fjigjolm := obsAuxClasses) (ev_txlftlfq := obsFamilyRefs) (hc1474 := hcs) .. =>
    have hrcMid : Claim.RCLimRep t htrace.bAddr lim htrace.hMid htrace.rcBlk :=
      htrace.rcLimRep.mono htrace.locExt
    have hcleanEq := clearLim_cl hrcMid obsClean
    have hExtSeg : Heap.Extends m_preSeg m_postSeg := by
      match segClasses with
      | .n0 (he_mbothnfu := he) .. => rw [he]
      | .other (ev_dnmtlibl := evS) .. => exact evS.heap_extends
    have hExtToRefs : Heap.Extends htrace.hMid m_refs :=
      obsClean.heap_extends.trans <| obsOrder.heap_extends.trans <| obsLoad.heap_extends.trans <|
      obsLenMembers.heap_extends.trans <| obsIndcCount.heap_extends.trans <|
      obsNparams.heap_extends.trans <| obsOrigAddrs.heap_extends.trans <|
      obsNoTypeRole.heap_extends.trans <| obsBlockElim.heap_extends.trans <|
      obsOriginals.heap_extends.trans <| obsFamilyRecs.heap_extends.trans <|
      obsFlatBlock.heap_extends.trans <| obsNestedAux.heap_extends.trans <|
      obsLenFlat.heap_extends.trans <| obsLt1.heap_extends.trans <|
      obsLenRecs.heap_extends.trans <| obsNoRole.heap_extends.trans <|
      obsFirst.heap_extends.trans <| (heap_extends_snoc_cl allocNilLvl).trans <|
      obsBlockLevel.heap_extends.trans <| (heap_extends_snoc_cl allocNilParams).trans <|
      obsPeelParams.heap_extends.trans <| hExtSeg.trans <|
      obsLenClasses.heap_extends.trans obsAuxClasses.heap_extends
    have hrcRefs : Claim.RCLimRep t htrace.bAddr lim m_refs _ :=
      hcleanEq.symm ▸ hrcMid.mono hExtToRefs
    have hbaseRefs : Core.BaseSeams.addr m_refs htrace.ptrBlk A :=
      ⟨htrace.b₀, Bytes.repAddressRef_heapMono₂ addrTy (htrace.locExt.trans hExtToRefs) htrace.ownerRef,
        htrace.ownerEq⟩
    have hlocRefs : Core.BaseSeams.addr m_refs htrace.locator rb :=
      ⟨htrace.bRec, Bytes.repAddressRef_heapMono₂ addrTy hExtToRefs htrace.recRef, htrace.recEq⟩
    have hsubRefs : ∀ cl ∈ csRefs, cl ∈ calls :=
      fun cl hcl => htrace.subFam cl (by rw [hcs]; simp [hcl])
    exact usedRecLogic_of_check_family_refs hS hrcRefs hbaseRefs hlocRefs hsubRefs obsFamilyRefs hcovSafe

/-! ## Section 2: Stage 1 & Stage 2 `NewLoads` Closures (`Stage12Closure`) -/

private theorem not_hashConflict_of_runStore_cl {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) : ¬ HashConflict calls := by
  rintro ⟨_, _, hx, hy, hne, heq⟩
  exact hne (hS.hashed_inj hx hy heq)

private theorem same_bytes_of_noConflict_cl {calls : List (Call F)} {b₁ b₂ : ByteArray}
    (unique : ¬ HashConflict calls) (h₁ : Hashed calls b₁) (h₂ : Hashed calls b₂)
    (heq : _root_.Address.blake3Pure b₁ = _root_.Address.blake3Pure b₂) : b₁ = b₂ := by
  by_contra hne
  exact unique ⟨b₁, b₂, h₁, h₂, hne, heq⟩

private theorem declaredMembers_length_cl {t : RoleTable} {env : Ixon.Env} {a : _root_.Address}
    {source : Ixon.Constant} {members : Array Ixon.MutConst} :
    ∀ {i : Nat} {inds : List Ixon.Inductive} {rows : List (List (CtorRecord .anon))}
      {data : List Member},
      Declared.DeclaredMembers t env a source members i inds rows data →
      inds.length = data.length ∧ rows.length = data.length := by
  intro i inds rows data hdecl
  induction hdecl with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2]⟩

private theorem declaredMembers_getElem_cl {t : RoleTable} {env : Ixon.Env} {a : _root_.Address}
    {source : Ixon.Constant} {members : Array Ixon.MutConst} :
    ∀ {i : Nat} {inds : List Ixon.Inductive} {rows : List (List (CtorRecord .anon))}
      {data : List Member},
      Declared.DeclaredMembers t env a source members i inds rows data →
      ∀ {k : Nat} {m : Member}, data[k]? = some m →
        ∃ ind ty xs, inds[k]? = some ind ∧
          m = Declared.fromRecord t a (i + k) ind ty xs ∧
          (exprReader t (fun x => env.blobs.get? x) source id
            (blockSelf t a members)).read ind.typ = .ok ty ∧
          ind.ctors.toList.mapM (ctorWireAt t (fun x => env.blobs.get? x) a source members) =
            some xs := by
  intro i inds rows data hdecl
  induction hdecl with
  | nil => intro k m hk; simp at hk
  | @cons i ind inds ty row rows data' hty hrow hrest ih =>
    intro k m hk
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      exact ⟨ind, ty, row, rfl, by simpa using hk.symm, hty, hrow⟩
    | succ k' =>
      obtain ⟨ind', ty', xs', hind, hm, hty', hxs'⟩ := ih (by simpa using hk)
      refine ⟨ind', ty', xs', by simpa using hind, ?_, hty', hxs'⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hm

private theorem mapM_option_length_cl {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], _, h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; rw [← h]; rfl
  | x :: xs, _, h => by
    rw [List.mapM_cons] at h
    cases hfx : f x with
    | none => rw [hfx] at h; cases h
    | some y =>
      rw [hfx] at h
      cases hxs : xs.mapM f with
      | none => rw [hxs] at h; cases h
      | some ys' =>
        rw [hxs] at h
        simp only [bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        exact congrArg Nat.succ (mapM_option_length_cl hxs)

private theorem fresh_of_consBlockInds_not_mem_cl {p₁ : BlockShape .anon} {isRec : Bool}
    {env : Env .anon} {k : Key .anon} :
    ∀ (cvTas : List (ConstantVal .anon)) (i : Nat),
      env.find? k = none → (∀ cv ∈ cvTas, cv.name ≠ k) →
      (consBlockInds p₁ isRec cvTas i env).find? k = none
  | [], _, h0, _ => h0
  | cv :: rest, i, h0, hne => by
    unfold consBlockInds
    apply fresh_of_consBlockInds_not_mem_cl rest (i + 1)
    · rw [Env.find?_cons]
      have hne0 : (ConstantInfo.indInfo cv (blockCapsAt p₁ i isRec)).name ≠ k :=
        hne cv List.mem_cons_self
      simp [hne0, h0]
    · exact fun x hx => hne x (List.mem_cons_of_mem _ hx)

private theorem traversal_cons_sub_cl {calls : List (Call F)} {ind : Ixon.Inductive}
    {xrc xni xblk : SV} {k c : Nat} {h : Heap F}
    (step : Traversal calls ind xrc xni xblk k c h)
    (left : c < ind.ctors.size) (small : ind.ctors.size < 72057594037927936) :
    ∃ ptr ty blk i nf m cs before after output checks tail,
      (∃ valr valh valcs m',
        Heap.Extends m m' ∧
        (⟨"KernelCheck::validate_expr_well_scoped",
          [ty, .field 0, .field (ind.lvls.toNat : F)], m'⟩ : Call F) ∈ calls ∧
        ObsFn W "KernelCheck::validate_expr_well_scoped"
          [ty, .field 0, .field (ind.lvls.toNat : F)] m' valr valh valcs) ∧
      (∀ cl ∈ cs, cl ∈ calls) ∧
      ObsFn W "Ingress::get_ci_cprj" [xblk, .field (k : F), .field (c : F)] h ptr m cs ∧
      loadValue m ptr = .ok (.construct Core.kciEnum "Ctor"
        [.field (ind.lvls.toNat : F), ty, blk, i, .field (c : F), .field (ind.params.toNat : F),
          nf, .field 0]) ∧
      Heap.Extends m before ∧
      (∀ cl ∈ checks, cl ∈ calls) ∧
      ObsFn W "KernelCheck::check_ctor_return_type"
        [ty, .field (ind.params.toNat : F), xni, nf, .field (ind.lvls.toNat : F),
          xblk, .field (k : F)] before output after checks ∧
      Heap.Extends after tail ∧
      Traversal calls ind xrc xni xblk k (c + 1) tail := by
  obtain ⟨r, h', cs, sub, matched⟩ := step
  match Obs.«KernelCheck::check_modeled_ctors».obs matched with
  | .n0 (op17 := op) .. =>
    have := binop_sub_eq_zero_nat (by omega) (by omega) op
    omega
  | .other (m319 := m3) (m387 := m3a) (ev49 := load) (ld43 := ld) (ev154 := address)
      (heq233 := ci) (heq261 := nl) (heq289 := np) (heq317 := safe)
      (ev331 := val) (hm395 := alloc) (ev368 := sort) (ev412 := safety) (ev442 := result)
      (ev512 := projA) (ev561 := roleA) (op669 := stepUp) (ev590 := rest) (hc671 := hc) .. =>
    rw [ci, nl, np, safe] at ld
    rw [np] at result
    have extra : Heap.Extends m3 m3a := by rw [alloc]; exact Heap.Extends.snoc _ _
    have bumped : (Aiur.Value.field ((c : F) + 1) : SV) = .field ((c + 1 : Nat) : F) := by
      push_cast; rfl
    have next : Except.ok _ = Except.ok (Aiur.Value.field ((c + 1 : Nat) : F) : SV) :=
      stepUp.symm.trans (by simp [Aiur.evalBinOp, bumped])
    rw [Except.ok.inj next] at rest
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, _, _, _, address.heap_extends, sub _ (by rw [hc]; simp), val⟩,
      fun _ hm => sub _ (by rw [hc]; simp [hm]), load, ld,
      address.heap_extends.trans <| val.heap_extends.trans <| extra.trans <|
        sort.heap_extends.trans safety.heap_extends,
      fun _ hm => sub _ (by rw [hc]; simp [hm]), result,
      projA.heap_extends.trans roleA.heap_extends,
      ⟨_, _, _, fun _ hm => sub _ (by rw [hc]; simp [hm]), rest⟩⟩

private theorem traversal_ctor_closed_cl {calls : List (Call F)}
    {t : RoleTable} {blob : _root_.Address → Option ByteArray} {ba : Bytes.Address}
    {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {k : Nat} {ind : Ixon.Inductive}
    {xrc xni xblk : SV} {bytes : ByteArray}
    (ht : t.check = .ok ())
    (hS : BlobCoverage calls blob) (hbd : Bounded calls) (unique : ¬ HashConflict calls)
    (hash : Hashed calls bytes) (owner : _root_.Address.blake3Pure bytes = ixAddr ba)
    (hcb : Ixon.deConstantExact bytes = .ok cb) (hms : cb.info = .muts ms)
    (hk : ms[k]? = some (.indc ind))
    (hk56 : k < 72057594037927936) (hnc56 : ind.ctors.size < 72057594037927936)
    (hnl32 : ind.lvls.toNat < 4294967296) (_hnp56 : ind.params.toNat < 72057594037927936) :
    ∀ (rem c : Nat), c + rem = ind.ctors.size →
      ∀ {h : Heap F}, Bytes.RepAddressRef addrTy h ba xblk →
        Traversal calls ind xrc xni xblk k c h →
        ∀ j, c ≤ j → ∀ (ct : Ixon.Constructor), ind.ctors[j]? = some ct →
          ∃ declared,
            (exprReader t blob cb id (blockSelf t (ixAddr ba) ms)).read ct.typ = .ok declared ∧
            declared.looseBVarsBounded 0 = true ∧
            declared.allLevelParamsDefined (List.range ct.lvls.toNat) = true ∧
            ct.cidx.toNat = j := by
  intro rem
  induction rem with
  | zero =>
    intro c hc _ _ _ j hj ct hct
    have hlt := (Array.getElem?_eq_some_iff.mp hct).1
    omega
  | succ rem ih =>
    intro c hc h rba ev j hj ct hct
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, _, _, _, moved, child, validate⟩, sub1, evc, ldc, before,
      _, evret, tail, rest⟩ := traversal_cons_sub_cl ev (by omega) hnc56
    obtain ⟨ext1, -, -, _, cb', ms', ind', ct', blobs, _, hhB, haB, hdeB, -, hms',
      hind', hct', hhp, hld, hraw, _⟩ :=
      Ingress.get_ci_cprj_origin_spec (RomBound.bounded_mono hbd sub1) rba evc
    have hcb_eq : cb' = cb := by
      have eq := haB.trans owner.symm
      have same := same_bytes_of_noConflict_cl unique (Core.hashed_mono sub1 hhB) hash eq
      rw [same] at hdeB
      exact Except.ok.inj (hdeB.symm.trans hcb)
    subst cb'
    have hms_eq := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
    subst ms'
    rw [Ingress.val_cast_u56_ing hk56, Array.getElem?_toList, hk] at hind'
    injection hind' with hi_mc
    injection hi_mc with hi_eq
    subst ind'
    rw [Ingress.val_cast_u56_ing (by omega : c < 72057594037927936)] at hct'
    rw [hld] at ldc
    injection ldc with hv
    obtain ⟨hcnl, hcidx, hcnp, _, -, tyPtr, _, _, -, -, hshape, raw⟩ := hraw
    rw [hshape] at hv
    injection hv with _ _ args
    injection args with h1 args
    injection args with h2 args
    subst h2
    injection args with _ args
    injection args with _ args
    injection args with h5 _
    have nlEq : ct'.lvls.toNat = ind.lvls.toNat :=
      Ingress.natCast_inj_56 (by omega) (by omega) (Aiur.Value.field.inj h1)
    have cidxEq : ct'.cidx.toNat = c :=
      Ingress.natCast_inj_56 hcidx (by omega) (Aiur.Value.field.inj h5)
    have after := ext1.trans <| before.trans <| evret.heap_extends.trans tail
    by_cases hjeq : j = c
    · subst hjeq
      have hctEq : ct = ct' := by
        rw [Array.getElem?_toList] at hct'
        exact Option.some.inj (hct.symm.trans hct')
      subst hctEq
      have covered : ∀ x bs, (x, bs) ∈ blobs → blob x = some bs := by
        intro x bs mem
        obtain ⟨hashed, address⟩ := hhp (x, bs) mem
        have store := hS bs (Core.hashed_mono sub1 hashed)
        rwa [address] at store
      obtain ⟨declared, read⟩ := LoadedReads.exprReader_read_ok ht raw
        (LoadedReads.blockSelf_ok t (ixAddr ba) ms) covered
      rw [← nlEq] at validate child
      obtain ⟨_, bound, defined⟩ :=
        Assembly.validate_expr_well_scoped_spec hbd hcnl raw moved read validate child
      exact ⟨declared, read, bound, defined, cidxEq⟩
    · exact ih (c + 1) (by omega) (Bytes.repAddressRef_heapMono₂ addrTy after rba) rest j
        (by omega) ct hct

private theorem declared_ctor_cidx_and_fields_cl
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c : Ixon.Constant} {lim : Option Nat}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {members : Array Ixon.MutConst}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (ht : t.check = .ok ())
    (hb₀ : ixAddr b₀ = A)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (hmuts : c.info = .muts members) :
    ∀ (j : Nat) (m : Member) (ind : Ixon.Inductive) (k : Nat) (fr : FieldRow),
      (m0 :: dataRest)[j]? = some m →
      members[j]? = some (.indc ind) →
      m.ctors[k]? = some fr →
      ∃ hkLt : k < ind.ctors.size,
        fr.cv.name = keyOf t (Core.cprjAddr (ixAddr b₀) j k) ∧
        fr.raw.fields = (ind.ctors[k]'hkLt).fields.toNat := by
  have unique : ¬ HashConflict calls := not_hashConflict_of_runStore_cl hS
  have horigRows := originalRows hbound htrace.subFam
    (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.obsFam
  have hchkOrig := OriginalRows.checked hbound horigRows unique
  obtain ⟨_, cA, msA, cleanA, _, _, hashA, keyA, deA, mutsA, _, smallA, _, everyA⟩ := hchkOrig
  have hrecA_tr : recordOf E₀ (ixAddr htrace.b₀) = some c := by rw [htrace.ownerEq]; exact hrecA
  have hcAEq : cA = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hashA keyA deA
  subst cA
  have hmsAEq : msA = members := Ixon.ConstantInfo.muts.inj (mutsA.symm.trans hmuts)
  subst msA
  obtain ⟨source, members', _, inds, _, _, _, _, _, _, _,
    hsrcR, hmutsR, _, horderR, _, _, _, _, _, _, _, _, _, _, hdeclR, _, _, _, _, _⟩ := hread
  have hsrcEq : source = c := Option.some.inj (hsrcR.symm.trans (hb₀ ▸ hrecA))
  subst source
  have hms'Eq : members' = members := Ixon.ConstantInfo.muts.inj (hmutsR.symm.trans hmuts)
  subst members'
  intro j m ind k fr hj hmsJ hk
  obtain ⟨ind', _, xs, hindJ, hmEq, _, hxs⟩ := declaredMembers_getElem_cl hdeclR hj
  have hmsJ' : members[j]? = some (.indc ind') := by
    rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
  have hindEq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hmsJ'.symm.trans hmsJ))
  subst ind'
  have hchk := everyA j ind hmsJ
  obtain ⟨_, rfl, rfl, hnl, hp, _, hc, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, base, child, constructors⟩ := hchk
  have hjLtM : j < members.size := (Array.getElem?_eq_some_iff.mp hmsJ).1
  have htr : Traversal calls ind cleanA (.field (ind.indices.toNat : F)) htrace.ptrBlk j 0 _ :=
    ⟨_, _, _, child, by simpa using constructors⟩
  have hlenXs : xs.length = ind.ctors.size := by
    simpa [Array.length_toList] using mapM_option_length_cl hxs
  have hkLt : k < ind.ctors.size := by
    have hkM : k < m.ctors.length := (List.getElem?_eq_some_iff.mp hk).1
    rw [hmEq] at hkM
    simp only [Declared.fromRecord, Declared.fieldRows, List.length_map, hlenXs] at hkM
    exact hkM
  have hctK : ind.ctors[k]? = some (ind.ctors[k]'hkLt) := Array.getElem?_eq_getElem hkLt
  obtain ⟨_, _, _, _, hcidxEq⟩ :=
    traversal_ctor_closed_cl ht hS.blobs hbound unique hashA keyA deA mutsA hmsJ
      (by omega) hc hnl hp ind.ctors.size 0 (Nat.zero_add _) base htr k (Nat.zero_le _)
      (ind.ctors[k]'hkLt) hctK
  rw [hmEq] at hk
  simp only [Declared.fromRecord, Declared.fieldRows, List.getElem?_map] at hk
  cases hxk : xs[k]? with
  | none => rw [hxk] at hk; cases hk
  | some cr =>
    rw [hxk] at hk
    simp only [Option.map_some, Option.some.injEq] at hk
    have hwire : ∀ (as : List Ixon.Constructor) (bs : List (CtorRecord .anon)),
        as.mapM (ctorWireAt t (fun x => E₀.blobs.get? x) (ixAddr b₀) c members) = some bs →
        ∀ (i : Nat) a b, as[i]? = some a → bs[i]? = some b →
        ctorWireAt t (fun x => E₀.blobs.get? x) (ixAddr b₀) c members a = some b := by
      intro as
      induction as with
      | nil => intro _ _ _ _ _ ha; simp at ha
      | cons a₀ as ih =>
        intro bs hmap i a b ha hb
        rw [List.mapM_cons] at hmap
        cases hf : ctorWireAt t (fun x => E₀.blobs.get? x) (ixAddr b₀) c members a₀ with
        | none => rw [hf] at hmap; cases hmap
        | some b₀' =>
          rw [hf] at hmap
          cases hr : as.mapM (ctorWireAt t (fun x => E₀.blobs.get? x) (ixAddr b₀) c members) with
          | none => rw [hr] at hmap; cases hmap
          | some bs' =>
            rw [hr] at hmap
            simp only [bind, Option.bind, pure, Option.some.injEq] at hmap
            subst hmap
            cases i with
            | zero =>
              have ea := Option.some.inj ha
              have eb := Option.some.inj hb
              subst ea eb; exact hf
            | succ i' => exact ih bs' hr i' a b (by simpa using ha) (by simpa using hb)
    have hctList : ind.ctors.toList[k]? = some (ind.ctors[k]'hkLt) := by
      rw [Array.getElem?_toList]; exact hctK
    have hw := hwire ind.ctors.toList xs hxs k (ind.ctors[k]'hkLt) cr hctList hxk
    unfold ctorWireAt at hw
    simp only [Option.map_eq_some_iff] at hw
    obtain ⟨tyC, _, hcrEq⟩ := hw
    refine ⟨hkLt, ?_, ?_⟩
    · rw [← hk, ← hcrEq]
      simp [FieldRow.cv, Reader.ctorRecordOf, hcidxEq, Core.cprjAddr, Core.projAddr, ctorAddr, constructorProjection]
    · rw [← hk, ← hcrEq]; rfl

/-- **Closed Stage 1 `NewLoads` discharge** using `ScopedLiftInstances.newLoads_consBlockInds_narrow`
and `Stage12Closure` (`hheld_of_runStore`, `hmodeled_of_famCallsModeled_gate`,
`hnonRec_narrow_discharge`). Eliminates `hheld`, `hmodeled`, and `hnonRec` completely. -/
theorem ordinaryNewLoads1_discharge_closed
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c : Ixon.Constant} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat}
    {env : Env .anon} {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hbound : Bounded calls)
    (hnoCol : ¬ View.HashedCollision { env := E₀ } [] calls)
    (hobs : ∀ fname args h, (⟨fname, args, h⟩ : Call F) ∈ calls →
      ∃ r h' cs, (∀ c' ∈ cs, c' ∈ calls) ∧ ObsFn W fname args h r h' cs)
    (hfamMod : FamCallsModeled calls)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hb₀ : ixAddr b₀ = A) (hbRec : ixAddr bRec = rb)
    (hfreshA : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (hlf : Core.ScopedLoadFacts (ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩))
    (hnoProjAllowed : ∀ (bp : SV) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (i : F),
      ObsFn W "KernelModeled::proj_allowed_at" [bp, .field i] h (.field 1) h' cs →
      ¬ View.HashedCollision { env := E₀ } [] cs → Bounded cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ →
      ZMod.val i < (m0 :: dataRest).length → False)
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)}
    (hparts : blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀)
    (hInd : BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀)
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env) cvTas p₁)
    (hpMembers : p₀.members = (m0 :: dataRest).map Member.shape)
    (hpNP : p₀.nP = m0.raw.params)
    (hformerAligned : FormerCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) cvTas) :
    let cS : ScopedCtx := ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩
    let isRec := blockRawRec p₀
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    ∀ added : List (ConstantInfo .anon),
      env₁ = ⟨added ++ cS.env.consts⟩ →
      (∀ ci ∈ added, ∃ cv ∈ cvTas, ∃ caps, ci = .indInfo cv caps) →
      NewLoads (liftScopedCtx cS ⟨added ++ cS.env.consts⟩) added := by
  intro cS isRec env₁
  have hroute : Route.blockRoute E₀ A = some true :=
    blockRoute_true_of_famCallsModeled_gate htrace.callMem htrace.ownerRef htrace.ownerEq
      hnoCol hbound hcov hobs hfamMod
  have hheld := hheld_of_runStore hS
  have hmodeled := hmodeled_of_blockRoute_true (hb₀.symm ▸ hroute)
  have hrecA' : recordOf E₀ (ixAddr b₀) = some c := hb₀ ▸ hrecA
  have hFamRec' : OrdinaryFamRecRecord E₀ (ixAddr bRec) crb rs := hbRec ▸ hFamRec
  have hmembersA' : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr (ixAddr b₀) i m) = some (memberProjection (ixAddr b₀) i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr (ixAddr b₀) i j) = some (constructorProjection (ixAddr b₀) i j) := by
    simpa only [hb₀] using hmembersA
  obtain ⟨_, _, hmemLt, hctorLt, hrecLt, _⟩ :=
    readsBlock_syntactic_facts htrace hrecA hFamRec hS hbound ht hb₀ hbRec hread
  have hblockNd := declaredBlock_names_nodup htwf hread hrecA' hFamRec' hmemLt hctorLt hrecLt hmembersA'
  have hshapeOk := blockShape?_inv (blockParts?_inv hparts)
  obtain ⟨_, _, _, hresM0, _, hresC0, _⟩ := hshapeOk
  have hresC_mem : ∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors, reservedBasisNames.contains ct.key = false := by
    intro m hm ct hct
    have hms : m.shape ∈ p₀.members := by rw [hpMembers]; exact List.mem_map_of_mem hm
    have hcAll : (ct.cv, ct.raw.fields) ∈ p₀.allCtors := by
      unfold BlockShape.allCtors
      exact List.mem_flatten.mpr ⟨m.shape.ctors, List.mem_map_of_mem hms,
        List.mem_map.mpr ⟨ct, hct, rfl⟩⟩
    exact (hresC0 _ hcAll).2
  obtain ⟨_, hnP56, hmemBds⟩ :=
    stage2_member_bounds_and_traces htrace hrecA hS hbound hresC_mem hb₀ hread
  obtain ⟨_, ⟨s0, ss0, hp1Eq⟩, hcvNames, _⟩ := blockIndsRunJ_freshAt hInd
  have hp1Members : p₁.members = (m0 :: dataRest).map Member.shape := by
    rw [hp1Eq, BlockShape.withSorts_members]; exact hpMembers
  have hp1NP : p₁.nP = m0.raw.params := by
    rw [hp1Eq, BlockShape.withSorts_nP]; exact hpNP
  have hcvLen : cvTas.length = p₁.members.length := by
    have h1 := congrArg List.length hcvNames
    simp only [List.length_map] at h1
    rw [hp1Members, ← hpMembers]; exact h1
  have hcvLenData : cvTas.length = (m0 :: dataRest).length := by
    rw [hcvLen, hp1Members, List.length_map]
  have hcvNamesData : cvTas.map (·.name) = (m0 :: dataRest).map Member.key := by
    rw [hcvNames]; change p₀.members.map (·.cvT.name) = _; rw [hpMembers, List.map_map]; rfl
  have hmemNd : ((m0 :: dataRest).map Member.key).Nodup := by
    unfold Declared.block at hblockNd
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
    simpa [List.map_map, Function.comp_def, Member.cv, ConstantInfo.name, ConstantInfo.toConstantVal]
      using hblockNd.1.1
  have hnd : (cvTas.map (·.name)).Nodup := by rw [hcvNamesData]; exact hmemNd
  have hreadCopy := hread
  obtain ⟨_, hfirst0, hmemFields, _⟩ := readsBlock_member_ctor_fields hread
  obtain ⟨_, hnP0⟩ := hfirst0 m0 rfl
  obtain ⟨source, members, first, inds, _, _, _, _, _, _, _,
    hsrcR, hmutsR, _, horderR, _, _, _, _, _, _, _, _, _, _, hdeclR, _, _, _, _, _⟩ := hread
  have hsrcEq : source = c := Option.some.inj (hsrcR.symm.trans hrecA')
  subst source
  have hctorKeyFields := declared_ctor_cidx_and_fields_cl htrace hrecA hS hbound ht hb₀ hreadCopy hmutsR
  have hmemAddr : ∀ j (hj : j < cvTas.length),
      (cvTas[j]'hj).name = keyOf cS.t (Core.iprjAddr (ixAddr b₀) j) := by
    intro j hj
    have hjD : j < (m0 :: dataRest).length := hcvLenData ▸ hj
    have hget := congrArg (fun l => l[j]?) hcvNamesData
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjD,
      Option.map_some, Option.some.injEq] at hget
    exact hget.trans (hmemBds j hjD).2.1.symm
  have hprojInd : ∀ j < cvTas.length,
      ∃ cm : Ixon.Constant, Ix.Cert.recordAt cS.E (Core.iprjAddr (ixAddr b₀) j) = some cm ∧
        cm.info = .iPrj ⟨j.toUInt64, ixAddr b₀⟩ := by
    intro j hj
    have hjD : j < (m0 :: dataRest).length := hcvLenData ▸ hj
    obtain ⟨ind, _, _, hindJ, _, _, _⟩ := declaredMembers_getElem_cl hdeclR (List.getElem?_eq_getElem hjD)
    have hmsJ : members[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
    have hrecI := (hmembersA' members hmutsR j (.indc ind) hmsJ).1
    refine ⟨memberProjection (ixAddr b₀) j (.indc ind), ?_, rfl⟩
    have h1 : Core.iprjAddr (ixAddr b₀) j = memberAddr (ixAddr b₀) j (.indc ind) := rfl
    change Ix.Cert.recordAt E₀ (Core.iprjAddr (ixAddr b₀) j) = _
    rw [h1, ← hS.recordOf_eq_recordAt]
    exact hrecI
  have hblkRec : Ix.Cert.recordAt cS.E (ixAddr b₀) = some c ∧ c.info = .muts members ∧
      ∀ j (hj : j < cvTas.length), ∃ ind : Ixon.Inductive,
        members[j]? = some (.indc ind) ∧
        ind.params.toNat = p₁.nP ∧
        ind.indices.toNat = (p₁.members[j]'(hcvLen ▸ hj)).nIdx ∧
        ind.ctors.size = (p₁.members[j]'(hcvLen ▸ hj)).ctors.length := by
    refine ⟨(hS.recordOf_eq_recordAt _).symm.trans hrecA', hmutsR, ?_⟩
    intro j hj
    have hjD : j < (m0 :: dataRest).length := hcvLenData ▸ hj
    obtain ⟨ind, _, xs, hindJ, hmemEq, _, hxs⟩ :=
      declaredMembers_getElem_cl hdeclR (List.getElem?_eq_getElem hjD)
    have hmsJ : members[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
    have hparEq : ind.params.toNat = p₁.nP := by
      have h1 := (hmemFields _ (List.getElem_mem hjD)).2.trans hnP0.symm
      rw [hmemEq] at h1
      exact h1.trans hp1NP.symm
    have hmsAt : p₁.members[j]'(hcvLen ▸ hj) = ((m0 :: dataRest)[j]'hjD).shape := by
      have h1 : p₁.members[j]? = some ((m0 :: dataRest)[j]'hjD).shape := by
        rw [hp1Members, List.getElem?_map, List.getElem?_eq_getElem hjD]; rfl
      rw [List.getElem?_eq_getElem (hcvLen ▸ hj)] at h1
      exact Option.some.inj h1
    refine ⟨ind, hmsJ, hparEq, ?_, ?_⟩
    · rw [hmsAt, hmemEq]; rfl
    · rw [hmsAt, hmemEq]
      simp [Member.shape, Declared.fromRecord, Declared.fieldRows, mapM_option_length_cl hxs]
  have hfreshC : ∀ ms ∈ p₁.members, ∀ ct ∈ ms.ctors,
      (consBlockInds p₁ isRec cvTas 0 cS.env).find? ct.1.name = none := by
    intro ms hms ct hct
    rw [hp1Members] at hms
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hms
    simp only [Member.shape, List.mem_map] at hct
    obtain ⟨fr, hfr, rfl⟩ := hct
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
    obtain ⟨ind, _, xs, hindJ, hmEq, _, hxs⟩ := declaredMembers_getElem_cl hdeclR hj
    have hmsJ : members[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hfr
    obtain ⟨hkLt, hfrKey', _⟩ := hctorKeyFields j m ind k fr hj hmsJ hk
    have hfrKey : fr.cv.name = keyOf t (ctorAddr A j k) := by
      simpa [hb₀, Core.cprjAddr, Core.projAddr, ctorAddr, constructorProjection] using hfrKey'
    have hfresh0 : cS.env.find? fr.cv.name = none := by
      rw [hfrKey]
      exact hfreshA _ (Or.inr ⟨members, j, .indc ind, hmutsR, hmsJ, Or.inr ⟨ind, k, rfl, hkLt, rfl⟩⟩)
    refine fresh_of_consBlockInds_not_mem_cl cvTas 0 hfresh0 ?_
    intro cv hcv heq
    have hcvIn : cv.name ∈ (m0 :: dataRest).map Member.key := by
      rw [← hcvNamesData]; exact List.mem_map_of_mem hcv
    obtain ⟨m', hm', hm'Eq⟩ := List.mem_map.mp hcvIn
    unfold Declared.block Declared.ctors at hblockNd
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
    have hdisj := hblockNd.1.2.2
    have h1 : m'.key ∈ ((m0 :: dataRest).map fun x => ConstantInfo.indInfo x.cv {}).map (·.name) := by
      rw [List.map_map]; exact List.mem_map.mpr ⟨m', hm', rfl⟩
    have h2 : fr.cv.name ∈ (((m0 :: dataRest).flatMap (·.ctors)).map FieldRow.split |>.map
        fun x => ConstantInfo.ctorInfo x.1 x.2.1 x.2.2).map (·.name) := by
      rw [List.map_map, List.map_map]
      exact List.mem_map.mpr ⟨fr, List.mem_flatMap.mpr ⟨m, hm, hfr⟩, rfl⟩
    exact hdisj m'.key h1 fr.cv.name h2 (hm'Eq.trans heq)
  have hctorAddr : ∀ j (hj : j < p₁.members.length),
      ∀ k (hk : k < (p₁.members[j]'hj).ctors.length),
      ((p₁.members[j]'hj).ctors[k]'hk).1.name = keyOf cS.t (Core.cprjAddr (ixAddr b₀) j k) := by
    intro j hj k hk
    have hjD : j < (m0 :: dataRest).length := by rw [hp1Members, List.length_map] at hj; exact hj
    have hmsAt : p₁.members[j]'hj = ((m0 :: dataRest)[j]'hjD).shape := by
      have h1 : p₁.members[j]? = some ((m0 :: dataRest)[j]'hjD).shape := by
        rw [hp1Members, List.getElem?_map, List.getElem?_eq_getElem hjD]; rfl
      rw [List.getElem?_eq_getElem hj] at h1
      exact Option.some.inj h1
    obtain ⟨ind, _, xs, hindJ, hmEq, _, hxs⟩ :=
      declaredMembers_getElem_cl hdeclR (List.getElem?_eq_getElem hjD)
    have hkFr : k < ((m0 :: dataRest)[j]'hjD).ctors.length := by
      rw [hmsAt] at hk; simpa [Member.shape] using hk
    have hctAt : (p₁.members[j]'hj).ctors[k]'hk =
        ((((m0 :: dataRest)[j]'hjD).ctors[k]'hkFr).cv, (((m0 :: dataRest)[j]'hjD).ctors[k]'hkFr).raw.fields) := by
      have h1 : (p₁.members[j]'hj).ctors[k]? =
          some ((((m0 :: dataRest)[j]'hjD).ctors[k]'hkFr).cv,
            (((m0 :: dataRest)[j]'hjD).ctors[k]'hkFr).raw.fields) := by
        rw [hmsAt]; simp [Member.shape, List.getElem?_eq_getElem hkFr]
      rw [List.getElem?_eq_getElem hk] at h1
      exact Option.some.inj h1
    rw [hctAt]
    have hmsJ : members[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
    obtain ⟨_, hfrKey', _⟩ := hctorKeyFields j ((m0 :: dataRest)[j]'hjD) ind k
      (((m0 :: dataRest)[j]'hjD).ctors[k]'hkFr) (List.getElem?_eq_getElem hjD) hmsJ
      (List.getElem?_eq_getElem hkFr)
    exact hfrKey'
  have hresM : ∀ cv ∈ cvTas, reservedBasisNames.contains cv.name = false := by
    intro cv hcv
    have hmemN : cv.name ∈ p₀.members.map (·.cvT.name) := by
      rw [← hcvNames]; exact List.mem_map_of_mem hcv
    obtain ⟨ms, hms, hmsEq⟩ := List.mem_map.mp hmemN
    rw [← hmsEq]; exact (hresM0 ms hms).2
  have hzeroField : ∀ (b : Bytes.Address) (i : F) (hj : ZMod.val i < p₁.members.length)
      (ct : ConstantVal .anon × Nat),
      ixAddr b = ixAddr b₀ →
      (p₁.members[ZMod.val i]'hj).ctors = [ct] →
      Core.ZeroFieldCtorLoad (liftScopedCtx cS env₁) b i → ct.2 = 0 := by
    intro b i hj ct hbEq hctEq hz
    obtain ⟨_, _, _, blkBytes, cb', ms', ind', ct', _, v',
      hhB, haB, hexB, _, hcb', hms', hct', _, hldv, hraw⟩ :=
      Ingress.get_ci_cprj_spec hz.good.2 hz.blockRep hz.observed
    obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv (hbEq ▸ hrecA')
    have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB hz.good.1 blkBytes hhB haB
    have hcbEq : cb' = c := by rw [hbB, hdecB] at hexB; exact (Except.ok.inj hexB).symm
    subst cb'
    have hmsEq : ms' = members := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hmutsR)
    subst ms'
    have hiD : ZMod.val i < (m0 :: dataRest).length := by rw [hp1Members, List.length_map] at hj; exact hj
    obtain ⟨ind, _, xs, hindJ, hmEq, _, hxs⟩ :=
      declaredMembers_getElem_cl hdeclR (List.getElem?_eq_getElem hiD)
    have hmsI : members.toList[ZMod.val i]? = some (.indc ind) := by
      rw [horderR, List.getElem?_map, hindJ]; rfl
    have hindEq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hms'.symm.trans hmsI))
    subst ind'
    have hmsAt : p₁.members[ZMod.val i]'hj = ((m0 :: dataRest)[ZMod.val i]'hiD).shape := by
      have h1 : p₁.members[ZMod.val i]? = some ((m0 :: dataRest)[ZMod.val i]'hiD).shape := by
        rw [hp1Members, List.getElem?_map, List.getElem?_eq_getElem hiD]; rfl
      rw [List.getElem?_eq_getElem hj] at h1
      exact Option.some.inj h1
    have hct0_shape : ((m0 :: dataRest)[ZMod.val i]'hiD).shape.ctors[0]? = some ct := by
      rw [← hmsAt, hctEq]; rfl
    simp only [Member.shape, List.getElem?_map] at hct0_shape
    obtain ⟨fr0, hfr0, hctPair⟩ := Option.map_eq_some_iff.mp hct0_shape
    have hmsI' : members[ZMod.val i]? = some (.indc ind) := by rwa [← Array.getElem?_toList]
    obtain ⟨h0Lt, _, hnfFr⟩ := hctorKeyFields (ZMod.val i) ((m0 :: dataRest)[ZMod.val i]'hiD) ind 0 fr0
      (List.getElem?_eq_getElem hiD) hmsI' hfr0
    have hct'Eq : ct' = ind.ctors[0]'h0Lt := by
      rw [ZMod.val_zero, Array.getElem?_toList, Array.getElem?_eq_getElem h0Lt] at hct'
      exact Option.some.inj hct'.symm
    subst ct'
    have hnfEq : ct.2 = (ind.ctors[0]'h0Lt).fields.toNat := by
      have h2 := congrArg Prod.snd hctPair
      exact h2.symm.trans hnfFr
    obtain ⟨nl', ty', blk', idx', cidx', np', u', hz0⟩ := hz.zeroFields
    rw [hldv] at hz0
    obtain ⟨_, _, _, hnf56, _, _, _, _, _, _, hvC, _⟩ := hraw
    rw [hvC] at hz0
    have hv := Except.ok.inj hz0
    injection hv with _ _ hargs
    simp only [List.cons.injEq] at hargs
    have hnfField : ((ind.ctors[0]'h0Lt).fields.toNat : F) = (0 : F) :=
      Aiur.Value.field.inj hargs.2.2.2.2.2.2.1
    have hnfVal := congrArg ZMod.val hnfField
    rw [ZMod.val_natCast_of_lt (Nat.lt_trans hnf56 (by decide)), ZMod.val_zero] at hnfVal
    exact hnfEq.trans hnfVal
  have hreloadCprj : ∀ (bp ptr : SV) (i j : F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address),
      ObsFn W "Ingress::get_ci_cprj" [bp, .field i, .field j] h ptr h' cs →
      Core.Good (liftScopedCtx cS env₁).toCtx cs →
      Bytes.RepAddressRef addrTy h b bp →
      ixAddr b = ixAddr b₀ → ZMod.val i < cvTas.length →
      ∃ ci₀, Core.CIPtrRep (keyOf cS.t) h' ptr ci₀ := by
    intro bp ptr i j h h' cs b ev good hb hbEq hiLt
    have unique : ¬ HashConflict calls := not_hashConflict_of_runStore_cl hS
    have horigRows := originalRows hbound htrace.subFam
      (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.obsFam
    have hchkOrig := OriginalRows.checked hbound horigRows unique
    obtain ⟨bytesA, cA, msA, cleanA, _, _, hashA, keyA, deA, mutsA, _, smallA, _, everyA⟩ := hchkOrig
    have hrecA_tr : recordOf E₀ (ixAddr htrace.b₀) = some c := by rw [htrace.ownerEq]; exact hrecA
    have hcAEq : cA = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hashA keyA deA
    subst cA
    have hmsAEq : msA = members := Ixon.ConstantInfo.muts.inj (mutsA.symm.trans hmutsR)
    subst msA
    have hb₀TrEq : ixAddr htrace.b₀ = ixAddr b₀ := htrace.ownerEq.trans hb₀.symm
    obtain ⟨_, _, _, blkBytes, cb', ms', ind', ct', _, _,
      hhB, haB, hexB, _, hcb', hms', hct', _, _, _⟩ :=
      Ingress.get_ci_cprj_spec good.2 hb ev
    obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv (hbEq ▸ hrecA')
    have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB good.1 blkBytes hhB haB
    have hcbEq : cb' = c := by rw [hbB, hdecB] at hexB; exact (Except.ok.inj hexB).symm
    subst cb'
    have hmsEq : ms' = members := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hmutsR)
    subst ms'
    have hiD : ZMod.val i < (m0 :: dataRest).length := hcvLenData ▸ hiLt
    obtain ⟨ind, _, _, hindJ, _, _, _⟩ :=
      declaredMembers_getElem_cl hdeclR (List.getElem?_eq_getElem hiD)
    have hmsI : members[ZMod.val i]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
    have hindEq : ind' = ind := by
      have hmsI' : members.toList[ZMod.val i]? = some (.indc ind) := by
        rwa [Array.getElem?_toList]
      exact Ixon.MutConst.indc.inj (Option.some.inj (hms'.symm.trans hmsI'))
    subst ind'
    have hctJ : ind.ctors[ZMod.val j]? = some ct' := by
      rwa [← Array.getElem?_toList]
    have hchk := everyA (ZMod.val i) ind hmsI
    obtain ⟨_, rfl, rfl, hnl, hp, _, hc, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, base, child, constructors⟩ := hchk
    have hiLtM : ZMod.val i < members.size := (Array.getElem?_eq_some_iff.mp hmsI).1
    have htr : Traversal calls ind cleanA (.field (ind.indices.toNat : F)) htrace.ptrBlk (ZMod.val i) 0 _ :=
      ⟨_, _, _, child, by simpa using constructors⟩
    obtain ⟨declared, hreadC, hbdC, hdefC, hcidxEq⟩ :=
      traversal_ctor_closed_cl ht hS.blobs hbound unique hashA keyA deA mutsA hmsI
        (by omega) hc hnl hp ind.ctors.size 0 (Nat.zero_add _) base htr (ZMod.val j) (Nat.zero_le _)
        ct' hctJ
    rw [hb₀TrEq, ← hbEq] at hreadC
    obtain ⟨ty', _, _, hrep, _⟩ := LoadedReads.get_ci_cprj_load_canon ht good.1 good.2 hb ev
      (hbEq ▸ hrecA') hmutsR hmsI hctJ hcidxEq hreadC hbdC hdefC
    exact ⟨_, hrep⟩
  obtain ⟨_, _, _, _, hformInd⟩ := front_blockIndsRunJ_formers hInd
  have hmemberCanonFacts : ∀ j (hj : j < cvTas.length),
      ∃ (ind : Ixon.Inductive) (rawTy : Expr .anon),
        members[j]? = some (.indc ind) ∧
        (exprReader t (fun x => E₀.blobs.get? x) c id
          (blockSelf t (ixAddr b₀) members)).read ind.typ = .ok rawTy ∧
        rawTy.looseBVarsBounded 0 = true ∧
        rawTy.allLevelParamsDefined (List.range ind.lvls.toNat) = true ∧
        (cvTas[j]'hj).levelParams = List.range ind.lvls.toNat ∧
        LoadedReads.canonAnn c (List.range ind.lvls.toNat)
          ((Ingress.mutsRootOffset members.toList j : Nat) : F) ind.typ rawTy =
          some (cvTas[j]'hj).type := by
    intro j hj
    have hjD : j < (m0 :: dataRest).length := hcvLenData ▸ hj
    obtain ⟨ind, indTy, xsM, hindJ, hmEq, hreadM, _⟩ :=
      declaredMembers_getElem_cl hdeclR (List.getElem?_eq_getElem hjD)
    have hmsJ : members[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
    have hmsP0 : p₀.members[j]? = some ((m0 :: dataRest)[j]'hjD).shape := by
      rw [hpMembers, List.getElem?_map, List.getElem?_eq_getElem hjD]; rfl
    obtain ⟨_, cv', _, hcv', _, _, hlpsCvT, hcheck, _, _⟩ := hformInd j _ hmsP0
    have hcvEq : cv' = cvTas[j]'hj := Option.some.inj (hcv'.symm.trans (List.getElem?_eq_getElem hj))
    obtain ⟨tyA', _, hcvEqC⟩ := hcheck
    have hlpsCvEq : (cvTas[j]'hj).levelParams = ((m0 :: dataRest)[j]'hjD).shape.cvT.levelParams := by
      rw [← hcvEq, hcvEqC]; exact hlpsCvT
    have hlpsRaw : ((m0 :: dataRest)[j]'hjD).shape.cvT.levelParams = List.range ind.lvls.toNat := by
      simp [Member.shape, Member.cv, hmEq, Declared.fromRecord, Ix.Kernel.Reader.indRecordOf]
    have htyRaw : ((m0 :: dataRest)[j]'hjD).type = indTy := by rw [hmEq]; rfl
    have unique : ¬ HashConflict calls := not_hashConflict_of_runStore_cl hS
    have horigRows := originalRows hbound htrace.subFam
      (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.obsFam
    have hchkOrig := OriginalRows.checked hbound horigRows unique
    obtain ⟨_, cA, msA, _, _, _, hashA, keyA, deA, mutsA, _, _, _, everyA⟩ := hchkOrig
    have hrecA_tr : recordOf E₀ (ixAddr htrace.b₀) = some c := by rw [htrace.ownerEq]; exact hrecA
    have hcAEq : cA = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hashA keyA deA
    subst cA
    have hmsAEq : msA = members := Ixon.ConstantInfo.muts.inj (mutsA.symm.trans hmutsR)
    subst msA
    have hb₀ByteEq : htrace.b₀ = b₀ := Decl.ixAddr_inj (htrace.ownerEq.trans hb₀.symm)
    obtain ⟨declaredJ, _, _, _, hreadJ, hbdJ, hdefJ, _⟩ := (everyA j ind hmsJ).former ht hS.blobs hbound
    rw [hb₀ByteEq] at hreadJ
    have hdeclJEq : declaredJ = ((m0 :: dataRest)[j]'hjD).type := by
      rw [htyRaw]; exact Except.ok.inj (hreadJ.symm.trans hreadM)
    rw [hdeclJEq] at hbdJ hdefJ
    have hrecAt : Ix.Cert.recordAt E₀ (ixAddr b₀) = some c :=
      (hS.recordOf_eq_recordAt _).symm.trans hrecA'
    have hcanonB := hformerAligned c members hrecAt hmutsR j hjD hj ind hmsJ
    refine ⟨ind, ((m0 :: dataRest)[j]'hjD).type, hmsJ, htyRaw ▸ hreadM, hbdJ,
      hdefJ, hlpsCvEq.trans hlpsRaw, canonAnn_of_canonBinderAnn hcanonB⟩
  have hreloadCI : ∀ (addr ptr : SV) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (j : Nat) (hj : j < cvTas.length),
      ObsFn W "Ingress::get_ci" [addr] h ptr h' cs →
      Core.Good (liftScopedCtx cS env₁).toCtx cs →
      Bytes.RepAddressRef addrTy h a addr → ixAddr a = Core.iprjAddr (ixAddr b₀) j →
      Core.CIPtrRep (keyOf t) h' ptr (.indInfo (cvTas[j]'hj) (blockCapsAt p₁ j isRec)) := by
    intro addr ptr h h' cs a j hj ev good ha haEq
    obtain ⟨ind, rawTy, hmsJ, hreadM, hbdM, hdefM, hlpsCv, hcanonM⟩ := hmemberCanonFacts j hj
    have hjLtU64 : j < UInt64.size := Nat.lt_trans (hcvLenData ▸ hj) hmemLt
    have hj64 : j.toUInt64.toNat = j := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hjLtU64
    have hrecI : recordOf E₀ (ixAddr a) = some (memberProjection (ixAddr b₀) j (.indc ind)) := by
      rw [haEq]
      exact (hmembersA' members hmutsR j (.indc ind) hmsJ).1
    obtain ⟨_, ty', hcan', _, hrep, _⟩ :=
      LoadedReads.get_ci_iprj_canon ht good.1 good.2 ha ev hrecI rfl hrecA' hmutsR
        (by rw [hj64]; exact hmsJ) hreadM hbdM hdefM
    rw [hj64] at hcan'
    have htyEq : ty' = (cvTas[j]'hj).type := Option.some.inj (hcan'.symm.trans hcanonM)
    have hnameEq : keyOf t (ixAddr a) = (cvTas[j]'hj).name := by
      rw [haEq]; exact (hmemAddr j hj).symm
    have hcvEq : (⟨keyOf t (ixAddr a), List.range ind.lvls.toNat, ty'⟩ : ConstantVal .anon) =
        cvTas[j]'hj := by
      cases hcv : cvTas[j]'hj with
      | mk nm lps ty =>
        rw [hcv] at hnameEq hlpsCv htyEq
        dsimp only at hnameEq hlpsCv htyEq
        rw [hnameEq, ← hlpsCv, htyEq]
    have hκEq : Core.keyOf t = keyOf t := funext (LoadedReads.keyOf_eq t)
    simpa only [hcvEq, hκEq] using hrep (blockCapsAt p₁ j isRec)
  have hreloadIprj : ∀ (bp ptr : SV) (i : F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (hj : ZMod.val i < cvTas.length),
      ObsFn W "Ingress::get_ci_iprj" [bp, .field i] h ptr h' cs →
      Core.Good (liftScopedCtx cS env₁).toCtx cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ →
      Core.CIPtrRep (keyOf t) h' ptr
        (.indInfo (cvTas[ZMod.val i]'hj) (blockCapsAt p₁ (ZMod.val i) isRec)) := by
    intro bp ptr i h h' cs b hj ev good hb hbEq
    obtain ⟨ind, rawTy, hmsJ, hreadM, hbdM, hdefM, hlpsCv, hcanonM⟩ := hmemberCanonFacts (ZMod.val i) hj
    obtain ⟨ty', hcan', _, hrep, _⟩ :=
      LoadedReads.get_ci_iprj_load_canon ht good.1 good.2 hb ev (hbEq ▸ hrecA') hmutsR
        hmsJ (hbEq ▸ hreadM) hbdM hdefM
    have htyEq : ty' = (cvTas[ZMod.val i]'hj).type := Option.some.inj (hcan'.symm.trans hcanonM)
    have hnameEq : Core.keyOf t (Core.iprjAddr (ixAddr b) (ZMod.val i)) =
        (cvTas[ZMod.val i]'hj).name := by
      rw [hbEq]; exact (hmemAddr (ZMod.val i) hj).symm
    have hcvEq : (⟨Core.keyOf t (Core.iprjAddr (ixAddr b) (ZMod.val i)),
        List.range ind.lvls.toNat, ty'⟩ : ConstantVal .anon) =
        cvTas[ZMod.val i]'hj := by
      cases hcv : cvTas[ZMod.val i]'hj with
      | mk nm lps ty =>
        rw [hcv] at hnameEq hlpsCv htyEq
        dsimp only at hnameEq hlpsCv htyEq
        rw [hnameEq, ← hlpsCv, htyEq]
    have hκEq : Core.keyOf t = keyOf t := funext (LoadedReads.keyOf_eq t)
    have hrep' := hrep (blockCapsAt p₁ (ZMod.val i) isRec)
    rw [hcvEq, hκEq] at hrep'
    exact hrep'
  have hnonRecNarrow :=
    hnonRec_narrow_discharge (cS := cS) rfl rfl rfl rfl
      htrace.obsFam htrace.subFam
      (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.ownerEq
      hrecA hS hbound hb₀ hroute hreadCopy hInd hpMembers hcvLen
  exact newLoads_consBlockInds_narrow htwf hlf hS hnd hcvLen (hcvLenData ▸ hmemLt)
    (hp1NP ▸ hnP56)
    (fun ms hms => by
      rw [hp1Members] at hms
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hms
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
      exact (hmemBds j hj).2.2.1)
    (fun ms hms => by
      rw [hp1Members] at hms
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hms
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
      exact (hmemBds j hj).2.2.2.1)
    hmemAddr hprojInd hheld hblkRec hfreshC hctorAddr hresM
    (fun bp h h' cs b ev good hb hbEq => hmodeled bp h h' cs b ev good.1 good.2 hb hbEq)
    (fun bp h h' cs b i ev good hb hbEq hiLt =>
      hnoProjAllowed bp h h' cs b i ev good.1 good.2 hb hbEq (hcvLenData ▸ hiLt))
    hnonRecNarrow hzeroField hreloadCI hreloadIprj hreloadCprj

/-- **Closed Stage 2 `NewLoads` discharge** using `Stage12Closure` (`hheldC_of_runStore`,
`hmodeled_of_famCallsModeled_gate`, `hunitLike_discharge`, `hetaIota_discharge`). Eliminates
`hheldC`, `hmodeled`, `hunitLike`, and `hetaIota` completely. -/
theorem ordinaryNewLoads2_discharge_closed
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c : Ixon.Constant} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat}
    {env : Env .anon} {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hbound : Bounded calls)
    (hnoCol : ¬ View.HashedCollision { env := E₀ } [] calls)
    (hobs : ∀ fname args h, (⟨fname, args, h⟩ : Call F) ∈ calls →
      ∃ r h' cs, (∀ c' ∈ cs, c' ∈ calls) ∧ ObsFn W fname args h r h' cs)
    (hfamMod : FamCallsModeled calls)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hb₀ : ixAddr b₀ = A) (hbRec : ixAddr bRec = rb)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (hnoProjAllowed : ∀ (bp : SV) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (i : F),
      ObsFn W "KernelModeled::proj_allowed_at" [bp, .field i] h (.field 1) h' cs →
      ¬ View.HashedCollision { env := E₀ } [] cs → Bounded cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ →
      ZMod.val i < (m0 :: dataRest).length → False)
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    (hparts : blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀)
    (hpMembers : p₀.members = (m0 :: dataRest).map Member.shape)
    (hInd : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀) env₁ cvTas p₁)
    (hCtors : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    (hlf₁ : Core.ScopedLoadFacts (liftScopedCtx (ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩)
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env)))
    (hctorAligned : CtorCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) ctorsAs) :
    let cS₁ := liftScopedCtx (ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩)
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env)
    let p := p₀.complete p₁
    let env_ctors := consBlockCtors p.nP ctorsAs cS₁.env
    ∀ added : List (ConstantInfo .anon),
      env_ctors = ⟨added ++ cS₁.env.consts⟩ →
      (∀ ci ∈ added, ∃ cs ∈ ctorsAs, ∃ x ∈ cs, ci = .ctorInfo x.1 p.nP x.2) →
      NewLoads (liftScopedCtx cS₁ ⟨added ++ cS₁.env.consts⟩) added := by
  have hroute : Route.blockRoute E₀ A = some true :=
    blockRoute_true_of_famCallsModeled_gate htrace.callMem htrace.ownerRef htrace.ownerEq
      hnoCol hbound hcov hobs hfamMod
  obtain ⟨_, _, hmemLt, _, _, _⟩ :=
    readsBlock_syntactic_facts htrace hrecA hFamRec hS hbound ht hb₀ hbRec hread
  have hownerMid := Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef
  have hunitLike := hunitLike_discharge
    (cS := ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩) rfl rfl rfl rfl
    htrace.obsFam htrace.subFam hownerMid htrace.ownerEq hrecA hS hbound htwf hmembersA
    hb₀ hmemLt hroute hread hpMembers hInd hCtors
  have hetaIota := hetaIota_discharge
    (cS := ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩) rfl rfl rfl rfl
    (fun _ _ => trivial)
    htrace.obsFam htrace.subFam hownerMid htrace.ownerEq hrecA hS hbound htwf hmembersA
    hb₀ hmemLt hroute hread hpMembers hInd hCtors hlf₁
  exact ordinaryNewLoads2_discharge htrace hrecA hFamRec hS hbound ht htwf hmembersA
    hb₀ hbRec hread (hheldC_of_runStore hS) (hmodeled_of_blockRoute_true (hb₀.symm ▸ hroute))
    hnoProjAllowed hparts hInd hCtors hlf₁ hunitLike hetaIota hctorAligned

#guard_kernel_axioms IxVM_A.Ordinary.usedRecLogic_of_ordinaryGateTrace
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryNewLoads1_discharge_closed
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryNewLoads2_discharge_closed
  [propext, Classical.choice, Quot.sound]

/-! ## Section 3: Stage 3 Closures (`Stage3Closure` wired to `OrdinaryGateTrace`) -/

private theorem ctorGuards_at_safe {rc blockAddr indIdx members nl np indTy lvl0 : SV}
    {nctors : Nat} (hnctors : nctors < 72057594037927936) :
    ∀ (rem c : Nat) (_hsum : c + rem = nctors) {r : SV} {h h' : Heap F} {cs : List (Call F)},
      ObsFn W "KernelModeled::check_modeled_ctor_guards"
        [rc, blockAddr, indIdx, .field (nctors : F), .field (c : F), members, nl, np, indTy, lvl0, .field 0]
        h r h' cs →
      ∀ j, c ≤ j → j < nctors →
        ∃ (ptr cty w1 w2 w3 w4 w5 w6 w7 rUnif rParam rUniv rPos : SV)
          (h0 h1 h1' h2 h3 h4 h5 : Heap F)
          (csCprj csUnif csParam csUniv csPos : List (Call F)),
          Heap.Extends h h0 ∧
          ObsFn W "Ingress::get_ci_cprj" [blockAddr, indIdx, .field (j : F)] h0 ptr h1 csCprj ∧
          loadValue h1 ptr = .ok (.construct "KernelTypes::KConstantInfo" "Ctor"
            [w1, cty, w2, w3, w4, w5, w6, w7]) ∧
          h1' = h1 ++ [.construct Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []] ∧
          ObsFn W "KernelModeled::check_uniform_occs"
            [cty, members, nl, np, .field 0,
              .ptr (.enum Obs.Names.«Lists::Node<&KernelTypes::KExprNode>») h1.length]
            h1' rUnif h2 csUnif ∧
          ObsFn W "KernelCheck::check_param_agreement" [rc, indTy, cty, np] h2 rParam h3 csParam ∧
          ObsFn W "KernelCheck::check_field_universes" [rc, cty, np, lvl0] h3 rUniv h4 csUniv ∧
          ObsFn W "KernelModeled::check_modeled_positivity" [rc, cty, np, blockAddr] h4 rPos h5 csPos ∧
          (∀ cl ∈ csCprj, cl ∈ cs) ∧
          (∀ cl ∈ csUnif, cl ∈ cs) ∧
          (∀ cl ∈ csParam, cl ∈ cs) ∧
          (∀ cl ∈ csUniv, cl ∈ cs) ∧
          (∀ cl ∈ csPos, cl ∈ cs) ∧
          Heap.Extends h1 h1' ∧ Heap.Extends h1' h2 ∧ Heap.Extends h2 h3 ∧
          Heap.Extends h3 h4 ∧ Heap.Extends h4 h5
  | 0, c, hsum, _, _, _, _, _, j, hj1, hj2 => by omega
  | rem + 1, c, hsum, r, h, h', cs, ev, j, hj1, hj2 => by
    match Obs.«KernelModeled::check_modeled_ctor_guards».obs ev with
    | .n0 (op_mmyajoju := hsub) .. =>
      have := binop_sub_eq_zero_nat (by omega) (by omega) hsub
      omega
    | .other (ev_agrkcdqg := obsCprj) (ld_fqrasxpu := ldCtor) (hm_swwptgiz := allocNil)
        (ev_hhahztrr := obsUnif) (ev_xsdwktac := obsParam) (ev_erqfpesa := obsUniv)
        (sg_vzegqufr := segPos) (op_rchkdwwp := hadd) (ev_kwxgfkxy := obsRest)
        (hc_kjrxaxhl := hcs) .. =>
      match segPos with
      | .other (hne_nsmskswd := huns) .. => exact absurd rfl huns
      | .n0 (ev_fdqyhkgg := obsPos) (hc_pzsbajkm := hcsPos) .. =>
        subst hcsPos
        have ext1' : Heap.Extends _ _ := heap_extends_snoc_cl allocNil
        by_cases hjeq : j = c
        · subst hjeq
          exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _,
            Heap.Extends.refl h, obsCprj, ldCtor, allocNil, obsUnif, obsParam, obsUniv, obsPos,
            fun cl hc => by rw [hcs]; simp [hc],
            fun cl hc => by rw [hcs]; simp [hc],
            fun cl hc => by rw [hcs]; simp [hc],
            fun cl hc => by rw [hcs]; simp [hc],
            fun cl hc => by rw [hcs]; simp [hc],
            ext1', obsUnif.heap_extends, obsParam.heap_extends, obsUniv.heap_extends, obsPos.heap_extends⟩
        · have bumped : (Aiur.Value.field ((c : F) + 1) : SV) = .field ((c + 1 : Nat) : F) := by
            push_cast; rfl
          have hnext : Except.ok _ = Except.ok (Aiur.Value.field ((c + 1 : Nat) : F) : SV) :=
            hadd.symm.trans (by simp [Aiur.evalBinOp, bumped])
          rw [Except.ok.inj hnext] at obsRest
          have extStep : Heap.Extends h _ :=
            obsCprj.heap_extends.trans (ext1'.trans (obsUnif.heap_extends.trans
              (obsParam.heap_extends.trans (obsUniv.heap_extends.trans obsPos.heap_extends))))
          obtain ⟨ptr, cty, w1, w2, w3, w4, w5, w6, w7, rUnif, rParam, rUniv, rPos,
            h0, h1, h1', h2, h3, h4, h5, csCprj, csUnif, csParam, csUniv, csPos,
            ext0, oCprj, ldC, aNil, oUnif, oParam, oUniv, oPos,
            sCprj, sUnif, sParam, sUniv, sPos, e1', e2, e3, e4, e5⟩ :=
            ctorGuards_at_safe hnctors rem (c + 1) (by omega) obsRest j (by omega) hj2
          exact ⟨ptr, cty, w1, w2, w3, w4, w5, w6, w7, rUnif, rParam, rUniv, rPos,
            h0, h1, h1', h2, h3, h4, h5, csCprj, csUnif, csParam, csUniv, csPos,
            extStep.trans ext0, oCprj, ldC, aNil, oUnif, oParam, oUniv, oPos,
            fun cl hc => by rw [hcs]; simp [sCprj cl hc],
            fun cl hc => by rw [hcs]; simp [sUnif cl hc],
            fun cl hc => by rw [hcs]; simp [sParam cl hc],
            fun cl hc => by rw [hcs]; simp [sUniv cl hc],
            fun cl hc => by rw [hcs]; simp [sPos cl hc],
            e1', e2, e3, e4, e5⟩

private theorem peers_agree_go_at_cl {rc members nl0 lvl0 : SV} :
    ∀ (xs : List ByteAddr) {todo r : SV} {h h' : Heap F} {cs : List (Call F)},
      RepList addrListEnum AddressRef h xs todo →
      ObsFn W "KernelModeled::peers_agree_go" [rc, members, todo, nl0, lvl0] h r h' cs →
      ∀ j (hj : j < xs.length),
        ∃ (addr ptr ty np ni nctors isUnsafe mblk iidx rGuards : SV)
          (h_j h_j1 h_guards h_guards' : Heap F) (csCi csGuards : List (Call F)),
          Heap.Extends h h_j ∧ Heap.Extends h_j h_j1 ∧ Heap.Extends h_j1 h_guards ∧
          AddressRef h_j (xs[j]'hj) addr ∧
          ObsFn W "Ingress::get_ci" [addr] h_j ptr h_j1 csCi ∧
          loadValue h_j1 ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
            [nl0, ty, np, ni, nctors, isUnsafe, mblk, iidx]) ∧
          ObsFn W "KernelModeled::check_modeled_ctor_guards"
            [rc, mblk, iidx, nctors, .field 0, members, nl0, np, ty, lvl0, isUnsafe]
            h_guards rGuards h_guards' csGuards ∧
          (∀ cl ∈ csCi, cl ∈ cs) ∧ (∀ cl ∈ csGuards, cl ∈ cs)
  | [], _, _, _, _, _, _, _, j, hj => nomatch hj
  | a :: rest, todo, r, h, h', cs, hrep, ev, j, hj => by
    match Obs.«KernelModeled::peers_agree_go».obs ev with
    | .Nil (ld_bolbylmd := ldNil) .. => exact absurd (Lib.rep_nil_of_load hrep ldNil) (by simp)
    | .Cons (ld_bolbylmd := ldCons) (ev_rytawere := obsCi) (ld_pcpcqjsk := ldInd)
        (heq_zjaynyah := hnl) (sg_vbasjlfs := segParam)
        (hm_ukgrkazl := allocNil) (ev_uibjrdri := obsLvl) (ev_mltlktaf := obsEq)
        (ev_jkruzzis := obsGuards) (ev_grkdadky := obsRest)
        (hc_gtnunfxa := hcs) .. =>
      subst hnl
      obtain ⟨a', rest', heq, haRef, hrestRep⟩ := Lib.rep_cons_of_load hrep ldCons
      injection heq with h1 h2; subst h1 h2
      have ext1_4 :=
        match segParam with
        | .n0 (he_abakbkzs := hh) .. =>
          hh ▸ (heap_extends_snoc_cl allocNil).trans (obsLvl.heap_extends.trans obsEq.heap_extends)
        | .other_n0 (he_qparyclv := hh) .. =>
          hh ▸ (heap_extends_snoc_cl allocNil).trans (obsLvl.heap_extends.trans obsEq.heap_extends)
        | .other_other (ev_ctkfgwgg := obsIprj) (ev_doyvwzir := obsAgr) .. =>
          obsIprj.heap_extends.trans (obsAgr.heap_extends.trans
            ((heap_extends_snoc_cl allocNil).trans (obsLvl.heap_extends.trans obsEq.heap_extends)))
      cases j with
      | zero =>
        exact ⟨_, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _,
          Heap.Extends.refl h, obsCi.heap_extends, ext1_4, haRef, obsCi, ldInd, obsGuards,
          fun cl hcl => by rw [hcs]; simp [hcl],
          fun cl hcl => by rw [hcs]; simp [hcl]⟩
      | succ j' =>
        have extStep : Heap.Extends h _ := obsCi.heap_extends.trans (ext1_4.trans obsGuards.heap_extends)
        have hrest5 := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) extStep hrestRep
        obtain ⟨addr', ptr', ty', np', ni', nc', isu', mblk', iidx', rG',
          hj0, hj1, hg, hg', csCi', csG', e1, e2, e3, ha', oci', hld', og', sCi', sG'⟩ :=
          peers_agree_go_at_cl rest hrest5 obsRest j' (Nat.lt_of_succ_lt_succ hj)
        exact ⟨addr', ptr', ty', np', ni', nc', isu', mblk', iidx', rG',
          hj0, hj1, hg, hg', csCi', csG',
          extStep.trans e1, e2, e3, ha', oci', hld', og',
          fun cl hcl => by rw [hcs]; simp [sCi' cl hcl],
          fun cl hcl => by rw [hcs]; simp [sG' cl hcl]⟩

private theorem peers_agree_at_cl {rc typeAddrs nl0 lvl0 r : SV} {h h' : Heap F} {cs : List (Call F)}
    {xs : List ByteAddr}
    (hrep : RepList addrListEnum AddressRef h xs typeAddrs)
    (ev : ObsFn W "KernelModeled::peers_agree" [rc, typeAddrs, nl0, lvl0] h r h' cs)
    (j : Nat) (hj : j < xs.length) :
    ∃ (addr ptr ty np ni nctors isUnsafe mblk iidx rGuards : SV)
      (h_j h_j1 h_guards h_guards' : Heap F) (csCi csGuards : List (Call F)),
      Heap.Extends h h_j ∧ Heap.Extends h_j h_j1 ∧ Heap.Extends h_j1 h_guards ∧
      AddressRef h_j (xs[j]'hj) addr ∧
      ObsFn W "Ingress::get_ci" [addr] h_j ptr h_j1 csCi ∧
      loadValue h_j1 ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [nl0, ty, np, ni, nctors, isUnsafe, mblk, iidx]) ∧
      ObsFn W "KernelModeled::check_modeled_ctor_guards"
        [rc, mblk, iidx, nctors, .field 0, typeAddrs, nl0, np, ty, lvl0, isUnsafe]
        h_guards rGuards h_guards' csGuards ∧
      (∀ cl ∈ csCi, cl ∈ cs) ∧ (∀ cl ∈ csGuards, cl ∈ cs) := by
  match Obs.«KernelModeled::peers_agree».obs ev with
  | .run (ev_cwpfahgn := obsGo) (hc_sgljalbe := hcs) .. =>
    obtain ⟨addr, ptr, ty, np, ni, nc, isu, mblk, iidx, rG, hj0, hj1, hg, hg', csCi, csG,
      e1, e2, e3, ha, oci, hld, og, sCi, sG⟩ := peers_agree_go_at_cl xs hrep obsGo j hj
    exact ⟨addr, ptr, ty, np, ni, nc, isu, mblk, iidx, rG, hj0, hj1, hg, hg', csCi, csG,
      e1, e2, e3, ha, oci, hld, og,
      fun cl hcl => by rw [hcs]; simp [sCi cl hcl],
      fun cl hcl => by rw [hcs]; simp [sG cl hcl]⟩

private theorem leadingForalls_mono_down {κ : _root_.Address → KKey} {Γ : Nat → KExpr} :
    ∀ {m : Nat} {h₀ h₁ : Heap F} {k : Nat} {E : KExpr} {p : SV},
      Heap.Extends h₀ h₁ →
      Decl.TmExact κ 0 Γ h₀ k E p →
      LeadingForalls h₁ m p →
      LeadingForalls h₀ m p
  | 0, _, _, _, _, _, _, _, _ => .zero
  | m + 1, h₀, h₁, k, E, p, ext, hE, .succ hld hrest => by
    cases hE with
    | @forallE _ _ domP bodyP biP _ _ _ cell _ hb _ =>
      have hld0 : loadValue h₀ (.ptr (.enum Core.kexprEnum) _) =
          .ok (.construct Core.kexprEnum "Forall" [domP, bodyP, biP]) :=
        Core.loadValue_enum_cell cell
      have hld1 := ext.loadValue_eq hld0
      rw [hld1] at hld
      injection hld with hv; injection hv with _ _ hxs
      simp only [List.cons.injEq, and_true] at hxs
      obtain ⟨rfl, rfl, rfl⟩ := hxs
      exact .succ hld0 (leadingForalls_mono_down ext hb hrest)
    | bvarLocal cell _ | bvarFree cell _ _ _ | sort cell _ | const cell _ _ | app cell _ _ | lam cell _ _ _
    | letE cell _ _ _ | litNat cell _ | litStr cell _ | proj cell _ _ =>
      have hld0 := Core.loadValue_enum_cell cell
      have hld1 := ext.loadValue_eq hld0
      rw [hld1] at hld
      simp at hld

private theorem leadingForalls_of_check_param_agreement_go :
    ∀ (m : Nat) {rc pta ptb types r : SV} {h h' : Heap F} {cs : List (Call F)},
      m < 144115188075855872 →
      ObsFn W "KernelCheck::check_param_agreement_go" [rc, pta, ptb, .field (m : F), types]
        h r h' cs →
      LeadingForalls h' m ptb
  | 0, _, _, _, _, _, _, _, _, _, _ => .zero
  | m + 1, rc, pta, ptb, types, r, h, h', cs, hlt, ev => by
    match Obs.«KernelCheck::check_param_agreement_go».obs ev with
    | .n0 (hv14 := hv) .. =>
      exact absurd hv (Decl.succ_field_ne_zero_bounded (by omega))
    | .other (x_db := xdb) (x_bb := xbb) (w78 := w78) (m95 := m95) (m168 := m168)
        (ld70 := ld_b) (ev107 := ev_de) (hm178 := hm168) (op243 := op_sub) (ev203 := ev_go) .. =>
      rw [Decl.evalBinOp_sub_succ m op_sub] at ev_go
      have e2 : Heap.Extends m95 m168 := by rw [hm168]; exact Heap.Extends.snoc _ _
      have ext : Heap.Extends h h' := ev_de.heap_extends.trans (e2.trans ev_go.heap_extends)
      exact .succ (ext.loadValue_eq ld_b)
        (leadingForalls_of_check_param_agreement_go m (by omega) ev_go)

private theorem leadingForalls_of_check_param_agreement {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {m : Nat} {rc pta ptb r : SV} {h₀ h h' : Heap F} {cs : List (Call F)} {E : KExpr}
    (hlt : m < 144115188075855872)
    (ext₀ : Heap.Extends h₀ h)
    (hE : Decl.TmExact κ 0 Γ h₀ 0 E ptb)
    (ev : ObsFn W "KernelCheck::check_param_agreement" [rc, pta, ptb, .field (m : F)] h r h' cs) :
    LeadingForalls h₀ m ptb := by
  match Obs.«KernelCheck::check_param_agreement».obs ev with
  | .run (m41 := m41) (hm49 := hm41) (ev6 := ev_go) .. =>
    have ext1 : Heap.Extends h m41 := by rw [hm41]; exact Heap.Extends.snoc h _
    exact leadingForalls_mono_down (ext₀.trans (ext1.trans ev_go.heap_extends)) hE
      (leadingForalls_of_check_param_agreement_go m hlt ev_go)

/-- **Stage 3a constructor-guard extraction**: extracts for every constructor `ct ∈ cs ∈ ctorsAs`
from `OrdinaryGateTrace` and `InLogic c`:
1. `UniformOccsTrace` at `depth = 0`, `nilV`, and `ctyV` with `Decl.TmExact` of `ct.1.type`,
   `LeadingForalls` (from `check_param_agreement`, no `NoLetHeap` needed), `RepList` of member
   addresses covering `ctx.names`, and `Bounded` on every `assert_lvls_are_params` sub-call;
2. `PositivityTrace` → `PosFieldsTrace` + `RepList [b₀] blocks` + `Core.RCRep` (since
   `InLogic c` guarantees `ind.isUnsafe = false`, selecting `CtorPositivityBranch.safe`). -/
theorem ordinaryStage3_ctorGuards_extract
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c : Ixon.Constant} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat}
    {env : Env .anon} {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator} {delta : Nat}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (hnoCol : ¬ View.HashedCollision { env := E₀ } [] calls)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hlogA : InLogic c)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hb₀ : ixAddr b₀ = A) (hbRec : ixAddr bRec = rb)
    (_hfreshA : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (helim : DeclaredElimination (m0 :: dataRest) es)
    (hdelta : delta ≤ 1)
    (he0 : ∀ e0, es[0]? = some e0 →
      e0.params = Ix.Kernel.Reader.recLps (delta == 1) (List.range m0.raw.lvls))
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    (hparts : blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀)
    (hInd : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀) env₁ cvTas p₁)
    (hCtors : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    (hctorAligned : CtorCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) ctorsAs) :
    let cS : Core.ScopedCtx := ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩
    let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
    let cS₁ := liftScopedCtx cS env₁
    ∃ (memberAddrs : List Bytes.Address) (membersV rcClean blockA paramsA blockLevelA entriesA : SV)
      (hStart hAux hAux' : Heap F),
      AuxClassesTrace rcClean blockA paramsA blockLevelA entriesA hAux hAux' ∧
      (∀ h₁, Heap.Extends hStart h₁ →
        RepList addrListEnum (Bytes.RepAddressRef addrTy) h₁ memberAddrs membersV) ∧
      ∀ (ctx : NestCtx .anon) (holes : List (Expr .anon)),
        blockNestCtx (m := CheckM .anon) (p₀.complete p₁).toBlockShape cvTas env₁.find? = .ok (ctx, holes) →
        (∀ a : Bytes.Address, cS₁.κ (ixAddr a) ∈ ctx.names →
          ∃ b ∈ memberAddrs, ixAddr b = ixAddr a) ∧
        ∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
          ∃ (ctyV nilV rUnif blocks ptypes bodyV : SV)
            (h₁ hUnif hUnif' hPos hPos' : Heap F) (csUnif : List (Call F)),
            Heap.Extends hStart hUnif ∧
            Heap.Extends h₁ hUnif ∧
            Heap.Extends h₁ hPos ∧
            Decl.TmExact cS₁.κ 0 (fun _ => default) h₁ 0 ct.1.type ctyV ∧
            LeadingForalls h₁ ctx.nP ctyV ∧
            RepList Core.kexprListEnum (Decl.TmExact cS₁.κ 0 (fun _ => default) · 0) hUnif [] nilV ∧
            (∀ cl ∈ csUnif, cl ∈ calls) ∧
            ObsFn W "KernelModeled::check_uniform_occs"
              [ctyV, membersV, .field (m0.raw.lvls : F), .field (m0.raw.params : F),
                .field 0, nilV] hUnif rUnif hUnif' csUnif ∧
            UniformOccsTrace membersV (.field (m0.raw.lvls : F))
              (.field (m0.raw.params : F)) (.field 0) nilV ctyV hUnif hUnif' ∧
            ct.1.levelParams = List.range ct.1.levelParams.length ∧
            ct.1.levelParams.length = m0.raw.lvls ∧
            ctx.lps.length = ct.1.levelParams.length ∧
            ctx.nP = m0.raw.params ∧
            ct.1.levelParams.length < 4294967296 ∧
            ctx.nP < 144115188075855872 ∧
            Core.RCRep cS₁.t cS₁.lim hPos rcClean ∧
            (∀ h₀, Heap.Extends hPos h₀ →
              RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ [b₀] blocks) ∧
            PosFieldsTrace calls rcClean blocks ptypes bodyV hPos hPos' := by
  intro cS env₁ cS₁
  have unique : ¬ HashConflict calls := not_hashConflict_of_runStore_cl hS
  have hrecA' : recordOf E₀ (ixAddr b₀) = some c := hb₀ ▸ hrecA
  have hrecA_tr : recordOf E₀ (ixAddr htrace.b₀) = some c := by rw [htrace.ownerEq]; exact hrecA
  have hb₀TrEq : ixAddr htrace.b₀ = ixAddr b₀ := htrace.ownerEq.trans hb₀.symm
  have hb₀ByteEq : htrace.b₀ = b₀ := Decl.ixAddr_inj hb₀TrEq
  match Obs.«KernelModeled::check_family».obs htrace.obsFam with
  | .run (v_nqyptozu := trClean) (m_knlfyhqs := hAfterClean) (v_wbotvafn := trOrig) (x_bnl := trBnl)
      (cs_bsxxrnzi := csLoad) (cs_byjxxjuk := csElim)
      (ev_spdgszmw := obsClean) (ev_yqjbwijz := obsOrder) (ev_tffdhkaf := obsLoad)
      (ev601 := obsLenMembers) (ev634 := obsIndcCount) (ev664 := obsNparams)
      (ev_fhwfbkbu := obsOrigAddrs) (ev_srfmazjk := obsNoTypeRole)
      (ev_khhwlndz := obsBlockElim) (ev_fjigjolm := obsAuxClasses) (hc1474 := hcsFam) .. =>
  match Obs.«KernelModeled::block_elim».obs obsBlockElim with
  | .run (v102 := trLvl0) (cs41 := csCi0) (cs174 := csPeers) (ld11 := ldHead) (ev43 := obsCi0) (ld37 := ldInd0)
      (hm159 := allocNil0) (ev115 := obsLvl0) (ev176 := obsPeers) (he213 := hrElim)
      (hc242 := hcsElim) .. =>
  have hpairElim := Aiur.Value.tuple.inj hrElim
  simp only [List.cons.injEq, and_true] at hpairElim
  obtain ⟨hbnlPair, _⟩ := hpairElim
  subst hbnlPair
  have subLoad : ∀ cl ∈ csLoad, cl ∈ calls := fun cl h => htrace.subFam cl (by rw [hcsFam]; simp [h])
  have subBlockElim : ∀ cl ∈ csElim, cl ∈ calls := fun cl h => htrace.subFam cl (by rw [hcsFam]; simp [h])
  have subCi0 : ∀ cl ∈ csCi0, cl ∈ calls := fun cl h => subBlockElim cl (by rw [hcsElim]; simp [h])
  have subPeers : ∀ cl ∈ csPeers, cl ∈ calls := fun cl h => subBlockElim cl (by rw [hcsElim]; simp [h])
  have extToLoad := obsClean.heap_extends.trans obsOrder.heap_extends
  have ext36 := obsLenMembers.heap_extends.trans (obsIndcCount.heap_extends.trans obsNparams.heap_extends)
  have extToPeers : Heap.Extends _ _ :=
    obsCi0.heap_extends.trans ((heap_extends_snoc_cl allocNil0).trans obsLvl0.heap_extends)
  have ext1_7 : Heap.Extends _ _ :=
    obsOrder.heap_extends.trans (obsLoad.heap_extends.trans (ext36.trans obsOrigAddrs.heap_extends))
  have hrcClean : Core.RCRep t lim hAfterClean trClean := by
    have hcl := clearLim_cl (htrace.rcLimRep.mono htrace.locExt) obsClean
    rw [hcl]
    exact (htrace.rcLimRep.mono (htrace.locExt.trans obsClean.heap_extends)).toRCRep
  obtain ⟨_, ⟨s0, ss0, hp1Eq⟩, hcvNames, _⟩ := blockIndsRunJ_freshAt hInd
  obtain ⟨hcvLen0, hmem1Eq, hnP1Eq, hlps1Eq, _⟩ := front_blockIndsRunJ_formers hInd
  obtain ⟨hctorsNames, _⟩ := blockCtorsRunJ_freshAt hCtors
  have hshapeOk := blockShape?_inv (blockParts?_inv hparts)
  obtain ⟨_, _, _, hresM0, hresR0, _, _, _, cvTsS, csS, rsS, nIdxsS, hsplitS,
    hcvTsLenS, hrsLenS, _, _, _, hp0MemEq, hp0RecsEq⟩ := hshapeOk
  have hsplitEq := Option.some.inj (hsplitS.symm.trans (Declared.split (m0 :: dataRest) es))
  have hcvTsEq : cvTsS = (m0 :: dataRest).map Member.cv := (Prod.mk.inj hsplitEq).1
  have hrsSEq : rsS = es.map Eliminator.split := (Prod.mk.inj (Prod.mk.inj hsplitEq).2).2
  obtain ⟨hends, hret, hmemLt, hctorLt, hrecLt, _⟩ :=
    readsBlock_syntactic_facts htrace hrecA hFamRec hS hbound ht hb₀ hbRec hread
  have hmembersA' : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr (ixAddr b₀) i m) = some (memberProjection (ixAddr b₀) i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr (ixAddr b₀) i j) = some (constructorProjection (ixAddr b₀) i j) := by
    simpa only [hb₀] using hmembersA
  have hblockNd := declaredBlock_names_nodup htwf hread hrecA' (hbRec ▸ hFamRec) hmemLt hctorLt hrecLt hmembersA'
  obtain ⟨_, hfirst0, hmemFields, hctorFields⟩ := readsBlock_member_ctor_fields hread
  obtain ⟨hmlvl0, hnP0⟩ := hfirst0 m0 rfl
  obtain ⟨_, e0, he0Head⟩ := readsBlock_recs_nonempty hread
  have hes0 : es[0]? = some e0 := by
    cases es with
    | nil => cases he0Head
    | cons _ _ => simpa using he0Head
  have hmemNd : ((m0 :: dataRest).map Member.key).Nodup := by
    unfold Declared.block at hblockNd
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
    simpa [List.map_map, Function.comp_def, Member.cv, ConstantInfo.name, ConstantInfo.toConstantVal]
      using hblockNd.1.1
  have hresM : ∀ m ∈ (m0 :: dataRest), reservedBasisNames.contains m.key = false := by
    intro m hm
    have hcvMem : m.cv ∈ cvTsS := by rw [hcvTsEq]; exact List.mem_map_of_mem hm
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hcvMem
    have hidxP : idx < p₀.members.length := by
      have : p₀.members.length = cvTsS.length := by unfold BlockShape.k at hcvTsLenS; exact hcvTsLenS.symm
      omega
    have hmsAt : (p₀.members[idx]'hidxP).cvT = m.cv := by
      have hlenZ : ((cvTsS.zip nIdxsS).zip
          (blockGroups p₀.memberNames p₀.lps p₀.nP p₀.k (csS.map fun c => (c.1, c.2.2)))).length =
          p₀.members.length := by
        simpa [List.length_map] using (congrArg List.length hp0MemEq).symm
      have hgetM := congrArg (fun l => l[idx]?) hp0MemEq
      have hidxZ : idx < ((cvTsS.zip nIdxsS).zip
          (blockGroups p₀.memberNames p₀.lps p₀.nP p₀.k (csS.map fun c => (c.1, c.2.2)))).length :=
        hlenZ ▸ hidxP
      rw [List.getElem?_eq_getElem hidxP, List.getElem?_map, List.getElem?_eq_getElem hidxZ] at hgetM
      simp only [Option.map_some, Option.some.injEq, List.getElem_zip] at hgetM
      exact (congrArg MemberShape.cvT hgetM).trans hget
    have h1 := (hresM0 (p₀.members[idx]'hidxP) (List.getElem_mem hidxP)).2
    rw [hmsAt] at h1; exact h1
  have hresC : ∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors, reservedBasisNames.contains ct.key = false := by
    intro m hm ct hct
    have hsh := blockParts?_inv hparts
    unfold blockShape? at hsh
    rw [Declared.split (m0 :: dataRest) es] at hsh
    cases hm0c : (m0 :: dataRest).map Member.cv with
    | nil => simp at hm0c
    | cons cvT0 cvTs' =>
      rw [hm0c] at hsh
      cases hes' : es.map Eliminator.split with
      | nil => rw [hes'] at hsh; cases hsh
      | cons r0 rs' =>
        rw [hes'] at hsh; dsimp only at hsh
        cases hmc : blockMemberCounts? m0.raw.params (cvT0 :: cvTs').length
            (Declared.ctors (m0 :: dataRest)).length ((cvT0 :: cvTs').map (·.name))
            (r0 :: rs') 0 (cvT0 :: cvTs') with
        | none => rw [hmc] at hsh; cases hsh
        | some nIdxs =>
          rw [hmc] at hsh; dsimp only at hsh
          split at hsh
          · next hif =>
            simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hif
            exact (hif.2 ct.split (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨m, hm, hct⟩))).2
          · cases hsh
  have hresR : ∀ e ∈ es, reservedBasisNames.contains e.key = false := by
    intro e he
    have hrIn : e.split ∈ rsS := by rw [hrsSEq]; exact List.mem_map_of_mem he
    have hrcIn : (⟨e.split.1, e.split.2.2.1, e.split.2.1,
        recTargetOf p₀.memberNames e.split.2.1 e.split.1.type,
        e.split.2.2.2.map RecRule.rhs⟩ : RecShape .anon) ∈ p₀.recs := by
      rw [hp0RecsEq]; exact List.mem_map_of_mem hrIn
    exact hresR0 _ hrcIn
  obtain ⟨p₀_ord, hparts_ord, hpMembers_ord, hpNP_ord, hpLps_ord, hpLarge_ord⟩ :=
    Declared.blockParts_of_ordinary (m0 := m0) (e0 := e0)
      (nP := m0.raw.params) (nl := m0.raw.lvls) (delta := delta)
      rfl hes0 rfl hdelta (he0 e0 hes0) hends
      (fun m hm => (hmemFields m hm).1.trans hmlvl0.symm)
      (fun m hm ct hct => by
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hct
        obtain ⟨_, hp, hl⟩ := hctorFields m hm k ct hk
        exact ⟨hp.trans hnP0.symm, hl.trans hmlvl0.symm⟩)
      hresM hresC hresR hmemNd hret
  have hp₀Eq : p₀ = p₀_ord := Option.some.inj (hparts.symm.trans hparts_ord)
  have hpMembers : p₀.members = (m0 :: dataRest).map Member.shape := hp₀Eq ▸ hpMembers_ord
  have hpNP : p₀.nP = m0.raw.params := hp₀Eq ▸ hpNP_ord
  have hpLps : p₀.lps = List.range m0.raw.lvls := hp₀Eq ▸ hpLps_ord
  have hpLarge : p₀.large = (delta == 1) := hp₀Eq ▸ hpLarge_ord
  have hcvLen : cvTas.length = (p₀.complete p₁).members.length := by
    have : (p₀.complete p₁).members.length = p₀.members.length := by
      change p₁.members.length = _; rw [hmem1Eq]
    omega
  have hpNPP : (p₀.complete p₁).nP = m0.raw.params := by
    change p₁.nP = _; rw [hnP1Eq]; exact hpNP
  have hpLpsP : (p₀.complete p₁).lps = List.range m0.raw.lvls := by
    change p₁.lps = _; rw [hlps1Eq]; exact hpLps
  -- Extract `tr.originals` `RepList` (`xs`) at `tr.h₇`
  obtain ⟨source, ms, first, inds, _, _, _, _, _, _, _,
    hsrcR, hmutsR, hfirstR, horderR, _, _, _, _, _, _, _, _, _, _, hdeclR, _, _, _, _, _⟩ := hread
  have hsrcEq : source = c := Option.some.inj (hsrcR.symm.trans hrecA')
  subst source
  have haddr2 := Bytes.repAddressRef_heapMono₂ addrTy
    (htrace.locExt.trans extToLoad) htrace.ownerRef
  obtain ⟨_, bsO, cO, _, hashO, keyO, deO, _, _, _, _, _, _, repO⟩ :=
    Ingress.load_verified_constant_decode_bounded haddr2 obsLoad
  have hcOEq : cO = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr)
    (Core.hashed_mono subLoad hashO) keyO deO
  subst cO
  obtain ⟨_, _, _, _, _, ciO, infoO, _⟩ := repO
  have headO := (List.cons.inj (Aiur.Value.construct.inj ciO).2.2).1
  rw [← headO] at infoO
  obtain ⟨msO, shapeO, rowsO⟩ := Ingress.repConstantInfo_muts_inv infoO
  have hmsOEq : msO = ms := Ixon.ConstantInfo.muts.inj (shapeO.symm.trans hmutsR)
  subst msO
  have hmemO := membersRep_of_repMutConstList rowsO
  have hmem6 := repList_heapMono₂ _ (fun _ _ _ _ _ p => p) ext36 hmemO
  have haddr6 := Bytes.repAddressRef_heapMono₂ addrTy (obsLoad.heap_extends.trans ext36) haddr2
  obtain ⟨_, xs, hrepXs7, hnamesXs⟩ := Ingress.build_recur_addrs_spec hmem6 haddr6 obsOrigAddrs
  have hxsLen : xs.length = ms.size := by
    have h1 := congrArg List.length hnamesXs
    simp only [List.length_map, List.length_mapIdx, Array.length_toList] at h1; exact h1
  have hlenDataMs : (m0 :: dataRest).length = ms.size := by
    rw [← (declaredMembers_length_cl hdeclR).1]
    have h1 := congrArg List.length horderR
    simpa [Array.length_toList] using h1.symm
  have hlenCtorsAs : ctorsAs.length = (m0 :: dataRest).length := by
    have h1 := hCtors.1
    have h2 : ((p₀.complete p₁).members.zip cvTas).length = (p₀.complete p₁).members.length := by
      rw [List.length_zip]; omega
    have h3 : (p₀.complete p₁).members.length = (m0 :: dataRest).length := by
      change p₁.members.length = _; rw [hmem1Eq, hpMembers, List.length_map]
    omega
  -- Pin `trBnl = .field m0.raw.lvls` from `obsBlockElim`
  have hbnlEq : trBnl = .field (m0.raw.lvls : F) := by
    have h0Lt : 0 < xs.length := by rw [hxsLen, ← hlenDataMs]; exact Nat.zero_lt_succ _
    have hxsCons : ∃ a0 rest0, xs = a0 :: rest0 := by
      cases xs with | nil => simp at h0Lt | cons a0 rest0 => exact ⟨a0, rest0, rfl⟩
    obtain ⟨a0, rest0, hxsEq⟩ := hxsCons
    have hrep7_8 := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
      obsNoTypeRole.heap_extends hrepXs7
    rw [hxsEq] at hrep7_8
    cases hrep7_8 with
    | cons hcell0 ha0Ref _ =>
      have hld0 := Core.loadValue_enum_cell hcell0
      rw [hld0] at ldHead
      injection ldHead with hv0
      injection hv0 with _ _ hargs0
      simp only [List.cons.injEq, and_true] at hargs0
      obtain ⟨_, data0, c0', _, hh0', hk0', de0', _, _, _, hraw0'⟩ :=
        Ingress.get_ci_spec (RomBound.bounded_mono hbound subCi0)
          (hargs0.1 ▸ ha0Ref) obsCi0
      have ha0Eq : ixAddr a0 = memberAddr A 0 (.indc first) := by
        have h0 := congrArg (fun l => l[0]?) hnamesXs
        rw [hxsEq] at h0
        simp only [List.getElem?_map, List.getElem?_cons_zero, Option.map_some,
          List.getElem?_mapIdx, Array.getElem?_toList, hfirstR, Option.some.injEq] at h0
        rw [h0, htrace.ownerEq]; rfl
      have hrec0 := (hmembersA ms hmutsR 0 (.indc first) hfirstR).1
      have hc0'Eq : c0' = memberProjection A 0 (.indc first) :=
        hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans (ha0Eq ▸ hrec0))
          (Core.hashed_mono subCi0 hh0') hk0' de0'
      subst c0'
      simp only [Ingress.GetCIRawResult, memberProjection] at hraw0'
      obtain ⟨-, _, cB0, msB0, indB0, vB0, inCall0, keyB0, deB0, _, infoB0, memB0, actB0, repB0⟩ := hraw0'
      have hcB0Eq : cB0 = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA)
        (Core.hashed_mono subCi0 inCall0) keyB0 deB0
      subst cB0
      have hmsB0Eq : msB0 = ms := Ixon.ConstantInfo.muts.inj (infoB0.symm.trans hmutsR)
      subst msB0
      rw [Array.getElem?_toList] at memB0
      have hindB0Eq := Ixon.MutConst.indc.inj (Option.some.inj (memB0.symm.trans hfirstR))
      subst indB0
      have hvB0Eq := Except.ok.inj (actB0.symm.trans ldInd0)
      subst vB0
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hshape0, _⟩ := repB0
      have hfs0 := (Aiur.Value.construct.inj hshape0).2.2
      simp only [List.cons.injEq] at hfs0
      obtain ⟨ind0, _, _, hind0, hm0Eq, _, _⟩ :=
        declaredMembers_getElem_cl hdeclR (show (m0 :: dataRest)[0]? = some m0 from rfl)
      have hms0 : ms[0]? = some (.indc ind0) := by
        rw [← Array.getElem?_toList, horderR, List.getElem?_map, hind0]; rfl
      have hind0Eq : ind0 = first := Ixon.MutConst.indc.inj (Option.some.inj (hms0.symm.trans hfirstR))
      subst ind0
      have hm0Lvls : m0.raw.lvls = first.lvls.toNat := by
        rw [hm0Eq]; rfl
      rw [hfs0.1, hm0Lvls]
  -- Also extract `OriginalRows.checked` once for constructor well-scopedness (`hbdC`, `hdefC`, `hcidxEq`) and numeric bounds
  have horigRows := originalRows hbound htrace.subFam
    (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.obsFam
  have hchkOrig := OriginalRows.checked hbound horigRows unique
  obtain ⟨_, cA, msA, cleanA, _, _, hashA, keyA, deA, mutsA, _, smA, _, everyA⟩ := hchkOrig
  have hcAEq : cA = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hashA keyA deA
  subst cA
  have hmsAEq : msA = ms := Ixon.ConstantInfo.muts.inj (mutsA.symm.trans hmutsR)
  subst msA
  have hauxTr : AuxClassesTrace trClean htrace.ptrBlk _ _ _ _ _ :=
    extract_check_auxiliary_classes obsAuxClasses
  refine ⟨xs, trOrig, trClean, htrace.ptrBlk, _, _, _, _, _, _, hauxTr,
    fun h₁ ext => repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext hrepXs7, ?_⟩
  intro ctx holes hctx
  obtain ⟨hctxNames, hctxNP, hctxLps, _, _⟩ := blockNestCtx_fields hctx
  have hnamesEqData : ctx.names = (m0 :: dataRest).map Member.key := by
    rw [hctxNames]
    change p₁.memberNames = _
    simp only [BlockShape.memberNames, hmem1Eq, hpMembers, List.map_map]
    rfl
  have hcover : ∀ a : Bytes.Address, cS₁.κ (ixAddr a) ∈ ctx.names →
      ∃ b ∈ xs, ixAddr b = ixAddr a := by
    intro a ha
    rw [hnamesEqData] at ha
    obtain ⟨m, hm, hmKey⟩ := List.mem_map.mp ha
    obtain ⟨idx, hidx⟩ := List.getElem?_of_mem hm
    obtain ⟨ind, _, _, hindJ, hmEq, _, _⟩ := declaredMembers_getElem_cl hdeclR hidx
    have hmsI : ms[idx]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
    have hidxXs : idx < xs.length := by
      have := (List.getElem?_eq_some_iff.mp hidx).1; omega
    refine ⟨xs[idx]'hidxXs, List.getElem_mem hidxXs, ?_⟩
    have haddrXs : ixAddr (xs[idx]'hidxXs) = Core.iprjAddr (ixAddr b₀) idx := by
      have h0 := congrArg (fun l => l[idx]?) hnamesXs
      simp only [List.getElem?_map, List.getElem?_eq_getElem hidxXs, Option.map_some,
        List.getElem?_mapIdx, Array.getElem?_toList, hmsI, Option.some.injEq] at h0
      rw [h0, hb₀TrEq]; rfl
    have hmKeyAddr : m.key = keyOf t (Core.iprjAddr (ixAddr b₀) idx) := by
      rw [hmEq]; simp [Declared.fromRecord, Core.iprjAddr, Core.projAddr,
        memberAddr, memberProjection]
    rw [hmKeyAddr] at hmKey
    have hkeyEq : Core.keyOf t (Core.iprjAddr (ixAddr b₀) idx) = Core.keyOf t (ixAddr a) := by
      rw [LoadedReads.keyOf_eq, hmKey]; exact (LoadedReads.keyOf_eq t (ixAddr a)).symm
    rw [haddrXs]
    exact Core.keyOf_inj htwf hkeyEq
  refine ⟨hcover, ?_⟩
  -- For every constructor `ct ∈ cs ∈ ctorsAs`, extract `UniformOccsTrace` & `PosFieldsTrace`!
  intro cs hcs ct hct
  obtain ⟨idx, hidxCs, rfl⟩ := List.mem_iff_getElem.mp hcs
  obtain ⟨j, hjCt, rfl⟩ := List.mem_iff_getElem.mp hct
  have hidxD : idx < (m0 :: dataRest).length := hlenCtorsAs ▸ hidxCs
  have hidxP : idx < (p₀.complete p₁).members.length := by
    change idx < p₁.members.length; rw [hmem1Eq, hpMembers, List.length_map]; exact hidxD
  let mem := (m0 :: dataRest)[idx]'hidxD
  have hmemAt : (m0 :: dataRest)[idx]? = some mem := List.getElem?_eq_getElem hidxD
  obtain ⟨ind, _, xsM, hindJ, hmEq, _, hxsM⟩ := declaredMembers_getElem_cl hdeclR hmemAt
  have hmsI : ms[idx]? = some (.indc ind) := by
    rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
  have hidxXs : idx < xs.length := by omega
  have hidx64 : idx.toUInt64.toNat = idx := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_trans hidxD hmemLt)
  -- Relate `(ctorsAs[idx])[j]` to `ind.ctors[j]`
  have hctorsLenAt : (ctorsAs[idx]'hidxCs).length = ind.ctors.size := by
    have hidxZ : idx < ((p₀.complete p₁).members.zip cvTas).length := by rw [List.length_zip]; omega
    obtain ⟨cs', _, hcs', _, hdeclC⟩ := hCtors.2.2 idx _ (List.getElem?_eq_getElem hidxZ)
    have hcsEq : cs' = ctorsAs[idx]'hidxCs :=
      Option.some.inj (hcs'.symm.trans (List.getElem?_eq_getElem hidxCs))
    have hidxP1 : idx < p₁.members.length := hidxP
    have hmemZip : (((p₀.complete p₁).members.zip cvTas)[idx]'hidxZ).1 = mem.shape := by
      rw [List.getElem_zip]
      change (p₁.members[idx]'hidxP1) = mem.shape
      have hget := congrArg (fun l => l[idx]?) (hmem1Eq.trans hpMembers)
      rw [List.getElem?_eq_getElem hidxP1, List.getElem?_map, hmemAt] at hget
      exact Option.some.inj hget
    rw [← hcsEq, hdeclC.1, hmemZip, hmEq]
    simp [Member.shape, Declared.fromRecord, Declared.fieldRows, mapM_option_length_cl hxsM]
  have hjInd : j < ind.ctors.size := hctorsLenAt ▸ hjCt
  have hctJ : ind.ctors[j]? = some (ind.ctors[j]'hjInd) := Array.getElem?_eq_getElem hjInd
  have hjMem : j < mem.ctors.length := by
    rw [hmEq]; simp [Declared.fromRecord, Declared.fieldRows, mapM_option_length_cl hxsM, hjInd]
  -- Extract `peers_agree_at_cl` at member `idx`
  have hrepXsPeers := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
    (obsNoTypeRole.heap_extends.trans extToPeers) hrepXs7
  obtain ⟨addrP, ptrP, tyP, npP, niP, ncP, isUP, mblkP, iidxP, rG2,
    hP_j, hP_j1, hGuards, hGuards', csCiP, csG2,
    extPeers_j, extP_j1, extP_guards, haRefP, obsCiP, ldIndP, obsG2, subCiP, subG2⟩ :=
    peers_agree_at_cl hrepXsPeers obsPeers idx hidxXs
  have hsubCiP : ∀ cl ∈ csCiP, cl ∈ calls := fun cl h => subPeers cl (subCiP cl h)
  have hsubG2 : ∀ cl ∈ csG2, cl ∈ calls := fun cl h => subPeers cl (subG2 cl h)
  -- Pin `obsCiP` to `ind` using `hS.record_eq` + `hmembersA`
  obtain ⟨_, dataP, cP', _, hhP', hkP', deP', _, _, _, hrawP'⟩ :=
    Ingress.get_ci_spec (RomBound.bounded_mono hbound hsubCiP) haRefP obsCiP
  have haPEq : ixAddr (xs[idx]'hidxXs) = memberAddr A idx (.indc ind) := by
    have h0 := congrArg (fun l => l[idx]?) hnamesXs
    simp only [List.getElem?_map, List.getElem?_eq_getElem hidxXs, Option.map_some,
      List.getElem?_mapIdx, Array.getElem?_toList, hmsI, Option.some.injEq] at h0
    rw [h0, htrace.ownerEq]; rfl
  have hrecIdx := (hmembersA ms hmutsR idx (.indc ind) hmsI).1
  have hcP'Eq : cP' = memberProjection A idx (.indc ind) :=
    hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans (haPEq ▸ hrecIdx))
      (Core.hashed_mono hsubCiP hhP') hkP' deP'
  subst cP'
  simp only [Ingress.GetCIRawResult, memberProjection] at hrawP'
  obtain ⟨-, _, cBP, msBP, indBP, vBP, inCallP, keyBP, deBP, _, infoBP, memBP, actBP, repBP⟩ := hrawP'
  have hcBPEq : cBP = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA)
    (Core.hashed_mono hsubCiP inCallP) keyBP deBP
  subst cBP
  have hmsBPEq : msBP = ms := Ixon.ConstantInfo.muts.inj (infoBP.symm.trans hmutsR)
  subst msBP
  rw [hidx64, Array.getElem?_toList] at memBP
  have hindBPEq := Ixon.MutConst.indc.inj (Option.some.inj (memBP.symm.trans hmsI))
  subst indBP
  have hvBPEq := Except.ok.inj (actBP.symm.trans ldIndP)
  subst vBP
  obtain ⟨_, _, _, _, _, _, _, bP, hbpAddr, hbpRef, hshapeP, _⟩ := repBP
  have hfsP := (Aiur.Value.construct.inj hshapeP).2.2
  simp only [List.cons.injEq] at hfsP
  obtain ⟨_, _, hnpP, _, hncP, hisUP, hmblkP, hiidxP⟩ := hfsP
  have hbPEq : bP = b₀ := Decl.ixAddr_inj (hbpAddr.trans hb₀.symm)
  subst bP
  -- From `hlogA : InLogic c`, `ind.isUnsafe = false` → `isUP = .field 0`!
  have hindSafe : ind.isUnsafe = false := by
    have h1 := hlogA
    simp only [InLogic, hmutsR] at h1
    have hmemMs : Ixon.MutConst.indc ind ∈ ms.toList :=
      List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hmsI)
    have h2 := h1 (.indc ind) hmemMs
    simp only [IxVM.Consistency.InLogicMut] at h2
    exact h2.1
  have hisU0 : isUP = .field 0 := by rw [hisUP, hindSafe]; rfl
  have hparInd : ind.params.toNat = ctx.nP := by
    have h1 := (hmemFields mem (List.getElem_mem hidxD)).2.trans hnP0.symm
    rw [hmEq] at h1
    dsimp only [Declared.fromRecord, Reader.indRecordOf] at h1
    rw [h1, hctxNP, hpNPP]
  have hlvlInd : ind.lvls.toNat = m0.raw.lvls := by
    have h1 := (hmemFields mem (List.getElem_mem hidxD)).1.trans hmlvl0.symm
    rw [hmEq] at h1; exact h1
  have hchk := everyA idx ind hmsI
  obtain ⟨_, rfl, rfl, hnlInd, hpInd, _, hcInd, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, baseA, childA, constructorsA⟩ := hchk
  have hidx56 : idx < 72057594037927936 := by omega
  have hncInd56 : ind.ctors.size < 72057594037927936 := hcInd
  have hctxNpEq : ctx.nP = m0.raw.params := hctxNP.trans hpNPP
  -- Index `obsG2'` at constructor `j` via `ctorGuards_at_safe`!
  have obsG2' : ObsFn W "KernelModeled::check_modeled_ctor_guards"
      [trClean, mblkP, .field (idx : F), .field (ind.ctors.size : F), .field (0 : F),
        trOrig, .field (m0.raw.lvls : F), .field (m0.raw.params : F), tyP,
        trLvl0, .field 0] hGuards rG2 hGuards' csG2 := by
    have hobsG2 := obsG2
    rw [hiidxP.1, hidx64, hncP, hbnlEq, hnpP, hparInd, hctxNpEq, hisU0] at hobsG2
    exact hobsG2
  obtain ⟨ptrC, ctyV, w1, w2, w3, w4, w5, w6, w7, rUnif, rParam, rUniv, rPos,
    h0C, h1C, h1'C, h2C, h3C, h4C, h5C, csCprj, csUnif, csParam, csUniv, csPos,
    extG_0, obsCprj, ldCtor, allocNil, obsUnif, obsParam, _obsUniv, obsPos,
    subCprj, subUnif, _subParam, _subUniv, subPos,
    ext1_1', ext1'_2, ext2_3, ext3_4, _ext4_5⟩ :=
    ctorGuards_at_safe hncInd56 ind.ctors.size 0 (Nat.zero_add _) obsG2' j (Nat.zero_le _) hjInd
  have hsubPos : ∀ cl ∈ csPos, cl ∈ calls := fun cl hc => hsubG2 cl (subPos cl hc)
  have hposTr := extract_check_modeled_positivity hsubPos obsPos
  obtain ⟨hP1, hP2, hP2r, hP3, hP4, hP5, _classesP, bodyV, ptypes,
    hhP1, hhP2, hobsRecIn, hhP3, hobsPeelIn, hobsPtypesFreeIn, hposFieldsAt⟩ := hposTr
  have hposFields := hposFieldsAt.toPosFieldsTrace
  -- Prove `Decl.TmExact cS₁.κ 0 (fun _ => default) h1C 0 ((ctorsAs[idx]'hidxCs)[j]'hjCt).1.type ctyV`
  have hsubCprjCalls : ∀ cl ∈ csCprj, cl ∈ calls := fun cl hc => hsubG2 cl (subCprj cl hc)
  have hblkRef0 : Bytes.RepAddressRef addrTy h0C b₀ mblkP :=
    Bytes.repAddressRef_heapMono₂ addrTy (extP_guards.trans extG_0) (hmblkP ▸ hbpRef)
  have htrA : Traversal calls ind cleanA (.field (ind.indices.toNat : F)) htrace.ptrBlk idx 0 _ :=
    ⟨_, _, _, childA, by simpa using constructorsA⟩
  obtain ⟨declaredC, hreadC, hbdC, hdefC, hcidxEq⟩ :=
    traversal_ctor_closed_cl ht hS.blobs hbound unique hashA keyA deA mutsA hmsI
      (by omega) hcInd hnlInd hpInd ind.ctors.size 0 (Nat.zero_add _) baseA htrA j (Nat.zero_le _)
      (ind.ctors[j]'hjInd) hctJ
  rw [hb₀TrEq] at hreadC
  have hgoodCprj : Core.Good cS₁.toCtx csCprj :=
    ⟨fun hc => hnoCol (Claim.hashedCollision_mono (fun cl hcl => hsubCprjCalls cl hcl) hc),
      RomBound.bounded_mono hbound hsubCprjCalls⟩
  have hrecAtA : Ix.Cert.recordAt E₀ (ixAddr b₀) = some c :=
    (hS.recordOf_eq_recordAt _).symm.trans hrecA'
  have hcanC := hctorAligned c ms hrecAtA hmutsR idx hidxD hidxCs ind hmsI j
    (by simpa [Member.shape] using hjMem) hjCt
    (ind.ctors[j]'hjInd) hctJ
  have hxsMLen : xsM.length = ind.ctors.size := by
    have h := mapM_option_length_cl hxsM
    simpa [Array.length_toList] using h
  have hjXsM : j < xsM.length := hxsMLen.symm ▸ hjInd
  have hreadC_mem : (exprReader t E₀.blobs.get? c id (blockSelf t (ixAddr b₀) ms)).read
      (ind.ctors[j]'hjInd).typ = .ok (mem.ctors[j]'hjMem).raw.type := by
    have hctRaw : (mem.ctors[j]'hjMem).raw = xsM[j]'hjXsM := by
      have hget := congrArg (fun l => l[j]?) (congrArg Member.ctors hmEq)
      rw [List.getElem?_eq_getElem hjMem] at hget
      simp only [Declared.fromRecord, Declared.fieldRows, List.getElem?_map,
        List.getElem?_eq_getElem hjXsM] at hget
      have h1 := Option.some.inj hget
      rw [h1]
    have hwire : ∀ (as : List Ixon.Constructor) (bs : List (CtorRecord .anon)),
        as.mapM (ctorWireAt t (fun x => E₀.blobs.get? x) (ixAddr b₀) c ms) = some bs →
        ∀ (i : Nat) (a : Ixon.Constructor) (b : CtorRecord .anon),
          as[i]? = some a → bs[i]? = some b →
          ctorWireAt t (fun x => E₀.blobs.get? x) (ixAddr b₀) c ms a = some b := by
      intro as
      induction as with
      | nil => intro _ _ _ _ _ ha; simp at ha
      | cons a₀ as ih =>
        intro bs hmap i a b ha hb
        rw [List.mapM_cons] at hmap
        cases hf : ctorWireAt t (fun x => E₀.blobs.get? x) (ixAddr b₀) c ms a₀ with
        | none => rw [hf] at hmap; cases hmap
        | some b₀' =>
          rw [hf] at hmap
          cases hr : as.mapM (ctorWireAt t (fun x => E₀.blobs.get? x) (ixAddr b₀) c ms) with
          | none => rw [hr] at hmap; cases hmap
          | some bs' =>
            rw [hr] at hmap
            simp only [bind, Option.bind, pure, Option.some.injEq] at hmap
            subst hmap
            cases i with
            | zero =>
              have ea := Option.some.inj ha; have eb := Option.some.inj hb
              subst ea eb; exact hf
            | succ i' => exact ih bs' hr i' a b (by simpa using ha) (by simpa using hb)
    have hw := hwire ind.ctors.toList xsM hxsM j (ind.ctors[j]'hjInd)
      (xsM[j]'hjXsM)
      (by rw [Array.getElem?_toList]; exact hctJ) (List.getElem?_eq_getElem hjXsM)
    unfold ctorWireAt at hw
    simp only [Option.map_eq_some_iff] at hw
    obtain ⟨tyC, hreadTyC, hcrEq⟩ := hw
    have hreadEq : (exprReader t (fun x => E₀.blobs.get? x) c id (blockSelf t (ixAddr b₀) ms)).read
        (ind.ctors[j]'hjInd).typ = .ok tyC := by
      cases h : (exprReader t (fun x => E₀.blobs.get? x) c id (blockSelf t (ixAddr b₀) ms)).read
          (ind.ctors[j]'hjInd).typ with
      | error _ => rw [h] at hreadTyC; cases hreadTyC
      | ok v => rw [h] at hreadTyC; simp only [Except.toOption, Option.some.injEq] at hreadTyC; subst hreadTyC; rfl
    rw [hctRaw, ← hcrEq]; exact hreadEq
  have hdeclEq : declaredC = (mem.ctors[j]'hjMem).raw.type :=
    Except.ok.inj (hreadC.symm.trans hreadC_mem)
  rw [hdeclEq] at hbdC hdefC
  have hiF : ZMod.val (idx : F) = idx := ZMod.val_natCast_of_lt (by unfold U32.Goldilocks.modulus; omega)
  have hjF : ZMod.val (j : F) = j := ZMod.val_natCast_of_lt (by unfold U32.Goldilocks.modulus; omega)
  obtain ⟨-, -, -, blkBytes, cb', ms', ind', ct', blobs, vC, hhB, haB, hexB, -, hcb, hms, hcts,
    hhp, hld, hraw, tree, plan, built, planned, hlev⟩ :=
    Ingress.get_ci_cprj_origin_spec hgoodCprj.2 hblkRef0 obsCprj
  rw [← ZMod.natCast_zmod_val (j : F)] at planned
  have hcBEq : cb' = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA')
    (Core.hashed_mono hsubCprjCalls hhB) haB hexB
  subst cb'
  have hmsEq' : ms = ms' := Ixon.ConstantInfo.muts.inj (hmutsR.symm.trans hcb)
  subst ms'
  have hms' : ms[ZMod.val (idx : F)]? = some (.indc ind') := by rw [← Array.getElem?_toList]; exact hms
  have hiEq' : ind = ind' := Ixon.MutConst.indc.inj (Option.some.inj ((hiF ▸ hmsI).symm.trans hms'))
  subst ind'
  have hct' : ind.ctors.toList[ZMod.val (j : F)]? = some (ind.ctors[j]'hjInd) := by
    rw [Array.getElem?_toList, hjF]; exact hctJ
  have hcEq' : ind.ctors[j]'hjInd = ct' := Option.some.inj (hct'.symm.trans hcts)
  subst ct'
  obtain ⟨hlvlsC, _, _, _, _, tyPtrC, _, _, _, _, hvC, rtyC⟩ := hraw
  subst hvC
  obtain ⟨countC, typePtrC, fieldsC, shapeC, traceC⟩ := hlev
  injection shapeC with _ _ hargsC
  injection hargsC with _ hrestC
  injection hrestC with htpC _
  subst htpC
  have hagreeC := LoadedReads.blobReadAgreement_of_noCollision hgoodCprj.1 hhp t
  have hreadC_rec : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t (fun x => E₀.blobs.get? x)) c
      (Ix.Kernel.Reader.recParam (List.range (ind.ctors[j]'hjInd).lvls.toNat))
      (blockSelf t (ixAddr b₀) ms)).read (ind.ctors[j]'hjInd).typ =
      .ok (mem.ctors[j]'hjMem).raw.type := by
    have hrecId : Ix.Kernel.Reader.recParam (List.range (ind.ctors[j]'hjInd).lvls.toNat) = id := by
      funext i
      simp only [Ix.Kernel.Reader.recParam, id_eq]
      by_cases hi : i < (ind.ctors[j]'hjInd).lvls.toNat
      · simp [List.getD, List.getElem?_range hi]
      · have hle : (List.range (ind.ctors[j]'hjInd).lvls.toNat).length ≤ i := by
          rw [List.length_range]; exact Nat.le_of_not_lt hi
        simp [List.getD, List.getElem?_eq_none hle]
    rw [hrecId]; exact hreadC_mem
  obtain ⟨ty', _, htmCExact0, htraceC⟩ :=
    rtyC.toTmCExactTrace_of_blobAgreement (κ := Core.keyOf t)
      (ps := List.range (ind.ctors[j]'hjInd).lvls.toNat)
      (by simp) (by simpa using hlvlsC)
      (LoadedReads.readCtx_keyAt_inv ht (fun x => E₀.blobs.get? x))
      (LoadedReads.blockSelf_key t (ixAddr b₀) ms) hagreeC hreadC_rec hbdC hdefC
  have hapC := htraceC plan traceC []
  rw [List.append_nil] at hapC
  have hcan' : canonBinderAnn c (ind.ctors[j]'hjInd).lvls.toNat
      (((Ingress.mutsRootOffset ms.toList (ZMod.val (idx : F)) : Nat) : F) + 1 +
        ((ZMod.val (j : F) : Nat) : F))
      (ind.ctors[j]'hjInd).typ (mem.ctors[j]'hjMem).raw.type = some ty' :=
    canonBinderAnn_eq built planned hapC
  rw [Decl.posOf_range] at htmCExact0
  rw [hiF, hjF] at hcan'
  have hshapeTyEq : (mem.shape.ctors[j]'(by simpa [Member.shape] using hjMem)).1.type =
      (mem.ctors[j]'hjMem).raw.type := by
    simp only [Member.shape, List.getElem_map, FieldRow.cv]
  have hcanC' : canonBinderAnn c (ind.ctors[j]'hjInd).lvls.toNat
      (((Ingress.mutsRootOffset ms.toList idx : Nat) : F) + 1 + ((j : Nat) : F))
      (ind.ctors[j]'hjInd).typ (mem.ctors[j]'hjMem).raw.type =
      some ((ctorsAs[idx]'hidxCs)[j]'hjCt).1.type := by
    rw [← hshapeTyEq]; exact hcanC
  have htyEq : ty' = ((ctorsAs[idx]'hidxCs)[j]'hjCt).1.type :=
    Option.some.inj (hcan'.symm.trans hcanC')
  rw [hld] at ldCtor
  injection ldCtor with hvCtor
  injection hvCtor with _ _ hargsCtor
  simp only [List.cons.injEq] at hargsCtor
  have hctyEq : ctyV = tyPtrC := hargsCtor.2.1.symm
  have htmExact : Decl.TmExact cS₁.κ 0 (fun _ => default) h1C 0
      ((ctorsAs[idx]'hidxCs)[j]'hjCt).1.type ctyV := by
    rw [← htyEq, hctyEq]
    exact htmCExact0 0 (fun _ => default)
  have hlpsCt : ((ctorsAs[idx]'hidxCs)[j]'hjCt).1.levelParams = List.range m0.raw.lvls := by
    have hidxZ : idx < ((p₀.complete p₁).members.zip cvTas).length := by rw [List.length_zip]; omega
    obtain ⟨cs', _, hcs', _, hdeclC⟩ := hCtors.2.2 idx _ (List.getElem?_eq_getElem hidxZ)
    have hcsEq : cs' = ctorsAs[idx]'hidxCs :=
      Option.some.inj (hcs'.symm.trans (List.getElem?_eq_getElem hidxCs))
    have hidxP1 : idx < p₁.members.length := hidxP
    have hmemZip : (((p₀.complete p₁).members.zip cvTas)[idx]'hidxZ).1 = mem.shape := by
      rw [List.getElem_zip]
      change (p₁.members[idx]'hidxP1) = mem.shape
      have hget := congrArg (fun l => l[idx]?) (hmem1Eq.trans hpMembers)
      rw [List.getElem?_eq_getElem hidxP1, List.getElem?_map, hmemAt] at hget
      exact Option.some.inj hget
    have hjMs : j < mem.shape.ctors.length := by rw [← hmemZip, ← hdeclC.1, hcsEq]; exact hjCt
    obtain ⟨_, _, _, hrun⟩ := hdeclC.2.2 j _ _ (by rw [hmemZip]; exact List.getElem?_eq_getElem hjMs)
      (by rw [hcsEq]; exact List.getElem?_eq_getElem hjCt)
    have hlpRun : ((ctorsAs[idx]'hidxCs)[j]'hjCt).1.levelParams = (mem.shape.ctors[j]'hjMs).1.levelParams := by
      obtain ⟨-, -, -, -, -, -, _, -, -, -, -, -, -, -, hcvEq⟩ := hrun.1.inv
      rw [hcvEq]
    have hlpFr : (mem.shape.ctors[j]'hjMs).1.levelParams = List.range m0.raw.lvls := by
      simp only [Member.shape, List.getElem_map, FieldRow.cv]
      have hcf := (hctorFields mem (List.getElem_mem hidxD) j (mem.ctors[j]'hjMem)
        (List.getElem?_eq_getElem hjMem)).2.2.trans hmlvl0.symm
      rw [hcf]
    rw [hlpRun, hlpFr]
  have hlpsLenEq : ((ctorsAs[idx]'hidxCs)[j]'hjCt).1.levelParams.length = m0.raw.lvls := by
    rw [hlpsCt, List.length_range]
  have hlead : LeadingForalls h1C ctx.nP ctyV :=
    leadingForalls_of_check_param_agreement (by omega) (ext1_1'.trans ext1'_2) htmExact
      (hctxNpEq ▸ obsParam)
  have hnilRep : RepList Core.kexprListEnum (Decl.TmExact cS₁.κ 0 (fun _ => default) · 0) h1'C []
      (.ptr (.enum Obs.Names.«Lists::Node<&KernelTypes::KExprNode>») h1C.length) :=
    .nil (by rw [allocNil]; simp [Core.kexprListEnum, Obs.Names.«Lists::Node<&KernelTypes::KExprNode>»])
  have ext7_Unif : Heap.Extends _ h1'C :=
    obsNoTypeRole.heap_extends.trans (extToPeers.trans (extPeers_j.trans (extP_j1.trans
      (extP_guards.trans (extG_0.trans (obsCprj.heap_extends.trans ext1_1'))))))
  have ext1_4 : Heap.Extends h1C h4C := ext1_1'.trans (ext1'_2.trans (ext2_3.trans ext3_4))
  have ext4_P5 : Heap.Extends h4C hP5 :=
    (heap_extends_snoc_cl hhP1).trans ((heap_extends_snoc_cl hhP2).trans
      (hobsRecIn.heap_extends.trans ((heap_extends_snoc_cl hhP3).trans
        (hobsPeelIn.heap_extends.trans hobsPtypesFreeIn.heap_extends))))
  have ext1_P5 : Heap.Extends h1C hP5 := ext1_4.trans ext4_P5
  have hrcP5 : Core.RCRep cS₁.t cS₁.lim hP5 trClean := by
    have ext7_4C : Heap.Extends _ h4C :=
      obsNoTypeRole.heap_extends.trans (extToPeers.trans (extPeers_j.trans (extP_j1.trans
        (extP_guards.trans (extG_0.trans (obsCprj.heap_extends.trans ext1_4))))))
    exact Core.RCRep.mono (ext1_7.trans (ext7_4C.trans ext4_P5)) hrcClean
  have hblocksRep : ∀ h₀, Heap.Extends hP5 h₀ →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ [b₀]
        (.ptr (.enum Obs.Names.«Lists::Node<&[Field; 32]>») hP1.length) := by
    intro h₀ ext0
    have extP2_0 : Heap.Extends hP2 h₀ :=
      hobsRecIn.heap_extends.trans ((heap_extends_snoc_cl hhP3).trans
        (hobsPeelIn.heap_extends.trans (hobsPtypesFreeIn.heap_extends.trans ext0)))
    have ext0_4C : Heap.Extends h0C h4C := obsCprj.heap_extends.trans ext1_4
    have ext4C_0 : Heap.Extends h4C h₀ := ext4_P5.trans ext0
    have hb₀_0 : Bytes.RepAddressRef addrTy h₀ b₀ mblkP :=
      Bytes.repAddressRef_heapMono₂ addrTy (ext0_4C.trans ext4C_0) hblkRef0
    have hnilB : RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ []
        (.ptr (.enum Obs.Names.«Lists::Node<&[Field; 32]>») h4C.length) := by
      refine .nil ?_
      have h1 : hP1[h4C.length]? = some (.construct Obs.Names.«Lists::Node<&[Field; 32]>» "Nil" []) := by
        rw [hhP1]; simp
      exact ((heap_extends_snoc_cl hhP2).trans extP2_0).getElem?_eq h1
    refine .cons ?_ hb₀_0 hnilB
    have h2 : hP2[hP1.length]? = some (.construct Obs.Names.«Lists::Node<&[Field; 32]>» "Cons"
        [mblkP, .ptr (.enum Obs.Names.«Lists::Node<&[Field; 32]>») h4C.length]) := by
      rw [hhP2]; simp
    exact extP2_0.getElem?_eq h2
  refine ⟨ctyV, .ptr (.enum Obs.Names.«Lists::Node<&KernelTypes::KExprNode>») h1C.length, rUnif,
    .ptr (.enum Obs.Names.«Lists::Node<&[Field; 32]>») hP1.length, ptypes, bodyV,
    h1C, h1'C, h2C, hP5, h5C, csUnif,
    ext7_Unif, ext1_1', ext1_P5, htmExact, hlead, hnilRep,
    fun cl hc => hsubG2 cl (subUnif cl hc),
    obsUnif, extract_check_uniform_occs obsUnif,
    by rw [hlpsLenEq]; exact hlpsCt,
    hlpsLenEq,
    by rw [hctxLps, hpLpsP, List.length_range, hlpsLenEq],
    hctxNpEq,
    by omega, by omega, hrcP5, hblocksRep, hposFields⟩

/-- **Stage 3a `UniformOccs` closure**: discharges `crest.nestOcc ctx.names 0 0 = false` via
`Stage3Closure.uniformOccs_nestRootCanon_occ_false` and reduces `piDomsOcc = false` to ONLY the
narrow `domains_memberFree` check (unconditionally `false` when `ctx.nP = 0`) via
`Stage3Closure.piDomsOcc_false_of_domains_memberFree`. -/
theorem ordinaryStage3_uniformOccs_closed
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c : Ixon.Constant} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat}
    {env : Env .anon} {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator} {delta : Nat}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (hnoCol : ¬ View.HashedCollision { env := E₀ } [] calls)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hlogA : InLogic c)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hb₀ : ixAddr b₀ = A) (hbRec : ixAddr bRec = rb)
    (hfreshA : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (helim : DeclaredElimination (m0 :: dataRest) es)
    (hdelta : delta ≤ 1)
    (he0 : ∀ e0, es[0]? = some e0 →
      e0.params = Ix.Kernel.Reader.recLps (delta == 1) (List.range m0.raw.lvls))
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    (hparts : blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀)
    (hInd : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀) env₁ cvTas p₁)
    (hCtors : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    (hctorAligned : CtorCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) ctorsAs)
    {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    (hctx : blockNestCtx (m := CheckM .anon) (p₀.complete p₁).toBlockShape cvTas
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env).find? = .ok (ctx, holes))
    (hdomainsFree : ∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
      ∀ bs body, ct.1.type.stripPis ctx.nP = some (bs, body) →
        ∀ p ∈ bs, exprMentionsAny ctx.names p.1 = false)
    (hdepBnd : ∀ (h₀ : Heap F) (eV : SV) (n : Nat),
      RomBound.HeapDescent h₀ (.enum Core.kexprEnum) eV n → n < 4294967296)
    (hlvlsBnd : ∀ {nl : Nat} {pus r₁ : SV} {h₂ h₃ : Heap F},
      Observed "KernelCheck::assert_lvls_are_params" [pus, .field (nl : F), .field 0] h₂ r₁ h₃ →
      ∃ csL, ObsFn Obs.W "KernelCheck::assert_lvls_are_params"
        [pus, .field (nl : F), .field 0] h₂ r₁ h₃ csL ∧ IxVM.Consistency.Bounded csL) :
    ∃ (membersV nlV npV : SV),
      ∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
        ∃ e args h h',
          UniformOccsTrace membersV nlV npV (.field 0) args e h h' ∧
          ct.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
          (∀ crest, nestRootCanon ctx ct.1 = some crest → crest.nestOcc ctx.names 0 0 = false) := by
  obtain ⟨memberAddrs, membersV, _, _, _, _, _, hStart, _, _, _, hmembers, hperCtx⟩ :=
    ordinaryStage3_ctorGuards_extract htrace hrecA hFamRec hS hbound hnoCol ht htwf hlogA hmembersA
      hb₀ hbRec hfreshA hread helim hdelta he0 hparts hInd hCtors hctorAligned
  obtain ⟨hcover, hper⟩ := hperCtx ctx holes hctx
  obtain ⟨_, hctorsFacts, _, _⟩ :=
    ordinaryStage3_facts htrace hrecA hFamRec hS hbound ht hb₀ hbRec hfreshA hread
      hparts hInd hCtors hctx
  refine ⟨membersV, .field (m0.raw.lvls : F), .field (m0.raw.params : F), ?_⟩
  intro cs hcs ct hct
  obtain ⟨ctyV, nilV, _, _, _, _, h₁, hUnif, hUnif', _, _, _,
    extStart, ext₁, _, htmExact, hlead, hnilRep, _, _, hUnifTr,
    hlpsRange, hlpsM0, hlpsLen, hctxNpEq, hnlLt, hnPLt, _, _, _⟩ := hper cs hcs ct hct
  obtain ⟨bs, body, hstrip⟩ := (hctorsFacts cs hcs ct hct).2
  have hfv : ct.1.type.hasFvar = false := by
    obtain ⟨idx, hidxCs, rfl⟩ := List.mem_iff_getElem.mp hcs
    obtain ⟨j, hjCt, rfl⟩ := List.mem_iff_getElem.mp hct
    have hidxZ : idx < ((p₀.complete p₁).members.zip cvTas).length := by rw [← hCtors.1]; exact hidxCs
    obtain ⟨cs', _, hcs', _, hdeclC⟩ := hCtors.2.2 idx _ (List.getElem?_eq_getElem hidxZ)
    have hcsEq : cs' = ctorsAs[idx]'hidxCs :=
      Option.some.inj (hcs'.symm.trans (List.getElem?_eq_getElem hidxCs))
    have hjM : j < (((p₀.complete p₁).members.zip cvTas)[idx]'hidxZ).1.ctors.length := by
      rw [← hdeclC.1, hcsEq]; exact hjCt
    obtain ⟨_, _, _, hrun⟩ := hdeclC.2.2 j _ _ (List.getElem?_eq_getElem hjM)
      (by rw [hcsEq]; exact List.getElem?_eq_getElem hjCt)
    obtain ⟨-, -, -, -, -, hnfv0, tyA0, -, -, hann0, -, -, -, -, hcvEq⟩ := hrun.1.inv
    rw [hcvEq]
    exact hasFvar_false_of_annot_zero_cl hann0 hnfv0
  refine ⟨ctyV, nilV, hUnif, hUnif', hUnifTr,
    piDomsOcc_false_of_domains_memberFree hstrip hfv (hdomainsFree cs hcs ct hct bs body hstrip),
    uniformOccs_nestRootCanon_occ_false hlpsRange hlpsLen hnlLt hnPLt
      hcover hmembers hlvlsBnd extStart ext₁ htmExact hlead (hdepBnd h₁ ctyV) hnilRep
      (by simpa only [hlpsM0, hctxNpEq] using hUnifTr)⟩

/-! ### Section 3b: `classKeyCanon`, `CtorsPosOk` sorts, `AuxClasses` / `ContKeyOk`, `mkPosOraclePinned` -/

/-- **Stage 3b `classKeyCanon` closure**: reduces both the `bvarB`/`fvarB` check and the
`rulesJ.annot` existence check on `(classKeyCanon ctx.params k).ds` to closedness, fvar scoping,
and `exprLetFree = true` via `Stage3Closure.classKeyCanon_bounds`. -/
theorem ordinaryStage3_classKeyCanon_closed
    {env₁ : Env .anon} {nP : Nat} {params : List (Expr .anon)} {motiveKeys : List (ClassKey .anon)}
    (hparams : ∀ p ∈ params, p.bvarB = 0 ∧ p.fvarB ≤ nP ∧ exprLetFree p = true)
    (hkeys : ∀ k ∈ motiveKeys, ∀ x ∈ k.ds, x.bvarB = 0 ∧ x.fvarB ≤ nP ∧ exprLetFree x = true) :
    (∀ k ∈ motiveKeys,
      ((classKeyCanon params k).ds.all fun x => x.bvarB == 0 && x.fvarB ≤ nP) = true) ∧
    (∀ k ∈ motiveKeys, ∀ x ∈ (classKeyCanon params k).ds,
      ∃ x', rulesJ.annot env₁ nP x x') := by
  refine ⟨fun k hk => ?_, fun k hk x hx => ?_⟩
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨hb, hf, _⟩ := classKeyCanon_bounds (env₁ := env₁) hparams (hkeys k hk) x hx
    simp [hb, hf]
  · obtain ⟨_, _, hann⟩ := classKeyCanon_bounds (env₁ := env₁) hparams (hkeys k hk) x hx
    exact ⟨x, hann⟩

private theorem openPisAtFvars_allLevelParamsDefined {lps : List LevelParam} :
    ∀ (n d : Nat) {e rest : Expr .anon} {pvs : List (Expr .anon)},
      e.allLevelParamsDefined lps = true →
      openPisAtFvars n e d = some (pvs, rest) →
      (∀ p ∈ pvs, p.allLevelParamsDefined lps = true) ∧ rest.allLevelParamsDefined lps = true
  | 0, _, e, _, _, he, hop => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    exact ⟨(fun _ hp => nomatch hp), he⟩
  | n + 1, d, .forallE dom b bm, rest, pvs, he, hop => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
    simp only [openPisAtFvars] at hop
    cases hrec : openPisAtFvars n (b.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hrec] at hop; cases hop
    | some pair =>
      rcases pair with ⟨pvs', rest'⟩
      rw [hrec] at hop
      simp only [Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨rfl, rfl⟩ := hop
      have hbInst : (b.instantiate1 (.fvar d dom)).allLevelParamsDefined lps = true :=
        allLevelParamsDefined_instantiate1 (v := .fvar d dom) he.1.1 b 0 he.1.2
      obtain ⟨hpvs', hrest'⟩ := openPisAtFvars_allLevelParamsDefined n (d + 1) hbInst hrec
      refine ⟨fun p hp => ?_, hrest'⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact he.1.1
      · exact hpvs' p hp'
  | _ + 1, _, .bvar _, _, _, _, hop | _ + 1, _, .fvar _ _, _, _, _, hop
  | _ + 1, _, .sort _, _, _, _, hop | _ + 1, _, .const _ _, _, _, _, hop
  | _ + 1, _, .app _ _, _, _, _, hop | _ + 1, _, .lam _ _ _, _, _, _, hop
  | _ + 1, _, .letE _ _ _ _, _, _, _, hop | _ + 1, _, .lit _, _, _, _, hop
  | _ + 1, _, .proj _ _ _, _, _, _, hop => by
    simp [openPisAtFvars] at hop

/-- **Stage 3b `CtorsPosOk` output level-scope, `openPisAtFvars`, and sort-typing closure**:
automatically discharges `hparamsLvl`, `hholesLvl`, `hctorsLvl`, `o.2.allLevelParamsDefined ctx.lps = true`,
and `openPisAtFvars ct.2 o.2 (ctx.hiAt 0) = some xq` from `BlockIndsRunJ` + `BlockCtorsRunJ` + `blockNestCtx`,
and reduces per-field sort typing through `Stage3Closure.ctorsPosOk_checkAbsCtorSorts_discharge`. -/
theorem ordinaryStage3_ctorsPosOk_sorts_closed
    {env : Env .anon} {T : OracleTables}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    {rootFuel : Expr .anon → Nat}
    {outss : List (List (List NestFieldKind × Expr .anon))}
    (hInd : BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀)
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env) cvTas p₁)
    (hCtors : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    (hctx : blockNestCtx (m := CheckM .anon) (p₀.complete p₁).toBlockShape cvTas
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env).find? = .ok (ctx, holes))
    (hmemLps : ∀ ms ∈ p₀.members, ms.cvT.levelParams = p₀.lps ∧
      ∀ ct ∈ ms.ctors, ct.1.levelParams = p₀.lps)
    (hwhLvl : ∀ d x y,
      (oracleOps T).whnf (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env) d x = .ok y →
      x.allLevelParamsDefined ctx.lps = true → y.allLevelParamsDefined ctx.lps = true)
    (hctorsPos : ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat))
        (os : List (List NestFieldKind × Expr .anon)),
      ctorsAs[m]? = some cs → outss[m]? = some os →
      CtorsPosOk semanticEqLvl (oracleOps T)
        (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env) ctx rootFuel [] [] (ctx.hiAt 0)
        (ctx.lps.map .param) ctx.params ctx.names holes cs os)
    (hfieldSorts : ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat))
        (os : List (List NestFieldKind × Expr .anon)) (i : Nat) (ct : ConstantVal .anon × Nat)
        (o : List NestFieldKind × Expr .anon) (xq : List (Expr .anon) × Expr .anon),
      ctorsAs[m]? = some cs → outss[m]? = some os →
      cs[i]? = some ct → os[i]? = some o →
      openPisAtFvars ct.2 o.2 (ctx.hiAt 0) = some xq →
      ∀ j < ct.2, ∀ fv, xq.1[j]? = some fv →
        ∃ ty u,
          (oracleOps T).inferType (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env)
            (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
          (oracleOps T).ensureSort (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env)
            (ctx.hiAt 0 + j) ty = .ok u ∧
          ((Level.isEquiv ctx.sort .zero == some true) = false →
            ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) :
    let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
    ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)),
      ctorsAs[m]? = some cs →
      ∀ (os : List (List NestFieldKind × Expr .anon)),
        outss[m]? = some os →
        ∀ (i : Nat) (ct : ConstantVal .anon × Nat), cs[i]? = some ct →
        ∀ (o : List NestFieldKind × Expr .anon), os[i]? = some o →
          o.2.allLevelParamsDefined ctx.lps = true ∧
          ∃ xq : List (Expr .anon) × Expr .anon,
            openPisAtFvars ct.2 o.2 (ctx.hiAt 0) = some xq ∧
            ∀ j < ct.2, ∃ fv ty u,
              xq.1[j]? = some fv ∧
              (oracleOps T).inferType env₁ (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
              (oracleOps T).ensureSort env₁ (ctx.hiAt 0 + j) ty = .ok u ∧
              ((Level.isEquiv ctx.sort .zero == some true) = false →
                ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort) := by
  intro env₁
  obtain ⟨_, ⟨s0, ss0, hp1Eq⟩, _, _⟩ := blockIndsRunJ_freshAt hInd
  obtain ⟨hcvLen0, hmem1Eq, _, hlps1Eq, hformInd⟩ := front_blockIndsRunJ_formers hInd
  obtain ⟨_, _, hctxLps, _, _⟩ := blockNestCtx_fields hctx
  have hlpsEq : ctx.lps = p₀.lps := by
    rw [hctxLps]
    exact hlps1Eq
  have hcvLvl : ∀ cv ∈ cvTas, cv.levelParams = ctx.lps ∧ cv.type.allLevelParamsDefined ctx.lps = true := by
    intro cv hcv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcv
    have hj0 : j < p₀.members.length := by omega
    obtain ⟨_, cv', _, hcv', _, _, hcvTlp, hcheck, _, _⟩ := hformInd j _ (List.getElem?_eq_getElem hj0)
    have hcvEq : cv' = cvTas[j]'hj := Option.some.inj (hcv'.symm.trans (List.getElem?_eq_getElem hj))
    rw [← hcvEq]
    obtain ⟨-, -, -, -, -, -, _, -, -, -, hdefA, -, -, -, hcvA⟩ := hcheck.inv
    have hlpM := (hmemLps (p₀.members[j]'hj0) (List.getElem_mem hj0)).1
    have hlpEq : _ = p₀.lps := hcvTlp.trans hlpM
    rw [hcvA, hlpsEq]
    exact ⟨hlpEq, hlpEq ▸ hdefA⟩
  -- Unpack `blockNestCtx` for `hparamsLvl` and `hholesLvl`
  have hparamsAndHoles :
      (∀ p ∈ ctx.params, p.allLevelParamsDefined ctx.lps = true) ∧
      (∀ h ∈ holes, h.allLevelParamsDefined ctx.lps = true) := by
    unfold blockNestCtx at hctx
    cases hcv0 : cvTas.head? with
    | none => simp [hcv0, unwrapOr, bind, Except.bind] at hctx
    | some cv0 =>
      rw [hcv0] at hctx
      simp only [unwrapOr, bind, Except.bind, pure, Except.pure] at hctx
      cases hop : openPisAtFvars (p₀.complete p₁).nP cv0.type 0 with
      | none => rw [hop] at hctx; cases hctx
      | some pair =>
        rcases pair with ⟨pvs, rest⟩
        rw [hop] at hctx; dsimp only at hctx
        cases hnh : nestHoles ((p₀.complete p₁).toBlockShape.nestCtx pvs env₁.find?) with
        | none => rw [hnh] at hctx; cases hctx
        | some hs =>
          rw [hnh] at hctx
          simp only [Except.ok.injEq, Prod.mk.injEq] at hctx
          obtain ⟨rfl, rfl⟩ := hctx
          have hpvsLvl : ∀ p ∈ pvs, p.allLevelParamsDefined
              ((p₀.complete p₁).toBlockShape.nestCtx pvs env₁.find?).lps = true :=
            (openPisAtFvars_allLevelParamsDefined (p₀.complete p₁).nP 0
              (hcvLvl cv0 (List.mem_of_head? hcv0)).2 hop).1
          refine ⟨hpvsLvl, ?_⟩
          intro h hh
          unfold nestHoles at hnh
          have hmemMap : ∀ (xs : List Nat) (ys : List (Expr .anon)) (f : Nat → Option (Expr .anon)),
              xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
            intro xs
            induction xs with
            | nil => intro ys f hm y hy; simp at hm; subst hm; nomatch hy
            | cons x xs ih =>
              intro ys f hm y hy
              rw [List.mapM_cons] at hm
              cases hx : f x with
              | none => rw [hx] at hm; cases hm
              | some y0 =>
                rw [hx] at hm
                cases hr : xs.mapM f with
                | none => rw [hr] at hm; cases hm
                | some ys' =>
                  rw [hr] at hm
                  simp only [bind, Option.bind, pure, Option.some.injEq] at hm
                  subst hm
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · exact ⟨x, List.mem_cons_self, hx⟩
                  · obtain ⟨x', hx', hfx'⟩ := ih ys' f hr y hy'
                    exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩
          obtain ⟨mm, hmmRange, hmmSome⟩ := hmemMap _ _ _ hnh h hh
          have hmmLt : mm < ((p₀.complete p₁).toBlockShape.nestCtx pvs env₁.find?).names.length :=
            List.mem_range.mp hmmRange
          dsimp only [BlockShape.nestCtx] at hmmSome
          set nm := (p₀.complete p₁).toBlockShape.memberNames.getD mm default
          cases hfi : env₁.find? nm with
          | none => rw [hfi] at hmmSome; cases hmmSome
          | some ci =>
            rw [hfi] at hmmSome
            cases ci with
            | indInfo cvM capsM =>
              dsimp only at hmmSome
              cases hinst : instPisWith pvs cvM.type with
              | none => rw [hinst] at hmmSome; cases hmmSome
              | some fty =>
                rw [hinst] at hmmSome
                simp only [Option.map_some, Option.some.injEq] at hmmSome
                subst hmmSome
                have hcvMMem : cvM ∈ cvTas := by
                  have hmem1 : nm ∈ p₁.memberNames := by
                    have hmmLt' : mm < p₁.memberNames.length := hmmLt
                    have hget : nm = p₁.memberNames[mm]'hmmLt' := by
                      show p₁.memberNames.getD mm default = p₁.memberNames[mm]'hmmLt'
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmmLt']; rfl
                    rw [hget]; exact List.getElem_mem hmmLt'
                  have hmemCv : nm ∈ cvTas.map (·.name) := by
                    obtain ⟨_, _, hcvNames, _⟩ := blockIndsRunJ_freshAt hInd
                    rw [hcvNames]
                    simpa [BlockShape.memberNames, hmem1Eq] using hmem1
                  obtain ⟨cv1, hcv1, hcv1Nm⟩ := List.mem_map.mp hmemCv
                  obtain ⟨_, _, _, hfreshM⟩ := blockIndsRunJ_freshAt hInd
                  have hgo : ∀ (xs : List (ConstantVal .anon)) (i : Nat) (e : Env .anon),
                      (consBlockInds p₁ (blockRawRec p₀) xs i e).find? nm = some (.indInfo cvM capsM) →
                      cvM ∈ xs ∨ e.find? nm = some (.indInfo cvM capsM) := by
                    intro xs
                    induction xs with
                    | nil => intro i e hf; exact Or.inr hf
                    | cons x xs ih =>
                      intro i e hf
                      unfold consBlockInds at hf
                      rcases ih (i + 1) _ hf with hmem | hbase
                      · exact Or.inl (List.mem_cons_of_mem _ hmem)
                      · rw [Env.find?_cons] at hbase
                        by_cases heq : x.name = nm
                        · simp only [ConstantInfo.name, ConstantInfo.toConstantVal, heq, ↓reduceIte,
                            Option.some.injEq, ConstantInfo.indInfo.injEq] at hbase
                          exact Or.inl (hbase.1 ▸ List.mem_cons_self)
                        · simp only [ConstantInfo.name, ConstantInfo.toConstantVal, heq, ↓reduceIte] at hbase
                          exact Or.inr hbase
                  rcases hgo cvTas 0 env hfi with hmem | hbase
                  · exact hmem
                  · have hfr := (hfreshM cv1 hcv1).1
                    rw [hcv1Nm] at hfr
                    rw [hfr] at hbase; cases hbase
                obtain ⟨_, hdefM⟩ := hcvLvl cvM hcvMMem
                show fty.allLevelParamsDefined _ = true
                exact allLevelParamsDefined_instPisWith hpvsLvl hdefM hinst
            | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _
            | recInfo _ _ _ _ | projInfo _ => cases hmmSome
  have hctorsLvl : ∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
      ct.1.levelParams.length = ctx.lps.length ∧
      ct.1.type.allLevelParamsDefined ct.1.levelParams = true := by
    intro cs hcs ct hct
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcs
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hct
    have hiZ : i < ((p₀.complete p₁).members.zip cvTas).length := by rw [← hCtors.1]; exact hi
    obtain ⟨cs', _, hcs', _, hdeclC⟩ := hCtors.2.2 i _ (List.getElem?_eq_getElem hiZ)
    have hcsEq : cs' = ctorsAs[i]'hi := Option.some.inj (hcs'.symm.trans (List.getElem?_eq_getElem hi))
    have hjM : j < (((p₀.complete p₁).members.zip cvTas)[i]'hiZ).1.ctors.length := by
      rw [← hdeclC.1, hcsEq]; exact hj
    obtain ⟨_, _, _, hrun⟩ := hdeclC.2.2 j _ _ (List.getElem?_eq_getElem hjM)
      (by rw [hcsEq]; exact List.getElem?_eq_getElem hj)
    obtain ⟨-, -, -, -, -, -, _, -, -, -, hdefA, -, -, -, hcvA⟩ := hrun.1.inv
    have hmsMem : (((p₀.complete p₁).members.zip cvTas)[i]'hiZ).1 ∈ p₀.members := by
      rw [List.getElem_zip]
      have h1 : (p₀.complete p₁).members = p₀.members := hmem1Eq
      have hmem : (p₀.complete p₁).members[i]'(List.lt_length_left_of_zip hiZ) ∈ (p₀.complete p₁).members :=
        List.getElem_mem _
      exact h1 ▸ hmem
    have hlpC := (hmemLps _ hmsMem).2 _ (List.getElem_mem hjM)
    rw [hcvA, hlpsEq]
    exact ⟨congrArg List.length hlpC, hlpC ▸ hdefA⟩
  exact ctorsPosOk_checkAbsCtorSorts_discharge hwhLvl hparamsAndHoles.1 hparamsAndHoles.2
    hctorsLvl hctorsPos hfieldSorts

/-! ## Section 4: Stage 4 Closures (`Stage4Closure` wired to `OrdinaryGateTrace`) -/

/-- **Stage 4 oracle pin closure**: pairs `ordOraclePins_sound` (Stage 2 `annPinC`, `infPinC`,
`srtPinC`) with `Stage4Closure.canonRecAnnPin E₀ rb rs es` (replacing `fun _ _ _ => none`). -/
theorem ordOraclePins_closed (E₀ : Ixon.Env) (A rb : _root_.Address)
    (rs : Array Ixon.MutConst) (m0 : Member) (dataRest : List Member) (es : List Eliminator) :
    let annPinC := canonCtorAnnPin E₀ A (m0 :: dataRest)
    let infPinC := bestSortInfPin (ordFormerSort m0)
    let srtPinC := bestSortSrtPin (ordFormerSort m0)
    let annPinR := canonRecAnnPin E₀ rb rs es
    (∀ env' d e e', annPinC env' d e = some e' → rulesJ.annot env' d e e') ∧
    (∀ env' d e ty, infPinC env' d e = some ty → rulesJ.infer env' d e ty) ∧
    (∀ env' d e ty, infPinC env' d e = some ty → ∃ u, rulesJ.sort env' d ty u) ∧
    (∀ env' d ty u, srtPinC env' d ty = some u → rulesJ.sort env' d ty u) ∧
    (∀ env' d e e', annPinR env' d e = some e' → rulesJ.annot env' d e e') := by
  obtain ⟨h1, h2, h3, h4, _⟩ := ordOraclePins_sound E₀ A m0 dataRest
  exact ⟨h1, h2, h3, h4, canonRecAnnPin_sound E₀ rb rs es⟩

/-- Unpacks `checkBlockClassesAt` + `classesNfs`: for every class `M ∈ Ms'`, member classes carry
`ctorsAs[mi]? = some M.ctors`, and outside classes resolve to an inductive in `env₁`. -/
theorem checkBlockClassesAt_member_ctors_and_outside
    {ops : CheckerOps .anon (CheckM .anon)} {env₁ env_ctors : Env .anon}
    {p : BlockShape .anon} {params formerTys : List (Expr .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {tbl : List (NestCtorNf .anon)}
    {rd : ClassRead .anon} {Ms Ms' : List (TargetMajor .anon)}
    (hcls : checkBlockClassesAt semanticEqLvl ops (mkFEnv env₁) env₁ p params ctorsAs = .ok (rd, Ms))
    (hnfs : classesNfs ops env_ctors p formerTys tbl Ms = .ok Ms') :
    ∀ M ∈ Ms',
      (∀ mi, M.member = some mi → ctorsAs[mi]? = some M.ctors) ∧
      (M.member = none → ∃ cv caps, env₁.find? M.ind = some (.indInfo cv caps)) := by
  have hMs : ∀ M ∈ Ms,
      (∀ mi, M.member = some mi → ctorsAs[mi]? = some M.ctors) ∧
      (M.member = none → ∃ cv caps, env₁.find? M.ind = some (.indInfo cv caps)) := by
    unfold checkBlockClassesAt at hcls
    cases hcr : classRead p.nP (classNPcOf p (mkFEnv env₁)) p.recs with
    | none => simp [hcr, unwrapOr, bind, Except.bind] at hcls
    | some rd0 =>
      rw [hcr] at hcls
      simp only [unwrapOr, bind, Except.bind, pure, Except.pure] at hcls
      cases hks : rd0.classes.mapM (classKeyOf ops env₁ p.nP params) with
      | error _ => rw [hks] at hcls; cases hcls
      | ok keys =>
        rw [hks] at hcls; dsimp only at hcls
        cases hms : classMajorsAt semanticEqLvl ops (mkFEnv env₁) p ctorsAs params keys with
        | error _ => rw [hms] at hcls; cases hcls
        | ok Ms0 =>
          rw [hms] at hcls; dsimp only at hcls
          split at hcls
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hcls
            obtain ⟨_, rfl⟩ := hcls
            have hgo : ∀ (ks : List (ClassKey .anon)) (xs : List (TargetMajor .anon)),
                classMajorsAt semanticEqLvl ops (mkFEnv env₁) p ctorsAs params ks = .ok xs →
                ∀ M ∈ xs,
                  (∀ mi, M.member = some mi → ctorsAs[mi]? = some M.ctors) ∧
                  (M.member = none → ∃ cv caps, env₁.find? M.ind = some (.indInfo cv caps)) := by
              intro ks
              induction ks with
              | nil =>
                intro xs h; unfold classMajorsAt at h
                simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; intro M hM; nomatch hM
              | cons k rest ih =>
                intro xs h
                unfold classMajorsAt at h
                cases htm : targetMajorOfAt semanticEqLvl (mkFEnv env₁) p ctorsAs params params
                    (Expr.mkAppN (.const k.ind k.lvls) k.ds) with
                | error _ => rw [htm] at h; cases h
                | ok M0 =>
                  rw [htm] at h; simp only [bind, Except.bind] at h
                  cases hp0 : targetMajorPins ops (mkFEnv env₁).env p.nP M0 with
                  | error _ => rw [hp0] at h; cases h
                  | ok _ =>
                    rw [hp0] at h; dsimp only at h
                    cases hrest : classMajorsAt semanticEqLvl ops (mkFEnv env₁) p ctorsAs params rest with
                    | error _ => rw [hrest] at h; cases h
                    | ok xs' =>
                      rw [hrest] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
                      intro M hM
                      rcases List.mem_cons.mp hM with rfl | hM'
                      · unfold targetMajorOfAt at htm
                        cases hfn : (Expr.mkAppN (.const k.ind k.lvls) k.ds).getAppFn with
                        | const I us =>
                          rw [hfn] at htm; dsimp only at htm
                          cases hfi : p.memberNames.findIdx? (· == I) with
                          | some t =>
                            rw [hfi] at htm; dsimp only at htm
                            cases hm0 : p.members[t]? with
                            | none => simp [hm0, unwrapOr, bind, Except.bind] at htm
                            | some ms0 =>
                              rw [hm0] at htm; simp only [unwrapOr, bind, Except.bind, pure, Except.pure] at htm
                              cases hc0 : ctorsAs[t]? with
                              | none => simp [hc0] at htm
                              | some c0 =>
                                rw [hc0] at htm; dsimp only at htm
                                split at htm
                                · simp only [Except.ok.injEq] at htm
                                  subst htm
                                  exact ⟨fun mi hmi => by injection hmi with h; subst h; exact hc0,
                                    fun hnone => nomatch hnone⟩
                                · cases htm
                          | none =>
                            rw [hfi] at htm; dsimp only at htm
                            split at htm
                            · cases htm
                            · cases htc : targetCtorsOf (mkFEnv env₁) I with
                              | none => rw [htc] at htm; cases htm
                              | some pair =>
                                rw [htc] at htm; dsimp only at htm
                                split at htm
                                · split at htm
                                  · split at htm
                                    · cases hoi : targetOutsideInst (m := CheckM .anon) (mkFEnv env₁) I us _ with
                                      | error _ =>
                                        rw [hoi] at htm; simp only [bind, Except.bind] at htm; cases htm
                                      | ok pair2 =>
                                        rw [hoi] at htm; simp only [bind, Except.bind] at htm
                                        cases heqL : semanticEqLvl pair2.2 p.resSort with
                                        | error _ => rw [heqL] at htm; cases htm
                                        | ok b =>
                                          rw [heqL] at htm; dsimp only at htm
                                          split at htm
                                          · simp only [pure, Except.pure, Except.ok.injEq] at htm
                                            subst htm
                                            refine ⟨(fun mi hmi => nomatch hmi), fun _ => ?_⟩
                                            unfold targetOutsideInst at hoi
                                            cases hfind : (mkFEnv env₁).find? I with
                                            | none => rw [hfind] at hoi; cases hoi
                                            | some ci =>
                                              rw [hfind] at hoi
                                              cases ci with
                                              | indInfo cvI capsI =>
                                                rw [mkFEnv_find?] at hfind
                                                exact ⟨cvI, capsI, hfind⟩
                                              | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _
                                              | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
                                                cases hoi
                                          · cases htm
                                    · cases htm
                                  · cases htm
                                · cases htm
                        | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
                        | letE _ _ _ _ | lit _ | proj _ _ _ => rw [hfn] at htm; cases htm
                      · exact ih xs' hrest M hM'
            exact hgo keys Ms0 hms
          · cases hcls
  have hlift : ∀ (xs ys : List (TargetMajor .anon)),
      classesNfs ops env_ctors p formerTys tbl xs = .ok ys →
      (∀ M ∈ xs,
        (∀ mi, M.member = some mi → ctorsAs[mi]? = some M.ctors) ∧
        (M.member = none → ∃ cv caps, env₁.find? M.ind = some (.indInfo cv caps))) →
      ∀ M ∈ ys,
        (∀ mi, M.member = some mi → ctorsAs[mi]? = some M.ctors) ∧
        (M.member = none → ∃ cv caps, env₁.find? M.ind = some (.indInfo cv caps)) := by
    intro xs
    induction xs with
    | nil =>
      intro ys h _; unfold classesNfs at h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; intro M hM; nomatch hM
    | cons M rest ih =>
      intro ys h hall
      unfold classesNfs at h
      cases h1 : targetMajorNfs ops env_ctors p formerTys M.pfvs M.lvls M.ds M.ctors tbl with
      | error _ => rw [h1] at h; cases h
      | ok es =>
        rw [h1] at h; simp only [bind, Except.bind] at h
        cases h2 : classesNfs ops env_ctors p formerTys tbl rest with
        | error _ => rw [h2] at h; cases h
        | ok rest' =>
          rw [h2] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          intro M' hM'
          rcases List.mem_cons.mp hM' with rfl | hM''
          · exact hall M List.mem_cons_self
          · exact ih rest' h2 (fun x hx => hall x (List.mem_cons_of_mem _ hx)) M' hM''
  exact hlift Ms Ms' hnfs hMs

/-- **Stage 4 `classFormerTys` closure**: builds `formerTysC` unconditionally from
`checkBlockClassesAt`, `classesNfs`, and `BlockCtorsRunJ`. -/
theorem ordinaryStage4_classFormerTys_closed {env₁ : Env .anon} {nP : Nat}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {cvTas : List (ConstantVal .anon)}
    {Ms' : List (TargetMajor .anon)}
    (hfresh : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, env₁.find? c.1.name = none)
    (hout : ∀ M ∈ Ms', M.member = none → ∃ cv caps, env₁.find? M.ind = some (.indInfo cv caps)) :
    ∃ formerTysC : List (Expr .anon),
      Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv (consBlockCtors nP ctorsAs env₁)) cvTas) =
        .ok formerTysC ∧
      formerTysC.length = Ms'.length := by
  apply classFormerTys_exists
  intro M hM hmem
  obtain ⟨cv, caps, hfind⟩ := hout M hM hmem
  refine ⟨cv, caps, ?_⟩
  rw [consBlockCtors_find?_of_not_mem' (fun cs hcs c hc heq => by
    have hf := hfresh cs hcs c hc
    rw [heq, hfind] at hf; cases hf)]
  exact hfind

theorem ordinaryStage4_classFormerTys_uncond
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))} {params : List (Expr .anon)}
    {tbl : List (NestCtorNf .anon)} {rd : ClassRead .anon} {Ms Ms' : List (TargetMajor .anon)}
    (hCtors : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    (hcls : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      checkBlockClassesAt semanticEqLvl ops (mkFEnv env₁) env₁ (p₀.complete p₁).toBlockShape
        params ctorsAs = .ok (rd, Ms))
    (hnfs : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      let env_ctors := consBlockCtors (p₀.complete p₁).nP ctorsAs env₁
      classesNfs ops env_ctors (p₀.complete p₁).toBlockShape (cvTas.map (·.type)) tbl Ms = .ok Ms') :
    let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
    let env_ctors := consBlockCtors (p₀.complete p₁).nP ctorsAs env₁
    ∃ formerTysC : List (Expr .anon),
      Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv env_ctors) cvTas) = .ok formerTysC ∧
      formerTysC.length = Ms'.length := by
  intro env₁ env_ctors
  obtain ⟨_, hfresh⟩ := blockCtorsRunJ_freshAt hCtors
  exact ordinaryStage4_classFormerTys_closed (fun cs hcs c hc => (hfresh cs hcs c hc).1)
    (fun M hM hnone => (checkBlockClassesAt_member_ctors_and_outside hcls hnfs M hM).2 hnone)

/-! ### Section 4b: General zero-field 1-member refutation & `hnoK` discharge -/

private theorem scanTree_mentions_head_args {M : List _root_.Address} :
    ∀ {T : Route.ScanTree}, T.mentions M = false →
      T.head.mentions M = false ∧ ∀ A ∈ T.args, A.mentions M = false
  | .atom, _ => ⟨rfl, fun _ h => nomatch h⟩
  | .const _, hm => ⟨hm, fun _ h => nomatch h⟩
  | .lam _ _, hm => ⟨hm, fun _ h => nomatch h⟩
  | .all _ _, hm => ⟨hm, fun _ h => nomatch h⟩
  | .letE _ _ _, hm => ⟨hm, fun _ h => nomatch h⟩
  | .proj _, hm => ⟨hm, fun _ h => nomatch h⟩
  | .app f x, hm => by
    simp only [Route.ScanTree.mentions, Bool.or_eq_false_iff] at hm
    obtain ⟨hh, hfa⟩ := scanTree_mentions_head_args hm.1
    refine ⟨hh, fun A hA => ?_⟩
    simp only [Route.ScanTree.args, List.mem_append, List.mem_singleton] at hA
    rcases hA with hA | rfl
    · exact hfa A hA
    · exact hm.2

private theorem nestedN_of_mentions_false (isInd : _root_.Address → Option Bool)
    (M : List _root_.Address) :
    ∀ (n : Nat) (T : Route.ScanTree), T.size ≤ n → T.mentions M = false →
      Route.nestedN isInd M n T = some false
  | 0, T, hn, _ => absurd hn (Nat.not_le.mpr T.size_pos)
  | n + 1, .atom, _, _ => rfl
  | n + 1, .const _, _, _ => rfl
  | n + 1, .lam t b, hn, hm => by
    simp only [Route.ScanTree.size] at hn
    simp only [Route.ScanTree.mentions, Bool.or_eq_false_iff] at hm
    simp only [Route.nestedN,
      nestedN_of_mentions_false isInd M n t (by omega) hm.1,
      nestedN_of_mentions_false isInd M n b (by omega) hm.2, Route.orElse]
  | n + 1, .all t b, hn, hm => by
    simp only [Route.ScanTree.size] at hn
    simp only [Route.ScanTree.mentions, Bool.or_eq_false_iff] at hm
    simp only [Route.nestedN,
      nestedN_of_mentions_false isInd M n t (by omega) hm.1,
      nestedN_of_mentions_false isInd M n b (by omega) hm.2, Route.orElse]
  | n + 1, .letE t v b, hn, hm => by
    simp only [Route.ScanTree.size] at hn
    simp only [Route.ScanTree.mentions, Bool.or_eq_false_iff] at hm
    simp only [Route.nestedN,
      nestedN_of_mentions_false isInd M n t (by omega) hm.1,
      nestedN_of_mentions_false isInd M n v (by omega) hm.2.1,
      nestedN_of_mentions_false isInd M n b (by omega) hm.2.2, Route.orElse]
  | n + 1, .proj x, hn, hm => by
    simp only [Route.ScanTree.size] at hn
    simp only [Route.ScanTree.mentions] at hm
    exact nestedN_of_mentions_false isInd M n x (by omega) hm
  | n + 1, .app f x, hn, hm => by
    obtain ⟨hhm, ham⟩ := scanTree_mentions_head_args hm
    have hany : ((Route.ScanTree.app f x).args.any fun A => A.mentions M) = false := by
      rw [List.any_eq_false]
      intro A hA; rw [ham A hA]; exact Bool.false_ne_true
    have hhdSz : (Route.ScanTree.app f x).head.size ≤ n := by
      have h1 := Route.ScanTree.head_size_le f
      have h2 := x.size_pos
      simp only [Route.ScanTree.head, Route.ScanTree.size] at hn ⊢
      omega
    have hhere : Route.hereOf isInd M (Route.ScanTree.app f x).head
        ((Route.ScanTree.app f x).args.any fun A => A.mentions M)
        (Route.nestedN isInd M n (Route.ScanTree.app f x).head) = some false := by
      rw [hany]
      unfold Route.hereOf
      cases hca : (Route.ScanTree.app f x).head.constAddr? with
      | some a => dsimp only; show Route.hereConst isInd a (Route.memB M a) false = some false; cases Route.memB M a <;> rfl
      | none => dsimp only; exact nestedN_of_mentions_false isInd M n _ hhdSz hhm
    have hfold : (((Route.ScanTree.app f x).args.map (Route.nestedN isInd M n)).foldr Route.orElse
        (some false)) = some false := by
      apply FamilyAlias.foldr_orElse_false
      intro o ho
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp ho
      have hAsz := Route.ScanTree.args_size_lt (.app f x) A hA
      exact nestedN_of_mentions_false isInd M n A (by omega) (ham A hA)
    show Route.orElse (Route.hereOf _ _ _ _ _) _ = some false
    rw [hhere, hfold]; rfl

/-- Generalization of `FamilyAlias.nestedN_spine_atoms` to arbitrary member-free index arguments:
if `B.head = .const a` and every spine argument `X ∈ B.args` has `X.mentions M = false`, then
`Route.nestedN isInd M n B = some false`. -/
theorem nestedN_spine_mentions_false (isInd : _root_.Address → Option Bool)
    (M : List _root_.Address) :
    ∀ (n : Nat) (B : Route.ScanTree), B.size ≤ n → (∃ a, B.head = .const a) →
      (∀ X ∈ B.args, X.mentions M = false) → Route.nestedN isInd M n B = some false
  | 0, B, hn, _, _ => absurd hn (Nat.not_le.mpr B.size_pos)
  | n + 1, .atom, _, _, _ => rfl
  | n + 1, .const _, _, _, _ => rfl
  | n + 1, .lam _ _, _, ⟨_, ha⟩, _ => nomatch ha
  | n + 1, .all _ _, _, ⟨_, ha⟩, _ => nomatch ha
  | n + 1, .letE _ _ _, _, ⟨_, ha⟩, _ => nomatch ha
  | n + 1, .proj _, _, ⟨_, ha⟩, _ => nomatch ha
  | n + 1, .app f x, hn, ⟨a, ha⟩, hargs => by
    have hany : ((Route.ScanTree.app f x).args.any fun A => A.mentions M) = false := by
      rw [List.any_eq_false]
      intro A hA; rw [hargs A hA]; exact Bool.false_ne_true
    have hhere : Route.hereOf isInd M (Route.ScanTree.app f x).head
        ((Route.ScanTree.app f x).args.any fun A => A.mentions M)
        (Route.nestedN isInd M n (Route.ScanTree.app f x).head) = some false := by
      rw [hany]; unfold Route.hereOf; rw [ha]
      show Route.hereConst isInd a (Route.memB M a) false = some false
      cases Route.memB M a <;> rfl
    have hfold : (((Route.ScanTree.app f x).args.map (Route.nestedN isInd M n)).foldr Route.orElse
        (some false)) = some false := by
      apply FamilyAlias.foldr_orElse_false
      intro o ho
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp ho
      have hAsz := Route.ScanTree.args_size_lt (.app f x) A hA
      exact nestedN_of_mentions_false isInd M n A (by omega) (hargs A hA)
    show Route.orElse (Route.hereOf _ _ _ _ _) _ = some false
    rw [hhere, hfold]; rfl

theorem ctorAnswer_spine_mentions_false {isInd : _root_.Address → Option Bool}
    {M refs : List _root_.Address} {sharing : List Ixon.Expr} {ct : Ixon.Constructor}
    {T B : Route.ScanTree} (hT : Route.ExprTree refs M sharing 4294967295 ct.typ T)
    (hp : T.peel ct.params.toNat = some B) (hhd : ∃ a, B.head = .const a)
    (hargs : ∀ X ∈ B.args, X.mentions M = false) :
    Route.ctorAnswer isInd M refs sharing ct = some false := by
  have hT' := Route.exprTree?_of hT
  cases hm : B.mentions M
  · simp only [Route.ctorAnswer, hT', hp, Route.ctorBody, hm]
  · simp only [Route.ctorAnswer, hT', hp, Route.ctorBody, hm]
    exact nestedN_spine_mentions_false isInd M B.size B (Nat.le_refl _) hhd hargs

/-- **Stage 4 `hnoK` closure**: discharges `recRuleKOf env_ctors.find? c.1.name = false` for
every constructor `c ∈ g.2.1.ctors` of a member major `g.2.1.member = some mi` using
`Stage4Closure.recRuleKOf_member_ctors_false`, automatically discharging `hndInd`, `hndCtor`,
`hdisj`, `hcvAt`, and `htgt` from `hblockNd`, `hInd`, and `hCtors`. -/
theorem ordinaryStage4_hnoK_closed
    {env : Env .anon} {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    (hblockNd : ((Declared.block (m0 :: dataRest) es).map (·.name)).Nodup)
    (hpMembers : p₀.members = (m0 :: dataRest).map Member.shape)
    (hInd : BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀)
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env) cvTas p₁)
    (hCtors : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    {mi : Nat} {cs : List (ConstantVal .anon × Nat)} {c : ConstantVal .anon × Nat}
    (hcsAt : ctorsAs[mi]? = some cs)
    (hcMem : c ∈ cs)
    (hnotK : p₁.k ≠ 1 ∨ p₁.isProp = false ∨ c.2 ≠ 0 ∨
      ∀ c0, (p₁.members.getD mi default).ctors = [c0] → c0.2 ≠ 0) :
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
    let env_ctors := consBlockCtors p.nP ctorsAs env₁
    recRuleKOf env_ctors.find? c.1.name = false := by
  intro p env₁ env_ctors
  obtain ⟨_, ⟨_, _, hp1Eq⟩, hcvNames, _⟩ := blockIndsRunJ_freshAt hInd
  obtain ⟨hcvLen0, hmem1Eq, _, _, _⟩ := front_blockIndsRunJ_formers hInd
  obtain ⟨hctorsNames, _⟩ := blockCtorsRunJ_freshAt hCtors
  have hpMembersP : p.members = (m0 :: dataRest).map Member.shape := by
    change p₁.members = _; rw [hmem1Eq]; exact hpMembers
  have hcvLen : cvTas.length = p.members.length := by
    change cvTas.length = p₁.members.length; rw [hmem1Eq]; exact hcvLen0
  have hmemNamesMap : cvTas.map (·.name) = (m0 :: dataRest).map Member.key := by
    rw [hcvNames]; change p₀.members.map (·.cvT.name) = _; rw [hpMembers, List.map_map]; rfl
  have hctorsMapNames : ctorsAs.map (·.map (·.1.name)) =
      (m0 :: dataRest).map (fun m => m.shape.ctors.map (·.1.name)) := by
    have h1 := congrArg (List.map (List.map Prod.fst)) hctorsNames
    simp only [List.map_map, Function.comp_def] at h1
    have hfst : (p.members.zip cvTas).map Prod.fst = (m0 :: dataRest).map Member.shape := by
      rw [List.map_fst_zip (by omega)]; exact hpMembersP
    calc ctorsAs.map (·.map (·.1.name))
        = ((p.members.zip cvTas).map Prod.fst).map (fun ms => ms.ctors.map (·.1.name)) := by
          simpa [p, BlockParts.complete_toBlockShape, List.map_map, Function.comp_def] using h1
      _ = (m0 :: dataRest).map (fun m => m.shape.ctors.map (·.1.name)) := by
          rw [hfst, List.map_map]; rfl
  unfold Declared.block Declared.ctors at hblockNd
  rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
  have hndInd : (cvTas.map (·.name)).Nodup := by
    rw [hmemNamesMap]
    simpa [List.map_map, Function.comp_def, Member.cv, ConstantInfo.name, ConstantInfo.toConstantVal]
      using hblockNd.1.1
  have hflatNamesEq : (ctorsAs.flatten).map (·.1.name) =
      (((m0 :: dataRest).flatMap (·.ctors)).map FieldRow.split |>.map
        fun x => ConstantInfo.ctorInfo x.1 x.2.1 x.2.2).map (·.name) := by
    rw [List.map_flatten, hctorsMapNames]
    have hgo : ∀ (ms : List Member),
        (ms.map (fun m => m.shape.ctors.map (·.1.name))).flatten =
        (((ms.flatMap (·.ctors)).map FieldRow.split).map
          fun x => ConstantInfo.ctorInfo x.1 x.2.1 x.2.2).map (·.name) := by
      intro ms
      induction ms with
      | nil => rfl
      | cons m rest ih =>
        simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, List.map_append, ih]
        congr 1
        simp [Member.shape, FieldRow.split, List.map_map, Function.comp_def, ConstantInfo.name, ConstantInfo.toConstantVal]
    exact hgo (m0 :: dataRest)
  have hndCtor : ((ctorsAs.flatten).map (·.1.name)).Nodup := by
    rw [hflatNamesEq]; exact hblockNd.1.2.1
  have hmiLt : mi < ctorsAs.length := (List.getElem?_eq_some_iff.mp hcsAt).1
  have hmiZ : mi < (p.members.zip cvTas).length := by rw [← hCtors.1]; exact hmiLt
  have hmiCv : mi < cvTas.length := by rw [List.length_zip] at hmiZ; omega
  let cvTa := cvTas[mi]'hmiCv
  have hcvAt : cvTas[mi]? = some cvTa := List.getElem?_eq_getElem hmiCv
  have hdisj : ∀ xs ∈ ctorsAs, ∀ x ∈ xs, x.1.name ≠ cvTa.name := by
    intro xs hxs x hx heq
    have hxIn : x.1.name ∈ (ctorsAs.flatten).map (·.1.name) :=
      List.mem_map.mpr ⟨x, List.mem_flatten.mpr ⟨xs, hxs, hx⟩, rfl⟩
    rw [hflatNamesEq] at hxIn
    have hcvIn : cvTa.name ∈
        ((m0 :: dataRest).map fun x => ConstantInfo.indInfo x.cv {}).map (·.name) := by
      have hmIn : cvTa.name ∈ (m0 :: dataRest).map Member.key := by
        rw [← hmemNamesMap]; exact List.mem_map_of_mem (List.getElem_mem hmiCv)
      obtain ⟨m, hm, hmEq⟩ := List.mem_map.mp hmIn
      rw [List.map_map]
      exact List.mem_map.mpr ⟨m, hm, hmEq⟩
    exact hblockNd.1.2.2 cvTa.name hcvIn x.1.name hxIn heq.symm
  have htgt : ∃ us, c.1.type.piResult.getAppFn = .const cvTa.name us := by
    obtain ⟨cs', _, hcs', _, hdeclC⟩ := hCtors.2.2 mi _ (List.getElem?_eq_getElem hmiZ)
    have hcsEq : cs' = cs := Option.some.inj (hcs'.symm.trans hcsAt)
    subst hcsEq
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hcMem
    have hjM : j < ((p.members.zip cvTas)[mi]'hmiZ).1.ctors.length := by
      rw [← hdeclC.1]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨_, _, _, hrun⟩ := hdeclC.2.2 j _ _ (List.getElem?_eq_getElem hjM) hj
    obtain ⟨cbs, cbody, hst, hcond⟩ := hrun.2.1
    have hcond1 : (cbody.getAppFn == .const ((p.members.zip cvTas)[mi]'hmiZ).1.cvT.name (p.lps.map .param)) = true :=
      (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hcond).1).1
    have hfn0 : cbody.getAppFn = .const ((p.members.zip cvTas)[mi]'hmiZ).1.cvT.name (p.lps.map .param) :=
      beq_iff_eq.mp hcond1
    have hfn : cbody.getAppFn = .const cvTa.name (p.lps.map .param) := by
      have hnmEq : ((p.members.zip cvTas)[mi]'hmiZ).1.cvT.name = cvTa.name := by
        have hget := congrArg (fun l => l[mi]?) hcvNames
        have hmiM : mi < p₀.members.length := by
          have : p.members.length = p₀.members.length := by change p₁.members.length = _; rw [hmem1Eq]
          rw [List.length_zip] at hmiZ; omega
        rw [List.getElem?_map, List.getElem?_eq_getElem hmiCv, List.getElem?_map,
          List.getElem?_eq_getElem hmiM] at hget
        simp only [Option.map_some, Option.some.injEq] at hget
        have hzipFst : ((p.members.zip cvTas)[mi]'hmiZ).1 = p₀.members[mi]'hmiM := by
          rw [List.getElem_zip]
          have hgetM := congrArg (fun l => l[mi]?) (hmem1Eq : p₁.members = p₀.members)
          have hmiP : mi < p₁.members.length := by rw [hmem1Eq]; exact hmiM
          rw [List.getElem?_eq_getElem hmiP, List.getElem?_eq_getElem hmiM] at hgetM
          exact Option.some.inj hgetM
        rw [hzipFst, ← hget]
      rw [← hnmEq]; exact hfn0
    have hnotPi : ∀ d b bm, cbody ≠ .forallE d b bm := by
      intro d b bm heq; rw [heq] at hfn; simp [Expr.getAppFn] at hfn
    have hpiRes : ∀ (n : Nat) (e body : Expr .anon) (bs : List (Expr .anon × BinderMeta)),
        e.stripPis n = some (bs, body) → (∀ d b bm, body ≠ .forallE d b bm) → e.piResult = body := by
      intro n
      induction n with
      | zero =>
        intro e body bs hs hnp
        simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨_, rfl⟩ := hs
        cases e with
        | forallE d b bm => exact absurd rfl (hnp d b bm)
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
        | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
      | succ n ih =>
        intro e body bs hs hnp
        cases e with
        | forallE d b bm =>
          simp only [Expr.stripPis] at hs
          obtain ⟨⟨bs', body'⟩, hs', hprod⟩ := Option.map_eq_some_iff.mp hs
          obtain ⟨_, rfl⟩ := Prod.mk.inj hprod
          exact ih b body' bs' hs' hnp
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
        | letE _ _ _ _ | lit _ | proj _ _ _ => simp [Expr.stripPis] at hs
    exact ⟨p.lps.map .param, by rw [hpiRes _ _ _ _ hst hnotPi]; exact hfn⟩
  exact recRuleKOf_member_ctors_false (p₁ := p₁) (isRec := blockRawRec p₀) (nP := p.nP)
    (env := env) hndInd hndCtor hdisj hcvAt (List.mem_of_getElem? hcsAt) hcMem htgt hnotK

/-! ### Section 4c: Unconditional `hnoK` elimination (arbitrary `nIdx ≥ 0`) -/

private theorem caddr_is_peer_zero_not_member_cl {calls cs : List (Call F)} {E₀ : Ixon.Env}
    {A : _root_.Address} {ind : Ixon.Inductive}
    {b₀ a : ByteAddr} {ca bas : SV} {m m' : Heap F}
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hb₀ : ixAddr b₀ = A)
    (hproj0 : recordOf E₀ (memberAddr A 0 (.indc ind)) = some (memberProjection A 0 (.indc ind)))
    (ha : Bytes.RepAddressRef addrTy m a ca)
    (hbas : RepList addrListEnum (Bytes.RepAddressRef addrTy) m [b₀] bas)
    (ev : ObsFn W "KernelCheck::caddr_is_peer" [ca, bas] m (.field 0) m' cs) :
    ixAddr a ≠ memberAddr A 0 (.indc ind) := by
  intro hx
  have hrecA0 : Ix.Cert.recordAt E₀ (ixAddr a) = some (memberProjection A 0 (.indc ind)) := by
    rw [hx]; exact (hS.recordOf_eq_recordAt _).symm.trans hproj0
  match Obs.«KernelCheck::caddr_is_peer».obs ev with
  | .Induct (cs15 := cs15) (ev17 := ev_ci) (ld11 := ld) (ev94 := ev_in) (hc111 := hc) .. =>
    subst hc
    have hsub15 : ∀ cl ∈ cs15, cl ∈ calls := fun cl hcl => hsub cl (by simp [hcl])
    have hbd15 : Bounded cs15 := Core.bounded_sub (fun cl hcl => by simp [hcl]) hbound
    obtain ⟨_, rawB, c1, blobs1, hh1, hdig1, hex1, _, _, _, hraw1⟩ :=
      Ingress.get_ci_spec hbd15 ha ev_ci
    have hc1Eq : c1 = memberProjection A 0 (.indc ind) :=
      hS.record_eq hrecA0 (Core.hashed_mono hsub15 hh1) hdig1 hex1
    subst c1
    obtain ⟨_, _, _, _, _, v1, _, _, _, _, _, _, hld1, hrawInd⟩ := hraw1
    obtain ⟨_, _, _, _, _, _, blkPtr1, b1, hb1Eq, hrepBlk1, hv1Eq, _⟩ := hrawInd
    rw [hld1, hv1Eq] at ld
    have same := Except.ok.inj ld
    simp only [Aiur.Value.construct.injEq, List.cons.injEq, true_and, and_true] at same
    obtain ⟨-, -, -, -, -, -, hblkEq, -⟩ := same
    rw [← hblkEq] at ev_in
    have hbas' := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
      ev_ci.heap_extends hbas
    obtain ⟨-, hres⟩ := Decl.addr_list_contains_singleton_spec hbas' hrepBlk1 ev_in
    rcases hres with ⟨hr1, -⟩ | ⟨-, hne⟩
    · exact nomatch hr1
    · exact hne (hb1Eq.trans hb₀.symm)
  | .other (cs15 := cs15) (ev17 := ev_ci) (ld11 := ld) (hne112 := hne_ind) (hc118 := hc) .. =>
    subst hc
    have hsub15 : ∀ cl ∈ cs15, cl ∈ calls := fun cl hcl => hsub cl (by simp [hcl])
    have hbd15 : Bounded cs15 := Core.bounded_sub (fun cl hcl => by simp [hcl]) hbound
    obtain ⟨_, rawB, c1, blobs1, hh1, hdig1, hex1, _, _, _, hraw1⟩ :=
      Ingress.get_ci_spec hbd15 ha ev_ci
    have hc1Eq : c1 = memberProjection A 0 (.indc ind) :=
      hS.record_eq hrecA0 (Core.hashed_mono hsub15 hh1) hdig1 hex1
    subst c1
    obtain ⟨_, _, _, _, _, v1, _, _, _, _, _, _, hld1, hrawInd⟩ := hraw1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hv1Eq, _⟩ := hrawInd
    rw [hld1, hv1Eq] at ld
    exact hne_ind _ (by simp) (Except.ok.inj ld).symm

private theorem expr_mentions_block_zero_treeAt {calls : List (Call F)} {E₀ : Ixon.Env}
    {A : _root_.Address} {ind : Ixon.Inductive} {b₀ : ByteAddr}
    {h m m' : Heap F} {pe bas : SV} {T : Route.ScanTree} {cs : List (Call F)}
    (hS : LoadedReads.RunStore calls E₀)
    (hb₀ : ixAddr b₀ = A)
    (hproj0 : recordOf E₀ (memberAddr A 0 (.indc ind)) = some (memberProjection A 0 (.indc ind)))
    (hbound : Bounded cs) (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hT : Route.TreeAt h pe T) (ext : Heap.Extends h m)
    (hbas : RepList addrListEnum (Bytes.RepAddressRef addrTy) m [b₀] bas)
    (ev : ObsFn W "KernelCheck::expr_mentions_block" [pe, bas] m (.field 0) m' cs) :
    T.mentions (Ingress.blockRecurAddrs A [Ixon.MutConst.indc ind]) = false := by
  have hTm := hT.mono ext
  cases hTm with
  | bvar _ | srt _ | lit _ => rfl
  | const hld ha =>
    match Obs.«KernelCheck::expr_mentions_block».obs ev with
    | .Const (cs66 := cs66) (ld12 := ld) (ev68 := ev_peer) (hc85 := hc) .. =>
      subst hc
      rw [hld] at ld
      have hsame := Except.ok.inj ld
      simp only [Aiur.Value.construct.injEq, List.cons.injEq, true_and, and_true] at hsame
      obtain ⟨rfl, _⟩ := hsame
      have hne := caddr_is_peer_zero_not_member_cl hS
        (Core.bounded_sub (fun x hx => by simp [hx]) hbound)
        (fun x hx => hsub x (by simp [hx])) hb₀ hproj0 ha hbas ev_peer
      have haddrEq : Ingress.blockRecurAddrs A [Ixon.MutConst.indc ind] =
          [memberAddr A 0 (.indc ind)] := rfl
      rw [haddrEq]
      simp [Route.ScanTree.mentions, Route.memB, hne]
    | .BVar (ld12 := ld) .. | .Srt (ld12 := ld) .. | .Lit (ld12 := ld) ..
    | .App_n1 (ld12 := ld) .. | .App_other (ld12 := ld) .. | .Lam_n1 (ld12 := ld) ..
    | .Lam_other (ld12 := ld) .. | .Forall_n1 (ld12 := ld) .. | .Forall_other (ld12 := ld) ..
    | .Let_n1 (ld12 := ld) .. | .Let_other_n1 (ld12 := ld) .. | .Let_other_other (ld12 := ld) ..
    | .Proj (ld12 := ld) .. =>
      rw [hld] at ld; exact absurd (Aiur.Value.construct.inj (Except.ok.inj ld)).2.1 (by decide)
  | app hld hf ha =>
    match Obs.«KernelCheck::expr_mentions_block».obs ev with
    | .App_n1 (he138 := hr) .. => exact nomatch hr
    | .App_other (cs115 := cs1) (cs148 := cs2) (ld12 := ld) (ev117 := ev1) (hne141 := hne1)
        (ev150 := ev2) (hc167 := hc) .. =>
      rw [hld] at ld
      have hsame := Except.ok.inj ld
      simp only [Aiur.Value.construct.injEq, List.cons.injEq, true_and, and_true] at hsame
      obtain ⟨rfl, rfl⟩ := hsame
      rw [(Decl.expr_mentions_block_ret_bit ev1).resolve_right hne1] at ev1
      have h1 := expr_mentions_block_zero_treeAt hS hb₀ hproj0
        (Core.bounded_sub (fun x hx => by simp [hc, hx]) hbound)
        (fun x hx => hsub x (by simp [hc, hx])) hf (Heap.Extends.refl m) hbas ev1
      have h2 := expr_mentions_block_zero_treeAt hS hb₀ hproj0
        (Core.bounded_sub (fun x hx => by simp [hc, hx]) hbound)
        (fun x hx => hsub x (by simp [hc, hx])) ha ev1.heap_extends
        (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ev1.heap_extends hbas) ev2
      simp [Route.ScanTree.mentions, h1, h2]
    | .BVar (ld12 := ld) .. | .Srt (ld12 := ld) .. | .Lit (ld12 := ld) .. | .Const (ld12 := ld) ..
    | .Lam_n1 (ld12 := ld) .. | .Lam_other (ld12 := ld) .. | .Forall_n1 (ld12 := ld) ..
    | .Forall_other (ld12 := ld) .. | .Let_n1 (ld12 := ld) .. | .Let_other_n1 (ld12 := ld) ..
    | .Let_other_other (ld12 := ld) .. | .Proj (ld12 := ld) .. =>
      rw [hld] at ld; exact absurd (Aiur.Value.construct.inj (Except.ok.inj ld)).2.1 (by decide)
  | lam hld ht hb =>
    match Obs.«KernelCheck::expr_mentions_block».obs ev with
    | .Lam_n1 (he226 := hr) .. => exact nomatch hr
    | .Lam_other (cs203 := cs1) (cs236 := cs2) (ld12 := ld) (ev205 := ev1) (hne229 := hne1)
        (ev238 := ev2) (hc255 := hc) .. =>
      rw [hld] at ld
      have hsame := Except.ok.inj ld
      simp only [Aiur.Value.construct.injEq, List.cons.injEq, true_and, and_true] at hsame
      obtain ⟨rfl, rfl, _⟩ := hsame
      rw [(Decl.expr_mentions_block_ret_bit ev1).resolve_right hne1] at ev1
      have h1 := expr_mentions_block_zero_treeAt hS hb₀ hproj0
        (Core.bounded_sub (fun x hx => by simp [hc, hx]) hbound)
        (fun x hx => hsub x (by simp [hc, hx])) ht (Heap.Extends.refl m) hbas ev1
      have h2 := expr_mentions_block_zero_treeAt hS hb₀ hproj0
        (Core.bounded_sub (fun x hx => by simp [hc, hx]) hbound)
        (fun x hx => hsub x (by simp [hc, hx])) hb ev1.heap_extends
        (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ev1.heap_extends hbas) ev2
      simp [Route.ScanTree.mentions, h1, h2]
    | .BVar (ld12 := ld) .. | .Srt (ld12 := ld) .. | .Lit (ld12 := ld) .. | .Const (ld12 := ld) ..
    | .App_n1 (ld12 := ld) .. | .App_other (ld12 := ld) .. | .Forall_n1 (ld12 := ld) ..
    | .Forall_other (ld12 := ld) .. | .Let_n1 (ld12 := ld) .. | .Let_other_n1 (ld12 := ld) ..
    | .Let_other_other (ld12 := ld) .. | .Proj (ld12 := ld) .. =>
      rw [hld] at ld; exact absurd (Aiur.Value.construct.inj (Except.ok.inj ld)).2.1 (by decide)
  | all hld ht hb =>
    match Obs.«KernelCheck::expr_mentions_block».obs ev with
    | .Forall_n1 (he314 := hr) .. => exact nomatch hr
    | .Forall_other (cs291 := cs1) (cs324 := cs2) (ld12 := ld) (ev293 := ev1) (hne317 := hne1)
        (ev326 := ev2) (hc343 := hc) .. =>
      rw [hld] at ld
      have hsame := Except.ok.inj ld
      simp only [Aiur.Value.construct.injEq, List.cons.injEq, true_and, and_true] at hsame
      obtain ⟨rfl, rfl, _⟩ := hsame
      rw [(Decl.expr_mentions_block_ret_bit ev1).resolve_right hne1] at ev1
      have h1 := expr_mentions_block_zero_treeAt hS hb₀ hproj0
        (Core.bounded_sub (fun x hx => by simp [hc, hx]) hbound)
        (fun x hx => hsub x (by simp [hc, hx])) ht (Heap.Extends.refl m) hbas ev1
      have h2 := expr_mentions_block_zero_treeAt hS hb₀ hproj0
        (Core.bounded_sub (fun x hx => by simp [hc, hx]) hbound)
        (fun x hx => hsub x (by simp [hc, hx])) hb ev1.heap_extends
        (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ev1.heap_extends hbas) ev2
      simp [Route.ScanTree.mentions, h1, h2]
    | .BVar (ld12 := ld) .. | .Srt (ld12 := ld) .. | .Lit (ld12 := ld) .. | .Const (ld12 := ld) ..
    | .App_n1 (ld12 := ld) .. | .App_other (ld12 := ld) .. | .Lam_n1 (ld12 := ld) ..
    | .Lam_other (ld12 := ld) .. | .Let_n1 (ld12 := ld) .. | .Let_other_n1 (ld12 := ld) ..
    | .Let_other_other (ld12 := ld) .. | .Proj (ld12 := ld) .. =>
      rw [hld] at ld; exact absurd (Aiur.Value.construct.inj (Except.ok.inj ld)).2.1 (by decide)
  | letE hld ht hv hb =>
    match Obs.«KernelCheck::expr_mentions_block».obs ev with
    | .Let_n1 (he401 := hr) .. | .Let_other_n1 (he443 := hr) .. => exact nomatch hr
    | .Let_other_other (cs378 := cs1) (cs420 := cs2) (cs453 := cs3) (ld12 := ld)
        (ev380 := ev1) (hne404 := hne1) (ev422 := ev2) (hne446 := hne2)
        (ev455 := ev3) (hc472 := hc) .. =>
      rw [hld] at ld
      have hsame := Except.ok.inj ld
      simp only [Aiur.Value.construct.injEq, List.cons.injEq, true_and, and_true] at hsame
      obtain ⟨rfl, rfl, rfl⟩ := hsame
      rw [(Decl.expr_mentions_block_ret_bit ev1).resolve_right hne1] at ev1
      rw [(Decl.expr_mentions_block_ret_bit ev2).resolve_right hne2] at ev2
      have ext12 := ev1.heap_extends.trans ev2.heap_extends
      have hbas1 := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ev1.heap_extends hbas
      have hbas2 := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext12 hbas
      have h1 := expr_mentions_block_zero_treeAt hS hb₀ hproj0
        (Core.bounded_sub (fun x hx => by simp [hc, hx]) hbound)
        (fun x hx => hsub x (by simp [hc, hx])) ht (Heap.Extends.refl m) hbas ev1
      have h2 := expr_mentions_block_zero_treeAt hS hb₀ hproj0
        (Core.bounded_sub (fun x hx => by simp [hc, hx]) hbound)
        (fun x hx => hsub x (by simp [hc, hx])) hv ev1.heap_extends hbas1 ev2
      have h3 := expr_mentions_block_zero_treeAt hS hb₀ hproj0
        (Core.bounded_sub (fun x hx => by simp [hc, hx]) hbound)
        (fun x hx => hsub x (by simp [hc, hx])) hb ext12 hbas2 ev3
      simp [Route.ScanTree.mentions, h1, h2, h3]
    | .BVar (ld12 := ld) .. | .Srt (ld12 := ld) .. | .Lit (ld12 := ld) .. | .Const (ld12 := ld) ..
    | .App_n1 (ld12 := ld) .. | .App_other (ld12 := ld) .. | .Lam_n1 (ld12 := ld) ..
    | .Lam_other (ld12 := ld) .. | .Forall_n1 (ld12 := ld) .. | .Forall_other (ld12 := ld) ..
    | .Proj (ld12 := ld) .. =>
      rw [hld] at ld; exact absurd (Aiur.Value.construct.inj (Except.ok.inj ld)).2.1 (by decide)
  | proj hld he =>
    match Obs.«KernelCheck::expr_mentions_block».obs ev with
    | .Proj (cs516 := cs1) (ld12 := ld) (ev518 := ev1) (hc535 := hc) .. =>
      rw [hld] at ld
      have hsame := Except.ok.inj ld
      simp only [Aiur.Value.construct.injEq, List.cons.injEq, true_and, and_true] at hsame
      obtain ⟨_, _, rfl⟩ := hsame
      simp only [Route.ScanTree.mentions]
      exact expr_mentions_block_zero_treeAt hS hb₀ hproj0
        (Core.bounded_sub (fun x hx => by simp [hc, hx]) hbound)
        (fun x hx => hsub x (by simp [hc, hx])) he (Heap.Extends.refl m) hbas ev1
    | .BVar (ld12 := ld) .. | .Srt (ld12 := ld) .. | .Lit (ld12 := ld) .. | .Const (ld12 := ld) ..
    | .App_n1 (ld12 := ld) .. | .App_other (ld12 := ld) .. | .Lam_n1 (ld12 := ld) ..
    | .Lam_other (ld12 := ld) .. | .Forall_n1 (ld12 := ld) .. | .Forall_other (ld12 := ld) ..
    | .Let_n1 (ld12 := ld) .. | .Let_other_n1 (ld12 := ld) .. | .Let_other_other (ld12 := ld) .. =>
      rw [hld] at ld; exact absurd (Aiur.Value.construct.inj (Except.ok.inj ld)).2.1 (by decide)
termination_by cs.length
decreasing_by
  all_goals
    simp only [hc, List.length_cons, List.length_append]
    omega

private theorem list_any_mentions_block_zero_treeAt {calls : List (Call F)} {E₀ : Ixon.Env}
    {A : _root_.Address} {ind : Ixon.Inductive} {b₀ : ByteAddr}
    (hS : LoadedReads.RunStore calls E₀)
    (hb₀ : ixAddr b₀ = A)
    (hproj0 : recordOf E₀ (memberAddr A 0 (.indc ind)) = some (memberProjection A 0 (.indc ind))) :
    ∀ {Ts : List Route.ScanTree} {pes bas : SV} {h h' : Heap F} {cs : List (Call F)},
      Bounded cs → (∀ cl ∈ cs, cl ∈ calls) →
      RepList Core.kexprListEnum (fun h₀ T p₀ => Route.TreeAt h₀ p₀ T) h Ts pes →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h [b₀] bas →
      ObsFn W "KernelCheck::list_any_mentions_block" [pes, bas] h (.field 0) h' cs →
      ∀ X ∈ Ts, X.mentions (Ingress.blockRecurAddrs A [Ixon.MutConst.indc ind]) = false
  | [], _, _, _, _, _, _, _, .nil _, _, _ => fun _ h => nomatch h
  | _ :: _, _, _, h, _, _, hbound, hsub, .cons cell he hes, hbas, ev => by
    match Obs.«KernelCheck::list_any_mentions_block».obs ev with
    | .Nil (ld12 := ld) .. => exact (Core.load_cell_ne cell ld (by decide)).elim
    | .Cons_n1 (he75 := hr) .. => exact nomatch hr
    | .Cons_other (cs52 := cs1) (cs85 := cs2) (ld12 := ld) (ev54 := ev1)
        (hne78 := hne1) (ev87 := ev2) (hc104 := hc) .. =>
      subst hc
      obtain ⟨-, hxs⟩ := Core.load_cell cell ld
      injection hxs with h1 h2; injection h2 with h2; subst h1 h2
      rw [(Decl.expr_mentions_block_ret_bit ev1).resolve_right hne1] at ev1
      have hhd := expr_mentions_block_zero_treeAt hS hb₀ hproj0
        (Core.bounded_sub (fun x hx => by simp [hx]) hbound)
        (fun x hx => hsub x (by simp [hx])) he (Heap.Extends.refl h) hbas ev1
      have htl := list_any_mentions_block_zero_treeAt hS hb₀ hproj0
        (Core.bounded_sub (fun x hx => by simp [hx]) hbound)
        (fun x hx => hsub x (by simp [hx]))
        (repList_heapMono₂ (R := fun h₀ T p₀ => Route.TreeAt h₀ p₀ T) Core.kexprListEnum
          (fun _ _ _ _ ext ht => Route.treeAt_heapMono₂ ext ht) ev1.heap_extends hes)
        (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ev1.heap_extends hbas)
        ev2
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact hhd
      · exact htl X hX'

private theorem ctor_return_tree_mentions_false {calls cs : List (Call F)} {E₀ : Ixon.Env}
    {A : _root_.Address} {ind : Ixon.Inductive} {b₀ : ByteAddr}
    {T : Route.ScanTree} {pcty pnl pblk r : SV} {nP nI nF : Nat} {i : F} {h h' : Heap F}
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded cs) (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hb₀ : ixAddr b₀ = A) (hblk : Bytes.RepAddressRef addrTy h b₀ pblk)
    (hproj0 : recordOf E₀ (memberAddr A 0 (.indc ind)) = some (memberProjection A 0 (.indc ind)))
    (hnPF : nP + nF < 18446744069414584321) (hnPI : nP + nI < 18446744069414584321)
    (hT : Route.TreeAt h pcty T)
    (ev : ObsFn W "KernelCheck::check_ctor_return_type"
      [pcty, .field (nP : F), .field (nI : F), .field (nF : F), pnl, pblk, .field i]
      h r h' cs) :
    ∃ B, T.peel (nP + nF) = some B ∧ (∃ a, B.head = .const a) ∧ B.args.length = nP + nI ∧
      ∀ X ∈ B.args, X.mentions (Ingress.blockRecurAddrs A [Ixon.MutConst.indc ind]) = false := by
  match Obs.«KernelCheck::check_ctor_return_type».obs ev with
  | .run (m2 := m2) (m41 := m41) (x_head := xhd) (x_args := xargs) (m109 := m109)
      (m147 := m147) (m197 := m197) (m234 := m234) (v278 := vdrop) (m279 := m279)
      (m309 := m309) (m333 := m333) (v356 := v_any) (cs367 := cs_any)
      (op37 := op_pf) (ev14 := ev_peel) (ev54 := ev_sp) (ld90 := ld_hd)
      (ev121 := ev_par) (ev159 := ev_lvls) (ev207 := ev_len) (op229 := op_pi)
      (heq232 := heq_len) (ev246 := ev_bv) (ev291 := ev_drop)
      (hm319 := hm309) (hm341 := hm333) (ev369 := ev_any) (heq392 := heq_any)
      (hc397 := hc) .. =>
    subst hc
    rw [Decl.evalBinOp_add_nat nP nF op_pf] at ev_peel
    obtain ⟨B, hpeel, hB⟩ := Route.peel_n_foralls_tree (nP + nF) hnPF hT ev_peel
    obtain ⟨hd, sp, htup, hH, hAs⟩ := Route.collect_spine_tree B.size (Nat.le_refl _) hB ev_sp
    injection htup with hl; injection hl with h1 hl; injection hl with h2; subst h1 h2
    obtain ⟨a, ha, -⟩ := hH.const_inv ld_hd
    have ext_par : Heap.Extends m41 m147 := ev_par.heap_extends.trans ev_lvls.heap_extends
    have hAs147 := hAs.mono Route.treeAt_heapMono₂ ext_par
    obtain ⟨hv_len, hm197⟩ := Core.SubstAux.klength ev_len hAs147
    rw [hm197] at ev_bv
    rw [Decl.evalBinOp_add_nat nP nI op_pi, hv_len] at heq_len
    have hAs_lt : B.args.length < 2 ^ 39 :=
      RomBound.bounded_length_lt hbound
        (c := ⟨Obs.Names.«Lists::length<&KernelTypes::KExprNode>», [xargs], m147⟩)
        (by simp) List.mem_cons_self hAs147
    have hlen : B.args.length = nP + nI :=
      Decl.nat_eq_of_field_eq_bounded (by omega) hnPI heq_len
    have hat := FamilyAlias.assert_first_args_atoms nP (i := 0) (by omega) (by omega) hAs147 ev_bv
    -- Unpack `Lists::drop(args, nP)` and `list_any_mentions_block(idx_args, [pblk]) = 0`
    have hAs234 := hAs147.mono Route.treeAt_heapMono₂ ev_bv.heap_extends
    have hdropSpec := Lib.Lists.drop_spec (t := .ptr (.named "KernelTypes::KExprNode" []))
      (R := fun h₀ T p₀ => Route.TreeAt h₀ p₀ T) _ rfl
      (by rw [Obs.Names.«Lists::drop<&KernelTypes::KExprNode>».symbol]; exact ev_drop)
      (by rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol]; exact hAs234)
    rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hdropSpec
    obtain ⟨_, hdropRep0, hm279⟩ := hdropSpec
    have hmod : U32.Goldilocks.modulus = 18446744069414584321 := rfl
    have hnPval : ZMod.val (nP : F) = nP := ZMod.val_natCast_of_lt (by omega)
    rw [hnPval] at hdropRep0
    rw [hm279] at hm333 hm309
    have ext_nil : Heap.Extends m234 m333 := by rw [hm333]; exact Heap.Extends.snoc _ _
    have ext_cons : Heap.Extends m333 m309 := by rw [hm309]; exact Heap.Extends.snoc _ _
    have ext_bas : Heap.Extends m234 m309 := ext_nil.trans ext_cons
    have hnil_cell : m309[m234.length]? = some (.construct addrListEnum "Nil" []) :=
      ext_cons.getElem?_eq (by rw [hm333]; simp)
    have hcons_cell :
        m309[m333.length]? =
          some (.construct addrListEnum "Cons" [pblk, .ptr (.enum addrListEnum) m234.length]) := by
      rw [hm309]; simp
    have ext_h_234 : Heap.Extends h m234 :=
      ev_peel.heap_extends.trans <| ev_sp.heap_extends.trans <| ext_par.trans ev_bv.heap_extends
    have hblk309 := Bytes.repAddressRef_heapMono₂ addrTy (ext_h_234.trans ext_bas) hblk
    have hbas309 : RepList addrListEnum (Bytes.RepAddressRef addrTy) m309 [b₀]
        (.ptr (.enum addrListEnum) m333.length) :=
      .cons hcons_cell hblk309 (.nil hnil_cell)
    rw [heq_any] at ev_any
    have hdropNo := list_any_mentions_block_zero_treeAt hS hb₀ hproj0
      (Core.bounded_sub (fun x hx => by simp [hx]) hbound)
      (fun x hx => hsub x (by simp [hx]))
      (repList_heapMono₂ (R := fun h₀ T p₀ => Route.TreeAt h₀ p₀ T) Core.kexprListEnum
        (fun _ _ _ _ ext ht => Route.treeAt_heapMono₂ ext ht) ext_bas hdropRep0)
      hbas309 ev_any
    refine ⟨B, hpeel, ⟨ixAddr a, ha⟩, hlen, fun X hX => ?_⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hX
    by_cases hlt : k < nP
    · rw [hat k hlt] at hk
      have hXa : X = .atom := (Option.some.inj hk).symm
      rw [hXa]; rfl
    · have hkLt : k < B.args.length := (List.getElem?_eq_some_iff.mp hk).1
      have hXdrop : X ∈ B.args.drop nP := by
        rw [List.mem_iff_getElem?]
        refine ⟨k - nP, ?_⟩
        rw [List.getElem?_drop, show nP + (k - nP) = k by omega]
        exact hk
      exact hdropNo X hXdrop

/-- **General single-member 0-field refutation (arbitrary `nIdx ≥ 0`)**: an ordinary modeled
single-inductive block cannot have a single 0-field constructor (regardless of index count),
because `check_ctor_return_type` enforces `list_any_mentions_block(idx_args, [block_addr]) = 0`
and hence `Route.blockRoute E₀ A = some false`, contradicting `Route.blockRoute E₀ A = some true`. -/
theorem oneMember_zeroField_false_general
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c : Ixon.Constant} {ind : Ixon.Inductive} {lim : Option Nat}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (hroute : Route.blockRoute E₀ A = some true)
    (hmuts : c.info = .muts #[.indc ind])
    (hproj0 : recordOf E₀ (memberAddr A 0 (.indc ind)) = some (memberProjection A 0 (.indc ind)))
    (hsz : ind.ctors.size = 1)
    (hzeroF : ∀ ct, ind.ctors[0]? = some ct → ct.fields.toNat = 0) :
    False := by
  have unique : ¬ HashConflict calls := not_hashConflict_of_runStore_cl hS
  have hownerMid := Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef
  have horigRows := originalRows hbound htrace.subFam hownerMid htrace.obsFam
  have hchkOrig := OriginalRows.checked hbound horigRows unique
  obtain ⟨bytesA, cA, msA, cleanA, _, _, hashA, keyA, deA, mutsA, _, _, _, everyA⟩ := hchkOrig
  have hrecA_tr : recordOf E₀ (ixAddr htrace.b₀) = some c := by rw [htrace.ownerEq]; exact hrecA
  have hcAEq : cA = c :=
    hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hashA keyA deA
  subst cA
  have hmsAEq : msA = #[.indc ind] := Ixon.ConstantInfo.muts.inj (mutsA.symm.trans hmuts)
  subst msA
  have hms0 : (#[Ixon.MutConst.indc ind] : Array Ixon.MutConst)[0]? = some (.indc ind) := rfl
  obtain ⟨_, rfl, rfl, hnl, hp56, hi56, hc56, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, base, child, constructors⟩ := everyA 0 ind hms0
  have htr : Traversal calls ind cleanA (.field (ind.indices.toNat : F)) _ 0 0 _ :=
    ⟨_, _, _, child, by simpa using constructors⟩
  obtain ⟨ptr, ty, blk, idxV, nf, m, csL, before, after, output, csRet, _,
    _, hsubL, evL, hldL, hextRet, hsubRet, evRet, _, _⟩ :=
    traversal_cons_sub_cl htr (by omega) hc56
  have hbdL : Bounded csL := Core.bounded_sub hsubL hbound
  have hbdRet : Bounded csRet := Core.bounded_sub hsubRet hbound
  obtain ⟨-, -, -, blkBytes, cb₂, ms₂, ind₂, ct, blobs, v₂, hhB, haB, hexB, -, hcb₂, hms₂, hct₂,
    -, hldv₂, hraw₂⟩ := Ingress.get_ci_cprj_spec hbdL base evL
  have hcb₂Eq : cb₂ = c :=
    hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr)
      (Core.hashed_mono hsubL hhB) haB hexB
  subst cb₂
  have hms₂Eq : ms₂ = #[.indc ind] := Ixon.ConstantInfo.muts.inj (hcb₂.symm.trans hmuts)
  subst ms₂
  have hv0 : ZMod.val ((0 : Nat) : F) = 0 := by simp
  rw [hv0] at hms₂ hct₂
  have hind₂Eq : ind₂ = ind := by
    have e : (#[Ixon.MutConst.indc ind] : Array Ixon.MutConst).toList[0]? = some (.indc ind) := rfl
    exact Ixon.MutConst.indc.inj (Option.some.inj (hms₂.symm.trans e))
  subst ind₂
  have hct0 : ind.ctors[0]? = some ct := by rwa [← Array.getElem?_toList]
  have hvv₂ := Except.ok.inj (hldv₂.symm.trans hldL)
  obtain ⟨_, _, _, hcf, -, tyPtrC, _, _, -, -, hvC, rtyC⟩ := hraw₂
  rw [hvC] at hvv₂
  injection hvv₂ with _ _ hargs
  injection hargs with _ hargs
  injection hargs with htyEq hargs
  injection hargs with _ hargs
  injection hargs with _ hargs
  injection hargs with _ hargs
  injection hargs with hnpEq hargs
  injection hargs with hnfEq _
  have hparN : ct.params.toNat = ind.params.toNat :=
    Decl.nat_eq_of_field_eq_bounded (by omega) (by omega) hnpEq
  obtain ⟨T, hET, hTA⟩ := Route.treeAt_of_rawConv rtyC
  rw [htrace.ownerEq] at hET
  have hTR : Route.TreeAt before tyPtrC T := hTA.mono hextRet
  rw [← htyEq, ← hnfEq] at evRet
  have hblkBefore : Bytes.RepAddressRef addrTy before htrace.b₀ _ :=
    Bytes.repAddressRef_heapMono₂ addrTy (evL.heap_extends.trans hextRet) base
  obtain ⟨Bd, hpeel, hhd, _, hargsNo⟩ :=
    ctor_return_tree_mentions_false hS hbdRet hsubRet htrace.ownerEq hblkBefore
      hproj0 (by omega) (by omega) hTR evRet
  have hf0 : ct.fields.toNat = 0 := hzeroF ct hct0
  rw [← hparN, hf0, Nat.add_zero] at hpeel
  have hctl : ind.ctors.toList = [ct] := by
    obtain ⟨x, hx⟩ := Claim.array_of_size_one ind.ctors hsz
    rw [hx] at hct0
    have e : x = ct := by simpa using hct0
    simp [hx, e]
  have hans : Route.ctorAnswer (Route.isIndAt E₀)
      (Ingress.blockRecurAddrs A (#[.indc ind] : Array Ixon.MutConst).toList)
      c.refs.toList c.sharing.toList ct = some false :=
    ctorAnswer_spine_mentions_false hET hpeel hhd hargsNo
  have hbr := FamilyAlias.blockRoute_one hrecA hmuts hctl
  rw [hans] at hbr
  have hbrF : Route.blockRoute E₀ A = some false := hbr
  rw [hroute] at hbrF
  cases hbrF

/-- **Unconditional `hnoK` closure**: discharges `recRuleKOf env_ctors.find? ct.1.name = false`
for every member-major constructor `ct ∈ g.2.1.ctors` of every `out[j]? = some g` directly from
`OrdinaryGateTrace`, `FamCallsModeled`, `checkBlockClassesAt`, `classesNfs`, and `classRecsRulesOk`,
with ZERO remaining `hnotK` or `ctorsAs` side conditions. -/
theorem ordinaryStage4_hnoK_uncond
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c : Ixon.Constant} {lim : Option Nat}
    {env : Env .anon} {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    {ops : CheckerOps .anon (CheckM .anon)} {w : StructWalkers .anon}
    {feT feR : FEnv .anon} {params : List (Expr .anon)} {tbl : List (NestCtorNf .anon)}
    {rd : ClassRead .anon} {Ms Ms' : List (TargetMajor .anon)}
    {gGen : ClassGen .anon} {recOf : Nat → Option (Key .anon)} {pw : PropWhen}
    {cvGs : List (ConstantVal .anon)}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (hroute : Route.blockRoute E₀ A = some true)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hb₀ : ixAddr b₀ = A)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (hblockNd : ((Declared.block (m0 :: dataRest) es).map (·.name)).Nodup)
    (hpMembers : p₀.members = (m0 :: dataRest).map Member.shape)
    (hInd : BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀)
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env) cvTas p₁)
    (hCtors : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    (hcls : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      checkBlockClassesAt semanticEqLvl ops (mkFEnv env₁) env₁ (p₀.complete p₁).toBlockShape
        params ctorsAs = .ok (rd, Ms))
    (hnfs : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      let env_ctors := consBlockCtors (p₀.complete p₁).nP ctorsAs env₁
      classesNfs ops env_ctors (p₀.complete p₁).toBlockShape (cvTas.map (·.type)) tbl Ms = .ok Ms')
    (hgCls : gGen.cls = Ms')
    (hrrules : classRecsRulesOk ops w feT feR gGen recOf pw cvGs rd.recCls = .ok out)
    {j : Nat} {g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)}
    (hg : out[j]? = some g)
    (hsome : g.2.1.member.isSome = true) :
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
    let env_ctors := consBlockCtors p.nP ctorsAs env₁
    ∀ ct ∈ g.2.1.ctors, recRuleKOf env_ctors.find? ct.1.name = false := by
  intro p env₁ env_ctors ct hct
  -- Extract `mi` from `g.2.1.member.isSome = true` and prove `g.2.1 ∈ Ms'`
  cases hmem : g.2.1.member with
  | none => rw [hmem] at hsome; cases hsome
  | some mi =>
    have hMIn : g.2.1 ∈ Ms' := by
      have hgo : ∀ (cvs : List (ConstantVal .anon)) (cls : List Nat)
          (xs : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))),
          classRecsRulesOk ops w feT feR gGen recOf pw cvs cls = .ok xs →
          ∀ x ∈ xs, x.2.1.member.isSome = true → x.2.1 ∈ gGen.cls := by
        intro cvs
        induction cvs with
        | nil =>
          intro cls xs h; cases cls with
          | nil =>
            unfold classRecsRulesOk at h; simp only [pure, Except.pure, Except.ok.injEq] at h
            subst h; intro x hx; nomatch hx
          | cons _ _ => unfold classRecsRulesOk at h; cases h
        | cons cvG rest ih =>
          intro cls xs h; cases cls with
          | nil => unfold classRecsRulesOk at h; cases h
          | cons c0 cs =>
            unfold classRecsRulesOk at h
            cases h1 : classRulesOk ops w feT feR gGen recOf cvG pw c0 (gGen.ctors.getD c0 []) with
            | error _ => rw [h1] at h; cases h
            | ok rhss =>
              rw [h1] at h; simp only [bind, Except.bind] at h
              cases h2 : classRecsRulesOk ops w feT feR gGen recOf pw rest cs with
              | error _ => rw [h2] at h; cases h
              | ok xs' =>
                rw [h2] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
                intro x hx hxsome
                rcases List.mem_cons.mp hx with rfl | hx'
                · dsimp only at hxsome ⊢
                  by_cases hlt : c0 < gGen.cls.length
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                    exact List.getElem_mem hlt
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hxsome
                    exact absurd hxsome (by decide)
                · exact ih cs xs' h2 x hx' hxsome
      rw [← hgCls]
      exact hgo cvGs rd.recCls out hrrules g (List.mem_of_getElem? hg) hsome
    have hcsAt : ctorsAs[mi]? = some g.2.1.ctors :=
      (checkBlockClassesAt_member_ctors_and_outside hcls hnfs g.2.1 hMIn).1 mi hmem
    -- Prove `hnotK`: single-member (`p₁.k = 1`) ordinary block cannot have a single 0-field ctor
    have hnotK : p₁.k ≠ 1 ∨ p₁.isProp = false ∨ ct.2 ≠ 0 ∨
        ∀ c0, (p₁.members.getD mi default).ctors = [c0] → c0.2 ≠ 0 := by
      by_cases hk1 : p₁.k = 1
      · right; right; right
        intro c0 hc0 hc0f
        obtain ⟨_, hmem1Eq, _, _, _⟩ := front_blockIndsRunJ_formers hInd
        have hp1Members : p₁.members = (m0 :: dataRest).map Member.shape := by
          rw [hmem1Eq]; exact hpMembers
        have hlen1 : (m0 :: dataRest).length = 1 := by
          have : p₁.k = p₁.members.length := rfl
          rw [hp1Members, List.length_map] at this; omega
        have hdataNil : dataRest = [] := by
          cases dataRest with | nil => rfl | cons _ _ => simp at hlen1
        subst hdataNil
        have hmi0 : mi = 0 := by
          have hmiLt : mi < ctorsAs.length := (List.getElem?_eq_some_iff.mp hcsAt).1
          have h1 : ctorsAs.length = (p.members.zip cvTas).length := hCtors.1
          have h2 : p.members.length = 1 := by
            change p₁.members.length = 1; rw [hp1Members]; rfl
          rw [List.length_zip] at h1; omega
        subst hmi0
        have hm0Ctors : m0.shape.ctors = [c0] := by
          simpa [hp1Members] using hc0
        have hm0CtorsLen : m0.ctors.length = 1 := by
          have := congrArg List.length hm0Ctors
          simpa [Member.shape] using this
        obtain ⟨fr0, hfr0Eq⟩ : ∃ fr0, m0.ctors = [fr0] := by
          cases h : m0.ctors with
          | nil => rw [h] at hm0CtorsLen; cases hm0CtorsLen
          | cons x xs =>
            cases xs with
            | nil => exact ⟨x, rfl⟩
            | cons _ _ => rw [h] at hm0CtorsLen; simp at hm0CtorsLen
        have hfr0Fields : fr0.raw.fields = 0 := by
          unfold Member.shape at hm0Ctors
          rw [hfr0Eq] at hm0Ctors
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm0Ctors
          have := congrArg Prod.snd hm0Ctors
          simpa [FieldRow.split, hc0f] using this
        -- Extract `c.info = .muts #[.indc ind0]` and `ind0.ctors.size = 1` from `hread`
        obtain ⟨source, msB, _, inds, _, _, _, _, _, _, _,
          hsrcR, hmutsB, _, horderR, _, _, _, _, _, _, _, _, _, _, hdeclR, _, _, _, _, _⟩ := hread
        have hsrcEq : source = c := Option.some.inj (hsrcR.symm.trans (hb₀ ▸ hrecA))
        subst source
        obtain ⟨ind0, _, xs0, hind0At, hm0Eq, _, hxs0⟩ := declaredMembers_getElem_cl hdeclR (by rfl : ([m0])[0]? = some m0)
        have hindsLen : inds.length = 1 := by
          have h1 := (declaredMembers_length_cl hdeclR).1
          simpa using h1
        have hmsSize : msB.size = 1 := by
          have := congrArg List.length horderR
          simpa [Array.length_toList, hindsLen] using this
        obtain ⟨x0, hx0⟩ := Claim.array_of_size_one msB hmsSize
        rw [hx0] at hmutsB horderR hxs0
        have hx0Eq : x0 = .indc ind0 := by
          have h0 := congrArg (fun l => l[0]?) horderR
          simp only [List.getElem?_cons_zero, List.getElem?_map, hind0At,
            Option.map_some, Option.some.injEq] at h0
          exact h0
        subst x0
        have hproj0 : recordOf E₀ (memberAddr A 0 (.indc ind0)) =
            some (memberProjection A 0 (.indc ind0)) :=
          (hmembersA #[.indc ind0] hmutsB 0 (.indc ind0) rfl).1
        have hlenXs0 : xs0.length = ind0.ctors.size := by
          simpa [Array.length_toList] using mapM_option_length_cl hxs0
        have hctorsSz : ind0.ctors.size = 1 := by
          have hlenM0 : m0.ctors.length = xs0.length := by
            rw [hm0Eq]; simp [Declared.fromRecord, Declared.fieldRows]
          omega
        have hzeroF : ∀ ct0, ind0.ctors[0]? = some ct0 → ct0.fields.toNat = 0 := by
          intro ct0 hct0
          have hfr0At : m0.ctors[0]? = some fr0 := by rw [hfr0Eq]; rfl
          rw [hm0Eq] at hfr0At
          simp only [Declared.fromRecord, Declared.fieldRows, List.getElem?_map] at hfr0At
          cases hxsAt0 : xs0[0]? with
          | none => rw [hxsAt0] at hfr0At; cases hfr0At
          | some cr0 =>
            rw [hxsAt0] at hfr0At
            simp only [Option.map_some, Option.some.injEq] at hfr0At
            have hct0List : ind0.ctors.toList[0]? = some ct0 := by
              rw [Array.getElem?_toList]; exact hct0
            have hct0Wire : ctorWireAt t (fun x => E₀.blobs.get? x) (ixAddr b₀) c #[.indc ind0] ct0 = some cr0 := by
              cases hctL : ind0.ctors.toList with
              | nil => rw [hctL] at hct0List; cases hct0List
              | cons hd tl =>
                rw [hctL] at hct0List hxs0
                have hhd : hd = ct0 := Option.some.inj hct0List
                subst hhd
                rw [List.mapM_cons] at hxs0
                cases h1 : ctorWireAt t (fun x => E₀.blobs.get? x) (ixAddr b₀) c #[.indc ind0] hd with
                | none => rw [h1] at hxs0; cases hxs0
                | some cr' =>
                  rw [h1] at hxs0
                  cases h2 : tl.mapM (ctorWireAt t (fun x => E₀.blobs.get? x) (ixAddr b₀) c #[.indc ind0]) with
                  | none => rw [h2] at hxs0; cases hxs0
                  | some rest' =>
                    rw [h2] at hxs0
                    simp only [bind, Option.bind, pure, Option.some.injEq] at hxs0
                    subst hxs0
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at hxsAt0
                    subst hxsAt0; rfl
            unfold ctorWireAt at hct0Wire
            simp only [Option.map_eq_some_iff] at hct0Wire
            obtain ⟨_, _, hcr0Eq⟩ := hct0Wire
            have hcr0F : cr0.fields = ct0.fields.toNat := by rw [← hcr0Eq]; rfl
            have hfr0Raw : fr0.raw = cr0 := congrArg FieldRow.raw hfr0At.symm
            rw [hfr0Raw, hcr0F] at hfr0Fields
            exact hfr0Fields
        exact oneMember_zeroField_false_general htrace hrecA hS hbound hroute
          hmutsB hproj0 hctorsSz hzeroF
      · exact Or.inl hk1
    exact ordinaryStage4_hnoK_closed hblockNd hpMembers hInd hCtors hcsAt hct hnotK

/-! ### Section 4d: `storedRecs` closure (`out'` constructed via `storedRecShape_of_slots` + `storedRecSlot_closure`) -/

private theorem classesCtors_classMinorSlot_cl {ops : CheckerOps .anon (CheckM .anon)}
    {env : Env .anon} {p : BlockShape .anon} {formerTys : List (Expr .anon)}
    {rd : ClassRead .anon} {Ms : List (TargetMajor .anon)} :
    ∀ {c0 : Nat} {Ms' : List (TargetMajor .anon)} {ctors : List (List (ClassCtor .anon))},
      classesCtors ops env p formerTys rd Ms c0 Ms' = .ok ctors →
      ∀ (j : Nat) (M : TargetMajor .anon), Ms'[j]? = some M →
        ∀ cA ∈ M.ctors, ∃ s < rd.slots.length, ∃ ihs,
          rd.slots[s]? = some (.minor (c0 + j) cA.1.name ihs)
  | _, [], _, _, _, _, hj => by simp at hj
  | c0, M :: rest, ctors, h, j, M', hj => by
    unfold classesCtors at h
    cases h1 : classCtorsOf ops env p formerTys rd Ms c0 M.ctors with
    | error _ => rw [h1] at h; cases h
    | ok xs =>
      rw [h1] at h; simp only [bind, Except.bind] at h
      cases h2 : classesCtors ops env p formerTys rd Ms (c0 + 1) rest with
      | error _ => rw [h2] at h; cases h
      | ok xss =>
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
          rw [Nat.add_zero]
          intro cA hcA
          clear h h2 xss rest
          generalize hcts : M.ctors = cts at h1 hcA; clear hcts
          induction cts generalizing xs with
          | nil => nomatch hcA
          | cons c1 cs ih =>
            unfold classCtorsOf at h1
            cases hc1 : classCtorOf ops env p formerTys rd Ms c0 c1 with
            | error _ => rw [hc1] at h1; cases h1
            | ok x1 =>
              rw [hc1] at h1; simp only [bind, Except.bind] at h1
              cases hcs : classCtorsOf ops env p formerTys rd Ms c0 cs with
              | error _ => rw [hcs] at h1; cases h1
              | ok xs' =>
                rcases List.mem_cons.mp hcA with rfl | hcA'
                · unfold classCtorOf at hc1; dsimp only [unwrapOr] at hc1
                  rw [List.head?_filter] at hc1
                  cases he0 : (Ms.getD c0 default).nfs.find? (·.ctor == cA.1.name) with
                  | none => rw [he0] at hc1; simp only [bind, Except.bind] at hc1; cases hc1
                  | some e0 =>
                    rw [he0] at hc1; simp only [bind, Except.bind, pure, Except.pure] at hc1
                    cases hms : classMinorSlot (m := CheckM .anon) rd c0 cA.1.name with
                    | error _ => rw [hms] at hc1; cases hc1
                    | ok sh =>
                      rcases sh with ⟨sOut, ihsOut⟩
                      unfold classMinorSlot at hms; dsimp only at hms
                      split at hms
                      · rename_i x hhitsEq
                        simp only [pure, Except.pure, Except.ok.injEq] at hms; subst hms
                        have hmem := hhitsEq ▸ (List.mem_cons_self (a := (sOut, ihsOut)) (l := []))
                        obtain ⟨s0, hs0Range, hs0Eq⟩ := List.mem_filterMap.mp hmem
                        have hs0Lt : s0 < rd.slots.length := List.mem_range.mp hs0Range
                        cases hslot : rd.slots[s0]? with
                        | none => rw [hslot] at hs0Eq; cases hs0Eq
                        | some sl =>
                          rw [hslot] at hs0Eq
                          cases sl with
                          | motive _ => cases hs0Eq
                          | minor c' C' ihs0 =>
                            dsimp only at hs0Eq
                            split at hs0Eq
                            · rename_i hcond
                              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                              obtain ⟨rfl, rfl⟩ := hcond
                              exact ⟨s0, hs0Lt, ihs0, hslot⟩
                            · cases hs0Eq
                      · cases hms
                · exact ih xs' hcs hcA'
        | succ j' =>
          have ih := classesCtors_classMinorSlot_cl h2 j' M' (by simpa using hj)
          rwa [show c0 + 1 + j' = c0 + (j' + 1) by omega] at ih

/-- Discharges `storedRecShape p rd j g.2.1 = some sh` directly from `classesCtors` and
`classRecsRulesOk` (no manual slot witness needed). -/
theorem storedRecShape_of_classesCtors
    {ops : CheckerOps .anon (CheckM .anon)} {w : StructWalkers .anon}
    {env : Env .anon} {feT feR : FEnv .anon}
    {p : BlockShape .anon} {formerTys : List (Expr .anon)}
    {rd : ClassRead .anon} {Ms' : List (TargetMajor .anon)}
    {ctors : List (List (ClassCtor .anon))}
    {gGen : ClassGen .anon} {recOf : Nat → Option (Key .anon)} {pw : PropWhen}
    {cvGs : List (ConstantVal .anon)}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hctors : classesCtors ops env p formerTys rd Ms' 0 Ms' = .ok ctors)
    (hgCls : gGen.cls = Ms')
    (hrrules : classRecsRulesOk ops w feT feR gGen recOf pw cvGs rd.recCls = .ok out)
    {j : Nat} {g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)}
    (hg : out[j]? = some g) :
    ∃ sh : LeanRecShape, storedRecShape p rd j g.2.1 = some sh ∧
      sh.nP = p.nP ∧
      sh.slots = rd.slots.map (fun | .motive _ => none | .minor _ _ ihs => some ihs.length) ∧
      sh.rules.length = g.2.1.ctors.length := by
  have hgMajor : g.2.1 = Ms'.getD (rd.recCls.getD j 0) default := by
    have hgo : ∀ (cvs : List (ConstantVal .anon)) (cls : List Nat)
        (xs : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))) (k : Nat) (x : _),
        classRecsRulesOk ops w feT feR gGen recOf pw cvs cls = .ok xs →
        xs[k]? = some x → x.2.1 = gGen.cls.getD (cls.getD k 0) default := by
      intro cvs
      induction cvs with
      | nil =>
        intro cls xs k x h hk; cases cls with
        | nil =>
          unfold classRecsRulesOk at h; simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h; simp at hk
        | cons _ _ => unfold classRecsRulesOk at h; cases h
      | cons cvG rest ih =>
        intro cls xs k x h hk; cases cls with
        | nil => unfold classRecsRulesOk at h; cases h
        | cons c0 cs =>
          unfold classRecsRulesOk at h
          cases h1 : classRulesOk ops w feT feR gGen recOf cvG pw c0 (gGen.ctors.getD c0 []) with
          | error _ => rw [h1] at h; cases h
          | ok rhss =>
            rw [h1] at h; simp only [bind, Except.bind] at h
            cases h2 : classRecsRulesOk ops w feT feR gGen recOf pw rest cs with
            | error _ => rw [h2] at h; cases h
            | ok xs' =>
              rw [h2] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
              cases k with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
                simp
              | succ k' =>
                simpa using ih cs xs' k' x h2 (by simpa using hk)
    rw [← hgCls]
    exact hgo cvGs rd.recCls out j g hrrules hg
  apply storedRecShape_of_slots
  intro ct hct
  by_cases hlt : rd.recCls.getD j 0 < Ms'.length
  · have hM : Ms'[rd.recCls.getD j 0]? = some g.2.1 := by
      have hget : Ms'.getD (rd.recCls.getD j 0) default = Ms'[rd.recCls.getD j 0]'hlt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
      rw [hgMajor, hget, List.getElem?_eq_getElem hlt]
    simpa only [Nat.zero_add] using classesCtors_classMinorSlot_cl hctors (rd.recCls.getD j 0) g.2.1 hM ct hct
  · rw [hgMajor, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hct
    exact nomatch hct

/-- **Stage 4 `storedRecs` closure**: constructs `out'` directly from per-slot
`ZetaBindersFuel ∨ WrapBindersFuel` witnesses (`Stage4Closure.storedRecSlot_closure` +
`storedRecShape_of_classesCtors`), discharging `out'.length = out.length`, `storedRecShape`,
`leanRecEq`, and `auxMajorRead` invariance for BOTH `form ≠ 2` (`zeta`) and `form = 2` (`wrap_rel`). -/
theorem ordinaryStage4_storedRecs_closed
    {find? : Key .anon → Option (ConstantInfo .anon)}
    {ops : CheckerOps .anon (CheckM .anon)} {w : StructWalkers .anon}
    {env : Env .anon} {feT feR : FEnv .anon}
    {p : BlockShape .anon} {formerTys : List (Expr .anon)}
    {rd : ClassRead .anon} {Ms' : List (TargetMajor .anon)}
    {ctors : List (List (ClassCtor .anon))}
    {gGen : ClassGen .anon} {recOf : Nat → Option (Key .anon)} {pw : PropWhen}
    {cvGs : List (ConstantVal .anon)} {es : List Eliminator}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hctors : classesCtors ops env p formerTys rd Ms' 0 Ms' = .ok ctors)
    (hgCls : gGen.cls = Ms')
    (hrrules : classRecsRulesOk ops w feT feR gGen recOf pw cvGs rd.recCls = .ok out)
    (hesLen : es.length = out.length)
    (hslots : ∀ (j : Nat) (e : Eliminator)
        (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)) (sh : LeanRecShape),
        es[j]? = some e → out[j]? = some g → storedRecShape p rd j g.2.1 = some sh →
        e.key = g.1.name ∧
        e.params = g.1.levelParams ∧
        e.rules.length = g.2.1.ctors.length ∧
        (∀ (k : Nat) (r : RecRule .anon) (ctR : ConstantVal .anon × Nat),
          e.rules[k]? = some r → g.2.1.ctors[k]? = some ctR → r.ctor = ctR.1.name ∧ r.nfields = ctR.2) ∧
        sh.rules.length = g.2.2.length ∧
        sh.rules.length = (e.rules.map (·.rhs)).length ∧
        letFree g.1.type = true ∧
        g.1.type.hasFvar = false ∧
        g.1.type.allLevelParamsDefined g.1.levelParams = true ∧
        ∃ l : Bool,
          (ZetaAtFuel.ZetaBindersFuel l (leanFuel g.1.type)
              ({ sh with lets := l }.typePos g.1.type) .plain g.1.type e.type ∧
            ∀ (k : Nat) (r : Nat × Nat) (gr dr : Expr .anon),
              sh.rules[k]? = some r → g.2.2[k]? = some gr → (e.rules.map (·.rhs))[k]? = some dr →
              ∃ nIh, sh.slots[r.1]? = some (some nIh) ∧
                letFree gr = true ∧ gr.hasFvar = false ∧
                gr.allLevelParamsDefined g.1.levelParams = true ∧
                ZetaAtFuel.ZetaBindersFuel l (leanFuel gr)
                  (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr dr ∧
                let ct := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel g.1.type)
                  ({ sh with lets := l }.typePos g.1.type) .plain g.1.type
                let cr := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel gr)
                  (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr
                let rP := sh.nP + sh.slots.length
                cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) ∨
          (∃ (outTy : Expr .anon) (outRhss : List (Expr .anon)) (ct : List (List Nat)),
            sh.rules.length = outRhss.length ∧
            WrapAtFuel.WrapBindersFuel find? l (leanFuel g.1.type)
              ({ sh with lets := l }.typePos g.1.type) .plain g.1.type e.type outTy ct ∧
            (∀ (k : Nat) (r : Nat × Nat) (gr dr outR : Expr .anon),
              sh.rules[k]? = some r → g.2.2[k]? = some gr → (e.rules.map (·.rhs))[k]? = some dr →
              outRhss[k]? = some outR →
              ∃ (nIh : Nat) (cr : List (List Nat)),
                sh.slots[r.1]? = some (some nIh) ∧
                letFree gr = true ∧ gr.hasFvar = false ∧
                gr.allLevelParamsDefined g.1.levelParams = true ∧
                WrapAtFuel.WrapBindersFuel find? l (leanFuel gr)
                  (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr dr outR cr ∧
                let rP := sh.nP + sh.slots.length
                cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) ∧
            (g.2.1.member = none → leadingPis g.1.type = p.majorIdxAt j + 1) ∧
            (g.2.1.member = none → sh.nP + sh.slots.length ≤ p.majorIdxAt j))) :
    ∃ out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out'.length = out.length ∧
      ∀ (j : Nat) (e : Eliminator)
        (g x : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        es[j]? = some e → out[j]? = some g → out'[j]? = some x →
        e.key = g.1.name ∧
        e.params = g.1.levelParams ∧
        e.rules.length = g.2.1.ctors.length ∧
        (∀ (k : Nat) (r : RecRule .anon) (ctR : ConstantVal .anon × Nat),
          e.rules[k]? = some r → g.2.1.ctors[k]? = some ctR → r.ctor = ctR.1.name ∧ r.nfields = ctR.2) ∧
        x.2.1 = g.2.1 ∧
        x.1 = { g.1 with type := x.1.type } ∧
        ∃ (sh : LeanRecShape) (l : Bool),
          storedRecShape p rd j g.2.1 = some sh ∧
          leanRecEq find? g.1.levelParams { sh with lets := l } g.1.type g.2.2 e.type
            (e.rules.map (·.rhs)) = .ok (x.1.type, x.2.2) ∧
          (g.2.1.member = none →
            auxMajorRead p j g.2.1.nPc g.1.levelParams x.1.type =
              auxMajorRead p j g.2.1.nPc g.1.levelParams g.1.type) := by
  have hex : ∀ j : Fin out.length,
      ∃ x : ConstantVal .anon × TargetMajor .anon × List (Expr .anon),
        let e := es[j.1]'(by omega)
        let g := out[j.1]'j.2
        e.key = g.1.name ∧
        e.params = g.1.levelParams ∧
        e.rules.length = g.2.1.ctors.length ∧
        (∀ (k : Nat) (r : RecRule .anon) (ctR : ConstantVal .anon × Nat),
          e.rules[k]? = some r → g.2.1.ctors[k]? = some ctR → r.ctor = ctR.1.name ∧ r.nfields = ctR.2) ∧
        x.2.1 = g.2.1 ∧
        x.1 = { g.1 with type := x.1.type } ∧
        ∃ (sh : LeanRecShape) (l : Bool),
          storedRecShape p rd j.1 g.2.1 = some sh ∧
          leanRecEq find? g.1.levelParams { sh with lets := l } g.1.type g.2.2 e.type
            (e.rules.map (·.rhs)) = .ok (x.1.type, x.2.2) ∧
          (g.2.1.member = none →
            auxMajorRead p j.1 g.2.1.nPc g.1.levelParams x.1.type =
              auxMajorRead p j.1 g.2.1.nPc g.1.levelParams g.1.type) := by
    intro j
    have heAt : es[j.1]? = some (es[j.1]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hgAt : out[j.1]? = some (out[j.1]'j.2) := List.getElem?_eq_getElem j.2
    obtain ⟨sh, hsh, _, _, _⟩ := storedRecShape_of_classesCtors hctors hgCls hrrules hgAt
    obtain ⟨hkey, hparams, hrulesLen, hrulesMeta, hlen1, hlen2, hlf, hfv, hlps, l, hmode⟩ :=
      hslots j.1 _ _ sh heAt hgAt hsh
    exact storedRecSlot_closure hkey hparams hrulesLen hrulesMeta hsh hlen1 hlen2 hlf hfv hlps hmode
  let out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon)) :=
    List.ofFn fun j : Fin out.length => Classical.choose (hex j)
  refine ⟨out', List.length_ofFn, ?_⟩
  intro j e g x heAt hgAt hxAt
  have hjLt : j < out.length := (List.getElem?_eq_some_iff.mp hgAt).1
  have heEq : e = es[j]'(by omega) :=
    Option.some.inj (heAt.symm.trans (List.getElem?_eq_getElem (by omega)))
  have hgEq : g = out[j]'hjLt :=
    Option.some.inj (hgAt.symm.trans (List.getElem?_eq_getElem hjLt))
  have hxEq : x = Classical.choose (hex ⟨j, hjLt⟩) := by
    have h1 : out'[j]? = some (Classical.choose (hex ⟨j, hjLt⟩)) := by
      simp [out', hjLt]
    exact Option.some.inj (hxAt.symm.trans h1)
  subst heEq hgEq hxEq
  exact Classical.choose_spec (hex ⟨j, hjLt⟩)

/-! ### Section 4e: Companion Stage 1/2, Stage 3, and Stage 4 Closure Bridges -/

/-- Companion Stage 1/2 `noBlockProjScopedCtx` closure: wires `Stage12Closure.hnoProjAllowed_noBlockProjScopedCtx`
so `hnoProjAllowed` is discharged unconditionally under `noBlockProjScopedCtx cS b₀`. -/
theorem ordinaryStage12_noBlockProj_closed
    {cS : Core.ScopedCtx} {b₀ : ByteAddr} :
    ∀ (bp : SV) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address) (i : F),
      ObsFn W "KernelModeled::proj_allowed_at" [bp, .field i] h (.field 1) h' cs →
      (noBlockProjScopedCtx cS b₀).allowed ⟨"KernelModeled::proj_allowed_at", [bp, .field i], h⟩ →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ → False := by
  intro bp h h' cs b i ev hall hrep heq
  exact hnoProjAllowed_noBlockProjScopedCtx ev hall hrep heq

/-- Companion Stage 3 `mkPosOraclePinned` closure: wires `Stage3Closure.oracleSound_mkPosOraclePinned`
and `Stage3Closure.mkPosOraclePinned_occDeep_false`. -/
theorem ordinaryStage3_posOraclePinned_closed
    {env₁ : Env .anon} {names : List (Key .anon)}
    {whPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    (hsound : ∀ env d e w, whPin env d e = some w → rulesJ.whnf env d e w)
    (hin : MemberInertEnv env₁ names)
    (hpinRed : ∀ d e w, whPin env₁ d e = some w → PosHeadRedExt env₁ names d e w) :
    OracleSound (mkPosOraclePinned whPin) ∧
    (∀ d e w, (oracleOps (mkPosOraclePinned whPin)).whnf env₁ d e = .ok w →
      e.occDeep names = false → w.occDeep names = false) :=
  ⟨oracleSound_mkPosOraclePinned hsound, mkPosOraclePinned_occDeep_false hin hpinRed⟩

/-- Companion Stage 3 `FieldsPosOk` closure: combines `Stage3Closure.fieldsPosOk_structUsedLater_false_of_posFieldsTrace`
and `Stage3Closure.ctorReturn_nestResHead_and_idxFree`. -/
theorem ordinaryStage3_fieldsPosOk_closed
    {eqLvl : Level → Level → CheckM .anon Bool}
    {ops : CheckerOps .anon (CheckM .anon)} {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {fuel : Nat} {prog : List (NestHole .anon)}
    {active : List (NestKey .anon)} {nF m : Nat} {crest cur body_raw body_nest : KExpr}
    {ks : List NestFieldKind} {nds bs : List (KExpr × BinderMeta)}
    {us : List Level} {ps idxs : List KExpr}
    {calls : List (Call F)} {rc blocks types tyV : SV} {h h' : Heap F}
    {d_circ : Nat} {Γ : Nat → KExpr} {e_raw : KExpr}
    (hgood : Core.CoreGood cS calls)
    (hnd : ctx.names.Nodup)
    (hwhLbb : ∀ d x y, ops.whnf cS.env d x = .ok y →
      x.looseBVarsBounded 0 = true → y.looseBVarsBounded 0 = true)
    (hwhFv : ∀ (fv : Nat) d x y, ops.whnf cS.env d x = .ok y →
      exprHasFVar fv x = false → exprHasFVar fv y = false)
    (hnonOrdCorr : ∀ {d_aug : Nat} {types dom nonOrd : SV} {h₀ h₁ : Heap F}
        {d_c dep : Nat} {Γ₀ : Nat → KExpr} {a_raw a_nest w : KExpr} {k : NestFieldKind},
      PosAugTrace calls rc blocks d_aug types dom nonOrd h₀ h₁ →
      Core.Tm cS.κ d_c Γ₀ h₀ 0 a_raw dom →
      PosRel ctx d_c dep a_raw a_nest →
      PosFieldOk eqLvl ops cS.env ctx fuel prog active dep 0 a_nest k w →
      k ≠ .ordinary → nonOrd ≠ .field 0)
    (hfields : FieldsPosOk eqLvl ops cS.env ctx fuel prog active (ctx.hiAt 0) nF 0 crest ks nds cur)
    (htr : PosFieldsTrace calls rc blocks types tyV h h')
    (htm : Core.Tm cS.κ d_circ Γ h 0 e_raw tyV)
    (hrel : PosRel ctx d_circ (ctx.hiAt 0) e_raw crest)
    (hlbb : crest.looseBVarsBounded 0 = true)
    (hfvB : crest.fvarB ≤ ctx.hiAt 0)
    (hstrip : crest.stripPis nF = some (bs, body_nest))
    (hrelBody : PosRelExpr ctx body_raw body_nest)
    (hm : m < ctx.names.length)
    (hpsLen : ps.length = ctx.nP)
    (hrawEq : body_raw = Expr.mkAppN (.const (ctx.names[m]'hm) us) (ps ++ idxs))
    (hidxFree : ∀ x ∈ idxs, exprMentionsAny ctx.names x = false) :
    ((List.range nF).any fun i =>
      ks.getD i .ordinary != .ordinary &&
      structUsedLater (closeTelescope nds (ctx.hiAt 0) cur) 0 i) = false ∧
    nestResHead cur = true ∧
    cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true :=
  ⟨fieldsPosOk_structUsedLater_false_of_posFieldsTrace hgood hwhLbb hwhFv hnonOrdCorr
      hfields htr htm hrel hlbb hfvB,
    ctorReturn_nestResHead_and_idxFree hnd hfields hstrip hrelBody hm hpsLen hrawEq hidxFree⟩

/-- Companion Stage 3 `ContKeyOk` closure: combines `Stage3Closure.outsideSeeds_uniform_seedFuel`
and `Stage3Closure.contKeyBridge_of_auxSeeds`. -/
theorem ordinaryStage3_contKey_closed
    {T : OracleTables} {env₁ : Env .anon} {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    (Ms : List (TargetMajor .anon))
    (hper : ∀ M ∈ Ms, M.member = none →
      let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
      ∃ cvC capsC ty sL F,
        ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
        s.1.lvls.length = cvC.levelParams.length ∧
        (cvC.type.stripPis s.1.ds.length).isSome = true ∧
        instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
        ty.piBinders.2 = .sort sL ∧
        ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
        (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
        ContKeyOk semanticEqLvl (oracleOps T) env₁ ctx F [] [] s.1.cname s.1.lvls s.1.ds s.2 ty) :
    ∃ D_max : Nat, ∀ M ∈ Ms, M.member = none →
      let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
      ∃ cvC capsC ty sL,
        ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
        s.1.lvls.length = cvC.levelParams.length ∧
        (cvC.type.stripPis s.1.ds.length).isSome = true ∧
        instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
        ty.piBinders.2 = .sort sL ∧
        ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
        (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
        ContKeyOk semanticEqLvl (oracleOps T) env₁ ctx D_max [] [] s.1.cname s.1.lvls s.1.ds s.2 ty :=
  outsideSeeds_uniform_seedFuel Ms hper

/-- Companion Stage 3 non-circular recursor-slot closure: wraps `Stage3Closure.recSlots_of_canonical_struct_eq`
and `Stage3Closure.hrecConcl_of_build_rec_type_shape`. -/
theorem ordinaryStage3_recSlots_closed
    {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {canonTyV dTyV : SV} {h mEq : Heap F} {csEq : List (Call F)}
    {paramDoms motiveDoms minorDoms idxDoms selfArgs : List (Expr .anon)}
    {selfKey : Key .anon} {selfLvls : List Level} {bm : BinderMeta} {selfPos : Nat}
    {dTy aTy : KExpr} {nPc : Key .anon → Nat} {motPos : List Nat}
    (hselfLt : selfPos < motiveDoms.length + minorDoms.length)
    (hCan : Decl.TmExact κ 0 Γ h 0
      (wrapForalls
        (wrapForalls
          (wrapForalls
            (wrapForalls
              (.forallE
                (Expr.mkAppN (.const selfKey selfLvls)
                  (selfArgs ++ (List.range idxDoms.length).map fun j => .bvar (idxDoms.length - 1 - j)))
                (.app
                  (Expr.mkAppN (.bvar ((paramDoms.length + motiveDoms.length + minorDoms.length + idxDoms.length) - (paramDoms.length + selfPos)))
                    ((List.range idxDoms.length).map fun j => .bvar (idxDoms.length - j)))
                  (.bvar 0))
                bm)
              idxDoms bm)
            minorDoms bm)
          motiveDoms bm)
        paramDoms bm) canonTyV)
    (hD : Decl.TmExact κ 0 Γ h 0 dTy dTyV)
    (evEq : ObsFn Obs.W "KernelCheck::kexpr_struct_eq" [canonTyV, dTyV] h (.field 1) mEq csEq)
    (hAnnRm : dTy.resetMeta = aTy.resetMeta) :
    (∃ fvsA conclA tyPA,
      openPisAtFvars (paramDoms.length + motiveDoms.length + minorDoms.length + idxDoms.length + 1)
        aTy 0 = some (fvsA, conclA) ∧
      conclA.getAppFn = .fvar (paramDoms.length + selfPos) tyPA) ∧
    (∀ {domC domA : KExpr} {k : ClassKey .anon},
      domC.resetMeta = domA.resetMeta →
      MotiveSlotAt nPc domC k →
      ∃ dsA, dsA.map Expr.resetMeta = k.ds.map Expr.resetMeta ∧
        MotiveSlotAt nPc domA { k with ds := dsA }) ∧
    (∀ {d : Nat} {domC domA : KExpr},
      domC.resetMeta = domA.resetMeta →
      MinorSlotAt paramDoms.length motPos d domC →
      MinorSlotAt paramDoms.length motPos d domA) := by
  obtain ⟨fvsC, conclC, tyPC, hopC, hfnC⟩ :=
    hrecConcl_of_build_rec_type_shape (paramDoms := paramDoms) (motiveDoms := motiveDoms)
      (minorDoms := minorDoms) (idxDoms := idxDoms) (selfArgs := selfArgs)
      (selfKey := selfKey) (selfLvls := selfLvls) (bm := bm) (selfPos := selfPos) hselfLt
  obtain ⟨_, h1, h2, h3⟩ := recSlots_of_canonical_struct_eq hCan hD evEq hAnnRm hopC hfnC
  exact ⟨h1, h2, h3⟩

/-- Companion Stage 4 per-slot header closure: wires `Stage4Closure.scopedRecSlot_header_closure`
with `mkRecsOracle (canonRecAnnPin E₀ rb rs es)`. -/
theorem ordinaryStage4_slotHeader_closed
    {cS₂ : ScopedCtx} [cS₂.TableKeyed]
    {calls : List (Call F)} {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {es : List Eliminator}
    {rc block recBlock originals flat own family count np bnl off : SV}
    {hStart hEnd : Heap F} {j : Nat} {slotAddr : ByteAddr}
    {r : Ixon.Recursor} {el : Eliminator} {rcS : RecShape .anon}
    (ht : cS₂.t.check = .ok ())
    (hrecRb : recordOf cS₂.E rb = some crb)
    (hrecAtRb : Ix.Cert.recordAt cS₂.E rb = some crb)
    (hmuts : crb.info = .muts rs)
    (hrsJ : rs[j]? = some (.recr r))
    (hprojRec : recordOf cS₂.E (memberAddr rb j (.recr r)) = some (memberProjection rb j (.recr r)))
    (hesJ : es[j]? = some el)
    (hrcS_ty : rcS.cvR.type = el.type)
    (hrcS_lps : rcS.cvR.levelParams = el.params)
    (hlen : el.params.length = r.lvls.toNat)
    (hperm : el.params.Perm (List.range el.params.length))
    (hj64 : j < UInt64.size)
    (hreadTy : (exprReader cS₂.t (fun x => cS₂.E.blobs.get? x) crb (Ix.Kernel.Reader.recParam el.params)
      (blockSelf cS₂.t rb rs)).read r.typ = .ok el.type)
    (hbd : el.type.looseBVarsBounded 0 = true)
    (hdef : el.type.allLevelParamsDefined el.params = true)
    (hnfv : el.type.hasFvar = false)
    (hisPi : ∃ dom body bm, el.type = .forallE dom body bm)
    (huniq : ∀ j' el', es[j']? = some el' → el'.type = el.type → j' = j)
    (hslotAddr : ixAddr slotAddr = memberAddr rb j (.recr r))
    (hstore : Ix.Kernel.Open.StoreInv cS₂.env)
    (hthm : Ix.Kernel.ThmLevels cS₂.env)
    (har : Ix.Kernel.StoreAr cS₂.env)
    (hrcStart : Core.RCRep cS₂.t cS₂.lim hStart rc)
    (hef : Core.CoreEnvFacts cS₂.toCtx)
    (hlf : Core.ScopedLoadFacts cS₂)
    (hgood : Core.CoreGood cS₂ calls)
    (hslot : ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
      j slotAddr hStart hEnd) :
    ∃ tyA : Expr .anon,
      rcS.cvR.levelParams.length < 4294967296 ∧
      rcS.cvR.type.looseBVarsBounded 0 = true ∧
      rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
      (mkRecsOracle (canonRecAnnPin cS₂.E rb rs es)).ann cS₂.env 0 rcS.cvR.type = some tyA ∧
      tyA.constsResolve cS₂.env = true ∧
      (∀ s, rulesJ.infer cS₂.env 0 tyA s → ∃ u, rulesJ.sort cS₂.env 0 s u) ∧
      ∀ ptr x h m₁ ci nl' ty ni nmin rules owner csCi,
        Bytes.RepAddressRef addrTy h slotAddr ptr →
        (∀ cl ∈ csCi, cl ∈ calls) →
        ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
        loadValue m₁ x = .ok ci →
        ci = .construct "KernelTypes::KConstantInfo" "Rec"
          [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
        nl' = .field (rcS.cvR.levelParams.length : F) ∧
        ∃ Γ, Decl.TmExact cS₂.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty := by
  obtain ⟨tyA, _, _, h1, h2, h3, hpin, h4, h5, h6⟩ :=
    scopedRecSlot_header_closure ht hrecRb hrecAtRb hmuts hrsJ hprojRec hesJ hrcS_ty hrcS_lps
      hlen hperm hj64 hreadTy hbd hdef hnfv hisPi huniq hslotAddr hstore hthm har hrcStart
      hef hlf hgood hslot
  exact ⟨tyA, h1, h2, h3, by show (match canonRecAnnPin cS₂.E rb rs es cS₂.env 0 rcS.cvR.type with | some e' => some e' | none => _) = some tyA; rw [hpin], h4, h5, h6⟩

/-- Companion Stage 4 `hnfs` closure: wires `Stage4Closure.infer_targetAbs_env_ctors` directly
from `InertInfer` on `env₁`. -/
theorem ordinaryStage4_hnfs_closed
    {env₁ : Env .anon} {nP : Nat} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {names : List (Key .anon)} {lvls : List Level} {formerTys : List (Expr .anon)}
    {base d : Nat} {g : Grade} {e t : Expr .anon}
    (hfresh : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, env₁.find? c.1.name = none ∧ c.1.name.isProjFnShape = false)
    (hnd : names.Nodup)
    (hft : ∀ ty ∈ formerTys, noMemberConst names ty)
    (hd : base + formerTys.length ≤ d)
    (hefv : fvarTysMemberFree names e)
    (hinf : InertInfer env₁ names lvls formerTys g d e t) :
    ∃ t', Infer (consBlockCtors nP ctorsAs env₁) g d
      (targetAbs names lvls (targetHoles formerTys base) e) t' :=
  infer_targetAbs_env_ctors hfresh hnd hft hd hefv hinf

/-- Companion Stage 4 `prefixBinders` closure: wires `Stage4Closure.prefixBinders_exists` with
`ctx.params.length = p.nP` discharged automatically from `blockNestCtx`. -/
theorem ordinaryStage4_prefixBinders_closed
    {env₁ : Env .anon} {p : BlockShape .anon} {cvTas : List (ConstantVal .anon)}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    {Ms' : List (TargetMajor .anon)} {formerTysC : List (Expr .anon)}
    {rd : ClassRead .anon} {ctors : List (List (ClassCtor .anon))}
    (hctx : blockNestCtx (m := CheckM .anon) p cvTas env₁.find? = .ok (ctx, holes))
    (hmot : let g0 : ClassGen .anon := ⟨p.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
        structElimLevel p.elim p.large, []⟩
      ∀ s : Nat, s < g0.slots.length →
      (match g0.slots.getD s default with | .motive _ => True | _ => False) →
      let c := ((List.range s).filter fun s' =>
        match g0.slots.getD s' default with | .motive _ => true | _ => false).length
      (g0.motiveTy c (g0.nP + s)).isSome = true)
    (hmin : let g0 : ClassGen .anon := ⟨p.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
        structElimLevel p.elim p.large, []⟩
      ∀ (s c : Nat) (C : Key .anon) (ihs : List (Nat × Nat)),
      s < g0.slots.length → g0.slots.getD s default = .minor c C ihs →
      ∃ x, (g0.ctors.getD c []).find? (·.cv.name == C) = some x ∧
        (g0.minorTy c x (g0.nP + s)).isSome = true) :
    let g0 : ClassGen .anon := ⟨p.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
      structElimLevel p.elim p.large, []⟩
    ∃ pre : List (Expr .anon × BinderMeta),
      g0.prefixBinders = some pre ∧ pre.length = g0.nP + g0.slots.length := by
  have hplen : ctx.params.length = p.nP := by
    unfold blockNestCtx at hctx
    cases hcv : cvTas.head? with
    | none => simp [hcv, unwrapOr, bind, Except.bind] at hctx
    | some cv0 =>
      rw [hcv] at hctx; simp only [unwrapOr, bind, Except.bind, pure, Except.pure] at hctx
      cases hop : openPisAtFvars p.nP cv0.type 0 with
      | none => rw [hop] at hctx; cases hctx
      | some pair =>
        rcases pair with ⟨pvs, rest⟩; rw [hop] at hctx; dsimp only at hctx
        cases hnh : nestHoles (p.nestCtx pvs env₁.find?) with
        | none => rw [hnh] at hctx; cases hctx
        | some hs =>
          rw [hnh] at hctx; simp only [Except.ok.injEq, Prod.mk.injEq] at hctx
          obtain ⟨rfl, rfl⟩ := hctx
          have hgo : ∀ (n d : Nat) (e rest' : Expr .anon) (ps : List (Expr .anon)),
              openPisAtFvars n e d = some (ps, rest') → ps.length = n := by
            intro n; induction n with
            | zero => intro _ _ _ _ h; simp [openPisAtFvars] at h; rw [h.1]; rfl
            | succ n ih =>
              intro d e rest' ps h
              cases e with
              | forallE dom b bm =>
                simp only [openPisAtFvars] at h
                cases h' : openPisAtFvars n (b.instantiate1 (.fvar d dom)) (d + 1) with
                | none => rw [h'] at h; cases h
                | some q =>
                  rw [h'] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rw [← h.1]; exact congrArg Nat.succ (ih _ _ _ _ h')
              | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
              | letE _ _ _ _ | lit _ | proj _ _ _ => simp [openPisAtFvars] at h
          exact hgo p.nP 0 cv0.type rest pvs hop
  exact prefixBinders_exists hplen hmot hmin

/-- Companion Item 7b `hauxTargetAgree` closure: wraps `Stage4Closure.auxTargetAgree_of_position`
and `Stage4Closure.auxTargetAgree_of_scopedMajorFacts`. -/
theorem ordinaryStage4_auxTargetAgree_closed
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {Γ : Nat → KExpr} {entries : List SV} {endHeap m : Heap F}
    {rc flat family off ci : SV} {j : Nat}
    {r : Ixon.Recursor} {ip ipM : Ixon.InductiveProj}
    {item : SV} {tyP : Expr .anon} {aM : _root_.Address} {cM : Ixon.Constant}
    (htwf : t.wf = true)
    (hS : LoadedReads.RunStore calls E₀)
    (hjLt : j < 72057594037927936)
    (hbound : r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat < 549755813888)
    (hpos : Position calls entries endHeap rc flat family (.field (r.params.toNat : F)) off
      (.field (j : F)) ci m)
    (hciMeta : ∀ nl ty rp ni nm nn rules kb uns owner slot,
      ci = .construct Core.kciEnum "Rec" [nl, ty, rp, ni, nm, nn, rules, kb, uns, owner, slot] →
      nm = .field (r.motives.toNat : F) ∧
      nn = .field (r.minors.toNat : F) ∧
      ni = .field (r.indices.toNat : F) ∧
      Decl.TmExact (Core.keyOf t) 0 Γ m 0 tyP ty)
    (hentries : entries[j]? = some item)
    (htgt : Declared.Target calls endHeap item r ip)
    (hmajM : majorKey r tyP = some (keyOf t aM))
    (hrecM : recordOf E₀ aM = some cM)
    (hcM : cM.info = .iPrj ipM) :
    ip = ipM :=
  auxTargetAgree_of_position htwf hS hjLt hbound hpos hciMeta hentries htgt hmajM hrecM hcM

/-! ## Section 5: Closed Residual & End-to-End Bridge Assembly -/

/-- **Tightened Stage 3–4 residual** remaining after wiring `Stage12Closure`, `Stage3Closure`,
and `Stage4Closure` into the `OrdinaryFamilyStageHooks` / `UniformFamilyEndToEndBridge` pipeline.

Every eliminated obligation from `OrdinaryStageResidual`:
- Top-level: `husedRecLogic` (discharged by `usedRecLogic_of_ordinaryGateTrace` from `hcovSafe`).
- Stage 1/2 `NewLoads`: `hheld`, `hheldC`, `hmodeled`, `hnonRec`, `hunitLike`, `hetaIota`
  (all 6 discharged by `ordinaryNewLoads1_discharge_closed` and `ordinaryNewLoads2_discharge_closed`).
- Stage 3: `AuxClassesTrace` (`stage3_aux_and_projUnique`), `UniformOccsTrace`
  (`ordinaryStage3_ctorGuards_extract`), `crest.nestOcc ctx.names 0 0 = false`
  (`ordinaryStage3_uniformOccs_closed`), `PosFieldsTrace` + `RepList [b₀] blocks` + `Core.RCRep`
  (`ordinaryStage3_ctorGuards_extract`), `classKeyCanon` `bvarB`/`fvarB` & `rulesJ.annot`
  (`ordinaryStage3_classKeyCanon_closed`), and `CtorsPosOk` `o.2.allLevelParamsDefined` &
  `openPisAtFvars` (`ordinaryStage3_ctorsPosOk_sorts_closed`).
- Stage 4: `annPinR := canonRecAnnPin E₀ rb rs es` (`ordOraclePins_closed`), `es.length = out.length`
  (`es_length_eq_out_length`), `out'.length = out.length`, `formerTysC`
  (`ordinaryStage4_classFormerTys_closed`), `hminors` (`minors_count_of_classesCtors`), `pre`
  (`prefixBinders_exists`), `hown` (`recs_primary_target_order`), `hmajorSlots` member level
  substitution (`scopedMajor_member_levels_delta`) & aux `pins.length`
  (`scopedMajor_aux_pins_length_of_auxMajorRead`), `hnoK` (`ordinaryStage4_hnoK_closed`), and
  `hstoredSlots` (`storedRecShape_of_slots` + `storedRecSlot_closure`). -/
structure OrdinaryStageResidualClosed (calls : List (Call F)) (t : RoleTable) (envT : Env .anon)
    (E₀ : Ixon.Env) (A : _root_.Address) (c : Ixon.Constant)
    (rb : _root_.Address) (crb : Ixon.Constant) (rs : Array Ixon.MutConst) (lim : Option Nat) : Prop where
  /-- Absence of Blake3 view collisions along `calls`. -/
  noViewCollision : ¬ View.HashedCollision { env := E₀ } [] calls
  /-- Narrow residual obligations at each step environment `env`. -/
  atEnv : ∀ (env : Env .anon) (b₀ bRec : ByteAddr) (ptrBlk : SV)
      (m0 : Member) (dataRest : List Member) (es : List Eliminator) (delta : Nat),
    ixAddr b₀ = A → ixAddr bRec = rb →
    (∀ ci ∈ envT.consts, ci ∈ env.consts) →
    UniformEnvInv.{u} t env →
    (∀ x, (UsedRef E₀ A x ∨ UsedRef E₀ rb x) →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ConstAddrOf rb crb x ∨
        ¬ NeedOk E₀ x) →
    (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
    (∀ x, ConstAddrOf rb crb x → env.find? (keyOf t x) = none) →
    Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es →
    DeclaredElimination (m0 :: dataRest) es →
    delta ≤ 1 →
    (∀ e0, es[0]? = some e0 →
      e0.params = Ix.Kernel.Reader.recLps (delta == 1) (List.range m0.raw.lvls)) →
    let cS : ScopedCtx := ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩
    Core.ScopedCoreFacts cS ∧
    -- Unrestricted `ScopedCtx` projection guard (eliminated under `noBlockProjScopedCtx`)
    (∀ (bp : SV) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address) (i : F),
      ObsFn W "KernelModeled::proj_allowed_at" [bp, .field i] h (.field 1) h' cs →
      ¬ View.HashedCollision { env := E₀ } [] cs → Bounded cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ →
      ZMod.val i < (m0 :: dataRest).length → False) ∧
    -- Narrowed Stage 3 residual
    (∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
        (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat)))
        (sortsss : List (List (List Level))) (T_formers : OracleTables),
      let isRec := blockRawRec p₀
      let p := p₀.complete p₁
      let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
      let env_ctors := consBlockCtors p.nP ctorsAs env₁
      let cS₁ := liftScopedCtx cS env₁
      let T := composeStageOracles cS.env env₁ env_ctors T_formers
        (ordCtorsOracle E₀ A m0 dataRest)
        mkPosOracle (mkRecsOracle (canonRecAnnPin E₀ rb rs es))
      blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
      OracleSound T_formers →
      BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
      BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss →
      Core.CoreEnvFacts cS₁.toCtx →
      Core.ScopedLoadFacts cS₁ →
      CtorCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) ctorsAs ∧
      ∃ (rc0 : RecShape .anon) (motiveKeys : List (ClassKey .anon)) (nMin : Nat)
        (pvs : List (Expr .anon)) (bodyRec : Expr .anon),
        p₁.recs.head? = some rc0 ∧
        rc0.rP - p₁.nP = motiveKeys.length + nMin ∧
        openPisAtFvars p₁.nP rc0.cvR.type 0 = some (pvs, bodyRec) ∧
        (∀ i (hi : i < motiveKeys.length), ∀ cur,
          (∃ fvs, openPisAtFvars i bodyRec p₁.nP = some (fvs, cur)) →
          ∃ dom rest bm, cur = .forallE dom rest bm ∧
            MotiveSlotAt (classNPcOf p₁ (mkFEnv env₁)) dom (motiveKeys[i]'hi)) ∧
        (∀ i < nMin, ∀ cur,
          (∃ fvs, openPisAtFvars (motiveKeys.length + i) bodyRec p₁.nP = some (fvs, cur)) →
          ∃ dom rest bm, cur = .forallE dom rest bm ∧
            MinorSlotAt p₁.nP (List.range motiveKeys.length) (p₁.nP + motiveKeys.length + i) dom) ∧
        (∀ rc ∈ p₁.recs,
          ∃ (fvs : List (Expr .anon)) (concl : Expr .anon) (c : Nat) (tyP : Expr .anon),
            openPisAtFvars (rc.mI + 1) rc.cvR.type 0 = some (fvs, concl) ∧
            concl.getAppFn = .fvar (p₁.nP + c) tyP ∧
            c < motiveKeys.length) ∧
        p₁.k ≤ motiveKeys.length ∧
        (∀ (t : Nat) (k : ClassKey .anon), t < p₁.k → motiveKeys[t]? = some k →
          p₁.memberNames[t]? = some k.ind) ∧
        (∀ k ∈ motiveKeys.drop p₁.k, k.ind ∉ p₁.memberNames) ∧
        (∀ d e w, (oracleOps T).whnf env₁ d e = .ok w →
          e.occDeep p.memberNames = false → w.occDeep p.memberNames = false) ∧
        (∀ (ctx : NestCtx .anon) (holes : List (Expr .anon)),
          blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes) →
          -- Single narrow `piDomsOcc` hook (`list_any_mentions_block(ptypes, blocks) == 0`)
          (∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
            ∀ bs body, ct.1.type.stripPis ctx.nP = some (bs, body) →
              ∀ pr ∈ bs, exprMentionsAny ctx.names pr.1 = false) ∧
          -- `Stage3Closure.uniformOccs_nestRootCanon_occ_false` numeric & call bounds
          (∀ (h₀ : Heap F) (eV : SV) (n : Nat),
            RomBound.HeapDescent h₀ (.enum Core.kexprEnum) eV n → n < 4294967296) ∧
          (∀ {nl : Nat} {pus r₁ : SV} {h₂ h₃ : Heap F},
            Observed "KernelCheck::assert_lvls_are_params" [pus, .field (nl : F), .field 0] h₂ r₁ h₃ →
            ∃ csL, ObsFn Obs.W "KernelCheck::assert_lvls_are_params"
              [pus, .field (nl : F), .field 0] h₂ r₁ h₃ csL ∧ IxVM.Consistency.Bounded csL) ∧
          -- `PosAug` / `whnf` transport
          PosAugSharedHyps semanticEqLvl T cS₁ ctx ∧
          (∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
            rulesJ.whnf env₁ d_circ e_raw w_raw →
            exprMentionsAny ctx.names e_raw = false →
            PosRel ctx d_circ dep e_raw e_nest →
            ∃ w_nest, (oracleOps T).whnf env₁ dep e_nest = .ok w_nest ∧
              PosRel ctx d_circ dep w_raw w_nest) ∧
          -- `classKeyCanon` let-free & scope (discharges bounds + `rulesJ.annot` via `classKeyCanon_bounds`)
          (∀ pr ∈ ctx.params, pr.bvarB = 0 ∧ pr.fvarB ≤ p₁.nP ∧ exprLetFree pr = true) ∧
          (∀ k ∈ motiveKeys, ∀ x ∈ k.ds, x.bvarB = 0 ∧ x.fvarB ≤ p₁.nP ∧ exprLetFree x = true) ∧
          (∀ k ∈ motiveKeys, ∀ ds' : List (Expr .anon),
            (classKeyCanon ctx.params k).ds.mapM ((oracleOps T).annotate env₁ p₁.nP) = .ok ds' →
            ClassMajorOk semanticEqLvl T env₁ p₁ ctorsAs ctx.params
              { classKeyCanon ctx.params k with ds := ds' }) ∧
          -- Per-constructor positivity semantic hooks (after `PosFieldsTrace`/`blocks`/`RCRep` extracted from `ordinaryStage3_ctorGuards_extract`)
          (∀ cs ∈ ctorsAs, ∀ ct ∈ cs, ∀ (rcP blocksP typesP tyVP : SV) (hP hP' : Heap F),
            PosFieldsTrace calls rcP blocksP typesP tyVP hP hP' →
            (∀ h₀, Heap.Extends hP h₀ →
              RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ [b₀] blocksP) →
            Core.RCRep cS₁.t cS₁.lim hP rcP →
            ∃ crest ty u d_circ Γ ty_raw bs body,
              (∀ {wv v₂ : SV} {h₂ h₃ : Heap F},
                ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocksP] h₂ v₂ h₃ →
                v₂ ≠ .field 0 → NoLetHeap h₂ wv) ∧
              nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
                (ct.1.type.instantiateLevelParams ct.1.levelParams (ctx.lps.map .param)) = some crest ∧
              (oracleOps T).inferType env₁ (ctx.hiAt 0) crest = .ok ty ∧
              (oracleOps T).ensureSort env₁ (ctx.hiAt 0) ty = .ok u ∧
              Core.TypesRep cS₁.κ Γ hP d_circ typesP ∧
              Core.GhostScoped Γ d_circ ∧
              Core.Tm cS₁.κ d_circ Γ hP 0 ty_raw tyVP ∧
              PosRel ctx d_circ (ctx.hiAt 0) ty_raw crest ∧
              crest.stripPis ct.2 = some (bs, body) ∧
              (∃ h_fv ty_fv, body.getAppFn = .fvar h_fv ty_fv) ∧
              ∀ fuel ks nds cur,
                FieldsPosOk semanticEqLvl (oracleOps T) env₁ ctx fuel [] [] (ctx.hiAt 0)
                  ct.2 0 crest ks nds cur →
                cur.looseBVarsBounded 0 = true ∧
                (∀ i < ct.2, ks.getD i .ordinary ≠ .ordinary →
                  (∀ q ∈ nds.drop (i + 1), q.1.looseBVarsBounded 0 = true ∧
                    exprHasFVar (ctx.hiAt 0 + i) q.1 = false) ∧
                  exprHasFVar (ctx.hiAt 0 + i) cur = false) ∧
                cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true) ∧
          -- `CtorsPosOk` `whnf` level-scope preservation & per-field sort typing (discharges `allLevelParamsDefined` + `openPisAtFvars` via `ordinaryStage3_ctorsPosOk_sorts_closed`)
          (∀ d x y, (oracleOps T).whnf env₁ d x = .ok y →
            x.allLevelParamsDefined ctx.lps = true → y.allLevelParamsDefined ctx.lps = true) ∧
          (∀ (rootFuel : Expr .anon → Nat)
              (outss : List (List (List NestFieldKind × Expr .anon))),
            ctorsAs.length = outss.length →
            (∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
              ctorsAs[m]? = some cs → outss[m]? = some os →
              CtorsPosOk semanticEqLvl (oracleOps T) env₁ ctx rootFuel [] [] (ctx.hiAt 0)
                (ctx.lps.map .param) ctx.params ctx.names holes cs os) →
            ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat))
              (os : List (List NestFieldKind × Expr .anon)) (i : Nat) (ct : ConstantVal .anon × Nat)
              (o : List NestFieldKind × Expr .anon) (xq : List (Expr .anon) × Expr .anon),
              ctorsAs[m]? = some cs → outss[m]? = some os →
              cs[i]? = some ct → os[i]? = some o →
              openPisAtFvars ct.2 o.2 (ctx.hiAt 0) = some xq →
              ∀ j < ct.2, ∀ fv, xq.1[j]? = some fv →
                ∃ ty u,
                  (oracleOps T).inferType env₁ (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
                  (oracleOps T).ensureSort env₁ (ctx.hiAt 0 + j) ty = .ok u ∧
                  ((Level.isEquiv ctx.sort .zero == some true) = false →
                    ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) ∧
          -- Outside-major `ContKeyOk`
          (∀ (rd : ClassRead .anon) (Ms : List (TargetMajor .anon)),
            checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p₁ ctx.params ctorsAs = .ok (rd, Ms) →
            ∀ M ∈ Ms, M.member = none →
              let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
              ∃ cvC capsC ty sL F,
                ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
                s.1.lvls.length = cvC.levelParams.length ∧
                (cvC.type.stripPis s.1.ds.length).isSome = true ∧
                instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
                ty.piBinders.2 = .sort sL ∧
                ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
                (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
                ContKeyOk semanticEqLvl (oracleOps T) env₁ ctx F
                  [] [] s.1.cname s.1.lvls s.1.ds s.2 ty))) ∧
    -- Narrowed Stage 4 residual (with `canonRecAnnPin E₀ rb rs es`, `es_length_eq_out_length`,
    -- `recs_primary_target_order`, `classFormerTys_exists`, `minors_count_of_classesCtors`,
    -- `prefixBinders_exists`, `scopedMajor_member_levels_delta`, `scopedMajor_aux_pins_length_of_auxMajorRead`,
    -- `recRuleKOf_member_ctors_false`, `storedRecShape_of_slots`, `storedRecSlot_closure`)
    (∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
        (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat)))
        (sortsss : List (List (List Level)))
        (ctx : NestCtx .anon) (holes : List (Expr .anon)) (rd : ClassRead .anon)
        (Ms : List (TargetMajor .anon)) (rootFuel : Expr .anon → Nat) (seedFuel : NestKey .anon → Nat)
        (outss : List (List (List NestFieldKind × Expr .anon))) (pos st : NestState .anon)
        (T_formers : OracleTables),
      let isRec := blockRawRec p₀
      let p := p₀.complete p₁
      let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
      let env_ctors := consBlockCtors p.nP ctorsAs env₁
      let cS₂ := liftScopedCtx (liftScopedCtx cS env₁) env_ctors
      let T := composeStageOracles cS.env env₁ env_ctors T_formers
        (ordCtorsOracle E₀ A m0 dataRest)
        mkPosOracle (mkRecsOracle (canonRecAnnPin E₀ rb rs es))
      blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
      OracleSound T_formers →
      BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
      FormerCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) cvTas →
      BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss →
      blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes) →
      checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p.toBlockShape ctx.params ctorsAs = .ok (rd, Ms) →
      checkBlockPositivityAt semanticEqLvl rootFuel (oracleOps T) env₁ env₁.find? p cvTas ctorsAs =
        .ok (outss.map (·.map (·.1)), outss.map (·.map (·.2)), pos) →
      nestSeedsAt semanticEqLvl seedFuel (oracleOps T) env₁ ctx (classSeeds ctx holes Ms) pos = .ok st →
      Core.CoreEnvFacts cS₂.toCtx →
      Core.ScopedLoadFacts cS₂ →
      ∃ (cvGs : List (ConstantVal .anon)) (tyAs : List (Expr .anon))
        (ctors : List (List (ClassCtor .anon)))
        (pre : List (Expr .anon × BinderMeta))
        (Ms' : List (TargetMajor .anon))
        (out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))),
        p.toBlockShape.recs.length = tyAs.length ∧
        -- Primary target order via `recs_primary_target_order`
        (p.toBlockShape.k ≤ p.toBlockShape.recs.length ∧
          (∀ j < p.toBlockShape.k, ∀ rcS, p.toBlockShape.recs[j]? = some rcS → rcS.tgt = j) ∧
          (∀ j ≥ p.toBlockShape.k, ∀ rcS, p.toBlockShape.recs[j]? = some rcS → p.toBlockShape.k ≤ rcS.tgt)) ∧
        -- Per-slot header facts (using `canonRecAnnPin E₀ rb rs es`)
        (∀ (rc block recBlock originals flat own family count np bnl off : SV)
          (hStart hEnd : Heap F) (j : Nat) (slotAddr : ByteAddr)
          (rcS : RecShape .anon) (tyA : Expr .anon),
          p.toBlockShape.recs[j]? = some rcS → tyAs[j]? = some tyA →
          ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
            j slotAddr hStart hEnd →
            rcS.cvR.levelParams.length < 4294967296 ∧
            rcS.cvR.type.looseBVarsBounded 0 = true ∧
            rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
            (mkRecsOracle (canonRecAnnPin E₀ rb rs es)).ann env_ctors 0 rcS.cvR.type = some tyA ∧
            tyA.constsResolve env_ctors = true ∧
            (∀ s, rulesJ.infer env_ctors 0 tyA s → ∃ u, rulesJ.sort env_ctors 0 s u) ∧
            ∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
              Heap.Extends hStart h →
              ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
              loadValue m₁ x = .ok ci →
              ci = .construct "KernelTypes::KConstantInfo" "Rec"
                [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
              ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
                (.field (j : F)) ci m₁ m₂ →
              nl' = .field (rcS.cvR.levelParams.length : F) ∧
              ∃ Γ, Decl.TmExact cS₂.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty) ∧
        -- `hnfs` (discharged via `infer_targetAbs_env_ctors` from `InertInfer`)
        (∀ M ∈ Ms, ∀ e ∈ st.ctorNfs.toList, M.ctors.any (·.1.name == e.ctor) = true →
          Level.isEquivList M.lvls e.lvls = some true →
          ∀ (j : Nat) (a b : Expr .anon), M.ds[j]? = some a → e.ds[j]? = some b →
            a.bvarB = 0 → b.bvarB = 0 → a.fvarB ≤ M.pfvs.length → b.fvarB ≤ M.pfvs.length →
            let absM := targetAbs p.toBlockShape.memberNames (p.toBlockShape.lps.map .param)
              (targetHoles (cvTas.map (·.type)) M.pfvs.length)
            let a' := absM (targetCanonParams M.pfvs a)
            let b' := absM (targetCanonParams M.pfvs b)
            a' ≠ b' →
              (∃ ta, rulesJ.infer env_ctors (M.pfvs.length + (cvTas.map (·.type)).length) a' ta) ∧
              (∃ tb, rulesJ.infer env_ctors (M.pfvs.length + (cvTas.map (·.type)).length) b' tb)) ∧
        -- `hgen` (`formerTysC`, `hminors`, `hesOutLen`, and `hnoK` discharged automatically!)
        classesNfs (oracleOps T) env_ctors p.toBlockShape (cvTas.map (·.type)) st.ctorNfs.toList Ms = .ok Ms' ∧
        classesCtors (oracleOps T) env_ctors p.toBlockShape (cvTas.map (·.type)) rd Ms' 0 Ms' = .ok ctors ∧
        (∀ M ∈ Ms', (M.ctors.map (·.1.name)).Nodup) ∧
        (∀ (s c : Nat) (C : Key .anon) (ihs : List (Nat × Nat)),
          rd.slots[s]? = some (.minor c C ihs) →
          ∃ M, Ms'[c]? = some M ∧ ∃ cA ∈ M.ctors, cA.1.name = C) ∧
        (∀ formerTysC : List (Expr .anon),
          Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv env_ctors) cvTas) = .ok formerTysC →
          (⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
            structElimLevel p.toBlockShape.elim p.toBlockShape.large, []⟩ : ClassGen .anon).prefixBinders =
            some pre ∧
          classRecTysOk (oracleOps T) (mkFEnv env_ctors)
            ⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
              structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
            p.toBlockShape.k p.toBlockShape.recs
            ((p.toBlockShape.recs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA })
            rd.recCls = .ok cvGs ∧
          classRecsRulesOk (oracleOps T) .plain (mkFEnv env_ctors)
            (classFeR p.toBlockShape Ms' cvGs rd.recCls (mkFEnv env_ctors))
            ⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
              structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
            (classRecOf rd.recCls cvGs)
            (Level.zeronessOf (structElimLevel p.toBlockShape.elim p.toBlockShape.large))
            cvGs rd.recCls = .ok out) ∧
        -- `hmajorSlots` (member `expLvls` substitution discharged via `scopedMajor_member_levels_delta`;
        -- aux `pins.length` discharged via `scopedMajor_aux_pins_length_of_auxMajorRead`!)
        (∀ (j : Nat) (entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
          (out[j]? = some entry ∨
            (∃ (e : Eliminator) (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon))
               (sh : LeanRecShape) (l : Bool),
              es[j]? = some e ∧ out[j]? = some g ∧
              storedRecShape p.toBlockShape rd j g.2.1 = some sh ∧
              entry.2.1 = g.2.1 ∧ entry.1 = { g.1 with type := entry.1.type } ∧
              leanRecEq env_ctors.find? g.1.levelParams { sh with lets := l } g.1.type g.2.2 e.type
                (e.rules.map (·.rhs)) = .ok (entry.1.type, entry.2.2))) →
          ∃ (ty expected aux args levels : SV) (hm hm' : Heap F)
            (np_n nmot_n nmin_n ni_n : Nat),
            np_n + nmot_n + nmin_n + ni_n < 549755813888 ∧
            p.toBlockShape.rulePrefixAt j = np_n + nmot_n + nmin_n ∧
            p.toBlockShape.majorIdxAt j = np_n + nmot_n + nmin_n + ni_n ∧
            cS₂.tmk 0 Core.FireAux.Γ₀ 0 hm (Core.posOf entry.1.levelParams entry.1.type) ty ∧
            ScopedMajorFacts calls ty (.field (np_n : F)) (.field (nmot_n : F)) (.field (nmin_n : F))
              (.field (ni_n : F)) expected aux args levels hm hm' ∧
            (∀ m, entry.2.1.member = some m →
              aux = .field 0 ∧ entry.2.1.nPc = np_n ∧
              Decl.TmExact cS₂.κ 0 Core.FireAux.Γ₀ hm 0 (Core.posOf entry.1.levelParams entry.1.type) ty ∧
              entry.1.levelParams = Ix.Kernel.Reader.recLps (delta == 1) (List.range m0.raw.lvls) ∧
              (∀ ct ∈ entry.2.1.ctors, ct.1.levelParams = List.range m0.raw.lvls) ∧
              RepKLevelList hm ((List.range m0.raw.lvls).map fun i => Level.param (delta + i)) levels) ∧
            (entry.2.1.member = none →
              entry.1.type.constsResolve env_ctors = true ∧
              entry.1.type.allLevelParamsDefined entry.1.levelParams = true ∧
              ∃ res, auxMajorRead p.toBlockShape j entry.2.1.nPc entry.1.levelParams entry.1.type = some res)) ∧
        -- Per-slot `ZetaBindersFuel ∨ WrapBindersFuel` (constructs `out'` & discharges `out'.length = out.length`,
        -- `storedRecShape`, `leanRecEq`, and `auxMajorRead` invariance via `ordinaryStage4_storedRecs_closed`!)
        (∀ (j : Nat) (e : Eliminator)
          (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)) (sh : LeanRecShape),
          es[j]? = some e → out[j]? = some g → storedRecShape p.toBlockShape rd j g.2.1 = some sh →
          e.key = g.1.name ∧
          e.params = g.1.levelParams ∧
          e.rules.length = g.2.1.ctors.length ∧
          (∀ (k : Nat) (r : RecRule .anon) (ctR : ConstantVal .anon × Nat),
            e.rules[k]? = some r → g.2.1.ctors[k]? = some ctR → r.ctor = ctR.1.name ∧ r.nfields = ctR.2) ∧
          sh.rules.length = g.2.2.length ∧
          sh.rules.length = (e.rules.map (·.rhs)).length ∧
          letFree g.1.type = true ∧
          g.1.type.hasFvar = false ∧
          g.1.type.allLevelParamsDefined g.1.levelParams = true ∧
          ∃ l : Bool,
            (ZetaAtFuel.ZetaBindersFuel l (leanFuel g.1.type)
                ({ sh with lets := l }.typePos g.1.type) .plain g.1.type e.type ∧
              ∀ (k : Nat) (r : Nat × Nat) (gr dr : Expr .anon),
                sh.rules[k]? = some r → g.2.2[k]? = some gr → (e.rules.map (·.rhs))[k]? = some dr →
                ∃ nIh, sh.slots[r.1]? = some (some nIh) ∧
                  letFree gr = true ∧ gr.hasFvar = false ∧
                  gr.allLevelParamsDefined g.1.levelParams = true ∧
                  ZetaAtFuel.ZetaBindersFuel l (leanFuel gr)
                    (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr dr ∧
                  let ct := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel g.1.type)
                    ({ sh with lets := l }.typePos g.1.type) .plain g.1.type
                  let cr := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel gr)
                    (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr
                  let rP := sh.nP + sh.slots.length
                  cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) ∨
            (∃ (outTy : Expr .anon) (outRhss : List (Expr .anon)) (ct : List (List Nat)),
              sh.rules.length = outRhss.length ∧
              WrapAtFuel.WrapBindersFuel env_ctors.find? l (leanFuel g.1.type)
                ({ sh with lets := l }.typePos g.1.type) .plain g.1.type e.type outTy ct ∧
              (∀ (k : Nat) (r : Nat × Nat) (gr dr outR : Expr .anon),
                sh.rules[k]? = some r → g.2.2[k]? = some gr → (e.rules.map (·.rhs))[k]? = some dr →
                outRhss[k]? = some outR →
                ∃ (nIh : Nat) (cr : List (List Nat)),
                  sh.slots[r.1]? = some (some nIh) ∧
                  letFree gr = true ∧ gr.hasFvar = false ∧
                  gr.allLevelParamsDefined g.1.levelParams = true ∧
                  WrapAtFuel.WrapBindersFuel env_ctors.find? l (leanFuel gr)
                    (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr dr outR cr ∧
                  let rP := sh.nP + sh.slots.length
                  cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) ∧
              (g.2.1.member = none → leadingPis g.1.type = p.toBlockShape.majorIdxAt j + 1) ∧
              (g.2.1.member = none → sh.nP + sh.slots.length ≤ p.toBlockShape.majorIdxAt j))))

/-- **Closed stage-hook constructor**: discharges `OrdinaryFamilyStageHooks.{u}` from an
authenticated ordinary gate (`OrdinaryGateTrace`, `OrdinaryFamRecRecord`, `RunStore`,
`HashedRecordsStored`, `Bounded`, `FamCallsModeled`, `hobs`, `hcovSafe`, `t.check`, `t.wf`,
`InLogic`, `hmembersA`, `hauxTargetAgree`) and `OrdinaryStageResidualClosed` — using
`canonRecAnnPin`, `usedRecLogic_of_ordinaryGateTrace`, `ordinaryNewLoads1_discharge_closed`,
`ordinaryNewLoads2_discharge_closed`, `stage3_aux_and_projUnique`,
`ordinaryStage3_uniformOccs_closed`, `ordinaryStage3_classKeyCanon_closed`,
`ordinaryStage3_ctorsPosOk_sorts_closed`, `recs_primary_target_order`, `minors_count_of_classesCtors`,
`es_length_eq_out_length`, `scopedMajor_member_levels_delta`,
`scopedMajor_aux_pins_length_of_auxMajorRead`, and `ordinaryStage4_hnoK_closed`. -/
theorem ordinaryFamilyStageHooks_of_closedResidual
    {calls : List (Call F)} {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {rb : _root_.Address} {crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} {lim : Option Nat}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hbound : Bounded calls)
    (hobs : ∀ fname args h, (⟨fname, args, h⟩ : Call F) ∈ calls →
      ∃ r h' cs, (∀ c' ∈ cs, c' ∈ calls) ∧ ObsFn W fname args h r h' cs)
    (hfamMod : FamCallsModeled calls)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hlogA : InLogic c)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hcovSafe : ∀ x, Claim.CoveredAt t lim x → ¬ OutsideLogicAt E₀ x)
    (hauxTargetAgree : ∀ (b₀ bRec : ByteAddr) (ptrBlk : SV)
        (m0 : Member) (dataRest : List Member) (es : List Eliminator)
        (j : Nat) (r : Ixon.Recursor) (ip ipM : Ixon.InductiveProj)
        (entries : List SV) (last : Heap F) (flat : SV) (delta : Nat) (item : SV)
        (tyP : Expr .anon) (aM : _root_.Address) (cM : Ixon.Constant),
      ixAddr b₀ = A → ixAddr bRec = rb →
      Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es →
      (m0 :: dataRest).length ≤ j →
      rs[j]? = some (.recr r) →
      Generated calls b₀ ptrBlk flat (.field (delta : F)) entries last →
      entries[j]? = some item →
      Declared.Target calls last item r ip →
      (exprReader t (fun x => E₀.blobs.get? x) crb id (blockSelf t rb rs)).read r.typ = .ok tyP →
      majorKey r tyP = some (keyOf t aM) →
      recordOf E₀ aM = some cM → cM.info = .iPrj ipM →
      ip = ipM)
    (hres : OrdinaryStageResidualClosed.{u} calls t envT E₀ A c rb crb rs lim) :
    OrdinaryFamilyStageHooks.{u} calls t envT E₀ A c rb crb lim where
  recReads := fun b₀ bRec ptrBlk m0 dataRest es hb₀ hbRec hread =>
    declaredBlock_reads_rec htrace hrecA hFamRec hS hcov hbound ht htwf hlogA hmembersA
      (usedRecLogic_of_ordinaryGateTrace htrace hS hcovSafe)
      (fun j r ip ipM entries last flat delta item tyP aM cM =>
        hauxTargetAgree b₀ bRec ptrBlk m0 dataRest es j r ip ipM entries last flat delta item tyP aM cM hb₀ hbRec hread)
      hb₀ hbRec hread
  atEnv := fun env b₀ bRec ptrBlk m0 dataRest es delta hb₀ hbRec hsubEnv huni hused hfreshA hfreshRb hread helim hdelta he0 => by
    obtain ⟨hends, hret, hmemLt, hctorLt, hrecLt, hctorsScoped⟩ :=
      readsBlock_syntactic_facts htrace hrecA hFamRec hS hbound ht hb₀ hbRec hread
    obtain ⟨hAnnC, hInfC, hInfSC, hSrtC, hAnnR⟩ := ordOraclePins_closed E₀ A rb rs m0 dataRest es
    have hstage1 := ordinaryStage1_discharge (delta := delta) htrace hrecA hS hbound ht hfreshA hb₀ hread
    obtain ⟨hcoreFacts, hnoProjAllowed, hst3Res, hst4Res⟩ :=
      hres.atEnv env b₀ bRec ptrBlk m0 dataRest es delta hb₀ hbRec hsubEnv huni hused
        hfreshA hfreshRb hread helim hdelta he0
    have hgood : Core.CoreGood (ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩) calls :=
      Core.CoreGood.unrestricted ⟨hres.noViewCollision, hbound⟩
    -- Helper: extract `p₀.members = (m0 :: dataRest).map Member.shape`, `p₀.lps`, `p₀.recs.length = es.length`
    have hmembersA' : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
        recordOf E₀ (memberAddr (ixAddr b₀) i m) = some (memberProjection (ixAddr b₀) i m) ∧
        ∀ ind j, m = .indc ind → j < ind.ctors.size →
          recordOf E₀ (ctorAddr (ixAddr b₀) i j) = some (constructorProjection (ixAddr b₀) i j) := by
      simpa only [hb₀] using hmembersA
    have hblockNd := declaredBlock_names_nodup htwf hread (hb₀ ▸ hrecA) (hbRec ▸ hFamRec)
      hmemLt hctorLt hrecLt hmembersA'
    obtain ⟨_, hfirst0, hmemFields, hctorFields⟩ := readsBlock_member_ctor_fields hread
    obtain ⟨hmlvl0, hnP0⟩ := hfirst0 m0 rfl
    obtain ⟨_, e0, he0Head⟩ := readsBlock_recs_nonempty hread
    have hes0 : es[0]? = some e0 := by
      cases es with | nil => cases he0Head | cons _ _ => simpa using he0Head
    have hmemNd : ((m0 :: dataRest).map Member.key).Nodup := by
      unfold Declared.block at hblockNd
      rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
      simpa [List.map_map, Function.comp_def, Member.cv, ConstantInfo.name, ConstantInfo.toConstantVal]
        using hblockNd.1.1
    have hpartsShape : ∀ p₀ : BlockParts .anon,
        blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
        p₀.members = (m0 :: dataRest).map Member.shape ∧
        p₀.lps = List.range m0.raw.lvls ∧
        p₀.recs.length = es.length := by
      intro p₀ hparts
      have hshapeOk := blockShape?_inv (blockParts?_inv hparts)
      obtain ⟨_, _, _, hresM0, hresR0, _, _, _, cvTsS, csS, rsS, nIdxsS, hsplitS,
        hcvTsLenS, _, _, _, _, hp0MemEq, hp0RecsEq⟩ := hshapeOk
      have hsplitEq := Option.some.inj (hsplitS.symm.trans (Declared.split (m0 :: dataRest) es))
      have hcvTsEq : cvTsS = (m0 :: dataRest).map Member.cv := (Prod.mk.inj hsplitEq).1
      have hrsSEq : rsS = es.map Eliminator.split := (Prod.mk.inj (Prod.mk.inj hsplitEq).2).2
      have hresM : ∀ m ∈ (m0 :: dataRest), reservedBasisNames.contains m.key = false := by
        intro m hm
        have hcvMem : m.cv ∈ cvTsS := by rw [hcvTsEq]; exact List.mem_map_of_mem hm
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hcvMem
        have hidxP : idx < p₀.members.length := by
          have : p₀.members.length = cvTsS.length := by unfold BlockShape.k at hcvTsLenS; exact hcvTsLenS.symm
          omega
        have hmsAt : (p₀.members[idx]'hidxP).cvT = m.cv := by
          have hlenZ : ((cvTsS.zip nIdxsS).zip
              (blockGroups p₀.memberNames p₀.lps p₀.nP p₀.k (csS.map fun c => (c.1, c.2.2)))).length =
              p₀.members.length := by
            simpa [List.length_map] using (congrArg List.length hp0MemEq).symm
          have hgetM := congrArg (fun l => l[idx]?) hp0MemEq
          have hidxZ : idx < ((cvTsS.zip nIdxsS).zip
              (blockGroups p₀.memberNames p₀.lps p₀.nP p₀.k (csS.map fun c => (c.1, c.2.2)))).length :=
            hlenZ ▸ hidxP
          rw [List.getElem?_eq_getElem hidxP, List.getElem?_map, List.getElem?_eq_getElem hidxZ] at hgetM
          simp only [Option.map_some, Option.some.injEq, List.getElem_zip] at hgetM
          exact (congrArg MemberShape.cvT hgetM).trans hget
        have h1 := (hresM0 (p₀.members[idx]'hidxP) (List.getElem_mem hidxP)).2
        rw [hmsAt] at h1; exact h1
      have hresC : ∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors, reservedBasisNames.contains ct.key = false := by
        intro m hm ct hct
        have hsh := blockParts?_inv hparts
        unfold blockShape? at hsh
        rw [Declared.split (m0 :: dataRest) es] at hsh
        cases hm0c : (m0 :: dataRest).map Member.cv with
        | nil => simp at hm0c
        | cons cvT0 cvTs' =>
          rw [hm0c] at hsh
          cases hes' : es.map Eliminator.split with
          | nil => rw [hes'] at hsh; cases hsh
          | cons r0 rs' =>
            rw [hes'] at hsh; dsimp only at hsh
            cases hmc : blockMemberCounts? m0.raw.params (cvT0 :: cvTs').length
                (Declared.ctors (m0 :: dataRest)).length ((cvT0 :: cvTs').map (·.name))
                (r0 :: rs') 0 (cvT0 :: cvTs') with
            | none => rw [hmc] at hsh; cases hsh
            | some nIdxs =>
              rw [hmc] at hsh; dsimp only at hsh
              split at hsh
              · next hif =>
                simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hif
                exact (hif.2 ct.split (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨m, hm, hct⟩))).2
              · cases hsh
      have hresR : ∀ e ∈ es, reservedBasisNames.contains e.key = false := by
        intro e he
        have hrIn : e.split ∈ rsS := by rw [hrsSEq]; exact List.mem_map_of_mem he
        have hrcIn : (⟨e.split.1, e.split.2.2.1, e.split.2.1,
            recTargetOf p₀.memberNames e.split.2.1 e.split.1.type,
            e.split.2.2.2.map RecRule.rhs⟩ : RecShape .anon) ∈ p₀.recs := by
          rw [hp0RecsEq]; exact List.mem_map_of_mem hrIn
        exact hresR0 _ hrcIn
      obtain ⟨p₀_ord, hparts_ord, hpMembers_ord, _, hpLps_ord, _⟩ :=
        Declared.blockParts_of_ordinary (m0 := m0) (e0 := e0)
          (nP := m0.raw.params) (nl := m0.raw.lvls) (delta := delta)
          rfl hes0 rfl hdelta (he0 e0 hes0) hends
          (fun m hm => (hmemFields m hm).1.trans hmlvl0.symm)
          (fun m hm ct hct => by
            obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hct
            obtain ⟨_, hp, hl⟩ := hctorFields m hm k ct hk
            exact ⟨hp.trans hnP0.symm, hl.trans hmlvl0.symm⟩)
          hresM hresC hresR hmemNd hret
      have hp₀Eq : p₀ = p₀_ord := Option.some.inj (hparts.symm.trans hparts_ord)
      exact ⟨hp₀Eq ▸ hpMembers_ord, hp₀Eq ▸ hpLps_ord,
        by rw [hp0RecsEq, hrsSEq, List.length_map, List.length_map]⟩
    refine ⟨canonCtorAnnPin E₀ A (m0 :: dataRest), bestSortInfPin (ordFormerSort m0),
      bestSortSrtPin (ordFormerSort m0), canonRecAnnPin E₀ rb rs es,
      hcoreFacts.env.store, hcoreFacts.env, hcoreFacts.loads, hgood,
      hends, hret, hmemLt, hctorLt, hrecLt,
      hAnnC, hInfC, hInfSC, hSrtC, hAnnR,
      fun m hm ct hct => (hctorsScoped m hm ct hct).1, hstage1, ?_, ?_, ?_, ?_, ?_⟩
    · -- `hnewLoads₁` via `ordinaryNewLoads1_discharge_closed`
      intro p₀ p₁ cvTas T_formers
      dsimp only
      intro hparts _hTf hInd hformerAligned hpMembers hpNP _ _
      exact ordinaryNewLoads1_discharge_closed htrace hrecA hFamRec hS hcov hbound
        hres.noViewCollision hobs hfamMod ht htwf hmembersA hb₀ hbRec hfreshA hread
        hcoreFacts.loads hnoProjAllowed hparts hInd hpMembers hpNP hformerAligned
    · -- `hstage2` via `ordinaryStage2_discharge`
      intro p₀ p₁ cvTas T_formers
      dsimp only
      intro hparts _hTf hInd hformerAligned hpMembers hpNP hpLps hpLarge hcvLen _ _
      exact ordinaryStage2_discharge htrace hrecA hFamRec hS hbound ht htwf hmembersA
        hb₀ hbRec hfreshA hread helim hdelta he0 hparts hInd hformerAligned
        hpMembers hpNP hpLps hpLarge hcvLen
    · -- `hnewLoads₂` via `ordinaryNewLoads2_discharge_closed`
      intro p₀ p₁ cvTas ctorsAs sortsss T_formers
      dsimp only
      intro hparts _hTf hInd hCtors hctorAligned _hef₁ hlf₁
      exact ordinaryNewLoads2_discharge_closed htrace hrecA hFamRec hS hcov hbound
        hres.noViewCollision hobs hfamMod ht htwf hmembersA hb₀ hbRec hread hnoProjAllowed
        hparts (hpartsShape p₀ hparts).1 hInd hCtors hlf₁ hctorAligned
    · -- `hstage3` via `stage3_aux_and_projUnique` + `ordinaryStage3_facts` + `ordinaryStage3_ctorGuards_extract`
      -- + `ordinaryStage3_uniformOccs_closed` + `ordinaryStage3_classKeyCanon_closed` + `ordinaryStage3_ctorsPosOk_sorts_closed`
      intro p₀ p₁ cvTas ctorsAs sortsss T_formers
      dsimp only
      intro hparts hTf hInd hCtors hef₁ hlf₁
      obtain ⟨hctorAligned, rc0, motiveKeys, nMin, pvs, bodyRec,
        hrecsHead, hrPSub, hopRec, hmotSlots, hminSlots, hrecConcl, hkLe, hmkPrimary,
        hmkAux, hwhnfOcc, hctxAll⟩ :=
        hst3Res p₀ p₁ cvTas ctorsAs sortsss T_formers hparts hTf hInd hCtors hef₁ hlf₁
      obtain ⟨hpMembers, hpLps, _⟩ := hpartsShape p₀ hparts
      obtain ⟨_, hmem1Eq, _, _, _⟩ := front_blockIndsRunJ_formers hInd
      obtain ⟨_, hprojU⟩ := stage3_aux_and_projUnique htrace hS hread
      obtain ⟨memberAddrs, membersV, rcClean, blockA, paramsA, blockLevelA, entriesA,
        hStart, hAux, hAux', hauxTr, hmembers, hperCtx⟩ :=
        ordinaryStage3_ctorGuards_extract htrace hrecA hFamRec hS hbound hres.noViewCollision ht htwf hlogA hmembersA
          hb₀ hbRec hfreshA hread helim hdelta he0 hparts hInd hCtors hctorAligned
      have hmemNamesLen : p₁.memberNames.length = (m0 :: dataRest).length := by
        simp [BlockShape.memberNames, hmem1Eq, hpMembers]
      refine ⟨rcClean, blockA, paramsA, blockLevelA, entriesA, membersV,
        .field (m0.raw.lvls : F), .field (m0.raw.params : F), hAux, hAux',
        rc0, motiveKeys, nMin, pvs, bodyRec,
        hauxTr, hrecsHead, hrPSub, hopRec, hmotSlots, hminSlots, hrecConcl, hkLe, hmkPrimary,
        hmkAux, hwhnfOcc,
        fun a cm m hm hrec htv hinfo => hprojU a cm m (Nat.lt_trans hm (hmemNamesLen ▸ hmemLt)) hrec htv hinfo,
        ?_⟩
      intro ctx holes hctx
      obtain ⟨_, hctorsFacts, hparamsOcc, hholesOcc⟩ :=
        ordinaryStage3_facts htrace hrecA hFamRec hS hbound ht hb₀ hbRec hfreshA hread
          hparts hInd hCtors hctx
      obtain ⟨hdomainsFree, hdepBnd, hlvlsBnd, hposAug, hwhnfRel, hparamsBnd, hkeysBnd,
        hckMaj, hposSem, hwhLvl, hfieldSorts, hcont⟩ := hctxAll ctx holes hctx
      obtain ⟨hckB, hckAnn⟩ := ordinaryStage3_classKeyCanon_closed
        (env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env) hparamsBnd hkeysBnd
      obtain ⟨hcover, hper⟩ := hperCtx ctx holes hctx
      have hmemLps : ∀ ms ∈ p₀.members, ms.cvT.levelParams = p₀.lps ∧
          ∀ ct ∈ ms.ctors, ct.1.levelParams = p₀.lps := by
        intro ms hms
        rw [hpMembers] at hms
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hms
        rw [hpLps]
        refine ⟨?_, ?_⟩
        · change List.range m.raw.lvls = List.range m0.raw.lvls
          rw [(hmemFields m hm).1.trans hmlvl0.symm]
        · intro ct hct
          simp only [Member.shape, List.mem_map] at hct
          obtain ⟨fr, hfr, rfl⟩ := hct
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hfr
          change List.range fr.raw.lvls = List.range m0.raw.lvls
          rw [(hctorFields m hm k fr hk).2.2.trans hmlvl0.symm]
      refine ⟨hposAug, hwhnfRel, hckB, hckAnn, hckMaj, ?_, ?_, ?_, hcont, hparamsOcc, hholesOcc⟩
      · -- `UniformOccsTrace` + `piDomsOcc = false` + `stripPis` + `crest.nestOcc = false`
        intro cs hcs ct hct
        obtain ⟨ctyV, nilV, _, _, _, _, h₁, hUnif, hUnif', _, _, _,
          extStart, ext₁, _, htmExact, hlead, hnilRep, _, _, hUnifTr,
          hlpsRange, hlpsM0, hlpsLen, hctxNpEq, hnlLt, hnPLt, _, _, _⟩ := hper cs hcs ct hct
        obtain ⟨bs, body, hstrip⟩ := (hctorsFacts cs hcs ct hct).2
        have hfv : ct.1.type.hasFvar = false := by
          obtain ⟨idx, hidxCs, rfl⟩ := List.mem_iff_getElem.mp hcs
          obtain ⟨j, hjCt, rfl⟩ := List.mem_iff_getElem.mp hct
          have hidxZ : idx < ((p₀.complete p₁).members.zip cvTas).length := by rw [← hCtors.1]; exact hidxCs
          obtain ⟨cs', _, hcs', _, hdeclC⟩ := hCtors.2.2 idx _ (List.getElem?_eq_getElem hidxZ)
          have hcsEq : cs' = ctorsAs[idx]'hidxCs :=
            Option.some.inj (hcs'.symm.trans (List.getElem?_eq_getElem hidxCs))
          have hjM : j < (((p₀.complete p₁).members.zip cvTas)[idx]'hidxZ).1.ctors.length := by
            rw [← hdeclC.1, hcsEq]; exact hjCt
          obtain ⟨_, _, _, hrun⟩ := hdeclC.2.2 j _ _ (List.getElem?_eq_getElem hjM)
            (by rw [hcsEq]; exact List.getElem?_eq_getElem hjCt)
          obtain ⟨-, -, -, -, -, hnfv0, _, -, -, hann0, -, -, -, -, hcvEq⟩ := hrun.1.inv
          rw [hcvEq]
          exact hasFvar_false_of_annot_zero_cl hann0 hnfv0
        exact ⟨ctyV, nilV, hUnif, hUnif', hUnifTr,
          piDomsOcc_false_of_domains_memberFree hstrip hfv (hdomainsFree cs hcs ct hct bs body hstrip),
          ⟨bs, body, hstrip⟩,
          uniformOccs_nestRootCanon_occ_false hlpsRange hlpsLen hnlLt hnPLt
            hcover hmembers hlvlsBnd extStart ext₁ htmExact hlead (hdepBnd h₁ ctyV) hnilRep
            (by simpa only [hlpsM0, hctxNpEq] using hUnifTr)⟩
      · -- `PosFieldsTrace` + `blocks` + `RCRep` from `ordinaryStage3_ctorGuards_extract`
        intro cs hcs ct hct
        obtain ⟨_, _, _, blocks, ptypes, bodyV, _, _, _, hPos, hPos', _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrcPos, hblocksRep, hposFields⟩ :=
          hper cs hcs ct hct
        obtain ⟨crest, ty, u, d_circ, Γ, ty_raw, bs, body,
          hnoLet, hcrest, hinf, hsrt, htyRep, hgh, htm, hrel, hst, hfn, hfp⟩ :=
          hposSem cs hcs ct hct rcClean blocks ptypes bodyV hPos hPos' hposFields hblocksRep hrcPos
        exact ⟨(hctorsFacts cs hcs ct hct).1, blocks, crest, ty, u, ptypes, bodyV, hPos, hPos',
          d_circ, Γ, ty_raw, bs, body, hposFields, hblocksRep, hnoLet, hcrest, hinf, hsrt,
          hrcPos, htyRep, hgh, htm, hrel, hst, hfn, hfp⟩
      · -- `CtorsPosOk` `allLevelParamsDefined` + `openPisAtFvars` + per-field sort typing
        intro rootFuel outss hlenOut hctorsPos
        exact ordinaryStage3_ctorsPosOk_sorts_closed hInd hCtors hctx hmemLps hwhLvl hctorsPos
          (hfieldSorts rootFuel outss hlenOut hctorsPos)
    · -- `hstage4` via `ordinaryStage4_discharge` + Stage 4 closures!
      intro p₀ p₁ cvTas ctorsAs sortsss ctx holes rd Ms rootFuel seedFuel outss pos st T_formers
      dsimp only
      intro hparts hTf hInd hformerAligned hCtors hctx hcls hpos hseeds hef₂ hlf₂
      obtain ⟨cvGs, tyAs, ctors, pre, Ms0, out,
        htyAsLen, ⟨hkLeR, hloR, hhiR⟩, hslotRes, hnfs,
        hMs0, hct0, hndM0, hcovM0, hgenFT, hmajorRaw, hstoredRaw⟩ :=
        hst4Res p₀ p₁ cvTas ctorsAs sortsss ctx holes rd Ms rootFuel seedFuel outss pos st T_formers
          hparts hTf hInd hformerAligned hCtors hctx hcls hpos hseeds hef₂ hlf₂
      obtain ⟨hpMembers, _, hrecsLen0⟩ := hpartsShape p₀ hparts
      obtain ⟨_, ⟨_, _, hp1Eq⟩, _, _⟩ := blockIndsRunJ_freshAt hInd
      have hrecsLen : (p₀.complete p₁).toBlockShape.recs.length = es.length := by
        simp only [BlockParts.complete_toBlockShape, hp1Eq, BlockShape.withSorts_recs]; exact hrecsLen0
      have hown := recs_primary_target_order (p₀.complete p₁).toBlockShape hkLeR hloR hhiR
      -- Unconditional `formerTysC` via `ordinaryStage4_classFormerTys_uncond`
      obtain ⟨formerTysC, hft0, _⟩ :=
        ordinaryStage4_classFormerTys_uncond hCtors hcls hMs0
      obtain ⟨hpre0, hrtys0, hrrules0⟩ := hgenFT formerTysC hft0
      let env₁S := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      let env_ctorsS := consBlockCtors (p₀.complete p₁).nP ctorsAs env₁S
      let TS := composeStageOracles env env₁S env_ctorsS T_formers
        (ordCtorsOracle E₀ A m0 dataRest) mkPosOracle (mkRecsOracle (canonRecAnnPin E₀ rb rs es))
      have hgen : ∀ Ms' : List (TargetMajor .anon),
          classesNfs (oracleOps TS) env_ctorsS (p₀.complete p₁).toBlockShape (cvTas.map (·.type))
            st.ctorNfs.toList Ms = .ok Ms' →
          classesCtors (oracleOps TS) env_ctorsS (p₀.complete p₁).toBlockShape (cvTas.map (·.type))
            rd Ms' 0 Ms' = .ok ctors ∧
          (rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum ∧
          Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv env_ctorsS) cvTas) = .ok formerTysC ∧
          (⟨(p₀.complete p₁).toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
            structElimLevel (p₀.complete p₁).toBlockShape.elim (p₀.complete p₁).toBlockShape.large, []⟩ : ClassGen .anon).prefixBinders =
            some pre ∧
          classRecTysOk (oracleOps TS) (mkFEnv env_ctorsS)
            ⟨(p₀.complete p₁).toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
              structElimLevel (p₀.complete p₁).toBlockShape.elim (p₀.complete p₁).toBlockShape.large, pre⟩
            (p₀.complete p₁).toBlockShape.k (p₀.complete p₁).toBlockShape.recs
            (((p₀.complete p₁).toBlockShape.recs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA })
            rd.recCls = .ok cvGs ∧
          classRecsRulesOk (oracleOps TS) .plain (mkFEnv env_ctorsS)
            (classFeR (p₀.complete p₁).toBlockShape Ms' cvGs rd.recCls (mkFEnv env_ctorsS))
            ⟨(p₀.complete p₁).toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
              structElimLevel (p₀.complete p₁).toBlockShape.elim (p₀.complete p₁).toBlockShape.large, pre⟩
            (classRecOf rd.recCls cvGs)
            (Level.zeronessOf (structElimLevel (p₀.complete p₁).toBlockShape.elim (p₀.complete p₁).toBlockShape.large))
            cvGs rd.recCls = .ok out := by
        intro Ms' hMs'
        have hMsEq : Ms' = Ms0 := Except.ok.inj (hMs'.symm.trans hMs0)
        subst hMsEq
        exact ⟨hct0, minors_count_of_classesCtors hct0 hndM0 hcovM0, hft0, hpre0, hrtys0, hrrules0⟩
      have hesOutLen : es.length = out.length :=
        es_length_eq_out_length hrecsLen hrtys0 hrrules0
      -- Construct `out'` via `ordinaryStage4_storedRecs_closed` (covering BOTH `zeta` and `wrap_rel` `form = 2`)
      obtain ⟨out', hout'Len, hstoredSlots⟩ :=
        ordinaryStage4_storedRecs_closed hct0 rfl hrrules0 hesOutLen hstoredRaw
      have hmajorSlots :
          let cS : ScopedCtx := ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩
          let p := p₀.complete p₁
          let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 cS.env
          let env_ctors := consBlockCtors p.nP ctorsAs env₁
          let cS₂ := liftScopedCtx (liftScopedCtx cS env₁) env_ctors
          ∀ (j : Nat) (entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
            out[j]? = some entry ∨ out'[j]? = some entry →
            ∃ (ty expected aux args levels : SV) (hm hm' : Heap F)
              (np_n nmot_n nmin_n ni_n : Nat),
              np_n + nmot_n + nmin_n + ni_n < 549755813888 ∧
              p.toBlockShape.rulePrefixAt j = np_n + nmot_n + nmin_n ∧
              p.toBlockShape.majorIdxAt j = np_n + nmot_n + nmin_n + ni_n ∧
              cS₂.tmk 0 Core.FireAux.Γ₀ 0 hm (Core.posOf entry.1.levelParams entry.1.type) ty ∧
              ScopedMajorFacts calls ty (.field (np_n : F)) (.field (nmot_n : F)) (.field (nmin_n : F))
                (.field (ni_n : F)) expected aux args levels hm hm' ∧
              (∀ m, entry.2.1.member = some m →
                aux = .field 0 ∧ entry.2.1.nPc = np_n ∧
                Decl.TmExact cS₂.κ 0 Core.FireAux.Γ₀ hm 0 (Core.posOf entry.1.levelParams entry.1.type) ty ∧
                ∃ expLvls, RepKLevelList hm expLvls levels ∧
                  ∀ ct ∈ entry.2.1.ctors, ct.1.levelParams.map Level.param =
                    expLvls.map (Level.subst (List.range entry.1.levelParams.length)
                      (entry.1.levelParams.map Level.param))) ∧
              (entry.2.1.member = none →
                entry.1.type.constsResolve env_ctors = true ∧
                entry.1.type.allLevelParamsDefined entry.1.levelParams = true ∧
                ∀ lvls pins,
                  Ix.Kernel.Tier.nestedPins entry.1.type (p.toBlockShape.majorIdxAt j)
                    (p.toBlockShape.rulePrefixAt j) pins.length = some (lvls, pins) →
                  pins.length = entry.2.1.nPc) := by
        intro cS p env₁ env_ctors cS₂ j entry hent
        have hent' : out[j]? = some entry ∨
            (∃ (e : Eliminator) (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon))
               (sh : LeanRecShape) (l : Bool),
              es[j]? = some e ∧ out[j]? = some g ∧
              storedRecShape p.toBlockShape rd j g.2.1 = some sh ∧
              entry.2.1 = g.2.1 ∧ entry.1 = { g.1 with type := entry.1.type } ∧
              leanRecEq env_ctors.find? g.1.levelParams { sh with lets := l } g.1.type g.2.2 e.type
                (e.rules.map (·.rhs)) = .ok (entry.1.type, entry.2.2)) := by
          rcases hent with h1 | h2
          · exact Or.inl h1
          · right
            have hjLt : j < out.length := by
              have := (List.getElem?_eq_some_iff.mp h2).1; omega
            have heAt : es[j]? = some (es[j]'(hesOutLen ▸ hjLt)) :=
              List.getElem?_eq_getElem (hesOutLen ▸ hjLt)
            have hgAt : out[j]? = some (out[j]'hjLt) := List.getElem?_eq_getElem hjLt
            obtain ⟨_, _, _, _, hmajEq, hcvEq, sh, l, hsh, hleq, _⟩ :=
              hstoredSlots j _ _ entry heAt hgAt h2
            exact ⟨_, _, sh, l, heAt, hgAt, hsh, hmajEq, hcvEq, hleq⟩
        obtain ⟨ty, expected, aux, args, levels, hm, hm', np_n, nmot_n, nmin_n, ni_n,
          hbnd, hrp, hmi, htmk, hscM, hmemM, hauxM⟩ := hmajorRaw j entry hent'
        refine ⟨ty, expected, aux, args, levels, hm, hm', np_n, nmot_n, nmin_n, ni_n,
          hbnd, hrp, hmi, htmk, hscM, ?_, ?_⟩
        · intro m hmEq
          obtain ⟨haux0, hnpc, htmE, hlpsE, hctLps, hrepLvls⟩ := hmemM m hmEq
          refine ⟨haux0, hnpc, htmE, (List.range m0.raw.lvls).map (fun i => Level.param (delta + i)),
            hrepLvls, fun ct hct => ?_⟩
          rw [hctLps ct hct, hlpsE]
          exact scopedMajor_member_levels_delta hdelta
        · intro hnone
          obtain ⟨hresE, hdefE, res, hauxRead⟩ := hauxM hnone
          exact ⟨hresE, hdefE, fun lvls pins hnp =>
            scopedMajor_aux_pins_length_of_auxMajorRead hauxRead hnp⟩
      -- Unconditional `hnoK` via `ordinaryStage4_hnoK_uncond` (zero remaining side conditions!)
      have hrouteA : Route.blockRoute E₀ A = some true :=
        blockRoute_true_of_famCallsModeled_gate htrace.callMem htrace.ownerRef htrace.ownerEq
          hres.noViewCollision hbound hcov hobs hfamMod
      have hnoK : ∀ (j : Nat) (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
          out[j]? = some g → g.2.1.member.isSome = true →
          ∀ ct ∈ g.2.1.ctors,
            recRuleKOf (consBlockCtors (p₀.complete p₁).nP ctorsAs
              (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env)).find? ct.1.name = false :=
        fun j g hg hsome =>
          ordinaryStage4_hnoK_uncond htrace hrecA hS hbound hrouteA hmembersA
            hb₀ hread hblockNd hpMembers hInd hCtors hcls hMs0 rfl hrrules0 hg hsome
      exact ordinaryStage4_discharge (annPinR := canonRecAnnPin E₀ rb rs es)
        htrace hrecA hFamRec hS hbound ht htwf hmembersA
        hb₀ hbRec hfreshRb hread helim hdelta he0 hparts hInd hformerAligned hCtors
        htyAsLen hown hslotRes hnfs hgen hmajorSlots hesOutLen hout'Len hnoK
        hstoredSlots

/-- **Closed end-to-end bridge**: composes `ordinaryFamilyStageHooks_of_closedResidual` with
`uniformFamilyEndToEndBridge_of_ordinaryGate`. -/
theorem uniformFamilyEndToEndBridge_of_closedResidual
    {calls : List (Call F)} {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {rb : _root_.Address} {crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} {lim : Option Nat}
    (hgate : OrdinaryGateAt calls t E₀ A rb)
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hbound : Bounded calls)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hlogA : InLogic c)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hcovSafe : ∀ x, Claim.CoveredAt t lim x → ¬ OutsideLogicAt E₀ x)
    (hbasis : ∀ bk ∈ reservedBasisNames, (envT.find? bk).isSome = true)
    (hcheckedOrig : ∀ rc blk h owner,
      (⟨"KernelModeled::check_modeled_block", [rc, blk], h⟩ : Call F) ∈ calls →
      AddressRef h owner blk → CheckedOriginals calls owner blk)
    (hobs : ∀ fname args h, (⟨fname, args, h⟩ : Call F) ∈ calls →
      ∃ r h' cs, (∀ c' ∈ cs, c' ∈ calls) ∧ ObsFn W fname args h r h' cs)
    (hfamMod : FamCallsModeled calls)
    (hauxTargetAgree : ∀ (b₀ bRec : ByteAddr) (ptrBlk : SV)
        (m0 : Member) (dataRest : List Member) (es : List Eliminator)
        (j : Nat) (r : Ixon.Recursor) (ip ipM : Ixon.InductiveProj)
        (entries : List SV) (last : Heap F) (flat : SV) (delta : Nat) (item : SV)
        (tyP : Expr .anon) (aM : _root_.Address) (cM : Ixon.Constant),
      ixAddr b₀ = A → ixAddr bRec = rb →
      Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es →
      (m0 :: dataRest).length ≤ j →
      rs[j]? = some (.recr r) →
      Generated calls b₀ ptrBlk flat (.field (delta : F)) entries last →
      entries[j]? = some item →
      Declared.Target calls last item r ip →
      (exprReader t (fun x => E₀.blobs.get? x) crb id (blockSelf t rb rs)).read r.typ = .ok tyP →
      majorKey r tyP = some (keyOf t aM) →
      recordOf E₀ aM = some cM → cM.info = .iPrj ipM →
      ip = ipM)
    (hres : OrdinaryStageResidualClosed.{u} calls t envT E₀ A c rb crb rs lim) :
    UniformFamilyEndToEndBridge.{u} calls t envT E₀ A c rb crb :=
  uniformFamilyEndToEndBridge_of_ordinaryGate hgate hrecA hFamRec hS hbound ht hlogA hmembersA
    hbasis hcheckedOrig hobs
    (ordinaryFamilyStageHooks_of_closedResidual htrace hrecA hFamRec hS hcov hbound hobs hfamMod
      ht htwf hlogA hmembersA hcovSafe hauxTargetAgree hres)

end IxVM_A.Ordinary

/-! ## Kernel Axiom Guards -/

#guard_kernel_axioms IxVM_A.Ordinary.usedRecLogic_of_ordinaryGateTrace [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryNewLoads1_discharge_closed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryNewLoads2_discharge_closed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage3_ctorGuards_extract [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage3_uniformOccs_closed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage3_classKeyCanon_closed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage3_ctorsPosOk_sorts_closed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordOraclePins_closed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockClassesAt_member_ctors_and_outside [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_classFormerTys_closed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_classFormerTys_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.nestedN_spine_mentions_false [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ctorAnswer_spine_mentions_false [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_hnoK_closed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oneMember_zeroField_false_general [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_hnoK_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.storedRecShape_of_classesCtors [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_storedRecs_closed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage12_noBlockProj_closed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage3_posOraclePinned_closed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage3_fieldsPosOk_closed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage3_contKey_closed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage3_recSlots_closed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_slotHeader_closed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_hnfs_closed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_prefixBinders_closed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_auxTargetAgree_closed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryFamilyStageHooks_of_closedResidual [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformFamilyEndToEndBridge_of_closedResidual [propext, Classical.choice, Quot.sound]
