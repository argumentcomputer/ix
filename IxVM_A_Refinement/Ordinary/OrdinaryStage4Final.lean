import IxVM_A_Refinement.Ordinary.Stage4Closure
import IxVM_A_Refinement.Ordinary.Stage34Glue
import IxVM_A_Refinement.Ordinary.RecsBuilderEq
import IxVM_A_Refinement.Ordinary.OriginalPrefix
import IxVM_A_Refinement.Ordinary.ElimDeclared
import IxVM_A_Refinement.Assembly.ProjSafe

/-! # Stage 4 Final Closures (`OrdinaryStage4Final`)

Discharge theorems for the Stage 4 ordinary-family recursor proof obligations:
- Ref-threaded `classStreamRecs_of_scopedRecSlots_ref` / `checkBlockRec_of_scopedRecSlots_ref`
  and `ScopedRecSlotGenFacts` extraction from `KernelModeled::check_generated_recs`.
- Auxiliary target agreement (`hauxTargetAgree`) on the shared `check_family` trace via
  `Stage4Closure.auxTargetAgree_of_position`.
- Recursor list length and primary target ordering (`hown`) via the `AuxNonBlock` growth invariant
  on `reconstruct_flat`, `OriginalPrefix`, `declaredBlock_names_nodup`, and
  `Stage4Closure.recs_primary_target_order`.
- Per-slot `ScopedHeaderFacts` (`hslotRes`), `check_rec_motive` conclusion-head pinning,
  recursor-type injectivity, and `Stage4Closure.scopedRecSlot_header_closure` with
  `canonRecAnnPin`.
- Recursor generation checks (`hnfs`, `classesNfs`, `classesCtors`, `prefixBinders`,
  `classRecTysOk`, `classRecsRulesOk`).
- Major-premise non-inertness (`tgtStoredRules_fire_ne_inert`), `ScopedMajorFacts` extraction,
  and stored-rule fuel witnesses (`ZetaBindersFuel` for `kexpr_struct_eq = 1` and
  `WrapBindersFuel` for `wrap_rel = 1`). -/

universe u

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 120000

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue evalBinOp)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Core (W KExpr KKey KLevel addrTy addrListEnum kexprListEnum ixAddr ScopedCtx)
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList)
open IxVM.Refinement.Core.Specs
open IxVM.Refinement.Typing
open IxVM.Refinement.Decl.Uniform
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model
open Ix.Kernel.Inductives.Gate (CtorRecord)
open IxVM_A.Ordinary.Declared (Member Eliminator FieldRow)

private theorem hasFvar_false_of_annot_zero_s4 {env : Env .anon} {e e' : Expr .anon}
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

/-! ## Section 1: Ref-Threaded `BridgeRecs` Wrappers & Enhanced Slot Extractor -/

/-- Ref-threaded variant of `BridgeRecs.classStreamRecs_of_scopedRecSlots` that passes the
slot's `Bytes.RepAddressRef addrTy h a ptr` and `∀ cl ∈ csCi, cl ∈ calls` from
`ScopedRecSlotFacts` directly into `hslotRep`. -/
theorem classStreamRecs_of_scopedRecSlots_ref {T : OracleTables} (hT : OracleSound T)
    {c : ScopedCtx} {calls : List (Call F)}
    {rc block recBlock originals flat own family count np bnl off : SV}
    {hStart hEnd : Heap F} {rcs : List (RecShape .anon)} {tyAs : List (Expr .anon)}
    (hlen : rcs.length = tyAs.length)
    (hstore : Ix.Kernel.Open.StoreInv c.env)
    (hthm : Ix.Kernel.ThmLevels c.env)
    (har : Ix.Kernel.StoreAr c.env)
    (hrc : Core.RCRep c.t c.lim hStart rc)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hslots : ∀ (j : Nat) (rcS : RecShape .anon) (tyA : Expr .anon),
      rcs[j]? = some rcS → tyAs[j]? = some tyA →
      ∃ (a : ByteAddr) (nl : Nat),
        nl < 4294967296 ∧
        rcS.cvR.levelParams.Perm (List.range nl) ∧
        c.env.find? rcS.cvR.name = none ∧
        reservedBasisNames.contains rcS.cvR.name = false ∧
        rcS.cvR.name.isProjFnShape = false ∧
        rcS.cvR.type.looseBVarsBounded 0 = true ∧
        rcS.cvR.type.hasFvar = false ∧
        rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
        T.ann c.env 0 rcS.cvR.type = some tyA ∧
        tyA.constsResolve c.env = true ∧
        (∀ s, rulesJ.infer c.env 0 tyA s → ∃ u, rulesJ.sort c.env 0 s u) ∧
        ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
            j a hStart hEnd ∧
          ∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
            Heap.Extends hStart h →
            Bytes.RepAddressRef addrTy h a ptr →
            (∀ cl ∈ csCi, cl ∈ calls) →
            ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
            loadValue m₁ x = .ok ci →
            ci = .construct "KernelTypes::KConstantInfo" "Rec"
              [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
            ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
              (.field (j : F)) ci m₁ m₂ →
            nl' = .field (nl : F) ∧
            ∃ Γ, Decl.TmExact c.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty) :
    classStreamRecs (oracleOps T) (mkFEnv c.env) rcs =
      .ok ((rcs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA }) := by
  refine classStreamRecs_oracle_ok hT hlen fun j rcS tyA hrcS htyA => ?_
  obtain ⟨a, nl, hnl, hperm, hfresh, hres, hnproj, hlb, hnfv, hlpsDef, hann, hresA, hsortAll,
    hslot, hslotRep⟩ := hslots j rcS tyA hrcS htyA
  obtain ⟨ptr, x, h, m₁, m₂, _, _, _, _, _, _, ci, nl', ty, ni, nmin, rules, owner,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    csCi, hExt₀, haddr, hsubCi, evCi, hld, hci, hhdr, _⟩ := hslot
  obtain ⟨rfl, Γ, hrep⟩ := hslotRep ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi
    hExt₀ haddr hsubCi evCi hld hci hhdr
  have hrcM₁ : Core.RCRep c.t c.lim m₁ rc := hrc.mono (hExt₀.trans evCi.heap_extends)
  have htyShape : ∀ nl'' ty'' ni'' nmin'' rules'' owner'',
      ci = .construct "KernelTypes::KConstantInfo" "Rec"
        [nl'', ty'', np, ni'', count, nmin'', rules'', .field 0, .field 0, owner'', .field (j : F)] →
      nl'' = .field (nl : F) ∧ ty'' = ty := by
    intro nl'' ty'' ni'' nmin'' rules'' owner'' heq
    have hf := (Aiur.Value.construct.inj (hci.symm.trans heq)).2.2
    simp only [List.cons.injEq] at hf
    exact ⟨hf.1.symm, hf.2.1.symm⟩
  have hnfvA : tyA.hasFvar = false :=
    hasFvar_false_of_annot_zero_s4 (hT.ann _ _ _ _ hann) hnfv
  obtain ⟨hdefA, stype, _, hinf, _⟩ :=
    scopedHeader_sort_rulesJ_perm hnl hperm hnfvA hstore hthm har hrcM₁ hef hlf hgood hhdr htyShape hrep
  have hlpsNd : LevelParam.nodup rcS.cvR.levelParams = true :=
    levelParam_nodup_of_nodup (hperm.nodup_iff.mpr List.nodup_range)
  exact ⟨hfresh, hres, hnproj, hlpsNd, hlb, hnfv, hlpsDef, hann, hdefA, hresA,
    ⟨stype, hinf⟩, hsortAll⟩

/-- Ref-threaded variant of `BridgeRecs.checkBlockRec_of_scopedRecSlots` whose per-slot
`hstreamSlots` receives `Bytes.RepAddressRef addrTy h slotAddr ptr` and `∀ cl ∈ csCi, cl ∈ calls`,
and whose major-firing obligation is stated directly in terms of `tgtStoredRules` firing (covering
both `kexpr_struct_eq` and `wrap_rel` families). -/
theorem checkBlockRec_of_scopedRecSlots_ref {T : OracleTables} (hT : OracleSound T)
    {c : ScopedCtx} {calls : List (Call F)} {t : RoleTable} {envIx : Ixon.Env}
    {a b : ByteAddr} {ptrBlk : SV}
    {rc block recBlock originals flat own family count np bnl off : SV}
    {hStart hEnd : Heap F}
    {p : BlockParts .anon} {nested : Bool}
    {params : List (Expr .anon)} {tbl : List (NestCtorNf .anon)}
    {rd : ClassRead .anon} {Ms Ms' : List (TargetMajor .anon)}
    {data : List Member} {es : List Eliminator} {nl delta : Nat}
    {cvTas cvGs : List (ConstantVal .anon)} {tyAs : List (Expr .anon)}
    {ctors : List (List (ClassCtor .anon))} {formerTysC : List (Expr .anon)}
    {pre : List (Expr .anon × BinderMeta)}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hread : Declared.ReadsBlock calls t envIx a b ptrBlk data es)
    (helim : DeclaredElimination data es)
    (hmembers : p.toBlockShape.members = data.map Member.shape)
    (hrecsLen : p.toBlockShape.recs.length = es.length)
    (htyAsLen : p.toBlockShape.recs.length = tyAs.length)
    (hlps : p.toBlockShape.lps = List.range nl)
    (hlarge : p.toBlockShape.large = (delta == 1))
    (helimParam : delta = 1 → p.toBlockShape.elim = nl)
    (hdelta : delta ≤ 1)
    (hrecParams : ∀ rcS ∈ p.toBlockShape.recs,
      rcS.cvR.levelParams = Ix.Kernel.Reader.recLps (delta == 1) (List.range nl))
    (hunres : ∀ rcS ∈ p.toBlockShape.recs, reservedRecName rcS.cvR.name = false)
    (hown : (p.toBlockShape.recs.filter (fun rcS => decide (rcS.tgt < p.toBlockShape.k))).map (·.tgt) =
      List.range p.toBlockShape.k)
    (hnd : (p.toBlockShape.recs.map (·.cvR.name)).Nodup)
    (hlargeRes : ∀ m u d, data[0]? = some m → EndsAt (m.raw.params + m.raw.indices) m.type u →
      (d == (1 : Nat)) = u.isNeverZero →
      p.toBlockShape.large = (d == 1) ∧ p.toBlockShape.resSort.isNeverZero = u.isNeverZero)
    (hstore : Ix.Kernel.Open.StoreInv c.env)
    (hthm : Ix.Kernel.ThmLevels c.env)
    (har : Ix.Kernel.StoreAr c.env)
    (hrc : Core.RCRep c.t c.lim hStart rc)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hstreamSlots : ∀ (j : Nat) (rcS : RecShape .anon) (tyA : Expr .anon),
      p.toBlockShape.recs[j]? = some rcS → tyAs[j]? = some tyA →
      ∃ (slotAddr : ByteAddr),
        rcS.cvR.levelParams.length < 4294967296 ∧
        c.env.find? rcS.cvR.name = none ∧
        reservedBasisNames.contains rcS.cvR.name = false ∧
        rcS.cvR.name.isProjFnShape = false ∧
        rcS.cvR.type.looseBVarsBounded 0 = true ∧
        rcS.cvR.type.hasFvar = false ∧
        rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
        T.ann c.env 0 rcS.cvR.type = some tyA ∧
        tyA.constsResolve c.env = true ∧
        (∀ s, rulesJ.infer c.env 0 tyA s → ∃ u, rulesJ.sort c.env 0 s u) ∧
        ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
            j slotAddr hStart hEnd ∧
          ∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
            Heap.Extends hStart h →
            Bytes.RepAddressRef addrTy h slotAddr ptr →
            (∀ cl ∈ csCi, cl ∈ calls) →
            ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
            loadValue m₁ x = .ok ci →
            ci = .construct "KernelTypes::KConstantInfo" "Rec"
              [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
            ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
              (.field (j : F)) ci m₁ m₂ →
            nl' = .field (rcS.cvR.levelParams.length : F) ∧
            ∃ Γ, Decl.TmExact c.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty)
    (hnfs : classesNfs (oracleOps T) c.env p.toBlockShape (cvTas.map (·.type)) tbl Ms = .ok Ms')
    (hctors : classesCtors (oracleOps T) c.env p.toBlockShape (cvTas.map (·.type)) rd Ms' 0 Ms' = .ok ctors)
    (hminors : (rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum)
    (hformers : Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv c.env) cvTas) = .ok formerTysC)
    (hpre : (⟨p.toBlockShape.nP, params, Ms', formerTysC, rd.slots, ctors,
      structElimLevel p.toBlockShape.elim p.toBlockShape.large, []⟩ : ClassGen .anon).prefixBinders =
      some pre)
    (hrecTys : classRecTysOk (oracleOps T) (mkFEnv c.env)
      ⟨p.toBlockShape.nP, params, Ms', formerTysC, rd.slots, ctors,
        structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
      p.toBlockShape.k p.toBlockShape.recs
      ((p.toBlockShape.recs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA })
      rd.recCls = .ok cvGs)
    (hrules : classRecsRulesOk (oracleOps T) .plain (mkFEnv c.env)
      (classFeR p.toBlockShape Ms' cvGs rd.recCls (mkFEnv c.env))
      ⟨p.toBlockShape.nP, params, Ms', formerTysC, rd.slots, ctors,
        structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
      (classRecOf rd.recCls cvGs)
      (Level.zeronessOf (structElimLevel p.toBlockShape.elim p.toBlockShape.large))
      cvGs rd.recCls = .ok out)
    (hfire : ∀ (j : Nat) (entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out[j]? = some entry →
      ∀ rl ∈ tgtStoredRules c.env.find? (·.constsResolve c.env) entry.1
          (p.toBlockShape.majorIdxAt j) (p.toBlockShape.rulePrefixAt j) entry.2.1 entry.2.2,
        rl.fire ≠ .inert) :
    checkBlockRec (oracleOps T) c.env p nested params tbl rd Ms (Declared.block data es) cvTas = .ok out := by
  have _ := readsBlock_recParams hread
  have hstream := classStreamRecs_of_scopedRecSlots_ref hT htyAsLen hstore hthm har hrc hef hlf hgood
    (fun j rcS tyA hrcS htyA => by
      obtain ⟨slotAddr, hnl, rest⟩ := hstreamSlots j rcS tyA hrcS htyA
      have hrcPerm : rcS.cvR.levelParams.Perm (List.range rcS.cvR.levelParams.length) := by
        rw [hrecParams rcS (List.mem_of_getElem? hrcS)]
        exact recLps_perm_range_br (delta == 1) nl
      exact ⟨slotAddr, rcS.cvR.levelParams.length, hnl, hrcPerm, rest⟩)
  have hdata0 : ∃ m0, data[0]? = some m0 := by
    obtain ⟨m, _, _, hm0, _⟩ := helim
    exact ⟨m, hm0⟩
  have hk : 0 < p.toBlockShape.k := by
    obtain ⟨m0, hm0⟩ := hdata0
    unfold BlockShape.k
    rw [hmembers, List.length_map]
    exact (List.getElem?_eq_some_iff.mp hm0).1 |> Nat.zero_lt_of_lt
  have hpins := targetRecPins_of_ordinary hdata0 hmembers hrecsLen hlps hlarge helimParam hdelta
    hrecParams hunres hown hnd
  have helimOk := blockLargeElimAllowed_of_declaredElim
    (nested := nested || Ms.any (·.member.isNone)) helim hlargeRes
  have hgen := genRecCheck_oracle_ok hpins hstream hk helimOk hnfs hctors hminors hformers
    hpre hrecTys hrules
  exact checkBlockRec_oracle_ok hgen hfire

/-- Enhanced per-recursor slot extraction from `KernelModeled::check_generated_recs`, retaining
both `ScopedRecSlotFacts` and `ScopedCanonicalGenFacts` (including `build_rec_type`,
`kexpr_struct_eq` / `wrap_rel`, `build_all_minors`, `populate_rules`, `compare_rules`), plus
the exact `check_rec_motive` observation from `check_generated_header`. -/
def ScopedRecSlotGenFacts (calls : List (Call F))
    (rc block recBlock originals flat own family count np bnl off : SV)
    (slotIdx : Nat) (a : ByteAddr) (hStart hEnd : Heap F) : Prop :=
  ∃ (ptr x : SV) (h m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ : Heap F)
      (ci nl ty ni nmin rules owner expected aux args levels
        target pnl pty pp pni nc safe pblk pidx lvls elim : SV)
      (csCi csHdr csMaj csCan : List (Call F)),
    Heap.Extends hStart h ∧
    AddressRef h a ptr ∧
    (∀ cl ∈ csCi, cl ∈ calls) ∧
    ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi ∧
    loadValue m₁ x = .ok ci ∧
    ci = .construct "KernelTypes::KConstantInfo" "Rec"
      [nl, ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (slotIdx : F)] ∧
    (∀ cl ∈ csHdr, cl ∈ calls) ∧
    (∃ rHdr, ObsFn Obs.W "KernelModeled::check_generated_header"
      [rc, block, recBlock, originals, family, ptr, count, np, bnl, off, .field (slotIdx : F), ci]
      m₁ rHdr m₂ csHdr) ∧
    ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
      (.field (slotIdx : F)) ci m₁ m₂ ∧
    Observed
      Obs.Names.«Lists::lookup<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
      [flat, .field (slotIdx : F)] m₂ (.tuple [expected, aux, args, levels]) m₃ ∧
    (∀ cl ∈ csMaj, cl ∈ calls) ∧
    (∃ rMaj, ObsFn Obs.W "KernelModeled::check_generated_major"
      [ty, np, count, nmin, ni, expected, aux, args, levels] m₃ rMaj m₄ csMaj) ∧
    ScopedMajorFacts calls ty np count nmin ni expected aux args levels m₃ m₄ ∧
    Observed "Ingress::get_ci" [expected] m₄ target m₅ ∧
    loadValue m₅ target = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
      [pnl, pty, pp, pni, nc, safe, pblk, pidx]) ∧
    Heap.Extends m₅ m₆ ∧
    Observed "KernelCheck::build_rec_lvls_list" [nl, .field 0] m₆ lvls m₇ ∧
    (∀ cl ∈ csCan, cl ∈ calls) ∧
    ScopedCanonicalGenFacts calls rc flat (.field (slotIdx : F)) nc pblk pidx np count nmin
      lvls family own rules ty pty pnl pni elim off m₇ m₈ ∧
    Heap.Extends m₈ hEnd

theorem ScopedRecSlotGenFacts.toScopedRecSlotFacts {calls : List (Call F)}
    {rc block recBlock originals flat own family count np bnl off : SV}
    {slotIdx : Nat} {a : ByteAddr} {hStart hEnd : Heap F}
    (hs : ScopedRecSlotGenFacts calls rc block recBlock originals flat own family count np bnl off
      slotIdx a hStart hEnd) :
    ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
      slotIdx a hStart hEnd := by
  obtain ⟨ptr, x, h, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, ci, nl, ty, ni, nmin, rules, owner,
    expected, aux, args, levels, target, pnl, pty, pp, pni, nc, safe, pblk, pidx, lvls, elim,
    csCi, _, _, _, hExt₀, haddr, hsubCi, evCi, hld, hci, _, _, hhdr, hsel, _, _, hmaj,
    hpar, hparLd, hex6, hbuild, _, hgen, hexEnd⟩ := hs
  exact ⟨ptr, x, h, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, ci, nl, ty, ni, nmin, rules, owner,
    expected, aux, args, levels, target, pnl, pty, pp, pni, nc, safe, pblk, pidx, lvls, elim,
    csCi, hExt₀, haddr, hsubCi, evCi, hld, hci, hhdr, hsel, hmaj, hpar, hparLd, hex6, hbuild,
    hgen.toScopedCanonicalRulesFacts, hexEnd⟩

theorem extract_scoped_generated_recs_gen
    {calls : List (Call F)} {rc block recBlock originals flat own family count np bnl off : SV} :
    ∀ (xs : List ByteAddr) (k : Nat) {todo form result : SV} {h₀ h h' : Heap F} {cs : List (Call F)},
      Heap.Extends h₀ h →
      RepList addrListEnum AddressRef h xs todo →
      (∀ cl ∈ cs, cl ∈ calls) →
      ObsFn Obs.W "KernelModeled::check_generated_recs"
        [rc, block, recBlock, originals, flat, own, family, todo, count, np, bnl, off,
          .field (k : F), form] h result h' cs →
      ∀ i a, xs[i]? = some a →
        ScopedRecSlotGenFacts calls rc block recBlock originals flat own family count np bnl off
          (k + i) a h₀ h'
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => fun _ _ hi => by cases hi
  | a :: rest, k, todo, form, result, h₀, h, h', cs, hExt₀, represented, hsub, seen => by
    match Obs.«KernelModeled::check_generated_recs».obs seen with
    | .Nil (ld_bolbylmd := nil) .. => cases Lib.rep_nil_of_load represented nil
    | .Cons (m_hhjkvmed := parentHeap) (m_sdolyudw := levelHeap)
        (cs_bgubmney := csCi) (cs_mkaushvk := csHdr) (cs_pmyjqkpi := csMaj) (cs_dkbylher := csCan)
        (ld_bolbylmd := cons) (ev_gvplgghb := load) (ld_wlteqzwl := held)
        (ev_bkzerpmv := check) (ev_nmmhlzok := selected) (ev_rzeezxjh := major)
        (ev_fcjknpdw := parent) (ld_chfoqvnw := parentShape) (sg_oilrznoi := branch)
        (ev_ioyfqqok := build) (ev_gkizwbda := canonical) (op_oytmuboa := increment)
        (ev_edzjiadz := later) (hc_gtnunfxa := hcalls) .. =>
      obtain ⟨_, _, same, addr, tail⟩ := Lib.rep_cons_of_load represented cons
      injection same with he ht
      subst he ht
      have extra : Heap.Extends parentHeap levelHeap := by
        match branch with
        | .n1 (hm_nylvawtz := alloc) .. | .other (hm_gkuczwro := alloc) .. =>
          rw [alloc]; exact Heap.Extends.snoc _ _
      intro i b atI
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at atI
        subst b
        rw [Nat.add_zero]
        have hsubCi : ∀ cl ∈ csCi, cl ∈ calls := fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl])
        have hsubHdr : ∀ cl ∈ csHdr, cl ∈ calls := fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl])
        have hsubMaj : ∀ cl ∈ csMaj, cl ∈ calls := fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl])
        have hsubCan : ∀ cl ∈ csCan, cl ∈ calls := fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl])
        have hhdr := extract_scoped_generated_header hsubHdr check
        have hmaj := extract_scoped_generated_major hsubMaj major
        have hgen := extract_scoped_canonical_gen_facts hsubCan canonical
        obtain ⟨nl', ty', ni', nmin', rules', owner', _, _, _, _, hshape', _⟩ := hhdr
        have hfields := (Aiur.Value.construct.inj hshape').2.2
        simp only [List.cons.injEq] at hfields
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hslot, _⟩ := hfields
        subst hslot
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, hExt₀, addr, hsubCi, load, held, rfl,
          hsubHdr, ⟨_, check⟩, extract_scoped_generated_header hsubHdr check,
          ⟨_, selected⟩, hsubMaj, ⟨_, major⟩, hmaj, ⟨_, parent⟩, parentShape, extra,
          ⟨_, build⟩, hsubCan, hgen, later.heap_extends⟩
      | succ i =>
        have ext := load.heap_extends.trans <| check.heap_extends.trans <|
          selected.heap_extends.trans <| major.heap_extends.trans <| parent.heap_extends.trans <|
          extra.trans <| build.heap_extends.trans canonical.heap_extends
        simp only [Aiur.evalBinOp, Except.ok.injEq] at increment
        rw [← increment, ← Nat.cast_one (R := F), ← Nat.cast_add] at later
        rw [show k + (i + 1) = k + 1 + i by omega]
        exact extract_scoped_generated_recs_gen rest (k + 1) (hExt₀.trans ext)
          (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext tail)
          (fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl])) later i b (by simpa using atI)

/-! ## Section 2: `AuxNonBlock` Growth Invariant, Shared `check_family` Extractor & `hauxTargetAgree` -/

/-- An entry in `flat` whose address is a hashed `.iPrj` of a 32-byte block distinct from `A`. -/
def AuxNonBlockEntry (calls : List (Call F)) (A : _root_.Address) (h : Heap F) (v : SV) : Prop :=
  ∃ (addr sp us : SV) (a cblk : ByteAddr) (i : Nat),
    v = .tuple [addr, .field 1, sp, us] ∧
    AddressRef h a addr ∧
    ixAddr cblk ≠ A ∧
    ixAddr a = Core.iprjAddr (ixAddr cblk) i ∧
    Hashed calls (Ixon.serConstant ⟨.iPrj ⟨i.toUInt64, ixAddr cblk⟩, #[], #[], #[], #[]⟩)

theorem AuxNonBlockEntry.mono {calls : List (Call F)} {A : _root_.Address} {h h' : Heap F} {v : SV}
    (ext : Heap.Extends h h') (ha : AuxNonBlockEntry calls A h v) :
    AuxNonBlockEntry calls A h' v := by
  obtain ⟨addr, sp, us, a, cblk, i, hv, hrep, hne, hdig, hh⟩ := ha
  exact ⟨addr, sp, us, a, cblk, i, hv, Bytes.repAddressRef_heapMono₂ addrTy ext hrep, hne, hdig, hh⟩

private def NonBlockGrowth (calls : List (Call F)) (A : _root_.Address)
    (h : Heap F) (input : SV) (h' : Heap F) (output : SV) : Prop :=
  ∀ xs, FlatValues h xs input →
    ∃ ys, (∀ y ∈ ys, AuxNonBlockEntry calls A h' y) ∧ FlatValues h' (xs ++ ys) output

private theorem NonBlockGrowth.keep {calls : List (Call F)} {A : _root_.Address}
    {h h' : Heap F} {v : SV} (ext : Heap.Extends h h') :
    NonBlockGrowth calls A h v h' v :=
  fun _ rep => ⟨[], by simp, by simpa using FlatValues.mono ext rep⟩

private theorem NonBlockGrowth.trans {calls : List (Call F)} {A : _root_.Address}
    {h m h' : Heap F} {x y z : SV}
    (extMH : Heap.Extends m h')
    (first : NonBlockGrowth calls A h x m y) (second : NonBlockGrowth calls A m y h' z) :
    NonBlockGrowth calls A h x h' z := by
  intro xs rep
  obtain ⟨ys, left, rep1⟩ := first _ rep
  obtain ⟨zs, right, rep2⟩ := second _ rep1
  refine ⟨ys ++ zs, ?_, by rwa [← List.append_assoc]⟩
  intro w mem
  rcases List.mem_append.mp mem with hy | hz
  · exact (left w hy).mono extMH
  · exact right w hz

private theorem nonBlockGrowth_starts_then {calls : List (Call F)} {A : _root_.Address}
    {h m k h' : Heap F} {name callee : String} {args inner : List SV}
    {output result x : SV} {cs cs' : List (Call F)}
    (run : ObsFn W name args h output h' cs) (_child : ObsFn W callee inner m result k cs')
    (inside : (⟨callee, inner, m⟩ : Call F) ∈ cs)
    (extK : Heap.Extends k h')
    (grows : Heap.Extends h m → NonBlockGrowth calls A m x k result)
    (next : Heap.Extends h k → NonBlockGrowth calls A k result h' output) :
    NonBlockGrowth calls A h x h' output :=
  have ext : Heap.Extends h m := (run.call_heap_bounds inside).1
  ((NonBlockGrowth.keep ext).trans _child.heap_extends (grows ext)).trans extK
    (next (ext.trans _child.heap_extends))

private theorem nonBlockGrowth_starts {calls : List (Call F)} {A : _root_.Address}
    {h m k h' : Heap F} {name callee : String} {args inner : List SV}
    {output result x : SV} {cs cs' : List (Call F)}
    (run : ObsFn W name args h output h' cs) (_child : ObsFn W callee inner m result k cs')
    (inside : (⟨callee, inner, m⟩ : Call F) ∈ cs)
    (grows : Heap.Extends h m → NonBlockGrowth calls A m x k result) :
    NonBlockGrowth calls A h x k result :=
  have ext : Heap.Extends h m := (run.call_heap_bounds inside).1
  (NonBlockGrowth.keep ext).trans _child.heap_extends (grows ext)

private theorem flat_originals_walk_nonBlock {calls : List (Call F)} {b : ByteAddr}
    {ms : Array Ixon.MutConst} (small : ms.size < 2 ^ 39) :
    ∀ (cur : List Ixon.MutConst) (pos : Nat)
      {all members block off result : SV} {h h' : Heap F} {cs : List (Call F)},
      (∀ cl ∈ cs, cl ∈ calls) → pos + cur.length = ms.size →
      (∀ i m, cur[i]? = some m → ms[pos + i]? = some m) →
      Core.Specs.Callees.MembersRep h ms.toList all →
      Core.Specs.Callees.MembersRep h cur members →
      AddressRef h b block →
      ObsFn W "KernelCheck::flat_originals_walk" [all, members, block, off, .field (pos : F)] h result h' cs →
      ∃ xs : List SV, FlatValues h' xs result ∧
        ∀ entry ∈ xs, ∃ (p sp us : SV) (a : ByteAddr) (i : Nat),
          entry = .tuple [p, .field 0, sp, us] ∧
          AddressRef h' a p ∧
          ixAddr a = Core.iprjAddr (ixAddr b) i ∧
          Hashed calls (Ixon.serConstant ⟨.iPrj ⟨i.toUInt64, ixAddr b⟩, #[], #[], #[], #[]⟩) := by
  intro cur
  induction cur with
  | nil =>
    intro pos all members block off result h h' cs _ _ _ _ hcur _ ev
    match Obs.«KernelCheck::flat_originals_walk».obs ev with
    | .Nil (he24 := hr) (hm23 := hm) .. =>
      cases hr; cases hm; exact ⟨[], Lib.rep_store_nil _, by simp⟩
    | .Cons_Indc (ld12 := ld) .. | .Cons_other (ld12 := ld) .. =>
      obtain ⟨_, _, bad, _⟩ := Lib.rep_cons_of_load hcur ld; cases bad
  | cons m rest ih =>
    intro pos all members block off result h h' cs hsub hsize hput hwhole hcur hbase ev
    have hslot : ms[pos]? = some m := by simpa using hput 0 m rfl
    have hnext : ∀ i v, rest[i]? = some v → ms[(pos + 1) + i]? = some v := by
      intro i v atI
      have mem := hput (i + 1) v (by simpa using atI)
      rwa [show pos + (i + 1) = (pos + 1) + i by omega] at mem
    match Obs.«KernelCheck::flat_originals_walk».obs ev with
    | .Nil (ld12 := ld) .. => cases Lib.rep_nil_of_load hcur ld
    | .Cons_other (ld12 := cell) (op431 := inc) (ev384 := recurse) (hc433 := children) .. =>
      obtain ⟨_, _, eq, _, repTail⟩ := Lib.rep_cons_of_load hcur cell
      injection eq with _ back; subst back
      obtain rfl := binop_add_one_nat inc
      exact ih (pos + 1)
        (fun cl hit => hsub cl (by rw [children]; simp [hit])) (by simp at hsize; omega) hnext
        hwhole repTail hbase recurse
    | .Cons_Indc (v68 := ptr) (m107 := m2) (m214 := m3) (v222 := us) (m223 := m4) (m315 := m6)
        (ld12 := cell) (ev81 := project) (ev122 := lookup) (sg221 := branch)
        (ev235 := levels) (he263 := output) (hm262 := last) (hm303 := empty)
        (op372 := inc) (ev325 := recurse) (hc374 := children) .. =>
      cases output; cases last; cases empty
      obtain ⟨_, _, eq, hheadM, repTail⟩ := Lib.rep_cons_of_load hcur cell
      injection eq with hhdM back; subst hhdM back
      cases m with
      | defn _ | recr _ =>
        obtain ⟨_, hsh⟩ := hheadM
        injection hsh with _ htag _
        simp [Callees.mutCtor] at htag
      | indc ind =>
        obtain ⟨ext, _, _, mc, a, mem, repA, address, hashed⟩ :=
          Ingress.projection_addr_hashed_spec hwhole hbase project
        have lt := (Array.getElem?_eq_some_iff.mp hslot).1
        have val := Ingress.val_cast_u56_ing (by omega : pos < 72057594037927936)
        rw [val] at mem address hashed
        rw [Array.getElem?_toList, hslot] at mem
        have same := Option.some.inj mem
        subst mc
        have sameHeap : m3 = m2 := by
          cases branch with
          | Induct _ _ _ _ _ _ _ _ _ _ hh _ | other _ _ hh _ => exact hh
        subst m3
        have nilExt : Heap.Extends m4 (m4 ++ [.construct kexprListEnum "Nil" []]) :=
          Heap.Extends.snoc _ _
        have forward := lookup.heap_extends.trans (levels.heap_extends.trans nilExt)
        have beginNext := ext.trans forward
        obtain rfl := binop_add_one_nat inc
        obtain ⟨xs, rep, each⟩ := ih (pos + 1)
          (fun cl hit => hsub cl (by rw [children]; simp [hit])) (by simp at hsize; omega) hnext
          (repList_heapMono₂ _ (fun _ _ _ _ _ hp => hp) beginNext hwhole)
          (repList_heapMono₂ _ (fun _ _ _ _ _ hp => hp) beginNext repTail)
          (Bytes.repAddressRef_heapMono₂ addrTy beginNext hbase) recurse
        let item : SV := .tuple [ptr, .field 0, .ptr (.enum kexprListEnum) m4.length, us]
        refine ⟨item :: xs, Lib.rep_store_cons exactValueMono rfl rep, fun entry hmem => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact ⟨ptr, _, us, a, pos, rfl,
            Bytes.repAddressRef_heapMono₂ addrTy
              (forward.trans (recurse.heap_extends.trans (Heap.Extends.snoc _ _))) repA,
            address, Core.hashed_mono (fun cl hit => hsub cl (by rw [children]; simp [hit])) hashed⟩
        · obtain ⟨p', sp', us', a', i', h1, h2, h3, h4⟩ := each entry htl
          exact ⟨p', sp', us', a', i', h1,
            Bytes.repAddressRef_heapMono₂ addrTy (Heap.Extends.snoc _ _) h2, h3, h4⟩

private theorem build_flat_originals_nonBlock {calls cs : List (Call F)} {b : ByteAddr}
    {block off output : SV} {bytes : ByteArray} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    {h h' : Heap F}
    (unique : ¬ HashConflict calls) (bound : Bounded calls)
    (hashed : Hashed calls bytes) (key : _root_.Address.blake3Pure bytes = ixAddr b)
    (read : Ixon.deConstantExact bytes = .ok c) (shape : c.info = .muts ms)
    (inside : ∀ cl ∈ cs, cl ∈ calls) (base : AddressRef h b block)
    (build : ObsFn W "KernelCheck::build_flat_originals" [block, off] h output h' cs) :
    ∃ xs : List SV, FlatValues h' xs output ∧
      ∀ entry ∈ xs, ∃ (p sp us : SV) (a : ByteAddr) (i : Nat),
        entry = .tuple [p, .field 0, sp, us] ∧
        AddressRef h' a p ∧
        ixAddr a = Core.iprjAddr (ixAddr b) i ∧
        Hashed calls (Ixon.serConstant ⟨.iPrj ⟨i.toUInt64, ixAddr b⟩, #[], #[], #[], #[]⟩) := by
  have loadedM : ∀ {val : SV} {h₁ : Heap F} {csL : List (Call F)},
      (∀ cl ∈ csL, cl ∈ calls) →
      ObsFn W "Ingress::load_verified_constant" [block] h val h₁ csL →
      ∃ members w1 w2 w3 w4,
        val = .construct "Ixon::Constant" "Mk"
          [.construct "Ixon::ConstantInfo" "Muts" [members], w1, w2, w3, w4] ∧
        Core.Specs.Callees.MembersRep h₁ ms.toList members := by
    intro val h₁ csL hsubL evL
    obtain ⟨_, bs, actual, hL, locL, decL, _, _, _, _, _, _, repL⟩ :=
      Ingress.load_verified_constant_decode base evL
    have eq : (⟨bs.toArray⟩ : ByteArray) = bytes := Classical.byContradiction fun ne =>
      unique ⟨_, _, Core.hashed_mono hsubL hL, hashed, ne, locL.trans key.symm⟩
    rw [eq] at decL
    have ec := Except.ok.inj (decL.symm.trans read)
    subst actual
    obtain ⟨iv, sh, rf, un, bd, rfl, hinfo⟩ := repL.toConstShapeRep
    rw [shape] at hinfo
    obtain ⟨xm, rfl, hms⟩ := hinfo
    exact ⟨xm, sh, rf, un, bd, rfl, hms⟩
  match Obs.«KernelCheck::build_flat_originals».obs build with
  | .Muts (m2 := m2) (x_members := xm) (cs92 := seen) (ev14 := load) (ev94 := walk) (hc134 := children) .. =>
    obtain ⟨_, _, _, _, _, same, represented⟩ :=
      loadedM (fun cl hit => inside cl (by rw [children]; simp [hit])) load
    injection same with _ _ fields
    injection fields with head _
    injection head with _ _ first
    injection first with eq; subst eq
    have hsm : ms.size < 2 ^ 39 := by
      have h1 := RomBound.bounded_length_lt bound
        (c := ⟨"KernelCheck::flat_originals_walk", [xm, xm, block, off, .field 0], m2⟩)
        (inside _ (by rw [children]; simp)) (List.Mem.head _) represented
      simpa using h1
    exact flat_originals_walk_nonBlock hsm ms.toList 0
      (fun cl (hit : cl ∈ seen) => inside cl (by rw [children]; simp [hit])) (by simp)
      (fun i m hit => by simpa using hit) represented represented
      (Bytes.repAddressRef_heapMono₂ addrTy load.heap_extends base) (by simpa using walk)
  | .other_Induct (ev14 := load) (hne135 := ne) (hc332 := children) ..
  | .other_other (ev14 := load) (hne135 := ne) (hc345 := children) .. =>
    obtain ⟨members, _, _, _, _, same, _⟩ :=
      loadedM (fun cl hit => inside cl (by rw [children]; simp [hit])) load
    injection same with _ _ fields
    injection fields with head _
    exact (ne [members] rfl head).elim

private theorem flatValues_det_s4 {h : Heap F} :
    ∀ {xs ys : List SV} {v : SV}, FlatValues h xs v → FlatValues h ys v → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hnil, hcons => by
    cases hnil with
    | nil hld =>
      cases hcons with
      | cons hld2 _ _ =>
        have h1 := Option.some.inj (hld.symm.trans hld2)
        injection h1 with _ htag _
        exact absurd htag (by decide)
  | _ :: _, [], _, hcons, hnil => by
    cases hnil with
    | nil hld =>
      cases hcons with
      | cons hld2 _ _ =>
        have h1 := Option.some.inj (hld.symm.trans hld2)
        injection h1 with _ htag _
        exact absurd htag (by decide)
  | x :: xs, y :: ys, _, hx, hy => by
    cases hx with
    | cons hld1 hr1 htl1 =>
      cases hy with
      | cons hld2 hr2 htl2 =>
        have heq := Option.some.inj (hld1.symm.trans hld2)
        injection heq with _ _ hargs
        injection hargs with hh htl
        injection htl with ht _
        subst hh ht
        have hxy : x = y := by
          unfold ExactValue at hr1 hr2
          exact hr1.trans hr2.symm
        rw [hxy, flatValues_det_s4 htl1 htl2]

private theorem ixAddr_inj_s4 {a b : ByteAddr} (h : ixAddr a = ixAddr b) : a = b := by
  have h1 : a.toArray = b.toArray := congrArg (fun x => x.hash.data) h
  cases a; cases b; simp only [Vector.mk.injEq]; exact h1

private theorem add_block_members_nonBlock {calls : List (Call F)} {A : _root_.Address}
    {h h' : Heap F} {members sp us acc out : SV} {cs : List (Call F)}
    {ms : List SV}
    (hrep : FlatValues h ms members)
    (hms : ∀ entry ∈ ms, ∃ (p sp0 us0 : SV) (a cblk : ByteAddr) (i : Nat),
      entry = .tuple [p, .field 0, sp0, us0] ∧
      AddressRef h a p ∧ ixAddr cblk ≠ A ∧
      ixAddr a = Core.iprjAddr (ixAddr cblk) i ∧
      Hashed calls (Ixon.serConstant ⟨.iPrj ⟨i.toUInt64, ixAddr cblk⟩, #[], #[], #[], #[]⟩))
    (run : ObsFn W "KernelModeled::add_block_members" [members, sp, us, acc] h out h' cs) :
    NonBlockGrowth calls A h acc h' out := by
  match Obs.«KernelModeled::add_block_members».obs run with
  | .Nil (he21 := output) .. =>
    rw [output]; exact NonBlockGrowth.keep run.heap_extends
  | .Cons (ld12 := hcons) (v194 := next) (m195 := m) (sg202 := step) (ev208 := recurse)
      (hc241 := children) .. =>
    cases ms with
    | nil =>
      cases hrep with
      | nil hld =>
        simp only [loadValue, hld, Aiur.Value.type, ne_eq, not_true_eq_false, ↓reduceIte,
          bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hcons
        injection hcons with _ htag _
        exact absurd htag (by decide)
    | cons entry rest =>
      obtain ⟨_, _, hpair, hhead, htail⟩ := Lib.rep_cons_of_load hrep hcons
      injection hpair with hhd htl; subst hhd htl
      obtain ⟨p, sp0, us0, a, cblk, i, hEntry, haRef, hne, hdig, hhh⟩ :=
        hms entry List.mem_cons_self
      rw [hEntry] at hhead
      have first : NonBlockGrowth calls A h acc m next := by
        cases step with
        | n1 _ _ read eq hm _ => rw [eq, hm]; exact NonBlockGrowth.keep read.heap_extends
        | other _ _ _ _ read _ push _ =>
          refine (NonBlockGrowth.keep read.heap_extends).trans push.heap_extends (fun xs rep => ?_)
          have appended := Lib.Lists.snoc_spec (t := flatTy) exactValueMono
            (by rw [Obs.Names.«Lists::snoc<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol]; exact push)
            (by rw [Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol]; exact rep)
            (show ExactValue _ (.tuple [_, .field 1, sp, us]) (.tuple [_, .field 1, sp, us]) from rfl)
          rw [Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol] at appended
          refine ⟨[_], fun y hy => ?_, appended⟩
          obtain rfl := List.mem_singleton.mp hy
          injection hhead with htl'
          injection htl' with hpEq _
          subst hpEq
          exact ⟨p, sp, us, a, cblk, i, rfl,
            Bytes.repAddressRef_heapMono₂ addrTy (read.heap_extends.trans push.heap_extends) haRef,
            hne, hdig, hhh⟩
      have extHM : Heap.Extends h m := by
        cases step with
        | n1 _ _ read _ hm _ => rw [hm]; exact read.heap_extends
        | other _ _ _ _ read _ push _ => exact read.heap_extends.trans push.heap_extends
      exact first.trans recurse.heap_extends
        (add_block_members_nonBlock (FlatValues.mono extHM htail)
          (fun e he => by
            obtain ⟨p', sp', us', a', cblk', i', h1, h2, h3, h4, h5⟩ := hms e (List.mem_cons_of_mem _ he)
            exact ⟨p', sp', us', a', cblk', i', h1, Bytes.repAddressRef_heapMono₂ addrTy extHM h2, h3, h4, h5⟩)
          recurse)
termination_by cs.length
decreasing_by rw [children]; simp; omega

mutual

private theorem occ_scan_nonBlock {calls : List (Call F)} {b₀ : ByteAddr}
    (unique : ¬ HashConflict calls) (bound : Bounded calls)
    {h h' : Heap F} {block expr d acc out : SV} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ calls) (hbase : AddressRef h b₀ block)
    (run : ObsFn W "KernelModeled::occ_scan" [block, expr, d, acc] h out h' cs) :
    NonBlockGrowth calls (ixAddr b₀) h acc h' out := by
  match Obs.«KernelModeled::occ_scan».obs run with
  | .n0 (he74 := output) .. | .other_other (he1110 := output) .. =>
    rw [output]; exact NonBlockGrowth.keep run.heap_extends
  | .other_App_Const_Induct_n1 (m2 := m2) (m26 := m26) (m39 := m3)
      (m113 := m4) (m177 := m5) (p185 := pci) (cs191 := cs3)
      (x_cblk := xcblk) (m396 := m6) (cs437 := cs5)
      (hm12 := hm12) (hm34 := hm34) (ev_yanxknqt := evm) (ev_catkzrqk := evsp)
      (ev193 := evci) (ld187 := ldci) (sg403 := sg) (ev439 := evorig)
      (ev480 := evtake) (ev466 := evlow) (ev423 := evadd) (hc518 := children) .. =>
    have hsubCi : ∀ cl ∈ cs3, cl ∈ calls := fun cl hc => hsub cl (by rw [children]; simp [hc])
    have hsubOrig : ∀ cl ∈ cs5, cl ∈ calls := fun cl hc => hsub cl (by rw [children]; simp [hc])
    obtain ⟨cba, bytesC, _, _, _, cbC, msC, _, rcba, _, _, _, _, _, _, hhC, hkC, hdeC, hmutsC, _⟩ :=
      targetParent (RomBound.bounded_mono bound hsubCi) evci ldci
    have ext0_26 : Heap.Extends h m26 := by rw [hm34]; exact Heap.Extends.snoc _ _
    have ext26_2 : Heap.Extends m26 m2 := by rw [hm12]; exact Heap.Extends.snoc _ _
    have ext05 : Heap.Extends h m5 :=
      ext0_26.trans (ext26_2.trans (evm.heap_extends.trans (evsp.heap_extends.trans evci.heap_extends)))
    have hbase5 : AddressRef m5 b₀ block := Bytes.repAddressRef_heapMono₂ addrTy ext05 hbase
    have hneAndExt : ixAddr cba ≠ ixAddr b₀ ∧ Heap.Extends m5 m6 := by
      cases sg with
      | n1 _ _ _ hr _ _ => exact absurd (Aiur.Value.field.inj hr) (by decide)
      | other_n1 _ _ _ _ _ _ _ _ _ _ _ _ hr _ _ => exact absurd (Aiur.Value.field.inj hr) (by decide)
      | other_other _ _ _ _ _ _ _ _ _ _ _ _ _ evaeq hne1 evlen evlt _ evtk evam _ =>
        obtain ⟨hveq, rfl⟩ := Lib.address_eq_spec evaeq rcba hbase5
        have hne : ixAddr cba ≠ ixAddr b₀ := fun heq => by
          have : cba = b₀ := ixAddr_inj_s4 heq
          rw [ite_eq_left this] at hveq
          exact hne1 hveq
        exact ⟨hne, evlen.heap_extends.trans (evlt.heap_extends.trans (evtk.heap_extends.trans evam.heap_extends))⟩
    obtain ⟨hne, ext56⟩ := hneAndExt
    obtain ⟨msOrig, hrepOrig, hmsOrig⟩ := build_flat_originals_nonBlock unique bound
      (Core.hashed_mono hsubCi hhC) hkC hdeC hmutsC hsubOrig
      (Bytes.repAddressRef_heapMono₂ addrTy ext56 rcba) evorig
    have ext79 : Heap.Extends _ _ := evtake.heap_extends.trans evlow.heap_extends
    have hadd := add_block_members_nonBlock (A := ixAddr b₀) (FlatValues.mono ext79 hrepOrig)
      (fun entry he => by
        obtain ⟨p, sp0, us0, a, i, h1, h2, h3, h4⟩ := hmsOrig entry he
        exact ⟨p, sp0, us0, a, cba, i, h1, Bytes.repAddressRef_heapMono₂ addrTy ext79 h2, hne, h3, h4⟩)
      evadd
    exact nonBlockGrowth_starts run evadd (by rw [children]; simp) (fun _ => hadd)
  | .other_App_Const_Induct_other (ev528 := visit) (hc561 := children) .. =>
    exact nonBlockGrowth_starts run visit (by rw [children]; simp) fun extV =>
      occ_scan_list_nonBlock unique bound (fun cl hc => hsub cl (by rw [children]; simp [hc]))
        (Bytes.repAddressRef_heapMono₂ addrTy extV hbase) visit
  | .other_App_Const_other (ev571 := visit) (hc604 := children) .. =>
    exact nonBlockGrowth_starts run visit (by rw [children]; simp) fun extV =>
      occ_scan_list_nonBlock unique bound (fun cl hc => hsub cl (by rw [children]; simp [hc]))
        (Bytes.repAddressRef_heapMono₂ addrTy extV hbase) visit
  | .other_App_other (ev651 := head) (ev614 := visit) (hc684 := children) .. =>
    exact nonBlockGrowth_starts_then run head (by rw [children]; simp) visit.heap_extends
      (fun extH => occ_scan_nonBlock unique bound (fun cl hc => hsub cl (by rw [children]; simp [hc]))
        (Bytes.repAddressRef_heapMono₂ addrTy extH hbase) head)
      (fun extV => occ_scan_list_nonBlock unique bound (fun cl hc => hsub cl (by rw [children]; simp [hc]))
        (Bytes.repAddressRef_heapMono₂ addrTy extV hbase) visit)
  | .other_Lam (ev758 := dom) (ev713 := body) (hc791 := children) .. =>
    exact nonBlockGrowth_starts_then run dom (by rw [children]; simp) body.heap_extends
      (fun extD => occ_scan_nonBlock unique bound (fun cl hc => hsub cl (by rw [children]; simp [hc]))
        (Bytes.repAddressRef_heapMono₂ addrTy extD hbase) dom)
      (fun extB => occ_scan_nonBlock unique bound (fun cl hc => hsub cl (by rw [children]; simp [hc]))
        (Bytes.repAddressRef_heapMono₂ addrTy extB hbase) body)
  | .other_Forall (ev865 := dom) (ev820 := body) (hc898 := children) .. =>
    exact nonBlockGrowth_starts_then run dom (by rw [children]; simp) body.heap_extends
      (fun extD => occ_scan_nonBlock unique bound (fun cl hc => hsub cl (by rw [children]; simp [hc]))
        (Bytes.repAddressRef_heapMono₂ addrTy extD hbase) dom)
      (fun extB => occ_scan_nonBlock unique bound (fun cl hc => hsub cl (by rw [children]; simp [hc]))
        (Bytes.repAddressRef_heapMono₂ addrTy extB hbase) body)
  | .other_Let (ev926 := visit) (hc1041 := children) .. =>
    exact nonBlockGrowth_starts run visit (by rw [children]; simp) fun extV =>
      occ_scan_nonBlock unique bound (fun cl hc => hsub cl (by rw [children]; simp [hc]))
        (Bytes.repAddressRef_heapMono₂ addrTy extV hbase) visit
  | .other_Proj (ev1071 := visit) (hc1104 := children) .. =>
    exact nonBlockGrowth_starts run visit (by rw [children]; simp) fun extV =>
      occ_scan_nonBlock unique bound (fun cl hc => hsub cl (by rw [children]; simp [hc]))
        (Bytes.repAddressRef_heapMono₂ addrTy extV hbase) visit
termination_by cs.length
decreasing_by all_goals rw [children]; simp only [List.length_append, List.length_cons]; omega

private theorem occ_scan_list_nonBlock {calls : List (Call F)} {b₀ : ByteAddr}
    (unique : ¬ HashConflict calls) (bound : Bounded calls)
    {h h' : Heap F} {block args d acc out : SV} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ calls) (hbase : AddressRef h b₀ block)
    (run : ObsFn W "KernelModeled::occ_scan_list" [block, args, d, acc] h out h' cs) :
    NonBlockGrowth calls (ixAddr b₀) h acc h' out := by
  match Obs.«KernelModeled::occ_scan_list».obs run with
  | .Nil (he21 := output) .. => rw [output]; exact NonBlockGrowth.keep run.heap_extends
  | .Cons (ev83 := first) (ev46 := rest) (hc116 := children) .. =>
    exact (occ_scan_nonBlock unique bound (fun cl hc => hsub cl (by rw [children]; simp [hc]))
      hbase first).trans rest.heap_extends
      (occ_scan_list_nonBlock unique bound (fun cl hc => hsub cl (by rw [children]; simp [hc]))
        (Bytes.repAddressRef_heapMono₂ addrTy first.heap_extends hbase) rest)
termination_by cs.length
decreasing_by all_goals rw [children]; simp only [List.length_append, List.length_cons]; omega

end

private theorem ctors_scan_nonBlock {calls : List (Call F)} {b₀ : ByteAddr}
    (unique : ¬ HashConflict calls) (bound : Bounded calls)
    {h h' : Heap F} {block owner idx count j np aux sp us acc out : SV} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ calls) (hbase : AddressRef h b₀ block)
    (run : ObsFn W "KernelModeled::ctors_scan"
      [block, owner, idx, count, j, np, aux, sp, us, acc] h out h' cs) :
    NonBlockGrowth calls (ixAddr b₀) h acc h' out := by
  match Obs.«KernelModeled::ctors_scan».obs run with
  | .n0 (he25 := output) .. => rw [output]; exact NonBlockGrowth.keep run.heap_extends
  | .other (ev328 := scan) (ev235 := visit) (hc360 := children) .. =>
    exact nonBlockGrowth_starts_then run scan (by rw [children]; simp) visit.heap_extends
      (fun extS => occ_scan_nonBlock unique bound (fun cl hc => hsub cl (by rw [children]; simp [hc]))
        (Bytes.repAddressRef_heapMono₂ addrTy extS hbase) scan)
      (fun extV => ctors_scan_nonBlock unique bound (fun cl hc => hsub cl (by rw [children]; simp [hc]))
        (Bytes.repAddressRef_heapMono₂ addrTy extV hbase) visit)
termination_by cs.length
decreasing_by rw [children]; simp only [List.length_append, List.length_cons]; omega

private theorem nested_walk_nonBlock {calls : List (Call F)} {b₀ : ByteAddr}
    (unique : ¬ HashConflict calls) (bound : Bounded calls)
    {h h' : Heap F} {block acc i out : SV} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ calls) (hbase : AddressRef h b₀ block)
    (run : ObsFn W "KernelModeled::nested_walk" [block, acc, i] h out h' cs) :
    NonBlockGrowth calls (ixAddr b₀) h acc h' out := by
  match Obs.«KernelModeled::nested_walk».obs run with
  | .n0 (he38 := output) .. => rw [output]; exact NonBlockGrowth.keep run.heap_extends
  | .other (ev201 := scan) (ev179 := visit) (hc296 := children) .. =>
    exact nonBlockGrowth_starts_then run scan (by rw [children]; simp) visit.heap_extends
      (fun extS => ctors_scan_nonBlock unique bound (fun cl hc => hsub cl (by rw [children]; simp [hc]))
        (Bytes.repAddressRef_heapMono₂ addrTy extS hbase) scan)
      (fun extV => nested_walk_nonBlock unique bound (fun cl hc => hsub cl (by rw [children]; simp [hc]))
        (Bytes.repAddressRef_heapMono₂ addrTy extV hbase) visit)
termination_by cs.length
decreasing_by rw [children]; simp only [List.length_append, List.length_cons]; omega

/-- Strengthened `OriginalPrefix`: every original entry `j < ms.size` satisfies `OriginalAt`,
and every auxiliary entry `j ≥ ms.size` satisfies `AuxNonBlockEntry` (pointing to a hashed `.iPrj`
of a block strictly distinct from `ixAddr b`). -/
theorem generatedPrefix_nonBlock {calls cs : List (Call F)} {b : ByteAddr} {block off output : SV}
    {bytes : ByteArray} {c : Ixon.Constant} {ms : Array Ixon.MutConst} {h h' : Heap F}
    (unique : ¬ HashConflict calls) (bound : Bounded calls) (hashed : Hashed calls bytes)
    (key : _root_.Address.blake3Pure bytes = ixAddr b)
    (read : Ixon.deConstantExact bytes = .ok c) (shape : c.info = .muts ms)
    (small : ms.size < 2 ^ 39) (only : ∀ m ∈ ms.toList, ∃ ind, m = .indc ind)
    (inside : ∀ cl ∈ cs, cl ∈ calls) (base : AddressRef h b block)
    (build : ObsFn W "KernelModeled::reconstruct_flat" [block, off] h output h' cs) :
    ∃ (origs auxs : List SV),
      FlatValues h' (origs ++ auxs) output ∧
      origs.length = ms.size ∧
      (∀ (i : Nat) (entry : SV), origs[i]? = some entry → OriginalAt calls b h' i entry) ∧
      (∀ y ∈ auxs, AuxNonBlockEntry calls (ixAddr b) h' y) := by
  obtain ⟨entries, hfv, origs, auxs0, hEq, hlen, horig, haux0⟩ :=
    generatedPrefix unique hashed key read shape small only inside base build
  match Obs.«KernelModeled::reconstruct_flat».obs build with
  | .run (ev_nqkjgfrd := seed) (ev_spcuvnac := walk) (hc_sgljalbe := children) .. =>
    obtain ⟨xs0, hfvSeed, hxs0⟩ := build_flat_originals_nonBlock unique bound hashed key read shape
      (fun cl hc => inside cl (by rw [children]; simp [hc])) base seed
    obtain ⟨auxs, hauxNB, hfvWalk⟩ :=
      nested_walk_nonBlock unique bound (fun cl hc => inside cl (by rw [children]; simp [hc]))
        (Bytes.repAddressRef_heapMono₂ addrTy seed.heap_extends base) walk xs0 hfvSeed
    have hdet : entries = xs0 ++ auxs := flatValues_det_s4 hfv hfvWalk
    rw [hEq] at hdet
    -- Both `origs` and `xs0` have every element with second tuple field `.field 0`, while
    -- `auxs0` and `auxs` have every element with second tuple field `.field 1`, so `origs = xs0` and `auxs0 = auxs`!
    have hsplit : ∀ (a₁ b₁ a₂ b₂ : List SV),
        a₁ ++ b₁ = a₂ ++ b₂ →
        (∀ x ∈ a₁, ∃ p s u, x = .tuple [p, .field 0, s, u]) →
        (∀ x ∈ b₁, ∃ p s u, x = .tuple [p, .field 1, s, u]) →
        (∀ x ∈ a₂, ∃ p s u, x = .tuple [p, .field 0, s, u]) →
        (∀ x ∈ b₂, ∃ p s u, x = .tuple [p, .field 1, s, u]) →
        a₁ = a₂ ∧ b₁ = b₂ := by
      intro a₁
      induction a₁ with
      | nil =>
        intro b₁ a₂ b₂ heq _ hb1 ha2 _
        cases a₂ with
        | nil => exact ⟨rfl, heq⟩
        | cons x rest =>
          have hx : x ∈ b₁ := by simp only [List.nil_append] at heq; rw [heq]; exact List.mem_cons_self
          obtain ⟨_, _, _, h1⟩ := hb1 x hx
          obtain ⟨_, _, _, h0⟩ := ha2 x List.mem_cons_self
          rw [h1] at h0; injection h0 with hl; injection hl with _ hl; injection hl with hf _
          exact absurd (Aiur.Value.field.inj hf) (by decide)
      | cons x rest ih =>
        intro b₁ a₂ b₂ heq ha1 hb1 ha2 hb2
        cases a₂ with
        | nil =>
          have hx : x ∈ b₂ := by simp only [List.nil_append] at heq; rw [← heq]; exact List.mem_cons_self
          obtain ⟨_, _, _, h0⟩ := ha1 x List.mem_cons_self
          obtain ⟨_, _, _, h1⟩ := hb2 x hx
          rw [h0] at h1; injection h1 with hl; injection hl with _ hl; injection hl with hf _
          exact absurd (Aiur.Value.field.inj hf) (by decide)
        | cons y rest2 =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, htail⟩ := heq
          obtain ⟨hr1, hr2⟩ := ih b₁ rest2 b₂ htail
            (fun z hz => ha1 z (List.mem_cons_of_mem _ hz)) hb1
            (fun z hz => ha2 z (List.mem_cons_of_mem _ hz)) hb2
          exact ⟨congrArg (x :: ·) hr1, hr2⟩
    have ha1 : ∀ x ∈ origs, ∃ p s u, x = .tuple [p, .field 0, s, u] := fun x hx => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
      obtain ⟨p, s, u, _, h, _⟩ := horig i x hi
      exact ⟨p, s, u, h⟩
    have hb1 : ∀ x ∈ auxs0, ∃ p s u, x = .tuple [p, .field 1, s, u] := fun x hx =>
      haux0 x hx
    have ha2 : ∀ x ∈ xs0, ∃ p s u, x = .tuple [p, .field 0, s, u] := fun x hx => by
      obtain ⟨p, s, u, _, _, h, _⟩ := hxs0 x hx
      exact ⟨p, s, u, h⟩
    have hb2 : ∀ x ∈ auxs, ∃ p s u, x = .tuple [p, .field 1, s, u] := fun x hx => by
      obtain ⟨p, s, u, _, _, _, h, _⟩ := hauxNB x hx
      exact ⟨p, s, u, h⟩
    obtain ⟨h1, h2⟩ := hsplit origs auxs0 xs0 auxs hdet ha1 hb1 ha2 hb2
    rw [h1] at hlen horig
    exact ⟨xs0, auxs, hfvWalk, hlen, horig, hauxNB⟩

private theorem role_ctx_without_axioms_rcRep_s4 {t : RoleTable} {lim : Option Nat}
    {rc r : SV} {h h' : Heap F} {cs : List (Call F)}
    (hrc : Core.RCRep t lim h rc)
    (ev : ObsFn W "KernelRoles::role_ctx_without_axioms" [rc] h r h' cs) :
    Core.RCRep t lim h' r := by
  obtain ⟨tbl, ax, node, hld, hshape, htbl⟩ := hrc
  match Obs.«KernelRoles::role_ctx_without_axioms».obs ev with
  | .Mk_Nil x_tbl x_lim ld hr hh _ =>
    rw [hr, hh]
    exact ⟨tbl, ax, node, hld, hshape, htbl⟩
  | .Mk_Node x_tbl x_lim _ _ _ _ _ ld hr hh _ =>
    rw [hld] at ld
    rcases hshape with ⟨n, hlim, hlt, rfl⟩ | ⟨_, rfl⟩
    · injection ld with hv; injection hv with _ _ hxs
      injection hxs with hxt hxs1; injection hxs1 with hxl _
      subst hxt hxl
      refine ⟨tbl, _, _, by
          rw [hr, hh]
          simpa [Aiur.Value.type] using Ingress.loadValue_snoc h (.construct "KernelRoles::RoleCtxNode" "Mk"
            [tbl, .field (n : F), .construct Obs.Names.«RBTreeMap::RBTreeMap<Field>» "Nil" []]),
        .inl ⟨n, hlim, hlt, rfl⟩, ?_⟩
      exact Core.TableRep.mono (by rw [hh]; exact Heap.Extends.snoc h _) htbl
    · simp at ld
  | .Assumed_Nil x_tbl ld hr hh _ =>
    rw [hr, hh]
    exact ⟨tbl, ax, node, hld, hshape, htbl⟩
  | .Assumed_Node x_tbl _ _ _ _ _ ld hr hh _ =>
    rw [hld] at ld
    rcases hshape with ⟨_, _, _, rfl⟩ | ⟨hlim, rfl⟩
    · simp at ld
    · injection ld with hv; injection hv with _ _ hxs
      injection hxs with hxt _
      subst hxt
      refine ⟨tbl, _, _, by
          rw [hr, hh]
          simpa [Aiur.Value.type] using Ingress.loadValue_snoc h (.construct "KernelRoles::RoleCtxNode" "Assumed"
            [tbl, .construct Obs.Names.«RBTreeMap::RBTreeMap<Field>» "Nil" []]),
        .inr ⟨hlim, rfl⟩, ?_⟩
      exact Core.TableRep.mono (by rw [hh]; exact Heap.Extends.snoc h _) htbl
  | .MkEval _ _ _ _ ld _ _ _ =>
    rw [hld] at ld; rcases hshape with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp at ld
  | .AssumedEval _ _ _ ld _ _ _ =>
    rw [hld] at ld; rcases hshape with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp at ld

/-- Combined shared-trace extractor from a single `KernelModeled::check_family` execution:
produces the exact `clean`, `flat`, `xsRec`, `origs`, `auxs` with:
- `Core.RCRep t lim hStart clean`
- `xsRec.length = rs.size` and `xsRec[j].ixAddr = memberAddr rb j (.recr r)`
- `origs.length = members.size`, `(origs ++ auxs).length = rs.size`
- `FlatValues hStart (origs ++ auxs) flat`
- `OriginalAt` on `origs` and `AuxNonBlockEntry` on `auxs`
- `ScopedRecSlotGenFacts` at every slot `j < rs.size`. -/
theorem check_family_slots_and_entries
    {calls csFam : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c crb : Ixon.Constant}
    {members rs : Array Ixon.MutConst} {lim : Option Nat}
    {b₀ bRec : ByteAddr} {rcBlk ptrBlk locator famOut : SV}
    {hMid hFamEnd : Heap F}
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (hsubFam : ∀ cl ∈ csFam, cl ∈ calls)
    (hownerRef : AddressRef hMid b₀ ptrBlk)
    (hrecRef : AddressRef hMid bRec locator)
    (hownerEq : ixAddr b₀ = A) (hrecEq : ixAddr bRec = rb)
    (hrcRep : Core.RCRep t lim hMid rcBlk)
    (hrecA : recordOf E₀ A = some c) (hmutsA : c.info = .muts members)
    (honlyI : ∀ m ∈ members.toList, ∃ ind, m = .indc ind)
    (hrecRb : recordOf E₀ rb = some crb) (hmutsRb : crb.info = .muts rs)
    (obsFam : ObsFn W "KernelModeled::check_family" [rcBlk, ptrBlk, locator] hMid famOut hFamEnd csFam) :
    ∃ (clean originals flat own family count np bnl off : SV) (hStart : Heap F)
      (xsRec : List ByteAddr) (origs auxs : List SV),
      Core.RCRep t lim hStart clean ∧
      xsRec.length = rs.size ∧
      rs.size < 2 ^ 39 ∧
      count = .field (rs.size : F) ∧
      xsRec.map ixAddr = (rs.toList.mapIdx fun i m => Core.projAddr (Callees.memberProjInfo rb i m)) ∧
      origs.length = members.size ∧
      (origs ++ auxs).length = rs.size ∧
      FlatValues hStart (origs ++ auxs) flat ∧
      (∀ (i : Nat) (entry : SV), origs[i]? = some entry → OriginalAt calls b₀ hStart i entry) ∧
      (∀ y ∈ auxs, AuxNonBlockEntry calls A hStart y) ∧
      ∀ (j : Nat) (slotAddr : ByteAddr),
        xsRec[j]? = some slotAddr →
        ScopedRecSlotGenFacts calls clean ptrBlk locator originals flat own family count np bnl off
          j slotAddr hStart hFamEnd := by
  have unique : ¬ HashConflict calls :=
    fun ⟨b₁, b₂, h₁, h₂, hne, he⟩ => hne (hS.hashed_inj h₁ h₂ he)
  match Obs.«KernelModeled::check_family».obs obsFam with
  | .run (v_ctjdqvxn := vFlatLen) (v_vmjmrthb := vRecsLen)
      (m_hwqtkrfy := m0a) (m_ifxogjfc := m0b) (m_yhdvxgor := m0)
      (m_huvwyube := m1) (m_iqndlvvs := m2) (m_datanwab := m3)
      (ev_spdgszmw := evClean) (ev_yqjbwijz := evOrder) (ev_tffdhkaf := evRead)
      (ev601 := evLen) (ev634 := evCnt) (ev664 := evParams)
      (ev_fhwfbkbu := evOrig) (ev_srfmazjk := evRoles) (ev_khhwlndz := evElim)
      (ev_gewhgzoi := evFirst) (ev_yqufphbw := evRecs) (ev_sxtmabtd := evCand)
      (ev_pwnldugi := evNested) (ev_wgrdxpxq := evN) (ev_dowjzuoi := evMany)
      (heq_rkkyjofg := hbig) (ev_qpbvzkmv := evLenRecs) (heq_nogwvvze := hsame)
      (ev_ursqbimm := evNoRole) (ev_dhyobyei := evHdr) (hm_vjnynkbf := hAlloc1)
      (ev_hfldupyl := evBlkLvl) (hm_mpzffpar := hAlloc2) (ev_jklmnquz := evPeel)
      (sg_amvlpzzv := sgCls) (ev_vyyljjue := evNAux) (ev_fjigjolm := evAux)
      (ev_txlftlfq := evRefs) (ev_mijgdqjt := evOwn) (ev_eyycsyxm := evGen)
      (hc1474 := hcalls) .. =>
    have extToLoad : Heap.Extends hMid _ := evClean.heap_extends.trans evOrder.heap_extends
    have extToRecs : Heap.Extends hMid _ :=
      extToLoad.trans <| evRead.heap_extends.trans <| evLen.heap_extends.trans <|
        evCnt.heap_extends.trans <| evParams.heap_extends.trans <| evOrig.heap_extends.trans <|
        evRoles.heap_extends.trans <| evElim.heap_extends.trans evFirst.heap_extends
    have extToNested : Heap.Extends hMid _ :=
      extToRecs.trans <| evRecs.heap_extends.trans evCand.heap_extends
    have extAlloc1 : Heap.Extends _ _ := hAlloc1 ▸ Heap.Extends.snoc _ _
    have extAlloc2 : Heap.Extends _ _ := hAlloc2 ▸ Heap.Extends.snoc _ _
    have extCls : Heap.Extends m2 m3 := by
      cases sgCls with
      | n0 _ _ hh _ => exact hh ▸ Heap.Extends.refl _
      | other _ _ ev _ => exact ev.heap_extends
    have extNestedToGen : Heap.Extends _ _ :=
      evN.heap_extends.trans <| evMany.heap_extends.trans <| evLenRecs.heap_extends.trans <|
        evNoRole.heap_extends.trans <| evHdr.heap_extends.trans <| extAlloc1.trans <|
        evBlkLvl.heap_extends.trans <| extAlloc2.trans <| evPeel.heap_extends.trans <|
        extCls.trans <| evNAux.heap_extends.trans <| evAux.heap_extends.trans <|
        evRefs.heap_extends.trans evOwn.heap_extends
    have extRecsToGen : Heap.Extends _ _ :=
      evCand.heap_extends.trans (evNested.heap_extends.trans extNestedToGen)
    have extCleanToGen : Heap.Extends _ _ :=
      evOrder.heap_extends.trans <| evRead.heap_extends.trans <| evLen.heap_extends.trans <|
        evCnt.heap_extends.trans <| evParams.heap_extends.trans <| evOrig.heap_extends.trans <|
        evRoles.heap_extends.trans <| evElim.heap_extends.trans <| evFirst.heap_extends.trans <|
        evRecs.heap_extends.trans extRecsToGen
    have hrcClean : Core.RCRep t lim _ _ :=
      (role_ctx_without_axioms_rcRep_s4 hrcRep evClean).mono extCleanToGen
    -- Decode block `A` from `evRead`
    obtain ⟨_, bsA, cA, _, hhA, hkA, hdeA, _, _, _, _, _, _, repA⟩ :=
      Ingress.load_verified_constant_decode_bounded
        (Bytes.repAddressRef_heapMono₂ addrTy extToLoad hownerRef) evRead
    have hrecAb₀ : recordOf E₀ (Ingress.ixAddr b₀) = some c := by
      change recordOf E₀ (Core.ixAddr b₀) = some c
      rw [hownerEq]; exact hrecA
    have hcAEq : cA = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecAb₀)
      (Core.hashed_mono (fun cl hc => hsubFam cl (by rw [hcalls]; simp [hc])) hhA) hkA hdeA
    subst cA
    obtain ⟨_, _, _, _, _, ciA, infoA, _⟩ := repA
    have headA := (List.cons.inj (Aiur.Value.construct.inj ciA).2.2).1
    rw [← headA] at infoA
    obtain ⟨msA, shapeA, rowsA⟩ := Ingress.repConstantInfo_muts_inv infoA
    have hmsAEq : msA = members := Ixon.ConstantInfo.muts.inj (shapeA.symm.trans hmutsA)
    subst msA
    have hsmallA : members.size < 2 ^ 39 := by
      have h1 := RomBound.bounded_length_lt hbound
        (c := ⟨Obs.Names.«Lists::length<Ixon::MutConst>», [_], _⟩)
        (hsubFam _ (by rw [hcalls]; simp)) (List.Mem.head _) rowsA
      simpa using h1
    -- Extract `xsRec` from `evRecs`
    have hrowsR := checkedRows hbound (fun cl hc => hsubFam cl (by rw [hcalls]; simp [hc]))
      (Bytes.repAddressRef_heapMono₂ addrTy extToRecs hrecRef) evRecs
    rcases hrowsR with hsing | ⟨_, cR, msR, xsRec, hhR, hkR, deR, shR, _, _, _, hrepR, hlenR, hnamesR⟩
    · exfalso
      have extRecsToLen : Heap.Extends _ _ :=
        evCand.heap_extends.trans (evNested.heap_extends.trans (evN.heap_extends.trans evMany.heap_extends))
      have hlen1 : vRecsLen = (Aiur.Value.field (1 : F) : SV) := by
        have hspec := Lib.Lists.length_spec
          (by rw [Obs.Names.«Lists::length<&[Field; 32]>».symbol]; exact evLenRecs)
          (by rw [Obs.Names.«Lists::Node<&[Field; 32]>».symbol]
              exact repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) extRecsToLen hsing)
        simpa using hspec.1
      rw [hbig] at evMany
      rw [hsame] at hlen1
      rw [hlen1] at evMany
      exact absurd ((Lib.less_than_fields_field evMany).2.2.1.mp rfl) (Nat.lt_irrefl _)
    · have hcREq : cR = crb := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans (hrecEq ▸ hrecRb)) hhR hkR deR
      subst cR
      have hmsREq : msR = rs := Ixon.ConstantInfo.muts.inj (shR.symm.trans hmutsRb)
      subst msR
      rw [hrecEq] at hnamesR
      -- Extract `origs ++ auxs` from `evNested` -> `reconstruct_flat`
      match Obs.«KernelModeled::check_nested_aux».obs evNested with
      | .run _ _ csRF _ _ _ _ _ _ _ _ _ obsRF e1 e2 _ e3 _ hrFlat hhFlat hcsN =>
        subst hrFlat hhFlat
        have hsubRF : ∀ cl ∈ csRF, cl ∈ calls := fun cl hc =>
          hsubFam cl (by rw [hcalls]; simp [hcsN, hc])
        obtain ⟨origs, auxs, hfvRF, hlenOrig, horigRF, hauxRF⟩ :=
          generatedPrefix_nonBlock unique hbound
            (Core.hashed_mono (fun cl hc => hsubFam cl (by rw [hcalls]; simp [hc])) hhA)
            hkA hdeA hmutsA hsmallA honlyI hsubRF
            (Bytes.repAddressRef_heapMono₂ addrTy extToNested hownerRef) obsRF
        have extRFToN : Heap.Extends _ _ := e1.heap_extends.trans (e2.heap_extends.trans e3.heap_extends)
        have extRFToGen : Heap.Extends _ _ := extRFToN.trans extNestedToGen
        -- Pin `(origs ++ auxs).length = rs.size` via `evN` and `evLenRecs`!
        have hlenFlat : vFlatLen = (Aiur.Value.field ((origs ++ auxs).length : F) : SV) := by
          have hspec := Lib.Lists.length_spec
            (by rw [Obs.Names.«Lists::length<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol]; exact evN)
            (by rw [Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol]
                exact FlatValues.mono extRFToN hfvRF)
          exact hspec.1
        have extRecsToLen : Heap.Extends _ _ :=
          evCand.heap_extends.trans (evNested.heap_extends.trans (evN.heap_extends.trans evMany.heap_extends))
        have hlenRecsEq : vRecsLen = (Aiur.Value.field (xsRec.length : F) : SV) := by
          have hspec := Lib.Lists.length_spec
            (by rw [Obs.Names.«Lists::length<&[Field; 32]>».symbol]; exact evLenRecs)
            (by rw [Obs.Names.«Lists::Node<&[Field; 32]>».symbol]
                exact repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) extRecsToLen hrepR)
          exact hspec.1
        have hlenFlatLt : (origs ++ auxs).length < 2 ^ 39 :=
          RomBound.bounded_length_lt hbound
            (c := ⟨Obs.Names.«Lists::length<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>», [_], _⟩)
            (hsubFam _ (by rw [hcalls]; simp)) (List.Mem.head _) (FlatValues.mono extRFToN hfvRF)
        have hlenRecsLt : xsRec.length < 2 ^ 39 :=
          RomBound.bounded_length_lt hbound
            (c := ⟨Obs.Names.«Lists::length<&[Field; 32]>», [_], _⟩)
            (hsubFam _ (by rw [hcalls]; simp)) (List.Mem.head _)
            (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) extRecsToLen hrepR)
        have hlenEqNat : (origs ++ auxs).length = rs.size := by
          have hfeq : ((origs ++ auxs).length : F) = (xsRec.length : F) :=
            Aiur.Value.field.inj (hlenFlat.symm.trans (hsame.symm.trans hlenRecsEq))
          have h1 : ((origs ++ auxs).length : F).val = (xsRec.length : F).val := congrArg ZMod.val hfeq
          rw [ZMod.val_natCast_of_lt (by omega : (origs ++ auxs).length < 18446744069414584321),
              ZMod.val_natCast_of_lt (by omega : xsRec.length < 18446744069414584321)] at h1
          exact h1.trans hlenR
        have hrepRecGen : RepList addrListEnum AddressRef _ xsRec _ :=
          repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) extRecsToGen hrepR
        have hgenAll := fun j slotAddr hj => by
          have hsc := extract_scoped_generated_recs_gen xsRec 0 (Heap.Extends.refl _) hrepRecGen
            (fun cl hc => hsubFam cl (by rw [hcalls]; simp [hc])) evGen j slotAddr hj
          simpa only [Nat.zero_add] using hsc
        exact ⟨_, _, _, _, _, vFlatLen, _, _, _, _, xsRec, origs, auxs,
          hrcClean, hlenR, hlenR ▸ hlenRecsLt, hlenFlat.trans (by rw [hlenEqNat]), hnamesR, hlenOrig, hlenEqNat,
          FlatValues.mono extRFToGen hfvRF,
          fun i entry hi => OriginalAt.mono extRFToGen (horigRF i entry hi),
          fun y hy => by rw [← hownerEq]; exact (hauxRF y hy).mono extRFToGen,
          hgenAll⟩

/-! ### Shared RawTm / `check_rec_motive` / `rec_major_pins` Extractors -/

private theorem majorKey_eq_of_eraseMeta_s4 {r : Ixon.Recursor} {a b : Expr .anon}
    (hem : a.eraseMeta = b.eraseMeta) : majorKey r a = majorKey r b := by
  have hstrip : ∀ (n : Nat) (x y : Expr .anon),
      x.eraseMeta = y.eraseMeta →
      match x.stripPis n, y.stripPis n with
      | some (_, rx), some (_, ry) => rx.eraseMeta = ry.eraseMeta
      | none, none => True
      | _, _ => False := by
    intro n
    induction n with
    | zero => intro x y h; simpa [Expr.stripPis] using h
    | succ n ih =>
      intro x y h
      cases x <;> cases y <;> simp [Expr.eraseMeta] at h
      case forallE.forallE tx bx mx ty by_ my =>
        have h' := ih bx by_ h.2
        simp only [Expr.stripPis]
        cases h1 : bx.stripPis n <;> cases h2 : by_.stripPis n <;> simp [h1, h2] at h' ⊢
        exact h'
      all_goals simp [Expr.stripPis]
  have hfn : ∀ (x y : Expr .anon), x.eraseMeta = y.eraseMeta →
      x.getAppFn.eraseMeta = y.getAppFn.eraseMeta := by
    intro x y h
    induction x generalizing y with
    | app f a ihf _ =>
      cases y with
      | app f' a' => simp only [Expr.eraseMeta, Expr.app.injEq] at h; exact ihf f' h.1
      | _ => simp [Expr.eraseMeta] at h
    | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ =>
      cases y <;> simp [Expr.eraseMeta] at h
      all_goals simp [Expr.getAppFn, Expr.eraseMeta, h]
  unfold majorKey binderDom headKey
  have hs := hstrip (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat) a b hem
  cases h1 : a.stripPis (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat) <;>
    cases h2 : b.stripPis (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat) <;>
    simp [h1, h2] at hs ⊢
  case some.some p1 p2 =>
    rcases p1 with ⟨_, ra⟩; rcases p2 with ⟨_, rb⟩
    cases ra <;> cases rb <;> simp [Expr.eraseMeta] at hs ⊢
    case forallE.forallE da _ _ db _ _ =>
      have hf := hfn da db hs.1
      cases hfa : da.getAppFn <;> cases hfb : db.getAppFn <;> simp [hfa, hfb, Expr.eraseMeta] at hf ⊢
      exact hf.1

private theorem majorKey_posOf_eq_s4 {r : Ixon.Recursor} {ps : List LevelParam} {e : Expr .anon} :
    majorKey r (Core.posOf ps e) = majorKey r e := by
  have hstrip : ∀ (n : Nat) (x : Expr .anon),
      match (Core.posOf ps x).stripPis n, x.stripPis n with
      | some (_, r1), some (_, r2) => r1 = Core.posOf ps r2
      | none, none => True
      | _, _ => False := by
    intro n
    induction n with
    | zero => intro x; simp [Expr.stripPis]
    | succ n ih =>
      intro x
      cases x with
      | forallE t b bm =>
        have h' := ih b
        simp only [Core.posOf, Expr.instantiateLevelParams, Expr.stripPis] at h' ⊢
        cases h1 : (b.instantiateLevelParams ps (Core.posLevels ps)).stripPis n <;>
          cases h2 : b.stripPis n <;> simp [h1, h2] at h' ⊢
        exact h'
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ =>
        simp [Core.posOf, Expr.instantiateLevelParams, Expr.stripPis]
  have hfn : ∀ (x : Expr .anon), (Core.posOf ps x).getAppFn = Core.posOf ps x.getAppFn := by
    intro x
    induction x with
    | app f a ihf _ => simpa [Core.posOf, Expr.instantiateLevelParams, Expr.getAppFn] using ihf
    | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
  unfold majorKey binderDom headKey
  have hs := hstrip (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat) e
  cases h1 : (Core.posOf ps e).stripPis (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat) <;>
    cases h2 : e.stripPis (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat) <;>
    simp [h1, h2] at hs ⊢
  case some.some p1 p2 =>
    rcases p1 with ⟨_, r1⟩; rcases p2 with ⟨_, r2⟩
    subst hs
    cases r2 with
    | forallE d _ _ =>
      simp only [Core.posOf, Expr.instantiateLevelParams, Option.bind_some]
      have hf := hfn d
      simp only [Core.posOf] at hf
      rw [hf]
      cases d.getAppFn <;> simp [Expr.instantiateLevelParams]
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [Core.posOf, Expr.instantiateLevelParams]

private theorem evalBinOp_add_nat_s4 {a b : Nat} {v : SV}
    (hop : evalBinOp .add (.field (a : F)) (.field (b : F)) = .ok v) :
    v = .field ((a + b : Nat) : F) := by
  simp only [evalBinOp, Except.ok.injEq] at hop
  rw [← hop]; push_cast; rfl

private theorem evalBinOp_sub_nat_s4 {a b : Nat} {v : SV}
    (hle : b ≤ a) (hop : evalBinOp .sub (.field (a : F)) (.field (b : F)) = .ok v) :
    v = .field ((a - b : Nat) : F) := by
  simp only [evalBinOp, Except.ok.injEq] at hop
  rw [← hop, Nat.cast_sub hle]

private theorem getAppFn_mkAppN_s4 : ∀ (h : Expr .anon) (args : List (Expr .anon)),
    (Expr.mkAppN h args).getAppFn = h.getAppFn
  | _, [] => rfl
  | h, a :: rest => getAppFn_mkAppN_s4 (.app h a) rest

private theorem rawTm_const_of_load_s4 {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {R E : KExpr} {p ap lsp : SV}
    (rep : Decl.RawTm κ d Γ h k R E p)
    (ld : loadValue h p = .ok (.construct Core.kexprEnum "Const" [ap, lsp])) :
    ∃ a ls,
      R = .const (κ (ixAddr a)) ls ∧
      Bytes.RepAddressRef addrTy h a ap := by
  cases rep with
  | const cell ra _ _ =>
    obtain ⟨-, hxs⟩ := Core.load_cell cell ld
    injection hxs with h1 hxs; injection hxs with h2
    subst h1 h2
    exact ⟨_, _, rfl, ra⟩
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | app cell _ _
  | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _ | litNat cell _ _
  | litStr cell _ _ | proj cell _ _ =>
    exact (Core.load_cell_ne cell ld (by decide)).elim

private theorem rawTm_bvar_of_load_s4 {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {R E : KExpr} {p iv : SV}
    (rep : Decl.RawTm κ 0 Γ h k R E p)
    (ld : loadValue h p = .ok (.construct Core.kexprEnum "BVar" [iv])) :
    ∃ i : F, iv = .field i ∧ i.val < 9223372036854775808 ∧ i.val < k ∧ R = .bvar i.val := by
  cases rep with
  | bvarLocal cell hsm hlt =>
    obtain ⟨-, hxs⟩ := Core.load_cell cell ld
    injection hxs with h1
    subst h1
    exact ⟨_, rfl, hsm, hlt, rfl⟩
  | bvarFree _ _ _ hd => omega
  | sort cell _ _ | const cell _ _ _ | app cell _ _ | lam cell _ _ _
  | forallE cell _ _ _ | letE cell _ _ _ | litNat cell _ _ | litStr cell _ _ | proj cell _ _ =>
    exact (Core.load_cell_ne cell ld (by decide)).elim

/-- Extracts `aTarget` and `majorKey r R = some (keyOf t (ixAddr aTarget))` directly from
`KernelModeled::rec_major_pins` on a `Decl.RawTm` representation (requiring no `letFree`). -/
theorem rec_major_pins_rawTm_majorKey {t : RoleTable} {Γ : Nat → KExpr}
    {r : Ixon.Recursor} {R E : Expr .anon} {rP ni : Nat}
    {ty target actualLevels pins : SV} {h h₁ : Heap F} {cs : List (Call F)}
    (hrP : rP = r.params.toNat + r.motives.toNat + r.minors.toNat)
    (hni : ni = r.indices.toNat)
    (hbound : rP + ni < 18446744069414584321)
    (hrep : Decl.RawTm (Core.keyOf t) 0 Γ h 0 R E ty)
    (ev : ObsFn W "KernelModeled::rec_major_pins"
      [ty, .field (rP : F), .field (ni : F)] h (.tuple [target, actualLevels, pins]) h₁ cs) :
    ∃ aTarget : ByteAddr,
      Bytes.RepAddressRef addrTy h₁ aTarget target ∧
      majorKey r R = some (keyOf t (ixAddr aTarget)) := by
  match Obs.«KernelModeled::rec_major_pins».obs ev with
  | .run (op37 := op_mi) (ev14 := ev_peel) (ld51 := ld_fa) (ev89 := ev_sp) (ld122 := ld_c)
      (ev157 := ev_ci) (ev270 := ev_len) (ev324 := ev_drop) (ev309 := ev_idx)
      (he359 := hr) (ev399 := ev_take) (ev385 := ev_low) (he423 := hh) .. =>
    subst hh
    injection hr with htl
    simp only [List.cons.injEq, and_true] at htl
    obtain ⟨rfl, rfl, rfl⟩ := htl
    have hv_mi := evalBinOp_add_nat_s4 op_mi
    rw [hv_mi] at ev_peel
    obtain ⟨hEqPeel, rbs, _, rem, _, hstrip, _, hrem⟩ :=
      Decl.peel_n_foralls_rawTm_bounded (rP + ni) (by omega) hrep ev_peel
    subst hEqPeel
    rw [Nat.zero_add] at hrem
    obtain ⟨dom, body, _, _, _, _, rfl, _, hdom, _, _⟩ := hrem.forallE_of_load' ld_fa
    obtain ⟨hd, sp, Rh, _, Ras, _, htup, hRh, _, _, hdom_eq, _, _⟩ :=
      Decl.collect_spine_rawTm_spec hdom ev_sp
    injection htup with hl; injection hl with h1 hl; injection hl with h2; subst h1 h2
    obtain ⟨a_ind, lvls, rfl, ha_ind⟩ := rawTm_const_of_load_s4 hRh ld_c
    have ext : Heap.Extends _ h₁ :=
      ev_ci.heap_extends.trans <| ev_len.heap_extends.trans <| ev_drop.heap_extends.trans <|
        ev_idx.heap_extends.trans <| ev_take.heap_extends.trans ev_low.heap_extends
    refine ⟨a_ind, Bytes.repAddressRef_heapMono₂ addrTy ext ha_ind, ?_⟩
    have hfn : dom.getAppFn = .const (Core.keyOf t (ixAddr a_ind)) lvls := by
      rw [hdom_eq, getAppFn_mkAppN_s4]; rfl
    unfold majorKey binderDom headKey
    rw [← hrP, ← hni, hstrip]
    simp only [Option.bind_some, hfn, LoadedReads.keyOf_eq]

/-- Extracts from `KernelModeled::check_rec_motive` on a `Decl.RawTm` representation that:
1. `R` peels `depth` leading foralls (`R.stripPis depth = some (bs, concl)`),
2. `concl.getAppFn = .bvar (depth - 1 - mpos)` (when `1 ≤ depth`, `mpos < depth`, `depth < 2^32`). -/
theorem check_rec_motive_rawTm_spec {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {R E : KExpr} {x_ty r : SV} {depth mpos : Nat} {h h' : Heap F} {cs : List (Call F)}
    (hdepth : 1 ≤ depth) (hmpos : mpos < depth) (hbound : depth < 18446744069414584321)
    (hrep : Decl.RawTm κ 0 Γ h 0 R E x_ty)
    (ev : ObsFn W "KernelModeled::check_rec_motive"
      [x_ty, .field (depth : F), .field (mpos : F)] h r h' cs) :
    ∃ bs concl,
      R.stripPis depth = some (bs, concl) ∧
      concl.getAppFn = .bvar (depth - 1 - mpos) := by
  match Obs.«KernelModeled::check_rec_motive».obs ev with
  | .run (ev14 := evp) (ev44 := evsp) (ld78 := ldb) (op132 := op1) (op124 := op2) (heq135 := heqj) .. =>
    obtain ⟨hh, rbs, _, rbody, _, hstrip, _, hrbody⟩ :=
      Decl.peel_n_foralls_rawTm_bounded depth hbound hrep evp
    subst hh
    obtain ⟨hd, sp, Rh, _, Ras, _, htup, hRh, _, _, hrbody_eq, _, _⟩ :=
      Decl.collect_spine_rawTm_spec hrbody evsp
    injection htup with hl; injection hl with h1 hl; injection hl with h2; subst h1 h2
    obtain ⟨iv, hivEq, _, _, hRhEq⟩ := rawTm_bvar_of_load_s4 hRh ldb
    have hop1 := evalBinOp_sub_nat_s4 (by omega) op1
    rw [hop1] at op2
    have hop2 := evalBinOp_sub_nat_s4 (Nat.le_sub_one_of_lt hmpos) op2
    rw [hivEq] at heqj
    have hfeq : iv = ((depth - 1 - mpos : Nat) : F) := Aiur.Value.field.inj (heqj.trans hop2)
    have hvalEq : iv.val = depth - 1 - mpos := by
      rw [hfeq, ZMod.val_natCast_of_lt (by omega : depth - 1 - mpos < 18446744069414584321)]
    refine ⟨rbs, rbody, hstrip, ?_⟩
    rw [hrbody_eq, getAppFn_mkAppN_s4, hRhEq, hvalEq]; rfl

private theorem stripPis_eq_of_eraseMeta_s4 :
    ∀ (n : Nat) {a b : Expr .anon} {bsa : List (Expr .anon × BinderMeta)} {ra : Expr .anon},
      a.eraseMeta = b.eraseMeta →
      a.stripPis n = some (bsa, ra) →
      ∃ bsb rb, b.stripPis n = some (bsb, rb) ∧ ra.eraseMeta = rb.eraseMeta
  | 0, a, b, bsa, ra, hem, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], b, rfl, hem⟩
  | n + 1, .forallE ta ba ma, b, bsa, ra, hem, h => by
    cases b with
    | forallE tb bb mb =>
      simp only [Expr.eraseMeta, Expr.forallE.injEq] at hem
      simp only [Expr.stripPis, Option.map_eq_some_iff] at h
      obtain ⟨⟨bsa', ra'⟩, hst, hmk⟩ := h
      simp only [Prod.mk.injEq] at hmk
      obtain ⟨rfl, rfl⟩ := hmk
      obtain ⟨bsb', rb', hstB, hemB⟩ := stripPis_eq_of_eraseMeta_s4 n hem.2.1 hst
      exact ⟨(tb, mb) :: bsb', rb', by simp [Expr.stripPis, hstB], hemB⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ => simp [Expr.eraseMeta] at hem
  | _ + 1, .bvar _, _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, _, h | _ + 1, .sort _, _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, _, h | _ + 1, .app _ _, _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, _, h | _ + 1, .lit _, _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, _, h => by
    simp [Expr.stripPis] at h

private theorem getAppFn_bvar_of_eraseMeta_s4 {a b : Expr .anon} {k : Nat}
    (hem : a.eraseMeta = b.eraseMeta) (hfn : a.getAppFn = .bvar k) :
    b.getAppFn = .bvar k := by
  induction a generalizing b with
  | app f x ihf _ =>
    cases b with
    | app f' x' =>
      simp only [Expr.eraseMeta, Expr.app.injEq] at hem
      exact ihf (b := f') hem.1 hfn
    | _ => simp [Expr.eraseMeta] at hem
  | bvar i =>
    cases b with
    | bvar j =>
      simp only [Expr.eraseMeta, Expr.bvar.injEq] at hem
      subst hem
      exact hfn
    | _ => simp [Expr.eraseMeta] at hem
  | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    simp [Expr.getAppFn] at hfn

private theorem stripPis_posOf_inv_s4 {ps : List LevelParam} :
    ∀ (n : Nat) {e : Expr .anon} {bs : List (Expr .anon × BinderMeta)} {r : Expr .anon},
      (Core.posOf ps e).stripPis n = some (bs, r) →
      ∃ bs' r', e.stripPis n = some (bs', r') ∧ r = Core.posOf ps r'
  | 0, e, bs, r, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], e, rfl, rfl⟩
  | n + 1, .forallE t b bm, bs, r, h => by
    simp only [Core.posOf, Expr.instantiateLevelParams, Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs1, r1⟩, hst, hmk⟩ := h
    simp only [Prod.mk.injEq] at hmk
    obtain ⟨rfl, rfl⟩ := hmk
    obtain ⟨bs', r', hst', hr'⟩ := stripPis_posOf_inv_s4 n (e := b) hst
    exact ⟨(t, bm) :: bs', r', by simp [Expr.stripPis, hst'], hr'⟩
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    simp [Core.posOf, Expr.instantiateLevelParams, Expr.stripPis] at h

private theorem getAppFn_bvar_of_posOf_s4 {ps : List LevelParam} {e : Expr .anon} {k : Nat}
    (hfn : (Core.posOf ps e).getAppFn = .bvar k) : e.getAppFn = .bvar k := by
  induction e with
  | app f a ihf _ =>
    simp only [Core.posOf, Expr.instantiateLevelParams, Expr.getAppFn] at hfn ⊢
    exact ihf hfn
  | bvar i =>
    simpa [Core.posOf, Expr.instantiateLevelParams, Expr.getAppFn] using hfn
  | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    simp [Core.posOf, Expr.instantiateLevelParams, Expr.getAppFn] at hfn

private theorem stripPis_nonForall_add_none_s4 :
    ∀ (n k : Nat) {e : Expr .anon} {bs : List (Expr .anon × BinderMeta)} {r : Expr .anon},
      0 < k →
      e.stripPis n = some (bs, r) →
      (∀ t b m, r ≠ .forallE t b m) →
      e.stripPis (n + k) = none
  | 0, k, e, bs, r, hk, h, hnf => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    cases k with
    | zero => omega
    | succ k' =>
      cases e with
      | forallE t b m => exact absurd rfl (hnf t b m)
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
  | n + 1, k, .forallE t b m, bs, r, hk, h, hnf => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', r'⟩, hst, hmk⟩ := h
    simp only [Prod.mk.injEq] at hmk
    obtain ⟨_, rfl⟩ := hmk
    have hnone := stripPis_nonForall_add_none_s4 n k hk hst hnf
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp [Expr.stripPis, hnone]
  | _ + 1, _, .bvar _, _, _, _, h, _ | _ + 1, _, .fvar _ _, _, _, _, h, _
  | _ + 1, _, .sort _, _, _, _, h, _ | _ + 1, _, .const _ _, _, _, _, h, _
  | _ + 1, _, .app _ _, _, _, _, h, _ | _ + 1, _, .lam _ _ _, _, _, _, h, _
  | _ + 1, _, .letE _ _ _ _, _, _, _, h, _ | _ + 1, _, .lit _, _, _, _, h, _
  | _ + 1, _, .proj _ _ _, _, _, _, h, _ => by simp [Expr.stripPis] at h

private theorem getAppFn_bvar_ne_forallE_s4 {e : Expr .anon} {k : Nat}
    (h : e.getAppFn = .bvar k) : ∀ t b m, e ≠ .forallE t b m := by
  intro t b m heq; subst heq; simp [Expr.getAppFn] at h

/-- Extracts from a `ScopedRecSlotGenFacts` slot `j` all raw recursor bounds, well-scoping of
`tyPs` (via `validate_expr_well_scoped_spec` + `Stage4Closure.read_recParam_bounds`), a
`Decl.RawTmExact` representation `R` with `R.eraseMeta = tyPs.eraseMeta`, the
`majorKey r tyPs = some (keyOf t (ixAddr aTarget))` pin, and the `check_rec_motive`
conclusion-head pin on `tyPs`. -/
private theorem slot_rawTm_and_motive_pins
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {clean ptrBlk locator originals flat own family count np bnl off : SV}
    {hStart hFamEnd : Heap F} {j : Nat} {slotAddr : ByteAddr}
    {r : Ixon.Recursor} {ps : List LevelParam} {tyId tyPs : Expr .anon} {entries : List SV}
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (hnc : ¬ View.HashedCollision { env := E₀ } [] calls)
    (ht : t.check = .ok ())
    (hrecRb : recordOf E₀ rb = some crb) (hmutsRb : crb.info = .muts rs)
    (hrsJ : rs[j]? = some (.recr r))
    (hrsSmall : rs.size < 2 ^ 39)
    (hcount : count = .field (rs.size : F))
    (hmemRb : recordOf E₀ (memberAddr rb j (.recr r)) = some (memberProjection rb j (.recr r)))
    (haddrJ : ixAddr slotAddr = memberAddr rb j (.recr r))
    (hfvStart : FlatValues hStart entries flat)
    (hlenPs : ps.length = r.lvls.toNat)
    (hpermPs : ps.Perm (List.range ps.length))
    (hreadId : (exprReader t (fun x => E₀.blobs.get? x) crb id (blockSelf t rb rs)).read r.typ = .ok tyId)
    (hreadPs : (exprReader t (fun x => E₀.blobs.get? x) crb (Ix.Kernel.Reader.recParam ps)
      (blockSelf t rb rs)).read r.typ = .ok tyPs)
    (hslot : ScopedRecSlotGenFacts calls clean ptrBlk locator originals flat own family count np bnl off
      j slotAddr hStart hFamEnd) :
    r.lvls.toNat < 4294967296 ∧
    r.params.toNat < 72057594037927936 ∧
    r.indices.toNat < 72057594037927936 ∧
    r.motives.toNat < 72057594037927936 ∧
    r.minors.toNat < 72057594037927936 ∧
    np = .field (r.params.toNat : F) ∧
    r.motives.toNat = rs.size ∧
    tyPs.looseBVarsBounded 0 = true ∧
    tyPs.allLevelParamsDefined ps = true ∧
    (∃ bs concl,
      tyPs.stripPis (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat + 1) =
        some (bs, concl) ∧
      concl.getAppFn = .bvar (r.motives.toNat + r.minors.toNat + r.indices.toNat - j)) ∧
    ∃ (expected aux args levels target : SV) (m₁ m₃ m₄ h₁ h₂ : Heap F) (aTarget : ByteAddr),
      Heap.Extends hStart m₁ ∧ Heap.Extends m₁ m₃ ∧ Heap.Extends m₃ h₁ ∧
      Heap.Extends h₁ h₂ ∧ Heap.Extends h₂ m₄ ∧ Heap.Extends m₄ hFamEnd ∧
      entries[j]? = some (.tuple [expected, aux, args, levels]) ∧
      Bytes.RepAddressRef addrTy h₁ aTarget target ∧
      Observed "Bytes::address_eq" [target, expected] h₁ (.field 1) h₂ ∧
      majorKey r tyPs = some (keyOf t (ixAddr aTarget)) := by
  have hjLt : j < rs.size := (Array.getElem?_eq_some_iff.mp hrsJ).1
  have hjU64 : j.toUInt64.toNat = j := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨ptr, x, h, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, ci, nlV, tyV, niV, nminV, rulesV, ownerV,
    expected, aux, args, levels, _, _, _, _, _, _, _, _, _, _, _,
    csCi, csHdr, csMaj, _, hExt₀, haddr, hsubCi, evCi, hldCi, hciEq, hsubHdr, ⟨rHdr, evHdr⟩, _,
    hsel, _, _, hmaj, hpar, _, hex6, hbuild, _, hgen, hexEnd⟩ := hslot
  have hrecJ : recordOf E₀ (ixAddr slotAddr) = some (memberProjection rb j (.recr r)) := by
    rw [haddrJ]; exact hmemRb
  -- Decode `Ingress::get_ci` on `slotAddr`
  have hbdCi := RomBound.bounded_mono hbound hsubCi
  have hncCi : ¬ View.HashedCollision { env := E₀ } [] csCi := fun hc =>
    hnc (Claim.hashedCollision_mono hsubCi hc)
  obtain ⟨_, dataCi, cCi, _, hhCi, hkeyCi, hdeCi, _, _, hhpCi, hrawCi⟩ :=
    Ingress.get_ci_spec hbdCi haddr evCi
  have hcCiEq : cCi = memberProjection rb j (.recr r) :=
    hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecJ)
      (Core.hashed_mono hsubCi hhCi) hkeyCi hdeCi
  subst cCi
  simp only [Ingress.GetCIRawResult, memberProjection] at hrawCi
  obtain ⟨_, payB, cB, msB, rB, vB, inB, keyB, deB, _, infB, memB, actB, repB⟩ := hrawCi
  have hcBEq := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecRb)
    (Core.hashed_mono hsubCi inB) keyB deB
  subst cB
  have hmsBEq := Ixon.ConstantInfo.muts.inj (infB.symm.trans hmutsRb)
  subst msB
  rw [hjU64, Array.getElem?_toList, hrsJ] at memB
  have hrBEq := Ixon.MutConst.recr.inj (Option.some.inj memB)
  subst rB
  have hvBEq := Except.ok.inj (actB.symm.trans hldCi)
  subst vB
  obtain ⟨hrLvls, hrParams, hrIndices, hrMotives, hrMinors, _, tyPtrB, _, _, _, _, _, hshB, hrawTyB, _⟩ := repB
  rw [hciEq] at hshB
  have hfB := (Aiur.Value.construct.inj hshB).2.2
  simp only [List.cons.injEq] at hfB
  obtain ⟨rfl, rfl, hnpEq, rfl, hcntEq, rfl, _⟩ := hfB
  have hmotEqSize : r.motives.toNat = rs.size := by
    have hfeq : (r.motives.toNat : F) = (rs.size : F) :=
      Aiur.Value.field.inj (hcntEq.symm.trans hcount)
    have hv := congrArg ZMod.val hfeq
    rw [ZMod.val_natCast_of_lt (by omega : r.motives.toNat < 18446744069414584321),
        ZMod.val_natCast_of_lt (by omega : rs.size < 18446744069414584321)] at hv
    exact hv
  -- Unpack `KernelModeled::check_generated_header` to get `validate_expr_well_scoped` + `check_rec_motive`
  match Obs.«KernelModeled::check_generated_header».obs evHdr with
  | .run (m_szntdslr := hPreScope) (hv_zoyjsilb := shapeH) (ev_fwmeaddx := ownerEqH) (ev_szazyqwh := fromAddrH)
      (ev_tafvrboq := targetEqH) (heq_zznrrnfa := rpEqH) (heq_japapzov := nmotEqH)
      (op_kuqwcmna := opM1) (op_uhdhqpup := opM2) (op_tgmrqnuk := opM3) (op_hhjvfdnb := opM4)
      (op_loulnedk := opM5) (ev_iiwjbhsh := evMotive) (ev_fsttmrab := evCarriers)
      (ev_wpzdvuuy := evScope) (hc_sgljalbe := hcsHdr) .. =>
    have hfH := (Aiur.Value.construct.inj (hciEq.symm.trans shapeH)).2.2
    simp only [List.cons.injEq] at hfH
    obtain ⟨hnlH, htyH, hrpH, hniH, hnmotH, hnminH, _, _, _, _, hslotH, _⟩ := hfH
    -- Check `validate_expr_well_scoped` on `tyId` and transport to `tyPs`
    rw [← hnlH, ← htyH] at evScope
    have hcallScope : (⟨"KernelCheck::validate_expr_well_scoped",
        [tyV, .field 0, .field (r.lvls.toNat : F)], hPreScope⟩ : Call F) ∈ calls :=
      hsubHdr _ (by rw [hcsHdr, ← hnlH, ← htyH]; simp)
    have extScope : Heap.Extends m₁ _ :=
      ownerEqH.heap_extends.trans <| fromAddrH.heap_extends.trans <| targetEqH.heap_extends.trans <|
        evMotive.heap_extends.trans evCarriers.heap_extends
    obtain ⟨_, hbdId, hdefId⟩ :=
      Assembly.validate_expr_well_scoped_spec hbound hrLvls hrawTyB extScope hreadId evScope hcallScope
    obtain ⟨hbdPs, hdefPs⟩ := read_recParam_bounds hreadPs hreadId hbdId (hlenPs ▸ hdefId)
    -- Build `Decl.RawTmExact` for `tyV` at `ps` via `toRawTmExactTrace_of_blobAgreement`
    have hagree := LoadedReads.blobReadAgreement_of_noCollision hncCi hhpCi t
    have hself_nil : ∀ i x m k, ([] : List _root_.Address)[i]? = some x →
        (blockSelf t rb rs) i = some m → m = .ok k → k = Core.keyOf t x :=
      fun _ _ _ _ hx => by simp at hx
    obtain ⟨hctxEq, htblEq⟩ := Ingress.memberReader_mk'_eq (readCtx t (fun x => E₀.blobs.get? x))
      crb (Ix.Kernel.Reader.recParam ps) (blockSelf t rb rs)
    have hreadPs' : Ix.Kernel.Reader.convExpr
        (Ix.Kernel.Reader.MemberReader.mk' (readCtx t (fun x => E₀.blobs.get? x)) crb
          (Ix.Kernel.Reader.recParam ps) (blockSelf t rb rs)).ecx
        (Ingress.buildShareTbl
          (Ix.Kernel.Reader.MemberReader.mk' (readCtx t (fun x => E₀.blobs.get? x)) crb
            (Ix.Kernel.Reader.recParam ps) (blockSelf t rb rs)).ecx
          (crb.sharing.toList.take crb.sharing.toList.length)) r.typ = .ok tyPs := by
      unfold exprReader Ix.Kernel.Reader.MemberReader.read at hreadPs
      rw [hctxEq, htblEq, ← List.take_length (l := crb.sharing.toList)] at hreadPs
      simpa only [hctxEq] using hreadPs
    obtain ⟨R', E', _, hrepAll, _, htraceR⟩ :=
      hrawTyB.toRawTmExactTrace_of_blobAgreement (κ := Core.keyOf t) (ps := ps)
        hpermPs (hlenPs ▸ hrLvls) (by rw [hctxEq]) (by rw [hctxEq])
        (by rw [hctxEq]; exact LoadedReads.readCtx_keyAt_inv ht (fun x => E₀.blobs.get? x))
        hself_nil (by rw [hctxEq]; exact hagree)
        (Nat.le_refl _) (Nat.min_le_right _ _) hreadPs' hbdPs hdefPs
    have hRawM1 : Decl.RawTmExact (Core.keyOf t) 0 (fun _ => .sort .zero) m₁ 0
        (Core.posOf ps R') (Core.posOf ps E') tyV :=
      hrepAll 0 (fun _ => .sort .zero)
    obtain ⟨plan, hplan⟩ := binderPlan hRawM1
    have htr0 := htraceR plan hplan []
    rw [List.append_nil] at htr0
    have hRem : R'.eraseMeta = tyPs.eraseMeta :=
      Ingress.applyRawBinderTrace_eraseMeta tyPs htr0
    -- Extract `check_rec_motive` on `tyPs`
    have hmotPins : ∃ bs concl,
        tyPs.stripPis (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat + 1) =
          some (bs, concl) ∧
        concl.getAppFn = .bvar (r.motives.toNat + r.minors.toNat + r.indices.toNat - j) := by
      have extMot : Heap.Extends m₁ _ :=
        ownerEqH.heap_extends.trans (fromAddrH.heap_extends.trans targetEqH.heap_extends)
      rw [← htyH] at evMotive
      rw [hnpEq] at opM1 opM5
      rw [← hnmotH, hcntEq] at opM1
      rw [← hnminH] at opM2
      rw [← hniH] at opM3
      have hm1 := evalBinOp_add_nat_s4 opM1; rw [hm1] at opM2
      have hm2 := evalBinOp_add_nat_s4 opM2; rw [hm2] at opM3
      have hm3 := evalBinOp_add_nat_s4 opM3; rw [hm3] at opM4
      have hm4 := evalBinOp_add_nat_s4 (b := 1) opM4; rw [hm4] at evMotive
      have hm5 := evalBinOp_add_nat_s4 opM5; rw [hm5] at evMotive
      obtain ⟨rbsP, rconclP, hstRP, hfnRP⟩ := check_rec_motive_rawTm_spec
        (by omega) (by omega) (by omega) (hRawM1.toRawTm.mono extMot) evMotive
      obtain ⟨rbs, rconcl, hstR, hrP_eq⟩ := stripPis_posOf_inv_s4 _ hstRP
      rw [hrP_eq] at hfnRP
      have hfnR := getAppFn_bvar_of_posOf_s4 hfnRP
      obtain ⟨bs, concl, hstTy, hemConcl⟩ := stripPis_eq_of_eraseMeta_s4 _ hRem hstR
      refine ⟨bs, concl, hstTy, ?_⟩
      have hfnTy := getAppFn_bvar_of_eraseMeta_s4 hemConcl hfnR
      have hsubEq :
          r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat + 1 - 1 -
            (r.params.toNat + j) =
          r.motives.toNat + r.minors.toNat + r.indices.toNat - j := by omega
      rwa [hsubEq] at hfnTy
    -- Extract `majorKey r tyPs = some (keyOf t (ixAddr aTarget))` from `hmaj`
    obtain ⟨evSelCs, evSel⟩ := hsel
    have extStartM2 : Heap.Extends hStart m₂ :=
      hExt₀.trans (evCi.heap_extends.trans evHdr.heap_extends)
    have hitemJ : entries[j]? = some (.tuple [expected, aux, args, levels]) :=
      FlatValues.atIndex (FlatValues.mono extStartM2 hfvStart) (by omega) evSel
    obtain ⟨s1, rP_sv, mm, target, actualLevels, pins, lowered, h₁, h₂, h₃, h₄, csP, csL, csLo,
      op1, op2, _, evPins, evEq, _, evLvls, _, _, evLow, hbranch⟩ := hmaj
    rw [hnpEq, hcntEq] at op1
    have hs1 := evalBinOp_add_nat_s4 op1; subst hs1
    have hrP := evalBinOp_add_nat_s4 op2; subst hrP
    have extM1M3 : Heap.Extends m₁ m₃ := evHdr.heap_extends.trans evSel.heap_extends
    obtain ⟨aTarget, haTarget, hmajRP⟩ :=
      rec_major_pins_rawTm_majorKey rfl rfl (by omega) (hRawM1.toRawTm.mono extM1M3) evPins
    have hmajTyPs : majorKey r tyPs = some (keyOf t (ixAddr aTarget)) := by
      rw [← majorKey_eq_of_eraseMeta_s4 hRem, ← majorKey_posOf_eq_s4 (ps := ps)]
      exact hmajRP
    have extH2M4 : Heap.Extends h₂ m₄ := by
      have ext4 : Heap.Extends h₄ m₄ := by
        rcases hbranch with ⟨_, _, _, _, evB⟩ | ⟨_, _, _, evZ⟩
        · exact evB.heap_extends
        · exact evZ.heap_extends
      exact evLvls.heap_extends.trans (evLow.heap_extends.trans ext4)
    have extM4End : Heap.Extends m₄ hFamEnd := by
      obtain ⟨_, evPar⟩ := hpar
      obtain ⟨_, evBld⟩ := hbuild
      obtain ⟨_, _, _, _, _, he1, ⟨_, _, _, _, evM, he2⟩, ⟨_, _, _, _, _, _, evP⟩, _, he3⟩ :=
        hgen.toScopedCanonicalRulesFacts
      exact evPar.heap_extends.trans <| hex6.trans <| evBld.heap_extends.trans <|
        he1.trans <| evM.heap_extends.trans <| he2.trans <| evP.heap_extends.trans <|
          he3.trans hexEnd
    obtain ⟨_, evEqObs⟩ := evEq
    exact ⟨hrLvls, hrParams, hrIndices, hrMotives, hrMinors, hnpEq, hmotEqSize, hbdPs, hdefPs,
      hmotPins, expected, aux, args, levels, target, m₁, m₃, m₄, h₁, h₂, aTarget,
      hExt₀.trans evCi.heap_extends, extM1M3, evPins.heap_extends, evEqObs.heap_extends,
      extH2M4, extM4End, hitemJ, haTarget, ⟨_, evEqObs⟩, hmajTyPs⟩

/-- Auxiliary target agreement (`hauxTargetAgree`) on the shared `check_family` trace:
for EVERY recursor slot `j < rs.size`, `Declared.Target` on the shared `check_family` flattened
class list `origs ++ auxs` agrees with the recursor type's `majorKey` projection (`ip = ipM`). -/
theorem ordinaryStage4_hauxTargetAgree_shared
    {calls csFam : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c crb : Ixon.Constant}
    {members rs : Array Ixon.MutConst} {lim : Option Nat}
    {b₀ bRec : ByteAddr} {rcBlk ptrBlk locator famOut : SV}
    {hMid hFamEnd : Heap F}
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (hnc : ¬ View.HashedCollision { env := E₀ } [] calls)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hsubFam : ∀ cl ∈ csFam, cl ∈ calls)
    (hownerRef : AddressRef hMid b₀ ptrBlk)
    (hrecRef : AddressRef hMid bRec locator)
    (hownerEq : ixAddr b₀ = A) (hrecEq : ixAddr bRec = rb)
    (hrcRep : Core.RCRep t lim hMid rcBlk)
    (hrecA : recordOf E₀ A = some c) (hmutsA : c.info = .muts members)
    (honlyI : ∀ m ∈ members.toList, ∃ ind, m = .indc ind)
    (hrecRb : recordOf E₀ rb = some crb) (hmutsRb : crb.info = .muts rs)
    (hmemRb : ∀ i m, rs[i]? = some m → recordOf E₀ (memberAddr rb i m) = some (memberProjection rb i m))
    (obsFam : ObsFn W "KernelModeled::check_family" [rcBlk, ptrBlk, locator] hMid famOut hFamEnd csFam) :
    ∃ (entries : List SV),
      entries.length = rs.size ∧
      ∀ (j : Nat) (r : Ixon.Recursor) (ip ipM : Ixon.InductiveProj)
        (item : SV) (tyP : Expr .anon) (aM : _root_.Address) (cM : Ixon.Constant),
        rs[j]? = some (.recr r) →
        entries[j]? = some item →
        Declared.Target calls hFamEnd item r ip →
        (exprReader t (fun x => E₀.blobs.get? x) crb id (blockSelf t rb rs)).read r.typ = .ok tyP →
        majorKey r tyP = some (keyOf t aM) →
        recordOf E₀ aM = some cM → cM.info = .iPrj ipM →
        ip = ipM := by
  obtain ⟨clean, originals, flat, own, family, count, np, bnl, off, hStart, xsRec, origs, auxs,
    _, hxsLen, hrsSmall, hcount, hxsNames, _, hentLen, hfvStart, horig, hauxNB, hslots⟩ :=
    check_family_slots_and_entries hS hbound hsubFam hownerRef hrecRef hownerEq hrecEq hrcRep
      hrecA hmutsA honlyI hrecRb hmutsRb obsFam
  refine ⟨origs ++ auxs, hentLen, fun j r ip ipM item tyP aM cM hrsJ hentJ htgt hread hmajM hrecM hcM => ?_⟩
  have hjLt : j < rs.size := (Array.getElem?_eq_some_iff.mp hrsJ).1
  have hjXs : j < xsRec.length := hxsLen.symm ▸ hjLt
  have haddrJ : ixAddr (xsRec[j]'hjXs) = memberAddr rb j (.recr r) := by
    have h1 := congrArg (fun l => l[j]?) hxsNames
    rw [List.getElem?_map, List.getElem?_eq_getElem hjXs, List.getElem?_mapIdx,
      Array.getElem?_toList, hrsJ] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    exact h1
  have hrecParamId : Ix.Kernel.Reader.recParam (List.range r.lvls.toNat) = id := by
    funext u
    simp only [Ix.Kernel.Reader.recParam, List.getD_eq_getElem?_getD, id_eq]
    by_cases hu : u < r.lvls.toNat
    · simp [List.getElem?_range hu]
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, expected, aux, args, levels, target, _, _, _, h₁, h₂, aTarget,
    _, _, _, ext12, ext24, ext4End, hitemJ, haTarget, heqObs, hmajTarget⟩ :=
    slot_rawTm_and_motive_pins hS hbound hnc ht hrecRb hmutsRb hrsJ hrsSmall hcount
      (hmemRb j (.recr r) hrsJ) haddrJ hfvStart List.length_range (by simp)
      hread (by simpa only [hrecParamId] using hread)
      (hslots j (xsRec[j]'hjXs) (List.getElem?_eq_getElem hjXs))
  have hitemEq : item = .tuple [expected, aux, args, levels] :=
    Option.some.inj (hentJ.symm.trans hitemJ)
  subst hitemEq
  obtain ⟨aExp, exp', aux', args', lvls', _, raw, c', cb, ms, ind,
    htup, haExpEnd, hhRaw, hdigRaw, hdeRaw, hinfoC, hrestTgt⟩ := htgt
  injection htup with htl
  simp only [List.cons.injEq, and_true] at htl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := htl
  have ext1End : Heap.Extends h₁ hFamEnd := ext12.trans (ext24.trans ext4End)
  have haExpH1 : Bytes.RepAddressRef addrTy h₁ aExp expected := by
    obtain ⟨_, evEq⟩ := heqObs
    have hld : ∃ v, loadValue h₁ expected = .ok v := by
      match Obs.«Bytes::address_eq».obs evEq with
      | .n0 (ld23 := ldE) .. | .other (ld23 := ldE) .. => exact ⟨_, ldE⟩
    obtain ⟨v, ldE⟩ := hld
    obtain ⟨ptrE, cellE, hptrEq, hgetEnd, hrepAddr⟩ := haExpEnd
    subst hptrEq
    cases hget1 : h₁[ptrE]? with
    | none => simp [loadValue, hget1] at ldE
    | some u =>
      have hu := Option.some.inj ((ext1End.getElem?_eq hget1).symm.trans hgetEnd)
      subst u
      exact ⟨ptrE, cellE, rfl, hget1, hrepAddr⟩
  exact auxTargetAgree_of_expected_pin htwf hS rfl
    ⟨aExp, expected, aux, args, levels, _, raw, c', cb, ms, ind,
      rfl, haExpEnd, hhRaw, hdigRaw, hdeRaw, hinfoC, hrestTgt⟩
    haTarget haExpH1 (fun a' ha' => IxVMRep.repAddressRef_det U32.Goldilocks.compatible ha' haExpEnd)
    heqObs hmajTarget hmajM hrecM hcM

/-! ### Primary Target Order (`hown`) from `OriginalPrefix` + `AuxNonBlock` -/

private theorem recTargetOf_of_majorKey_s4 {names : List (Key .anon)} {r : Ixon.Recursor}
    {mI : Nat} {ty : Expr .anon} {k : Key .anon}
    (hmI : mI = r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat)
    (hmaj : majorKey r ty = some k) :
    recTargetOf names mI ty = (names.findIdx? (· == k)).getD names.length := by
  unfold majorKey binderDom headKey at hmaj
  unfold recTargetOf
  rw [hmI]
  cases hst : ty.stripPis (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat) with
  | none => rw [hst] at hmaj; cases hmaj
  | some p =>
    rcases p with ⟨bs, rem⟩
    rw [hst] at hmaj
    cases rem with
    | forallE dom body bm =>
      simp only [Option.bind_some] at hmaj ⊢
      cases hfn : dom.getAppFn with
      | const n us =>
        rw [hfn] at hmaj
        have hkEq : n = k := Option.some.inj hmaj
        subst hkEq; rfl
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        rw [hfn] at hmaj; cases hmaj
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      cases hmaj

private theorem findIdx?_eq_some_of_nodup_s4 {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α} {i : Nat} {a : α},
      xs.Nodup → xs[i]? = some a → xs.findIdx? (· == a) = some i
  | [], _, _, _, hi => by simp at hi
  | x :: xs, 0, a, _, hi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    simp [List.findIdx?, List.findIdx?.go]
  | x :: xs, i + 1, a, hnd, hi => by
    rw [List.nodup_cons] at hnd
    have haMem : a ∈ xs := List.mem_of_getElem? (by simpa using hi)
    have hne : x ≠ a := fun h => hnd.1 (h ▸ haMem)
    have ih := findIdx?_eq_some_of_nodup_s4 hnd.2 (by simpa using hi)
    have hstep : ∀ (ys : List α) (k : Nat),
        List.findIdx?.go (· == a) ys (k + 1) = (List.findIdx?.go (· == a) ys k).map (· + 1) := by
      intro ys
      induction ys with
      | nil => intro _; rfl
      | cons y ys' ihy =>
        intro k
        unfold List.findIdx?.go
        split
        · rfl
        · exact ihy (k + 1)
    unfold List.findIdx? at ih ⊢
    unfold List.findIdx?.go
    rw [ite_eq_right (by simp [hne])]
    rw [hstep xs 0, ih]
    rfl

private theorem findIdx?_eq_none_of_not_mem_s4 {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {a : α} (hnot : a ∉ xs) : xs.findIdx? (· == a) = none := by
  rw [List.findIdx?_eq_none_iff]
  intro x hx
  have hne : x ≠ a := fun h => hnot (h ▸ hx)
  simpa [beq_iff_eq] using hne

/-- Length bound and primary target order (`hown`):
from the authenticated `check_family` trace, proves `p.k ≤ p.recs.length`,
`j < p.k → rcS.tgt = j`, `j ≥ p.k → p.k ≤ rcS.tgt`, and
`(p.recs.filter (fun rcS => decide (rcS.tgt < p.k))).map (·.tgt) = List.range p.k`. -/
theorem ordinaryStage4_primary_target_order_final
    {calls csFam : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c crb : Ixon.Constant}
    {members rs : Array Ixon.MutConst} {lim : Option Nat}
    {b₀ bRec : ByteAddr} {rcBlk ptrBlk locator famOut : SV}
    {hMid hFamEnd : Heap F}
    {p : BlockShape .anon}
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (hnc : ¬ View.HashedCollision { env := E₀ } [] calls)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hsubFam : ∀ cl ∈ csFam, cl ∈ calls)
    (hownerRef : AddressRef hMid b₀ ptrBlk)
    (hrecRef : AddressRef hMid bRec locator)
    (hownerEq : ixAddr b₀ = A) (hrecEq : ixAddr bRec = rb)
    (hrcRep : Core.RCRep t lim hMid rcBlk)
    (hrecA : recordOf E₀ A = some c) (hmutsA : c.info = .muts members)
    (honlyI : ∀ m ∈ members.toList, ∃ ind, m = .indc ind)
    (hrecRb : recordOf E₀ rb = some crb) (hmutsRb : crb.info = .muts rs)
    (hmemRb : ∀ i m, rs[i]? = some m → recordOf E₀ (memberAddr rb i m) = some (memberProjection rb i m))
    (obsFam : ObsFn W "KernelModeled::check_family" [rcBlk, ptrBlk, locator] hMid famOut hFamEnd csFam)
    (hpK : p.k = members.size)
    (hpMemLen : p.memberNames.length = members.size)
    (hpMemAt : ∀ i < members.size, p.memberNames[i]? = some (keyOf t (Core.iprjAddr A i)))
    (hpMemNd : p.memberNames.Nodup)
    (hpRecsLen : p.recs.length = rs.size)
    (hslotRec : ∀ (j : Nat) (rcS : RecShape .anon), p.recs[j]? = some rcS →
      ∃ r tyId,
        rs[j]? = some (.recr r) ∧
        rcS.tgt = recTargetOf p.memberNames rcS.mI rcS.cvR.type ∧
        rcS.mI = r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat ∧
        rcS.cvR.levelParams.length = r.lvls.toNat ∧
        rcS.cvR.levelParams.Perm (List.range rcS.cvR.levelParams.length) ∧
        (exprReader t (fun x => E₀.blobs.get? x) crb id (blockSelf t rb rs)).read r.typ = .ok tyId ∧
        (exprReader t (fun x => E₀.blobs.get? x) crb (Ix.Kernel.Reader.recParam rcS.cvR.levelParams)
          (blockSelf t rb rs)).read r.typ = .ok rcS.cvR.type) :
    p.k ≤ p.recs.length ∧
    (∀ j < p.k, ∀ rcS, p.recs[j]? = some rcS → rcS.tgt = j) ∧
    (∀ j ≥ p.k, ∀ rcS, p.recs[j]? = some rcS → p.k ≤ rcS.tgt) ∧
    (p.recs.filter (fun rcS => decide (rcS.tgt < p.k))).map (·.tgt) = List.range p.k := by
  obtain ⟨clean, originals, flat, own, family, count, np, bnl, off, hStart, xsRec, origs, auxs,
    _, hxsLen, hrsSmall, hcount, hxsNames, horigsLen, hentLen, hfvStart, horig, hauxNB, hslots⟩ :=
    check_family_slots_and_entries hS hbound hsubFam hownerRef hrecRef hownerEq hrecEq hrcRep
      hrecA hmutsA honlyI hrecRb hmutsRb obsFam
  have hkLe : p.k ≤ p.recs.length := by
    have : origs.length ≤ (origs ++ auxs).length := by simp
    omega
  have hlo : ∀ j < p.k, ∀ rcS, p.recs[j]? = some rcS → rcS.tgt = j := by
    intro j hjK rcS hrcS
    obtain ⟨r, tyId, hrsJ, htgtEq, hmIEq, hlenPs, hpermPs, hreadId, hreadPs⟩ := hslotRec j rcS hrcS
    have hjLt : j < rs.size := (Array.getElem?_eq_some_iff.mp hrsJ).1
    have hjXs : j < xsRec.length := hxsLen.symm ▸ hjLt
    have haddrJ : ixAddr (xsRec[j]'hjXs) = memberAddr rb j (.recr r) := by
      have h1 := congrArg (fun l => l[j]?) hxsNames
      rw [List.getElem?_map, List.getElem?_eq_getElem hjXs, List.getElem?_mapIdx,
        Array.getElem?_toList, hrsJ] at h1
      exact Option.some.inj h1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, expected, aux, args, levels, target, m₁, m₃, m₄, h₁, h₂, aTarget,
      extS1, ext13, ext3h1, _, _, _, hitemJ, haTarget, ⟨_, evEq⟩, hmajTy⟩ :=
      slot_rawTm_and_motive_pins hS hbound hnc ht hrecRb hmutsRb hrsJ hrsSmall hcount
        (hmemRb j (.recr r) hrsJ) haddrJ hfvStart hlenPs hpermPs hreadId hreadPs
        (hslots j (xsRec[j]'hjXs) (List.getElem?_eq_getElem hjXs))
    have hjOrig : j < origs.length := by omega
    rw [List.getElem?_append_left hjOrig] at hitemJ
    obtain ⟨pO, sO, uO, aO, hshapeO, hrepO, hdigO, _⟩ := horig j _ hitemJ
    injection hshapeO with htlO
    simp only [List.cons.injEq, and_true] at htlO
    obtain ⟨rfl, rfl, rfl, rfl⟩ := htlO
    have haOH1 : AddressRef h₁ aO expected :=
      Bytes.repAddressRef_heapMono₂ addrTy (extS1.trans (ext13.trans ext3h1)) hrepO
    have heq := (Lib.address_eq_spec evEq haTarget haOH1).1
    have haEq : aTarget = aO := by
      by_contra hne
      rw [ite_eq_right_iff.mpr fun hc => absurd hc hne] at heq
      exact absurd (Aiur.Value.field.inj heq) one_ne_zero
    subst haEq
    rw [hownerEq] at hdigO
    rw [hdigO] at hmajTy
    rw [htgtEq, recTargetOf_of_majorKey_s4 hmIEq hmajTy]
    rw [findIdx?_eq_some_of_nodup_s4 hpMemNd (hpMemAt j (by omega))]
    rfl
  have hhi : ∀ j ≥ p.k, ∀ rcS, p.recs[j]? = some rcS → p.k ≤ rcS.tgt := by
    intro j hjGe rcS hrcS
    obtain ⟨r, tyId, hrsJ, htgtEq, hmIEq, hlenPs, hpermPs, hreadId, hreadPs⟩ := hslotRec j rcS hrcS
    have hjLt : j < rs.size := (Array.getElem?_eq_some_iff.mp hrsJ).1
    have hjXs : j < xsRec.length := hxsLen.symm ▸ hjLt
    have haddrJ : ixAddr (xsRec[j]'hjXs) = memberAddr rb j (.recr r) := by
      have h1 := congrArg (fun l => l[j]?) hxsNames
      rw [List.getElem?_map, List.getElem?_eq_getElem hjXs, List.getElem?_mapIdx,
        Array.getElem?_toList, hrsJ] at h1
      exact Option.some.inj h1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, expected, aux, args, levels, target, m₁, m₃, m₄, h₁, h₂, aTarget,
      extS1, ext13, ext3h1, _, _, _, hitemJ, haTarget, ⟨_, evEq⟩, hmajTy⟩ :=
      slot_rawTm_and_motive_pins hS hbound hnc ht hrecRb hmutsRb hrsJ hrsSmall hcount
        (hmemRb j (.recr r) hrsJ) haddrJ hfvStart hlenPs hpermPs hreadId hreadPs
        (hslots j (xsRec[j]'hjXs) (List.getElem?_eq_getElem hjXs))
    have hjGeOrig : origs.length ≤ j := by omega
    rw [List.getElem?_append_right hjGeOrig] at hitemJ
    obtain ⟨pA, sA, uA, aA, cblkA, iA, hshapeA, hrepA, hcblkNe, hdigA, hhashA⟩ :=
      hauxNB _ (List.mem_of_getElem? hitemJ)
    injection hshapeA with htlA
    simp only [List.cons.injEq, and_true] at htlA
    obtain ⟨rfl, rfl, rfl, rfl⟩ := htlA
    have haAH1 : AddressRef h₁ aA expected :=
      Bytes.repAddressRef_heapMono₂ addrTy (extS1.trans (ext13.trans ext3h1)) hrepA
    have heq := (Lib.address_eq_spec evEq haTarget haAH1).1
    have haEq : aTarget = aA := by
      by_contra hne
      rw [ite_eq_right_iff.mpr fun hc => absurd hc hne] at heq
      exact absurd (Aiur.Value.field.inj heq) one_ne_zero
    subst haEq
    have hnotMem : keyOf t (ixAddr aTarget) ∉ p.memberNames := by
      intro hmem
      obtain ⟨m, hm⟩ := List.getElem?_of_mem hmem
      have hmLt : m < members.size := by
        have := (List.getElem?_eq_some_iff.mp hm).1; omega
      have hkeyEq : keyOf t (ixAddr aTarget) = keyOf t (Core.iprjAddr A m) :=
        Option.some.inj (hm.symm.trans (hpMemAt m hmLt))
      have haddrEq : ixAddr aTarget = Core.iprjAddr A m := by
        rw [← LoadedReads.keyOf_eq, ← LoadedReads.keyOf_eq] at hkeyEq
        exact Core.keyOf_inj htwf hkeyEq
      have hmOrig : m < origs.length := by omega
      obtain ⟨_, _, _, _, _, _, _, hhashM⟩ := horig m _ (List.getElem?_eq_getElem hmOrig)
      rw [hownerEq] at hhashM
      have hserEq :
          Ixon.serConstant ⟨.iPrj ⟨iA.toUInt64, ixAddr cblkA⟩, #[], #[], #[], #[]⟩ =
          Ixon.serConstant ⟨.iPrj ⟨m.toUInt64, ixAddr b₀⟩, #[], #[], #[], #[]⟩ :=
        hS.hashed_inj hhashA (hownerEq ▸ hhashM) (by
          change Core.iprjAddr (ixAddr cblkA) iA = Core.iprjAddr (ixAddr b₀) m
          rw [← hdigA, hownerEq, haddrEq])
      have hwfIprj : ∀ (k : UInt64) (blk : ByteAddr),
          (⟨.iPrj ⟨k, ixAddr blk⟩, #[], #[], #[], #[]⟩ : Ixon.Constant).wireWF := fun k blk => by
        refine ⟨?_, by simp [Ixon.bindersWireWF]⟩
        simp only [Ixon.ConstantInfo.wireWF, Core.ixAddr, ByteArray.size]
        exact blk.size_toArray
      have hdeA := Ixon.Verify.deConstantExact_serConstant
        ⟨.iPrj ⟨iA.toUInt64, ixAddr cblkA⟩, #[], #[], #[], #[]⟩ (hwfIprj iA.toUInt64 cblkA)
      have hdeM := Ixon.Verify.deConstantExact_serConstant
        ⟨.iPrj ⟨m.toUInt64, ixAddr b₀⟩, #[], #[], #[], #[]⟩ (hwfIprj m.toUInt64 b₀)
      rw [hserEq] at hdeA
      have hcEq := Except.ok.inj (hdeA.symm.trans hdeM)
      have hinfoEq := Ixon.ConstantInfo.iPrj.inj (congrArg Ixon.Constant.info hcEq)
      exact hcblkNe ((congrArg Ixon.InductiveProj.block hinfoEq).trans hownerEq)
    rw [htgtEq, recTargetOf_of_majorKey_s4 hmIEq hmajTy, findIdx?_eq_none_of_not_mem_s4 hnotMem]
    simp only [Option.getD_none, hpMemLen, hpK, le_refl]
  exact ⟨hkLe, hlo, hhi, recs_primary_target_order p hkLe hlo hhi⟩

/-! ### Per-Slot `ScopedHeaderFacts` & `canonRecAnnPin` (`hslotRes` + `tyAs`) -/

/-- Recursor-type injectivity, `hisPi`, `tyAs` construction, and per-slot `ScopedHeaderFacts`:
from the authenticated `check_family` trace (using `check_rec_motive` conclusion-head pins for
injectivity `el₁.type = el₂.type → j₁ = j₂` and `hisPi`) and `Stage4Closure.scopedRecSlot_header_closure`,
constructs `tyAs` of length `p.recs.length` and discharges EVERY slot's `ScopedHeaderFacts`,
`canonRecAnnPin = some tyA`, `constsResolve`, `infer → sort`, and `Decl.TmExact` (matching
`classStreamRecs_of_scopedRecSlots_ref`!). -/
theorem ordinaryStage4_slotHeader_final
    {calls csFam : List (Call F)} {cS₂ : ScopedCtx} [cS₂.TableKeyed]
    {A rb : _root_.Address} {c crb : Ixon.Constant}
    {members rs : Array Ixon.MutConst}
    {b₀ bRec : ByteAddr} {rcBlk ptrBlk locator famOut : SV}
    {hMid hFamEnd : Heap F}
    {p : BlockShape .anon} {es : List Eliminator}
    (hS : LoadedReads.RunStore calls cS₂.E)
    (hbound : Bounded calls)
    (hnc : ¬ View.HashedCollision { env := cS₂.E } [] calls)
    (ht : cS₂.t.check = .ok ())
    (hsubFam : ∀ cl ∈ csFam, cl ∈ calls)
    (hownerRef : AddressRef hMid b₀ ptrBlk)
    (hrecRef : AddressRef hMid bRec locator)
    (hownerEq : ixAddr b₀ = A) (hrecEq : ixAddr bRec = rb)
    (hrcRep : Core.RCRep cS₂.t cS₂.lim hMid rcBlk)
    (hrecA : recordOf cS₂.E A = some c) (hmutsA : c.info = .muts members)
    (honlyI : ∀ m ∈ members.toList, ∃ ind, m = .indc ind)
    (hrecRb : recordOf cS₂.E rb = some crb) (hmutsRb : crb.info = .muts rs)
    (hmemRb : ∀ i m, rs[i]? = some m → recordOf cS₂.E (memberAddr rb i m) = some (memberProjection rb i m))
    (obsFam : ObsFn W "KernelModeled::check_family" [rcBlk, ptrBlk, locator] hMid famOut hFamEnd csFam)
    (hstore : Ix.Kernel.Open.StoreInv cS₂.env)
    (hthm : Ix.Kernel.ThmLevels cS₂.env)
    (har : Ix.Kernel.StoreAr cS₂.env)
    (hef : Core.CoreEnvFacts cS₂.toCtx)
    (hlf : Core.ScopedLoadFacts cS₂)
    (hgood : Core.CoreGood cS₂ calls)
    (hpRecsLen : p.recs.length = rs.size)
    (hesLen : es.length = rs.size)
    (hslotData : ∀ (j : Nat) (rcS : RecShape .anon) (el : Eliminator),
      p.recs[j]? = some rcS → es[j]? = some el →
      ∃ r tyId,
        rs[j]? = some (.recr r) ∧
        rcS.cvR.type = el.type ∧
        rcS.cvR.levelParams = el.params ∧
        el.params.length = r.lvls.toNat ∧
        el.params.Perm (List.range el.params.length) ∧
        el.type.hasFvar = false ∧
        (exprReader cS₂.t (fun x => cS₂.E.blobs.get? x) crb id (blockSelf cS₂.t rb rs)).read r.typ = .ok tyId ∧
        (exprReader cS₂.t (fun x => cS₂.E.blobs.get? x) crb (Ix.Kernel.Reader.recParam el.params)
          (blockSelf cS₂.t rb rs)).read r.typ = .ok el.type) :
    ∃ (clean originals flat own family count np bnl off : SV) (hStart : Heap F)
      (xsRec : List ByteAddr) (tyAs : List (Expr .anon)),
      Core.RCRep cS₂.t cS₂.lim hStart clean ∧
      xsRec.length = rs.size ∧
      p.recs.length = tyAs.length ∧
      (∀ (j : Nat) (slotAddr : ByteAddr),
        xsRec[j]? = some slotAddr →
        ScopedRecSlotGenFacts calls clean ptrBlk locator originals flat own family count np bnl off
          j slotAddr hStart hFamEnd) ∧
      (∀ (j : Nat) (slotAddr : ByteAddr) (rcS : RecShape .anon) (tyA : Expr .anon),
        xsRec[j]? = some slotAddr →
        p.recs[j]? = some rcS →
        tyAs[j]? = some tyA →
        rcS.cvR.levelParams.length < 4294967296 ∧
        rcS.cvR.type.looseBVarsBounded 0 = true ∧
        rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
        canonRecAnnPin cS₂.E rb rs es cS₂.env 0 rcS.cvR.type = some tyA ∧
        tyA.constsResolve cS₂.env = true ∧
        (∀ s, rulesJ.infer cS₂.env 0 tyA s → ∃ u, rulesJ.sort cS₂.env 0 s u) ∧
        ∀ ptr x h m₁ ci nl' ty ni nmin rules owner csCi,
          Bytes.RepAddressRef addrTy h slotAddr ptr →
          (∀ cl ∈ csCi, cl ∈ calls) →
          ObsFn W "Ingress::get_ci" [ptr] h x m₁ csCi →
          loadValue m₁ x = .ok ci →
          ci = .construct "KernelTypes::KConstantInfo" "Rec"
            [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
          nl' = .field (rcS.cvR.levelParams.length : F) ∧
          ∃ Γ, Decl.TmExact cS₂.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty) := by
  obtain ⟨clean, originals, flat, own, family, count, np, bnl, off, hStart, xsRec, origs, auxs,
    hrcClean, hxsLen, hrsSmall, hcount, hxsNames, _, _, hfvStart, _, _, hslots⟩ :=
    check_family_slots_and_entries hS hbound hsubFam hownerRef hrecRef hownerEq hrecEq hrcRep
      hrecA hmutsA honlyI hrecRb hmutsRb obsFam
  have hrecAtRb : Ix.Cert.recordAt cS₂.E rb = some crb :=
    (hS.recordOf_eq_recordAt rb).symm.trans hrecRb
  -- Per-slot motive pins and bounds for EVERY `j < rs.size`
  have hallMotive : ∀ (j : Nat) (hj : j < rs.size),
      let rcS := p.recs[j]'(hpRecsLen.symm ▸ hj)
      let el := es[j]'(hesLen.symm ▸ hj)
      ∃ r,
        rs[j]? = some (.recr r) ∧
        rcS.cvR.type = el.type ∧
        rcS.cvR.levelParams = el.params ∧
        el.params.length = r.lvls.toNat ∧
        el.params.Perm (List.range el.params.length) ∧
        el.type.hasFvar = false ∧
        (exprReader cS₂.t (fun x => cS₂.E.blobs.get? x) crb (Ix.Kernel.Reader.recParam el.params)
          (blockSelf cS₂.t rb rs)).read r.typ = .ok el.type ∧
        r.params.toNat < 72057594037927936 ∧
        r.motives.toNat = rs.size ∧
        np = .field (r.params.toNat : F) ∧
        el.type.looseBVarsBounded 0 = true ∧
        el.type.allLevelParamsDefined el.params = true ∧
        (∃ bs concl,
          el.type.stripPis (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat + 1) =
            some (bs, concl) ∧
          concl.getAppFn = .bvar (r.motives.toNat + r.minors.toNat + r.indices.toNat - j)) := by
    intro j hj
    dsimp only
    obtain ⟨r, tyId, hrsJ, hrcTy, hrcLps, hlenPs, hpermPs, hnfv, hreadId, hreadPs⟩ :=
      hslotData j _ _ (List.getElem?_eq_getElem (hpRecsLen.symm ▸ hj))
        (List.getElem?_eq_getElem (hesLen.symm ▸ hj))
    have hjXs : j < xsRec.length := hxsLen.symm ▸ hj
    have haddrJ : ixAddr (xsRec[j]'hjXs) = memberAddr rb j (.recr r) := by
      have h1 := congrArg (fun l => l[j]?) hxsNames
      rw [List.getElem?_map, List.getElem?_eq_getElem hjXs, List.getElem?_mapIdx,
        Array.getElem?_toList, hrsJ] at h1
      exact Option.some.inj h1
    obtain ⟨_, hrParams, _, _, _, hnpEq, hmotEq, hbdPs, hdefPs, hmotPins, _⟩ :=
      slot_rawTm_and_motive_pins hS hbound hnc ht hrecRb hmutsRb hrsJ hrsSmall hcount
        (hmemRb j (.recr r) hrsJ) haddrJ hfvStart hlenPs hpermPs hreadId hreadPs
        (hslots j (xsRec[j]'hjXs) (List.getElem?_eq_getElem hjXs))
    exact ⟨r, hrsJ, hrcTy, hrcLps, hlenPs, hpermPs, hnfv, hreadPs, hrParams, hmotEq, hnpEq,
      hbdPs, hdefPs, hmotPins⟩
  -- Recursor-type injectivity across slots from `check_rec_motive`!
  have huniqueAll : ∀ (j₁ j₂ : Nat) (el₁ el₂ : Eliminator),
      es[j₁]? = some el₁ → es[j₂]? = some el₂ → el₁.type = el₂.type → j₁ = j₂ := by
    intro j₁ j₂ el₁ el₂ he1 he2 htyEq
    have hj1 : j₁ < rs.size := hesLen ▸ (List.getElem?_eq_some_iff.mp he1).1
    have hj2 : j₂ < rs.size := hesLen ▸ (List.getElem?_eq_some_iff.mp he2).1
    have hel1 : el₁ = es[j₁]'(hesLen.symm ▸ hj1) :=
      Option.some.inj (he1.symm.trans (List.getElem?_eq_getElem (hesLen.symm ▸ hj1)))
    have hel2 : el₂ = es[j₂]'(hesLen.symm ▸ hj2) :=
      Option.some.inj (he2.symm.trans (List.getElem?_eq_getElem (hesLen.symm ▸ hj2)))
    subst hel1 hel2
    obtain ⟨r₁, _, _, _, _, _, _, _, hp1, hm1, hnp1, _, _, ⟨bs1, c1, hst1, hfn1⟩⟩ := hallMotive j₁ hj1
    obtain ⟨r₂, _, _, _, _, _, _, _, hp2, hm2, hnp2, _, _, ⟨bs2, c2, hst2, hfn2⟩⟩ := hallMotive j₂ hj2
    rw [← htyEq] at hst2
    -- Depths must match (since neither `c1` nor `c2` is a `forallE`)
    set d1 := r₁.params.toNat + r₁.motives.toNat + r₁.minors.toNat + r₁.indices.toNat + 1
    set d2 := r₂.params.toNat + r₂.motives.toNat + r₂.minors.toNat + r₂.indices.toNat + 1
    have hdEq : d1 = d2 := by
      rcases Nat.lt_trichotomy d1 d2 with hlt | heq | hgt
      · have hnone := stripPis_nonForall_add_none_s4 d1 (d2 - d1) (by omega) hst1
          (getAppFn_bvar_ne_forallE_s4 hfn1)
        rw [show d1 + (d2 - d1) = d2 by omega] at hnone
        rw [hnone] at hst2; cases hst2
      · exact heq
      · have hnone := stripPis_nonForall_add_none_s4 d2 (d1 - d2) (by omega) hst2
          (getAppFn_bvar_ne_forallE_s4 hfn2)
        rw [show d2 + (d1 - d2) = d1 by omega] at hnone
        rw [hnone] at hst1; cases hst1
    rw [hdEq] at hst1
    have hcEq : c1 = c2 := (Prod.mk.inj (Option.some.inj (hst1.symm.trans hst2))).2
    subst hcEq
    have hbvarEq :
        r₁.motives.toNat + r₁.minors.toNat + r₁.indices.toNat - j₁ =
        r₂.motives.toNat + r₂.minors.toNat + r₂.indices.toNat - j₂ :=
      Expr.bvar.inj (hfn1.symm.trans hfn2)
    have hrpEq : r₁.params.toNat = r₂.params.toNat := by
      have hfeq : (r₁.params.toNat : F) = (r₂.params.toNat : F) :=
        Aiur.Value.field.inj (hnp1.symm.trans hnp2)
      have hv := congrArg ZMod.val hfeq
      rw [ZMod.val_natCast_of_lt (by omega : r₁.params.toNat < 18446744069414584321),
          ZMod.val_natCast_of_lt (by omega : r₂.params.toNat < 18446744069414584321)] at hv
      exact hv
    omega
  -- Per-slot existential `tyA` via `Stage4Closure.scopedRecSlot_header_closure`
  have hperSlot : ∀ j : Fin p.recs.length,
      let rcS := p.recs[j.1]'j.2
      let slotAddr := xsRec[j.1]'(by omega)
      ∃ tyA : Expr .anon,
        rcS.cvR.levelParams.length < 4294967296 ∧
        rcS.cvR.type.looseBVarsBounded 0 = true ∧
        rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
        canonRecAnnPin cS₂.E rb rs es cS₂.env 0 rcS.cvR.type = some tyA ∧
        tyA.constsResolve cS₂.env = true ∧
        (∀ s, rulesJ.infer cS₂.env 0 tyA s → ∃ u, rulesJ.sort cS₂.env 0 s u) ∧
        ∀ ptr x h m₁ ci nl' ty ni nmin rules owner csCi,
          Bytes.RepAddressRef addrTy h slotAddr ptr →
          (∀ cl ∈ csCi, cl ∈ calls) →
          ObsFn W "Ingress::get_ci" [ptr] h x m₁ csCi →
          loadValue m₁ x = .ok ci →
          ci = .construct "KernelTypes::KConstantInfo" "Rec"
            [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j.1 : F)] →
          nl' = .field (rcS.cvR.levelParams.length : F) ∧
          ∃ Γ, Decl.TmExact cS₂.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty := by
    intro j
    have hjRs : j.1 < rs.size := hpRecsLen ▸ j.2
    have hjXs : j.1 < xsRec.length := hxsLen.symm ▸ hjRs
    obtain ⟨r, hrsJ, hrcTy, hrcLps, hlenPs, hpermPs, hnfv, hreadPs, _, _, _, hbdPs, hdefPs,
      ⟨bs, concl, hstPi, _⟩⟩ := hallMotive j.1 hjRs
    have hisPi : ∃ dom body bm, (es[j.1]'(hesLen.symm ▸ hjRs)).type = .forallE dom body bm := by
      cases hty : (es[j.1]'(hesLen.symm ▸ hjRs)).type with
      | forallE dom body bm => exact ⟨dom, body, bm, rfl⟩
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        rw [hty] at hstPi; simp [Expr.stripPis] at hstPi
    have haddrJ : ixAddr (xsRec[j.1]'hjXs) = memberAddr rb j.1 (.recr r) := by
      have h1 := congrArg (fun l => l[j.1]?) hxsNames
      rw [List.getElem?_map, List.getElem?_eq_getElem hjXs, List.getElem?_mapIdx,
        Array.getElem?_toList, hrsJ] at h1
      exact Option.some.inj h1
    obtain ⟨tyA, _, _, h1, h2, h3, hpin, h4, h5, h6⟩ :=
      scopedRecSlot_header_closure ht hrecRb hrecAtRb hmutsRb hrsJ (hmemRb j.1 (.recr r) hrsJ)
        (List.getElem?_eq_getElem (hesLen.symm ▸ hjRs)) hrcTy hrcLps hlenPs hpermPs
        (by show j.1 < 2 ^ 64; omega) hreadPs hbdPs hdefPs hnfv hisPi
        (fun j' el' he' hty' => huniqueAll j' j.1 el' _ he' (List.getElem?_eq_getElem (hesLen.symm ▸ hjRs)) hty')
        haddrJ hstore hthm har hrcClean hef hlf hgood
        (hslots j.1 (xsRec[j.1]'hjXs) (List.getElem?_eq_getElem hjXs)).toScopedRecSlotFacts
    exact ⟨tyA, h1, h2, h3, hpin, h4, h5, h6⟩
  let tyAs : List (Expr .anon) := List.ofFn fun j : Fin p.recs.length => Classical.choose (hperSlot j)
  refine ⟨clean, originals, flat, own, family, count, np, bnl, off, hStart, xsRec, tyAs,
    hrcClean, hxsLen, List.length_ofFn.symm, hslots, ?_⟩
  intro j slotAddr rcS tyA hslotAt hrcSAt htyAAt
  have hjLt : j < p.recs.length := (List.getElem?_eq_some_iff.mp hrcSAt).1
  have hrcEq : rcS = p.recs[j]'hjLt :=
    Option.some.inj (hrcSAt.symm.trans (List.getElem?_eq_getElem hjLt))
  have hslEq : slotAddr = xsRec[j]'(by omega) :=
    Option.some.inj (hslotAt.symm.trans (List.getElem?_eq_getElem (by omega)))
  have htyAEq : tyA = Classical.choose (hperSlot ⟨j, hjLt⟩) := by
    have h1 : tyAs[j]? = some (Classical.choose (hperSlot ⟨j, hjLt⟩)) := by
      simp [tyAs, hjLt]
    exact Option.some.inj (htyAAt.symm.trans h1)
  subst hrcEq hslEq htyAEq
  exact Classical.choose_spec (hperSlot ⟨j, hjLt⟩)

/-! ## Section 5: `hnfs`, `classesNfs`, `classesCtors`, `prefixBinders`, `classRecTysOk`, `classRecsRulesOk` -/

/-- Discharges both the `hnfs` typing side-condition
(via `Stage4Closure.infer_targetAbs_env_ctors`) and `classesNfs` + exact membership of matching
`st.ctorNfs` entries (via `Stage34Glue.classesNfs_of_nestState`). -/
theorem ordinaryStage4_hnfs_and_classesNfs_final
    {T : OracleTables} (hT : OracleSound T)
    {env₁ : Env .anon} {p : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {st : NestState .anon} {Ms : List (TargetMajor .anon)}
    (hfresh : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, env₁.find? c.1.name = none ∧ c.1.name.isProjFnShape = false)
    (hnd : p.memberNames.Nodup)
    (hft : ∀ ty ∈ cvTas.map (·.type), noMemberConst p.memberNames ty)
    (hinert : ∀ M ∈ Ms, ∀ e ∈ st.ctorNfs.toList, M.ctors.any (·.1.name == e.ctor) = true →
      Level.isEquivList M.lvls e.lvls = some true →
      ∀ (j : Nat) (a b : Expr .anon), M.ds[j]? = some a → e.ds[j]? = some b →
        a.bvarB = 0 → b.bvarB = 0 → a.fvarB ≤ M.pfvs.length → b.fvarB ≤ M.pfvs.length →
        let absM := targetAbs p.memberNames (p.lps.map .param)
          (targetHoles (cvTas.map (·.type)) M.pfvs.length)
        let ca := targetCanonParams M.pfvs a
        let cb := targetCanonParams M.pfvs b
        absM ca ≠ absM cb →
          fvarTysMemberFree p.memberNames ca ∧
          fvarTysMemberFree p.memberNames cb ∧
          (∃ ta, InertInfer env₁ p.memberNames (p.lps.map .param) (cvTas.map (·.type)) .full
            (M.pfvs.length + (cvTas.map (·.type)).length) ca ta) ∧
          (∃ tb, InertInfer env₁ p.memberNames (p.lps.map .param) (cvTas.map (·.type)) .full
            (M.pfvs.length + (cvTas.map (·.type)).length) cb tb)) :
    let env_ctors := consBlockCtors p.nP ctorsAs env₁
    (∀ M ∈ Ms, ∀ e ∈ st.ctorNfs.toList, M.ctors.any (·.1.name == e.ctor) = true →
      Level.isEquivList M.lvls e.lvls = some true →
      ∀ (j : Nat) (a b : Expr .anon), M.ds[j]? = some a → e.ds[j]? = some b →
        a.bvarB = 0 → b.bvarB = 0 → a.fvarB ≤ M.pfvs.length → b.fvarB ≤ M.pfvs.length →
        let absM := targetAbs p.memberNames (p.lps.map .param)
          (targetHoles (cvTas.map (·.type)) M.pfvs.length)
        let a' := absM (targetCanonParams M.pfvs a)
        let b' := absM (targetCanonParams M.pfvs b)
        a' ≠ b' →
          (∃ ta, rulesJ.infer env_ctors (M.pfvs.length + (cvTas.map (·.type)).length) a' ta) ∧
          (∃ tb, rulesJ.infer env_ctors (M.pfvs.length + (cvTas.map (·.type)).length) b' tb)) ∧
    ∃ Ms',
      classesNfs (oracleOps T) env_ctors p (cvTas.map (·.type)) st.ctorNfs.toList Ms = .ok Ms' ∧
      Ms'.length = Ms.length ∧
      ∀ (j : Nat) (M M' : TargetMajor .anon), Ms[j]? = some M → Ms'[j]? = some M' →
        (∃ es, M' = { M with nfs := es }) ∧
        ∀ e ∈ st.ctorNfs.toList, M.ctors.any (·.1.name == e.ctor) = true →
          targetClassMatch (oracleOps T) env_ctors p (cvTas.map (·.type))
            M.pfvs M.lvls M.ds e.lvls e.ds = .ok true →
          e ∈ M'.nfs := by
  have hnfs : ∀ M ∈ Ms, ∀ e ∈ st.ctorNfs.toList, M.ctors.any (·.1.name == e.ctor) = true →
      Level.isEquivList M.lvls e.lvls = some true →
      ∀ (j : Nat) (a b : Expr .anon), M.ds[j]? = some a → e.ds[j]? = some b →
        a.bvarB = 0 → b.bvarB = 0 → a.fvarB ≤ M.pfvs.length → b.fvarB ≤ M.pfvs.length →
        let absM := targetAbs p.memberNames (p.lps.map .param)
          (targetHoles (cvTas.map (·.type)) M.pfvs.length)
        let a' := absM (targetCanonParams M.pfvs a)
        let b' := absM (targetCanonParams M.pfvs b)
        a' ≠ b' →
          (∃ ta, rulesJ.infer (consBlockCtors p.nP ctorsAs env₁)
            (M.pfvs.length + (cvTas.map (·.type)).length) a' ta) ∧
          (∃ tb, rulesJ.infer (consBlockCtors p.nP ctorsAs env₁)
            (M.pfvs.length + (cvTas.map (·.type)).length) b' tb) := by
    intro M hM e he hct hlv j a b ha hb hba hbb hfa hfb absM a' b' hne
    obtain ⟨hfaM, hfbM, ⟨ta, hia⟩, ⟨tb, hib⟩⟩ :=
      hinert M hM e he hct hlv j a b ha hb hba hbb hfa hfb hne
    exact ⟨infer_targetAbs_env_ctors hfresh hnd hft (le_refl _) hfaM hia,
      infer_targetAbs_env_ctors hfresh hnd hft (le_refl _) hfbM hib⟩
  exact ⟨hnfs, classesNfs_of_nestState hT hnfs⟩

/-- Discharges `classesCtors` and `hminors`, wiring `Stage4Closure.targetK53_of_eraseFVarTys`,
`RecsGeneratorEq.classCtorOf_oracle_ok`, `RecsGeneratorEq.classesCtors_oracle_ok`, and
`Stage4Closure.minors_count_of_classesCtors` into a single discharge producing `ctors` with
`classesCtors ... = .ok ctors` and `(rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum`. -/
theorem ordinaryStage4_classesCtors_final
    {T : OracleTables}
    {env_ctors : Env .anon} {p : BlockShape .anon} {formerTys : List (Expr .anon)}
    {rd : ClassRead .anon} {Ms' : List (TargetMajor .anon)}
    (hndM : ∀ M ∈ Ms', (M.ctors.map (·.1.name)).Nodup)
    (hcovM : ∀ (s c : Nat) (C : Key .anon) (ihs : List (Nat × Nat)),
      rd.slots[s]? = some (.minor c C ihs) →
      ∃ M, Ms'[c]? = some M ∧ ∃ cA ∈ M.ctors, cA.1.name = C)
    (hper : ∀ (j : Nat) (M : TargetMajor .anon), Ms'[j]? = some M →
      ∀ (k : Nat) (cA : ConstantVal .anon × Nat), M.ctors[k]? = some cA →
        ∃ (e0 : NestCtorNf .anon) (s : Nat) (ihs : List (Nat × Nat))
          (fvs : List (Expr .anon)) (body0 tyD : Expr .anon) (ks : List ClassField),
          (M.nfs.filter (·.ctor == cA.1.name)).head? = some e0 ∧
          s < rd.slots.length ∧
          rd.slots[s]? = some (.minor j cA.1.name ihs) ∧
          (∀ s' c' C' ihs', rd.slots[s']? = some (.minor c' C' ihs') →
            c' = j → C' = cA.1.name → s' = s) ∧
          openPisAtFvars cA.2 e0.ty (p.nP + p.k) = some (fvs, body0) ∧
          fvs.length = ks.length ∧
          (∀ (i : Nat) (f : Expr .anon) (kf : ClassField),
            fvs[i]? = some f → ks[i]? = some kf →
            let w := f.fvarTypeD
            (w.nestOcc p.memberNames 0 0 = false ∧ ihs.filter (·.1 == i) = [] ∧ kf = .ordinary) ∨
            (∃ t, w.nestOcc p.memberNames 0 0 = true ∧ ihs.filter (·.1 == i) = [(i, t)] ∧
              kf = .recursive t w.piBinders.1.length)) ∧
          (∀ (i : Nat) (t tele : Nat),
            ks[i]? = some (.recursive t tele) →
            ∃ teleB leaf f₀,
              (fvs.getD i default).fvarTypeD.stripPis tele = some (teleB, leaf) ∧
              classLeafAt (Ms'.getD t default) leaf = true ∧
              ((targetPiDomsWith fvs e0.ty).getD [])[i]? = some f₀ ∧
              targetK53 (oracleOps T) env_ctors p formerTys (Ms'.getD t default) teleB leaf f₀ = .ok true ∧
              ∀ e ∈ M.nfs.filter (·.ctor == cA.1.name),
                ∃ f, ((targetPiDomsWith fvs e.ty).getD [])[i]? = some f ∧
                  f₀.eraseFVarTys = f.eraseFVarTys) ∧
          instPisWith M.ds (targetCtorAt M cA.1) = some tyD) :
    ∃ ctors : List (List (ClassCtor .anon)),
      classesCtors (oracleOps T) env_ctors p formerTys rd Ms' 0 Ms' = .ok ctors ∧
      Ms'.length = ctors.length ∧
      (rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum := by
  have hctorAt : ∀ (j : Fin Ms'.length) (k : Fin (Ms'[j.1]'j.2).ctors.length),
      ∃ x : ClassCtor .anon,
        classCtorOf (oracleOps T) env_ctors p formerTys rd Ms' j.1
          ((Ms'[j.1]'j.2).ctors[k.1]'k.2) = .ok x := by
    intro j k
    let M := Ms'[j.1]'j.2
    let cA := (Ms'[j.1]'j.2).ctors[k.1]'k.2
    obtain ⟨e0, s, ihs, fvs, body0, tyD, ks, hhead, hsLt, hslot, huniq, hopen, hksLen, hfields, hagree, htyD⟩ :=
      hper j.1 M (List.getElem?_eq_getElem j.2) k.1 cA (List.getElem?_eq_getElem k.2)
    have hMgetD : Ms'.getD j.1 default = M := by
      simp [List.getD_eq_getElem?_getD, M]
    refine ⟨⟨cA.1, cA.2, ks, tyD, e0.ty⟩, ?_⟩
    exact classCtorOf_oracle_ok
      (by rwa [hMgetD]) hsLt hslot huniq hopen hksLen hfields
      (fun i t tele hki => by
        obtain ⟨teleB, leaf, f₀, hst, hleaf, _, hk53, hall⟩ := hagree i t tele hki
        refine ⟨teleB, leaf, hst, hleaf, fun e he => ?_⟩
        rw [hMgetD] at he
        obtain ⟨f, hf, heq⟩ := hall e he
        exact ⟨f, hf, targetK53_of_eraseFVarTys heq hk53⟩)
      (by rwa [hMgetD])
  let ctors : List (List (ClassCtor .anon)) :=
    List.ofFn fun j : Fin Ms'.length =>
      List.ofFn fun k : Fin (Ms'[j.1]'j.2).ctors.length =>
        Classical.choose (hctorAt j k)
  have hctOk : classesCtors (oracleOps T) env_ctors p formerTys rd Ms' 0 Ms' = .ok ctors := by
    refine classesCtors_oracle_ok 0 (by simp [ctors]) ?_
    intro j M xs hM hxs
    have hjLt : j < Ms'.length := (List.getElem?_eq_some_iff.mp hM).1
    have hMEq : M = Ms'[j]'hjLt := Option.some.inj (hM.symm.trans (List.getElem?_eq_getElem hjLt))
    have hxsEq : xs = List.ofFn (fun k : Fin (Ms'[j]'hjLt).ctors.length =>
        Classical.choose (hctorAt ⟨j, hjLt⟩ k)) := by
      have h1 : ctors[j]? = some (List.ofFn fun k : Fin (Ms'[j]'hjLt).ctors.length =>
          Classical.choose (hctorAt ⟨j, hjLt⟩ k)) := by
        simp [ctors, hjLt]
      exact Option.some.inj (hxs.symm.trans h1)
    subst hMEq hxsEq
    refine ⟨by simp, fun k cA x hcA hx => ?_⟩
    have hkLt : k < (Ms'[j]'hjLt).ctors.length := (List.getElem?_eq_some_iff.mp hcA).1
    have hcAEq : cA = (Ms'[j]'hjLt).ctors[k]'hkLt :=
      Option.some.inj (hcA.symm.trans (List.getElem?_eq_getElem hkLt))
    have hxEq : x = Classical.choose (hctorAt ⟨j, hjLt⟩ ⟨k, hkLt⟩) := by
      have h1 : (List.ofFn fun k' : Fin (Ms'[j]'hjLt).ctors.length =>
          Classical.choose (hctorAt ⟨j, hjLt⟩ k'))[k]? =
          some (Classical.choose (hctorAt ⟨j, hjLt⟩ ⟨k, hkLt⟩)) := by
        simp [hkLt]
      exact Option.some.inj (hx.symm.trans h1)
    subst hcAEq hxEq
    simpa only [Nat.zero_add] using Classical.choose_spec (hctorAt ⟨j, hjLt⟩ ⟨k, hkLt⟩)
  exact ⟨ctors, hctOk, by simp [ctors], minors_count_of_classesCtors hctOk hndM hcovM⟩

/-- Discharges `prefixBinders` and binder metadata, wiring `blockNestCtx` +
`Stage4Closure.prefixBinders_exists`, also proving every binder in `pre` has metadata `g0.bm`
(and `display = default`). -/
theorem ordinaryStage4_prefixBinders_final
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
      g0.prefixBinders = some pre ∧
      pre.length = g0.nP + g0.slots.length ∧
      (∀ b ∈ pre, b.2 = g0.bm) ∧
      (∀ b ∈ pre, b.2.display = default) := by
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
  let g0 : ClassGen .anon := ⟨p.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
    structElimLevel p.elim p.large, []⟩
  obtain ⟨pre, hpre, hlen⟩ := prefixBinders_exists (g := g0) hplen hmot hmin
  have hbm : ∀ b ∈ pre, b.2 = g0.bm := by
    unfold ClassGen.prefixBinders at hpre
    change Option.bind _ _ = some pre at hpre
    rw [Option.bind_eq_some_iff] at hpre
    obtain ⟨slotBs, hsl, hEq⟩ := hpre
    simp only [pure, Option.some.injEq] at hEq
    subst hEq
    intro b hb
    rcases List.mem_append.mp hb with h1 | h2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
    · obtain ⟨s, hs, hget⟩ := List.mem_iff_getElem.mp h2
      have hmap : ∀ {xs : List Nat} {ys : List (Expr .anon × BinderMeta)}
          {f : Nat → Option (Expr .anon × BinderMeta)},
          xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
        intro xs
        induction xs with
        | nil =>
          intro ys f h; simp only [List.mapM_nil, pure, Option.some.injEq] at h
          subst h; intro _ hy; cases hy
        | cons a as ih =>
          intro ys f h
          rw [List.mapM_cons] at h
          cases hfa : f a with
          | none => rw [hfa] at h; cases h
          | some ya =>
            rw [hfa] at h
            cases hrest : as.mapM f with
            | none => rw [hrest] at h; cases h
            | some yas =>
              rw [hrest] at h
              simp only [bind, Option.bind, pure, Option.some.injEq] at h
              subst h
              intro y hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact ⟨a, List.mem_cons_self, hfa⟩
              · obtain ⟨x, hx, hfx⟩ := ih hrest y hy'
                exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
      obtain ⟨idx, _, hf⟩ := hmap hsl b h2
      dsimp only at hf
      cases hsl0 : g0.slots.getD idx default with
      | motive t =>
        rw [hsl0] at hf; dsimp only at hf
        cases hmt : g0.motiveTy _ (g0.nP + idx) with
        | none => rw [hmt] at hf; cases hf
        | some mty =>
          rw [hmt] at hf; simp only [bind, Option.bind, pure, Option.some.injEq] at hf
          rw [← hf]
      | minor c C ihs =>
        rw [hsl0] at hf; dsimp only at hf
        cases hfd : (g0.ctors.getD c []).find? (·.cv.name == C) with
        | none => rw [hfd] at hf; cases hf
        | some x =>
          rw [hfd] at hf; simp only [bind, Option.bind] at hf
          cases hmt : g0.minorTy c x (g0.nP + idx) with
          | none => rw [hmt] at hf; cases hf
          | some mty =>
            rw [hmt] at hf; simp only [pure, Option.some.injEq] at hf
            rw [← hf]
  refine ⟨pre, hpre, hlen, hbm, fun b hb => ?_⟩
  rw [hbm b hb]; rfl

private theorem consumeLeanSteps_to_consumeStar {find? : Key .anon → Option (ConstantInfo .anon)}
    {k : Nat} {t a : KExpr} (h : ConsumeLeanSteps find? k t a) :
    ConsumeStar find? t a := by
  induction h with
  | zero _ => exact .refl _
  | @step k' g' a₁ b' hhead h1 _ ih =>
    have hc : consumeWrapper find? g' = some a₁ := by
      unfold consumeLeanOnce at h1
      unfold consumeWrapper
      cases hfn : g'.getAppFn <;> rw [hfn] at h1 <;> try cases h1
      cases hargs : g'.getAppArgs <;> rw [hargs] at h1 <;> try cases h1
      dsimp only at h1 ⊢
      split at h1
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        rw [ite_eq_left hc.2]
        exact h1
      · cases h1
    exact .step hc ih

/-- Converts `Stage4Closure.WrapRelLean` (from `wrap_rel_any_mode_spec` or `ExprSemEq`) into
`Decl.WrapRelSem`, hence directly into kernel `DefEq` via `Decl.WrapRelSem.defeq`! -/
theorem wrapRelLean_to_wrapRelSem_s4 {find? : Key .anon → Option (ConstantInfo .anon)}
    {g d : KExpr} (h : WrapRelLean find? g d) :
    Decl.WrapRelSem find? g d := by
  induction h with
  | bvar i => exact .bvar i
  | fvar _ ih => exact .fvar ih
  | sort hu => exact .sort hu
  | const hus => exact .const hus
  | lit l => exact .lit l
  | app _ _ ihf iha => exact .app ihf iha
  | lam hpw hs _ _ ihw ihb =>
    exact .lam hpw (Decl.ConsumeStar.toWrapDomSem (consumeLeanSteps_to_consumeStar hs) ihw) ihb
  | forallE hpw hs _ _ ihw ihb =>
    exact .forallE hpw (Decl.ConsumeStar.toWrapDomSem (consumeLeanSteps_to_consumeStar hs) ihw) ihb
  | letE _ _ _ iht ihv ihb => exact .letE iht ihv ihb
  | proj _ ihe => exact .proj ihe

/-- Kernel `DefEq env depth d g` from `WrapRelLean env.find? g d` (covering BOTH `form ≠ 2`
via `WrapRelLean.ofExprSemEq` AND `form = 2` via `Stage4Closure.wrap_rel_any_mode_spec`). -/
theorem defeq_of_wrapRelLean_s4 {env : Env .anon} {depth : Nat} {g d : KExpr}
    (h : WrapRelLean env.find? g d)
    (hl : letFree d = true)
    (hok : Decl.defnAritiesOk env.find? g = true)
    (hlbb : g.looseBVarsBounded 0 = true) :
    DefEq env depth d g :=
  (wrapRelLean_to_wrapRelSem_s4 h).defeq hl hok hlbb

/-- Discharges `classRecTysOk` from per-slot `classGenRecTy`
witnesses and either `WrapRelLean` (`form = 2` via `wrap_rel_any_mode_spec`) or `ExprSemEq`
(`form ≠ 2` via `kexpr_struct_eq` + `build_rec_type_struct_eq_classGen` + `resetMeta_eq_of_posOf_perm`),
using `RecsAndTablesRun.classRecTysOk_oracle_ok`. -/
theorem ordinaryStage4_classRecTysOk_final
    {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {g : ClassGen .anon} {k : Nat}
    {rcs : List (RecShape .anon)} {tyAs : List (Expr .anon)} {recCls : List Nat}
    (hlen1 : rcs.length = tyAs.length)
    (hlen2 : rcs.length = recCls.length)
    (hper : ∀ (j : Nat) (rc : RecShape .anon) (tyA : Expr .anon) (c : Nat),
      rcs[j]? = some rc → tyAs[j]? = some tyA → recCls[j]? = some c →
      ∃ gty : Expr .anon,
        rc.tgt = (g.cls.getD c default).member.getD k ∧
        rc.rP = g.nP + g.slots.length ∧
        rc.mI = rc.rP + (g.cls.getD c default).nIdx ∧
        classGenRecTy g c = some gty ∧
        env.find? rc.cvR.name = none ∧
        reservedBasisNames.contains rc.cvR.name = false ∧
        rc.cvR.name.isProjFnShape = false ∧
        LevelParam.nodup rc.cvR.levelParams = true ∧
        gty.looseBVarsBounded 0 = true ∧
        gty.hasFvar = false ∧
        gty.allLevelParamsDefined rc.cvR.levelParams = true ∧
        gty.constsResolve env = true ∧
        (∃ s, rulesJ.infer env 0 gty s) ∧
        (∀ s, rulesJ.infer env 0 gty s → ∃ u, rulesJ.sort env 0 s u) ∧
        (rulesJ.defeq env 0 tyA gty ∨
          (WrapRelLean env.find? gty tyA ∧
            letFree tyA = true ∧
            Decl.defnAritiesOk env.find? gty = true))) :
    ∃ (gtys : List (Expr .anon)),
      gtys.length = rcs.length ∧
      classRecTysOk (oracleOps T) (mkFEnv env) g k rcs
        ((rcs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA }) recCls =
        .ok ((rcs.zip gtys).map fun (rc, gty) => { rc.cvR with type := gty }) := by
  have hex : ∀ j : Fin rcs.length,
      let rc := rcs[j.1]'j.2
      let tyA := tyAs[j.1]'(hlen1 ▸ j.2)
      let c := recCls[j.1]'(hlen2 ▸ j.2)
      ∃ gty : Expr .anon,
        rc.tgt = (g.cls.getD c default).member.getD k ∧
        rc.rP = g.nP + g.slots.length ∧
        rc.mI = rc.rP + (g.cls.getD c default).nIdx ∧
        classGenRecTy g c = some gty ∧
        env.find? rc.cvR.name = none ∧
        reservedBasisNames.contains rc.cvR.name = false ∧
        rc.cvR.name.isProjFnShape = false ∧
        LevelParam.nodup rc.cvR.levelParams = true ∧
        gty.looseBVarsBounded 0 = true ∧
        gty.hasFvar = false ∧
        gty.allLevelParamsDefined rc.cvR.levelParams = true ∧
        gty.constsResolve env = true ∧
        (∃ s, rulesJ.infer env 0 gty s) ∧
        (∀ s, rulesJ.infer env 0 gty s → ∃ u, rulesJ.sort env 0 s u) ∧
        rulesJ.defeq env 0 tyA gty := by
    intro j
    obtain ⟨gty, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
      hper j.1 _ _ _ (List.getElem?_eq_getElem j.2)
        (List.getElem?_eq_getElem (hlen1 ▸ j.2))
        (List.getElem?_eq_getElem (hlen2 ▸ j.2))
    refine ⟨gty, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_⟩
    rcases h15 with hdeq | ⟨hw, hlf, hok⟩
    · exact hdeq
    · exact defeq_of_wrapRelLean_s4 hw hlf hok h9
  let gtys : List (Expr .anon) := List.ofFn fun j : Fin rcs.length => Classical.choose (hex j)
  refine ⟨gtys, List.length_ofFn, ?_⟩
  refine classRecTysOk_oracle_ok hT (by simp [hlen1]) hlen2 (by simp [gtys]) ?_
  intro j rc cvRi c gty hrc hcv hc hgty
  have hjLt : j < rcs.length := (List.getElem?_eq_some_iff.mp hrc).1
  have hrcEq : rc = rcs[j]'hjLt := Option.some.inj (hrc.symm.trans (List.getElem?_eq_getElem hjLt))
  have hcEq : c = recCls[j]'(hlen2 ▸ hjLt) :=
    Option.some.inj (hc.symm.trans (List.getElem?_eq_getElem (hlen2 ▸ hjLt)))
  have hgtyEq : gty = Classical.choose (hex ⟨j, hjLt⟩) := by
    have h1 : gtys[j]? = some (Classical.choose (hex ⟨j, hjLt⟩)) := by simp [gtys, hjLt]
    exact Option.some.inj (hgty.symm.trans h1)
  have hcvEq : cvRi = { (rcs[j]'hjLt).cvR with type := tyAs[j]'(hlen1 ▸ hjLt) } := by
    have h1 : ((rcs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA })[j]? =
        some { (rcs[j]'hjLt).cvR with type := tyAs[j]'(hlen1 ▸ hjLt) } := by
      rw [List.getElem?_eq_getElem (by simp only [List.length_map, List.length_zip, ← hlen1, Nat.min_self]; exact hjLt)]
      simp [List.getElem_zip]
    exact Option.some.inj (hcv.symm.trans h1)
  subst hrcEq hcEq hgtyEq hcvEq
  exact Classical.choose_spec (hex ⟨j, hjLt⟩)

/-- Discharges `classRecsRulesOk`, wiring `Stage4Closure.infer_classGenRule_opened` and
`RecsGeneratorEq.classRecsRulesOk_of_genRules` into a single discharge producing `out`. -/
theorem ordinaryStage4_classRecsRulesOk_final
    {T : OracleTables} (hT : OracleSound T)
    {feT feR : FEnv .anon} {g : ClassGen .anon} {recOf : Nat → Option (Key .anon)}
    {cvGs : List (ConstantVal .anon)} {recCls : List Nat}
    (hpreLen : g.pre.length = g.nP + g.slots.length)
    (hpreBm : ∀ b ∈ g.pre, b.2 = g.bm)
    (h1 : cvGs.length = recCls.length)
    (hper : ∀ (j : Nat) (cvG : ConstantVal .anon) (c : Nat),
      cvGs[j]? = some cvG → recCls[j]? = some c →
      ∀ (k : Nat) (x : ClassCtor .anon), (g.ctors.getD c [])[k]? = some x →
        ∃ gen : Expr .anon,
          classGenRule g recOf (cvG.levelParams.map .param) c x = some gen ∧
          let n := g.nP + g.slots.length + x.nF
          gen.looseBVarsBounded 0 = true ∧
          gen.hasFvar = false ∧
          gen.allLevelParamsDefined cvG.levelParams = true ∧
          gen.constsResolveF feR = true ∧
          (∀ rbs rbody, gen.stripLams n = some (rbs, rbody) →
            rbs.all (fun b => b.1.constsResolveF feT) = true) ∧
          ∃ (fvs : List (Expr .anon)) (minorIdx motIdx d : Nat)
            (minorTy maj : Expr .anon) (args ifs margs : List (Expr .anon)),
            openLamsAtFvars n gen 0 = some (fvs, Expr.mkAppN (.fvar minorIdx minorTy) args) ∧
            minorIdx < n ∧
            margs.length = ifs.length + 1 ∧
            instPisWith args minorTy =
              some (Expr.mkAppN (.fvar motIdx
                (closeTelescope (ifs.map classBinder) d (.forallE maj (.sort g.elim) default))) margs) ∧
            ∀ (i : Nat) (a dom body : Expr .anon) (bm : BinderMeta),
              args[i]? = some a →
              instPisWith (args.take i) minorTy = some (.forallE dom body bm) →
              ∃ aty, Infer feR.env .full n a aty ∧ DefEq feR.env n aty dom) :
    ∃ rhssList : List (List (Expr .anon)),
      rhssList.length = cvGs.length ∧
      classRecsRulesOk (oracleOps T) .plain feT feR g recOf (Level.zeronessOf g.elim) cvGs recCls =
        .ok ((cvGs.zip (recCls.zip rhssList)).map fun (cvG, c, gens) =>
          (cvG, g.cls.getD c default, gens)) := by
  have hex : ∀ (j : Fin cvGs.length) (k : Fin (g.ctors.getD (recCls[j.1]'(h1 ▸ j.2)) []).length),
      let cvG := cvGs[j.1]'j.2
      let c := recCls[j.1]'(h1 ▸ j.2)
      let x := (g.ctors.getD c [])[k.1]'k.2
      ∃ gen : Expr .anon,
        classGenRule g recOf (cvG.levelParams.map .param) c x = some gen ∧
        let n := g.nP + g.slots.length + x.nF
        gen.looseBVarsBounded 0 = true ∧
        gen.hasFvar = false ∧
        gen.allLevelParamsDefined cvG.levelParams = true ∧
        gen.constsResolveF feR = true ∧
        (∃ fvs rest, openLamsAtFvars n gen 0 = some (fvs, rest) ∧
          (∃ ty, rulesJ.infer feR.env n rest ty) ∧
          (∀ ty, rulesJ.infer feR.env n rest ty →
            n = 0 ∨
            match rest.lamPw with
            | some pwI => Level.zeronessOf g.elim = pwI
            | none =>
              typeSortPW (fun _ => none) ty = some (Level.zeronessOf g.elim) ∨
              ((∃ tt, rulesJ.infer feR.env n ty tt) ∧
                ∀ tt, rulesJ.infer feR.env n ty tt →
                  (∃ v, rulesJ.sort feR.env n tt v) ∧
                  ∀ v, rulesJ.sort feR.env n tt v → Level.zeronessOf v = Level.zeronessOf g.elim))) ∧
        (∀ rbs rbody, gen.stripLams n = some (rbs, rbody) →
          rbs.all (fun b => b.1.constsResolveF feT) = true) := by
    intro j k
    obtain ⟨gen, hgr, hlb, hnfv, hlps, hresR, hdomRes, fvs, minorIdx, motIdx, d, minorTy, maj,
      args, ifs, margs, hopen, hidx, hmlen, hinst, hargs⟩ :=
      hper j.1 _ _ (List.getElem?_eq_getElem j.2) (List.getElem?_eq_getElem (h1 ▸ j.2))
        k.1 _ (List.getElem?_eq_getElem k.2)
    obtain ⟨hinf, hdatum⟩ := infer_classGenRule_opened hidx hmlen hinst hargs
    exact ⟨gen, hgr, hlb, hnfv, hlps, hresR, ⟨fvs, _, hopen, hinf, hdatum⟩, hdomRes⟩
  let rhssList : List (List (Expr .anon)) :=
    List.ofFn fun j : Fin cvGs.length =>
      List.ofFn fun k : Fin (g.ctors.getD (recCls[j.1]'(h1 ▸ j.2)) []).length =>
        Classical.choose (hex j k)
  refine ⟨rhssList, List.length_ofFn, ?_⟩
  refine classRecsRulesOk_of_genRules hT hpreLen hpreBm h1 (by simp [rhssList]) ?_
  intro j cvG c gens hcv hc hgens
  have hjLt : j < cvGs.length := (List.getElem?_eq_some_iff.mp hcv).1
  have hcvEq : cvG = cvGs[j]'hjLt := Option.some.inj (hcv.symm.trans (List.getElem?_eq_getElem hjLt))
  have hcEq : c = recCls[j]'(h1 ▸ hjLt) :=
    Option.some.inj (hc.symm.trans (List.getElem?_eq_getElem (h1 ▸ hjLt)))
  have hgensEq : gens = List.ofFn (fun k : Fin (g.ctors.getD (recCls[j]'(h1 ▸ hjLt)) []).length =>
      Classical.choose (hex ⟨j, hjLt⟩ k)) := by
    have hAt : rhssList[j]? = some (List.ofFn fun k : Fin (g.ctors.getD (recCls[j]'(h1 ▸ hjLt)) []).length =>
        Classical.choose (hex ⟨j, hjLt⟩ k)) := by
      simp [rhssList, hjLt]
    exact Option.some.inj (hgens.symm.trans hAt)
  subst hcvEq hcEq hgensEq
  refine ⟨by simp, fun k x gen hx hgen => ?_⟩
  have hkLt : k < (g.ctors.getD (recCls[j]'(h1 ▸ hjLt)) []).length := (List.getElem?_eq_some_iff.mp hx).1
  have hxEq : x = (g.ctors.getD (recCls[j]'(h1 ▸ hjLt)) [])[k]'hkLt :=
    Option.some.inj (hx.symm.trans (List.getElem?_eq_getElem hkLt))
  have hgenEq : gen = Classical.choose (hex ⟨j, hjLt⟩ ⟨k, hkLt⟩) := by
    have hAt : (List.ofFn fun k' : Fin (g.ctors.getD (recCls[j]'(h1 ▸ hjLt)) []).length =>
        Classical.choose (hex ⟨j, hjLt⟩ k'))[k]? =
        some (Classical.choose (hex ⟨j, hjLt⟩ ⟨k, hkLt⟩)) := by
      rw [List.getElem?_ofFn]
      rw [dite_eq_left hkLt]
    exact Option.some.inj (hgen.symm.trans hAt)
  subst hxEq hgenEq
  exact Classical.choose_spec (hex ⟨j, hjLt⟩ ⟨k, hkLt⟩)

/-! ## Section 6: `hmajorRaw` (`tgtStoredRules_fire_ne_inert`) & `hstoredRaw` (`ZetaBindersFuel ∨ WrapBindersFuel`) -/

/-! ### Algebraic `tgtStoredRules_fire_ne_inert` on `classGenRecTy` (covers both `form ≠ 2` and `form = 2`) -/

private theorem wrapForalls_stripPis_s4 (bm : BinderMeta) :
    ∀ (ds : List (Expr .anon)) (body : Expr .anon),
      (wrapForalls body ds bm).stripPis ds.length = some (ds.map (·, bm), body)
  | [], body => rfl
  | d :: ds, body => by
    simp only [wrapForalls, List.length_cons, Expr.stripPis, wrapForalls_stripPis_s4 bm ds body,
      Option.map_some, List.map_cons]

private theorem stripPis_add_s4 :
    ∀ (n₁ n₂ : Nat) {e r₁ r₂ : Expr .anon} {bs₁ bs₂ : List (Expr .anon × BinderMeta)},
      e.stripPis n₁ = some (bs₁, r₁) →
      r₁.stripPis n₂ = some (bs₂, r₂) →
      e.stripPis (n₁ + n₂) = some (bs₁ ++ bs₂, r₂)
  | 0, n₂, e, r₁, r₂, bs₁, bs₂, h1, h2 => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simpa using h2
  | n₁ + 1, n₂, .forallE t b m, r₁, r₂, bs₁, bs₂, h1, h2 => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h1
    obtain ⟨⟨bs₁', r₁'⟩, hst, hmk⟩ := h1
    simp only [Prod.mk.injEq] at hmk
    obtain ⟨rfl, rfl⟩ := hmk
    have ih := stripPis_add_s4 n₁ n₂ hst h2
    rw [show n₁ + 1 + n₂ = (n₁ + n₂) + 1 by omega]
    simp only [Expr.stripPis, ih, Option.map_some, List.cons_append]
  | _ + 1, _, .bvar _, _, _, _, _, h1, _ | _ + 1, _, .fvar _ _, _, _, _, _, h1, _
  | _ + 1, _, .sort _, _, _, _, _, h1, _ | _ + 1, _, .const _ _, _, _, _, _, h1, _
  | _ + 1, _, .app _ _, _, _, _, _, h1, _ | _ + 1, _, .lam _ _ _, _, _, _, _, h1, _
  | _ + 1, _, .letE _ _ _ _, _, _, _, _, h1, _ | _ + 1, _, .lit _, _, _, _, _, h1, _
  | _ + 1, _, .proj _ _ _, _, _, _, _, h1, _ => by simp [Expr.stripPis] at h1

private theorem stripPis_of_resetMeta_s4 :
    ∀ (n : Nat) {a b : Expr .anon} {bsb : List (Expr .anon × BinderMeta)} {rb : Expr .anon},
      a.resetMeta = b.resetMeta →
      b.stripPis n = some (bsb, rb) →
      ∃ bsa ra, a.stripPis n = some (bsa, ra) ∧ ra.resetMeta = rb.resetMeta
  | 0, a, b, bsb, rb, hrm, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], a, rfl, hrm⟩
  | n + 1, a, .forallE tb bb mb, bsb, rb, hrm, h => by
    cases a with
    | forallE ta ba ma =>
      simp only [Expr.resetMeta, Expr.forallE.injEq] at hrm
      simp only [Expr.stripPis, Option.map_eq_some_iff] at h
      obtain ⟨⟨bsb', rb'⟩, hst, hmk⟩ := h
      simp only [Prod.mk.injEq] at hmk
      obtain ⟨rfl, rfl⟩ := hmk
      obtain ⟨bsa', ra', hstA, hrmA⟩ := stripPis_of_resetMeta_s4 n hrm.2.1 hst
      exact ⟨(ta, ma) :: bsa', ra', by simp only [Expr.stripPis, hstA, Option.map_some], hrmA⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ => simp [Expr.resetMeta] at hrm
  | _ + 1, _, .bvar _, _, _, _, h | _ + 1, _, .fvar _ _, _, _, _, h | _ + 1, _, .sort _, _, _, _, h
  | _ + 1, _, .const _ _, _, _, _, h | _ + 1, _, .app _ _, _, _, _, h | _ + 1, _, .lam _ _ _, _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, _, h | _ + 1, _, .lit _, _, _, _, h | _ + 1, _, .proj _ _ _, _, _, _, h => by
    simp [Expr.stripPis] at h

private theorem getAppFn_args_of_resetMeta_s4 :
    ∀ {a b : Expr .anon}, a.resetMeta = b.resetMeta →
      a.getAppFn.resetMeta = b.getAppFn.resetMeta ∧
      a.getAppArgs.map Expr.resetMeta = b.getAppArgs.map Expr.resetMeta := by
  intro a
  induction a with
  | app f x ihf _ =>
    intro b hrm
    cases b with
    | app f' x' =>
      simp only [Expr.resetMeta, Expr.app.injEq] at hrm
      obtain ⟨hfn, hargs⟩ := ihf hrm.1
      exact ⟨hfn, by simp only [Expr.getAppArgs, List.map_append, List.map_singleton, hargs, hrm.2]⟩
    | _ => simp [Expr.resetMeta] at hrm
  | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _
  | letE _ _ _ _ | lit _ | proj _ _ _ =>
    intro b hrm
    cases b with
    | app _ _ => simp [Expr.resetMeta] at hrm
    | _ => exact ⟨hrm, rfl⟩

private theorem getAppArgs_mkAppN_const_s4 (n : Key .anon) (ls : List Level) :
    ∀ (args : List (Expr .anon)),
      (Expr.mkAppN (.const n ls) args).getAppFn = .const n ls ∧
      (Expr.mkAppN (.const n ls) args).getAppArgs = args := by
  have haux : ∀ (args : List (Expr .anon)) (f : Expr .anon),
      (Expr.mkAppN f args).getAppArgs = f.getAppArgs ++ args := by
    intro args
    induction args with
    | nil => intro f; simp [Expr.mkAppN]
    | cons a rest ih =>
      intro f
      simp only [Expr.mkAppN, ih, Expr.getAppArgs, List.append_assoc, List.singleton_append]
  intro args
  refine ⟨by rw [getAppFn_mkAppN_s4]; rfl, ?_⟩
  rw [haux args (.const n ls)]
  rfl

private theorem resetMeta_eq_bvar_inv_s4 {e : Expr .anon} {i : Nat}
    (h : e.resetMeta = (Expr.bvar i : Expr .anon).resetMeta) : e = .bvar i := by
  cases e <;> simp [Expr.resetMeta] at h
  exact congrArg Expr.bvar h

private theorem lowerBVars_liftLooseBVars_s4 (k : Nat) :
    ∀ (e : Expr .anon) (c : Nat),
      (e.liftLooseBVars k c).lowerBVars k c = e
  | .bvar i, c => by
    simp only [Expr.liftLooseBVars]
    by_cases h : c ≤ i
    · rw [ite_eq_left h, Expr.lowerBVars, ite_eq_left (by omega : c + k ≤ i + k)]
      simp
    · rw [ite_eq_right h, Expr.lowerBVars, ite_eq_right (by omega : ¬ c + k ≤ i)]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by
    simp [Expr.liftLooseBVars, Expr.lowerBVars,
      lowerBVars_liftLooseBVars_s4 k f c, lowerBVars_liftLooseBVars_s4 k a c]
  | .lam t b _, c => by
    simp [Expr.liftLooseBVars, Expr.lowerBVars,
      lowerBVars_liftLooseBVars_s4 k t c, lowerBVars_liftLooseBVars_s4 k b (c + 1)]
  | .forallE t b _, c => by
    simp [Expr.liftLooseBVars, Expr.lowerBVars,
      lowerBVars_liftLooseBVars_s4 k t c, lowerBVars_liftLooseBVars_s4 k b (c + 1)]
  | .letE t v b _, c => by
    simp [Expr.liftLooseBVars, Expr.lowerBVars,
      lowerBVars_liftLooseBVars_s4 k t c, lowerBVars_liftLooseBVars_s4 k v c,
      lowerBVars_liftLooseBVars_s4 k b (c + 1)]
  | .proj _ _ e, c => by
    simpa [Expr.liftLooseBVars, Expr.lowerBVars] using lowerBVars_liftLooseBVars_s4 k e c

private theorem resetMeta_liftLooseBVars_s4 (k : Nat) :
    ∀ (e : Expr .anon) (c : Nat),
      (e.liftLooseBVars k c).resetMeta = e.resetMeta.liftLooseBVars k c
  | .bvar i, c => by simp only [Expr.liftLooseBVars, Expr.resetMeta]; split <;> rfl
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by
    simp [Expr.liftLooseBVars, Expr.resetMeta,
      resetMeta_liftLooseBVars_s4 k f c, resetMeta_liftLooseBVars_s4 k a c]
  | .lam t b _, c => by
    simp [Expr.liftLooseBVars, Expr.resetMeta,
      resetMeta_liftLooseBVars_s4 k t c, resetMeta_liftLooseBVars_s4 k b (c + 1)]
  | .forallE t b _, c => by
    simp [Expr.liftLooseBVars, Expr.resetMeta,
      resetMeta_liftLooseBVars_s4 k t c, resetMeta_liftLooseBVars_s4 k b (c + 1)]
  | .letE t v b _, c => by
    simp [Expr.liftLooseBVars, Expr.resetMeta,
      resetMeta_liftLooseBVars_s4 k t c, resetMeta_liftLooseBVars_s4 k v c,
      resetMeta_liftLooseBVars_s4 k b (c + 1)]
  | .proj _ _ e, c => by
    simpa [Expr.liftLooseBVars, Expr.resetMeta] using resetMeta_liftLooseBVars_s4 k e c

private theorem resetMeta_lowerBVars_s4 (k : Nat) :
    ∀ (e : Expr .anon) (c : Nat),
      (e.lowerBVars k c).resetMeta = e.resetMeta.lowerBVars k c
  | .bvar i, c => by simp only [Expr.lowerBVars, Expr.resetMeta]; split <;> rfl
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by
    simp [Expr.lowerBVars, Expr.resetMeta,
      resetMeta_lowerBVars_s4 k f c, resetMeta_lowerBVars_s4 k a c]
  | .lam t b _, c => by
    simp [Expr.lowerBVars, Expr.resetMeta,
      resetMeta_lowerBVars_s4 k t c, resetMeta_lowerBVars_s4 k b (c + 1)]
  | .forallE t b _, c => by
    simp [Expr.lowerBVars, Expr.resetMeta,
      resetMeta_lowerBVars_s4 k t c, resetMeta_lowerBVars_s4 k b (c + 1)]
  | .letE t v b _, c => by
    simp [Expr.lowerBVars, Expr.resetMeta,
      resetMeta_lowerBVars_s4 k t c, resetMeta_lowerBVars_s4 k v c,
      resetMeta_lowerBVars_s4 k b (c + 1)]
  | .proj _ _ e, c => by
    simpa [Expr.lowerBVars, Expr.resetMeta] using resetMeta_lowerBVars_s4 k e c

private theorem lift_lower_of_resetMeta_lift_s4 (k : Nat) :
    ∀ {e p : Expr .anon} (c : Nat),
      e.resetMeta = (p.liftLooseBVars k c).resetMeta →
      (e.lowerBVars k c).liftLooseBVars k c = e := by
  intro e
  induction e with
  | bvar i =>
    intro p c h
    cases p with
    | bvar j =>
      simp only [Expr.liftLooseBVars, Expr.resetMeta] at h
      by_cases hj : c ≤ j
      · rw [ite_eq_left hj] at h
        simp only [Expr.resetMeta, Expr.bvar.injEq] at h
        subst h
        simp [Expr.lowerBVars, Expr.liftLooseBVars, show c + k ≤ j + k by omega, hj]
      · rw [ite_eq_right hj] at h
        simp only [Expr.resetMeta, Expr.bvar.injEq] at h
        subst h
        simp [Expr.lowerBVars, Expr.liftLooseBVars, show ¬ c + k ≤ i by omega, hj]
    | _ => simp [Expr.liftLooseBVars, Expr.resetMeta] at h
  | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _ _; rfl
  | app f a ihf iha =>
    intro p c h
    cases p with
    | app f' a' =>
      simp only [Expr.liftLooseBVars, Expr.resetMeta, Expr.app.injEq] at h
      simp [Expr.lowerBVars, Expr.liftLooseBVars, ihf c h.1, iha c h.2]
    | bvar _ => simp only [Expr.liftLooseBVars] at h; split at h <;> simp [Expr.resetMeta] at h
    | _ => simp [Expr.liftLooseBVars, Expr.resetMeta] at h
  | lam t b m iht ihb =>
    intro p c h
    cases p with
    | lam t' b' m' =>
      simp only [Expr.liftLooseBVars, Expr.resetMeta, Expr.lam.injEq] at h
      simp [Expr.lowerBVars, Expr.liftLooseBVars, iht c h.1, ihb (c + 1) h.2.1]
    | bvar _ => simp only [Expr.liftLooseBVars] at h; split at h <;> simp [Expr.resetMeta] at h
    | _ => simp [Expr.liftLooseBVars, Expr.resetMeta] at h
  | forallE t b m iht ihb =>
    intro p c h
    cases p with
    | forallE t' b' m' =>
      simp only [Expr.liftLooseBVars, Expr.resetMeta, Expr.forallE.injEq] at h
      simp [Expr.lowerBVars, Expr.liftLooseBVars, iht c h.1, ihb (c + 1) h.2.1]
    | bvar _ => simp only [Expr.liftLooseBVars] at h; split at h <;> simp [Expr.resetMeta] at h
    | _ => simp [Expr.liftLooseBVars, Expr.resetMeta] at h
  | letE t v b m iht ihv ihb =>
    intro p c h
    cases p with
    | letE t' v' b' m' =>
      simp only [Expr.liftLooseBVars, Expr.resetMeta, Expr.letE.injEq] at h
      simp [Expr.lowerBVars, Expr.liftLooseBVars, iht c h.1, ihv c h.2.1, ihb (c + 1) h.2.2.1]
    | bvar _ => simp only [Expr.liftLooseBVars] at h; split at h <;> simp [Expr.resetMeta] at h
    | _ => simp [Expr.liftLooseBVars, Expr.resetMeta] at h
  | proj s i e ihe =>
    intro p c h
    cases p with
    | proj s' i' e' =>
      simp only [Expr.liftLooseBVars, Expr.resetMeta, Expr.proj.injEq] at h
      simpa [Expr.lowerBVars, Expr.liftLooseBVars] using ihe c h.2.2
    | bvar _ => simp only [Expr.liftLooseBVars] at h; split at h <;> simp [Expr.resetMeta] at h
    | _ => simp [Expr.liftLooseBVars, Expr.resetMeta] at h

private theorem lowerBVars_props_of_resetMeta_s4 {d : Nat}
    {env : Env .anon} :
    ∀ {e p : Expr .anon},
      e.resetMeta = p.resetMeta →
      (p.hasFvar = false → e.hasFvar = false) ∧
      (p.looseBVarsBounded d = true → e.looseBVarsBounded d = true) ∧
      (p.constsResolve env = true → e.constsResolve env = true) := by
  intro e
  induction e generalizing d with
  | bvar i =>
    intro p h; cases p <;> simp [Expr.resetMeta] at h
    subst h; exact ⟨fun _ => rfl, id, fun _ => rfl⟩
  | fvar _ _ iht =>
    intro p h; cases p <;> simp [Expr.resetMeta] at h
    exact ⟨fun hp => by simp [Expr.hasFvar] at hp, fun _ => rfl,
      fun hp => by simp only [Expr.constsResolve] at hp ⊢; exact (iht (d := d) h.2).2.2 hp⟩
  | sort _ =>
    intro p h; cases p <;> simp [Expr.resetMeta] at h
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | const n us =>
    intro p h; cases p <;> simp [Expr.resetMeta] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨fun _ => rfl, fun _ => rfl, id⟩
  | lit _ =>
    intro p h; cases p <;> simp [Expr.resetMeta] at h
    subst h; exact ⟨fun _ => rfl, fun _ => rfl, id⟩
  | app f a ihf iha =>
    intro p h; cases p <;> simp [Expr.resetMeta] at h
    have hf := ihf (d := d) h.1; have ha := iha (d := d) h.2
    refine ⟨fun hp => by simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hp ⊢; exact ⟨hf.1 hp.1, ha.1 hp.2⟩,
      fun hp => by simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hp ⊢; exact ⟨hf.2.1 hp.1, ha.2.1 hp.2⟩,
      fun hp => by simp only [Expr.constsResolve, Bool.and_eq_true] at hp ⊢; exact ⟨hf.2.2 hp.1, ha.2.2 hp.2⟩⟩
  | lam t b _ iht ihb =>
    intro p h; cases p <;> simp [Expr.resetMeta] at h
    have ht := iht (d := d) h.1; have hb := ihb (d := d + 1) h.2
    refine ⟨fun hp => by simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hp ⊢; exact ⟨ht.1 hp.1, hb.1 hp.2⟩,
      fun hp => by simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hp ⊢; exact ⟨ht.2.1 hp.1, hb.2.1 hp.2⟩,
      fun hp => by simp only [Expr.constsResolve, Bool.and_eq_true] at hp ⊢; exact ⟨ht.2.2 hp.1, hb.2.2 hp.2⟩⟩
  | forallE t b _ iht ihb =>
    intro p h; cases p <;> simp [Expr.resetMeta] at h
    have ht := iht (d := d) h.1; have hb := ihb (d := d + 1) h.2
    refine ⟨fun hp => by simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hp ⊢; exact ⟨ht.1 hp.1, hb.1 hp.2⟩,
      fun hp => by simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hp ⊢; exact ⟨ht.2.1 hp.1, hb.2.1 hp.2⟩,
      fun hp => by simp only [Expr.constsResolve, Bool.and_eq_true] at hp ⊢; exact ⟨ht.2.2 hp.1, hb.2.2 hp.2⟩⟩
  | letE t v b _ iht ihv ihb =>
    intro p h; cases p <;> simp [Expr.resetMeta] at h
    have ht := iht (d := d) h.1; have hv := ihv (d := d) h.2.1; have hb := ihb (d := d + 1) h.2.2.1
    refine ⟨fun hp => by simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hp ⊢; exact ⟨⟨ht.1 hp.1.1, hv.1 hp.1.2⟩, hb.1 hp.2⟩,
      fun hp => by simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hp ⊢; exact ⟨⟨ht.2.1 hp.1.1, hv.2.1 hp.1.2⟩, hb.2.1 hp.2⟩,
      fun hp => by simp only [Expr.constsResolve, Bool.and_eq_true] at hp ⊢; exact ⟨⟨ht.2.2 hp.1.1, hv.2.2 hp.1.2⟩, hb.2.2 hp.2⟩⟩
  | proj _ _ s ihs =>
    intro p h; cases p <;> simp [Expr.resetMeta] at h
    obtain ⟨rfl, rfl, he⟩ := h
    have hs := ihs (d := d) he
    exact ⟨hs.1, hs.2.1, fun hp => by
      simp only [Expr.constsResolve, Bool.and_eq_true] at hp ⊢
      exact ⟨hp.1, hs.2.2 hp.2⟩⟩

private theorem allLevelParamsDefined_lowerBVars_s4 {lps : List LevelParam} (k : Nat) :
    ∀ (e : Expr .anon) (c : Nat),
      e.allLevelParamsDefined lps = true → (e.lowerBVars k c).allLevelParamsDefined lps = true
  | .bvar _, _, _ => by simp only [Expr.lowerBVars]; split <;> rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.lowerBVars, Expr.allLevelParamsDefined,
      allLevelParamsDefined_lowerBVars_s4 k f c h.1, allLevelParamsDefined_lowerBVars_s4 k a c h.2]
  | .lam t b _, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.lowerBVars, Expr.allLevelParamsDefined,
      allLevelParamsDefined_lowerBVars_s4 k t c h.1.1,
      allLevelParamsDefined_lowerBVars_s4 k b (c + 1) h.1.2, h.2]
  | .forallE t b _, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.lowerBVars, Expr.allLevelParamsDefined,
      allLevelParamsDefined_lowerBVars_s4 k t c h.1.1,
      allLevelParamsDefined_lowerBVars_s4 k b (c + 1) h.1.2, h.2]
  | .letE t v b _, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.lowerBVars, Expr.allLevelParamsDefined,
      allLevelParamsDefined_lowerBVars_s4 k t c h.1.1,
      allLevelParamsDefined_lowerBVars_s4 k v c h.1.2,
      allLevelParamsDefined_lowerBVars_s4 k b (c + 1) h.2]
  | .proj _ _ s, c, h => by
    simpa [Expr.lowerBVars, Expr.allLevelParamsDefined] using allLevelParamsDefined_lowerBVars_s4 k s c h

private theorem allLevelParamsDefined_of_stripPis_s4 {lps : List LevelParam} :
    ∀ (n : Nat) {e r : Expr .anon} {bs : List (Expr .anon × BinderMeta)},
      e.allLevelParamsDefined lps = true →
      e.stripPis n = some (bs, r) →
      r.allLevelParamsDefined lps = true
  | 0, e, r, bs, hdef, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact hdef
  | n + 1, .forallE t b m, r, bs, hdef, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hdef
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', r'⟩, hst, hmk⟩ := h
    simp only [Prod.mk.injEq] at hmk
    obtain ⟨_, rfl⟩ := hmk
    exact allLevelParamsDefined_of_stripPis_s4 n hdef.1.2 hst
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, h => by
    simp [Expr.stripPis] at h

private theorem allLevelParamsDefined_getAppArgs_s4 {lps : List LevelParam} :
    ∀ (e : Expr .anon),
      e.allLevelParamsDefined lps = true →
      ∀ x ∈ e.getAppArgs, x.allLevelParamsDefined lps = true
  | .app f a, hdef => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true, Expr.getAppArgs,
      List.mem_append, List.mem_singleton] at hdef ⊢
    rintro x (hx | rfl)
    · exact allLevelParamsDefined_getAppArgs_s4 f hdef.1 x hx
    · exact hdef.2
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lam _ _ _, _
  | .forallE _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => by
    simp [Expr.getAppArgs]

private theorem allLevelParamsDefined_getAppFn_s4 {lps : List LevelParam} :
    ∀ (e : Expr .anon),
      e.allLevelParamsDefined lps = true → e.getAppFn.allLevelParamsDefined lps = true
  | .app f a, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    exact allLevelParamsDefined_getAppFn_s4 f h.1
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .lam _ _ _, h
  | .forallE _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => h

private theorem abstractPrefix_lit_s4 (l : Literal) :
    ∀ (n c : Nat), abstractPrefix n c (.lit l) = .lit l
  | 0, _ => rfl
  | n + 1, c => abstractPrefix_lit_s4 l n (c + 1)

private theorem abstractPrefix_letE_s4 (t v b : Expr .anon) (lm : LetMeta) :
    ∀ (n c : Nat), abstractPrefix n c (.letE t v b lm) =
      .letE (abstractPrefix n c t) (abstractPrefix n c v) (abstractPrefix n (c + 1) b) lm
  | 0, _ => rfl
  | n + 1, c => by
    change abstractPrefix n (c + 1) ((Expr.letE t v b lm).abstract1 n c) = _
    simp only [Expr.abstract1]
    exact abstractPrefix_letE_s4 _ _ _ lm n (c + 1)

private theorem abstractPrefix_proj_s4 (s : Key .anon) (i : Nat) (e : Expr .anon) :
    ∀ (n c : Nat), abstractPrefix n c (.proj s i e) = .proj s i (abstractPrefix n c e)
  | 0, _ => rfl
  | n + 1, c => by
    change abstractPrefix n (c + 1) ((Expr.proj s i e).abstract1 n c) = _
    simp only [Expr.abstract1]
    exact abstractPrefix_proj_s4 s i _ n (c + 1)

private theorem fvarsLt_of_fvarB_le_s4 (n : Nat) :
    ∀ (e : Expr .anon), e.fvarB ≤ n → FvarsLt n e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar j _, h => by rw [Expr.fvarB_eq] at h; simp only [Expr.fvarRange] at h; simp only [FvarsLt]; omega
  | .app f a, h => by
    rw [Expr.fvarB_eq] at h; simp only [Expr.fvarRange, Nat.max_le] at h
    exact ⟨fvarsLt_of_fvarB_le_s4 n f (Expr.fvarB_eq f ▸ h.1),
      fvarsLt_of_fvarB_le_s4 n a (Expr.fvarB_eq a ▸ h.2)⟩
  | .lam t b _, h => by
    rw [Expr.fvarB_eq] at h; simp only [Expr.fvarRange, Nat.max_le] at h
    exact ⟨fvarsLt_of_fvarB_le_s4 n t (Expr.fvarB_eq t ▸ h.1),
      fvarsLt_of_fvarB_le_s4 n b (Expr.fvarB_eq b ▸ h.2)⟩
  | .forallE t b _, h => by
    rw [Expr.fvarB_eq] at h; simp only [Expr.fvarRange, Nat.max_le] at h
    exact ⟨fvarsLt_of_fvarB_le_s4 n t (Expr.fvarB_eq t ▸ h.1),
      fvarsLt_of_fvarB_le_s4 n b (Expr.fvarB_eq b ▸ h.2)⟩
  | .letE t v b _, h => by
    rw [Expr.fvarB_eq] at h; simp only [Expr.fvarRange, Nat.max_le] at h
    exact ⟨fvarsLt_of_fvarB_le_s4 n t (Expr.fvarB_eq t ▸ h.1.1),
      fvarsLt_of_fvarB_le_s4 n v (Expr.fvarB_eq v ▸ h.1.2),
      fvarsLt_of_fvarB_le_s4 n b (Expr.fvarB_eq b ▸ h.2)⟩
  | .proj _ _ e, h => by
    rw [Expr.fvarB_eq] at h; simp only [Expr.fvarRange] at h
    exact fvarsLt_of_fvarB_le_s4 n e (Expr.fvarB_eq e ▸ h)

private theorem abstractPrefix_hasFvar_false_s4 (k : Nat) :
    ∀ (e : Expr .anon) (cut : Nat), e.fvarB ≤ k → (abstractPrefix k cut e).hasFvar = false
  | .bvar _, _, _ => by simp [abstractPrefix_bvar, Expr.hasFvar]
  | .sort _, _, _ => by simp [abstractPrefix_sort, Expr.hasFvar]
  | .const _ _, _, _ => by simp [abstractPrefix_const, Expr.hasFvar]
  | .lit l, cut, _ => by rw [abstractPrefix_lit_s4]; rfl
  | .fvar i ty, cut, hfb => by
    rw [Expr.fvarB_eq] at hfb; simp only [Expr.fvarRange] at hfb
    rw [abstractPrefix_fvar_lt k cut i ty (by omega)]; rfl
  | .app f a, cut, hfb => by
    rw [Expr.fvarB_eq] at hfb; simp only [Expr.fvarRange, Nat.max_le] at hfb
    rw [abstractPrefix_app]
    simp [Expr.hasFvar, abstractPrefix_hasFvar_false_s4 k f cut (Expr.fvarB_eq f ▸ hfb.1),
      abstractPrefix_hasFvar_false_s4 k a cut (Expr.fvarB_eq a ▸ hfb.2)]
  | .lam t b bm, cut, hfb => by
    rw [Expr.fvarB_eq] at hfb; simp only [Expr.fvarRange, Nat.max_le] at hfb
    rw [abstractPrefix_lam]
    simp [Expr.hasFvar, abstractPrefix_hasFvar_false_s4 k t cut (Expr.fvarB_eq t ▸ hfb.1),
      abstractPrefix_hasFvar_false_s4 k b (cut + 1) (Expr.fvarB_eq b ▸ hfb.2)]
  | .forallE t b bm, cut, hfb => by
    rw [Expr.fvarB_eq] at hfb; simp only [Expr.fvarRange, Nat.max_le] at hfb
    rw [abstractPrefix_forallE]
    simp [Expr.hasFvar, abstractPrefix_hasFvar_false_s4 k t cut (Expr.fvarB_eq t ▸ hfb.1),
      abstractPrefix_hasFvar_false_s4 k b (cut + 1) (Expr.fvarB_eq b ▸ hfb.2)]
  | .letE t v b lm, cut, hfb => by
    rw [Expr.fvarB_eq] at hfb; simp only [Expr.fvarRange, Nat.max_le] at hfb
    rw [abstractPrefix_letE_s4]
    simp [Expr.hasFvar, abstractPrefix_hasFvar_false_s4 k t cut (Expr.fvarB_eq t ▸ hfb.1.1),
      abstractPrefix_hasFvar_false_s4 k v cut (Expr.fvarB_eq v ▸ hfb.1.2),
      abstractPrefix_hasFvar_false_s4 k b (cut + 1) (Expr.fvarB_eq b ▸ hfb.2)]
  | .proj s i e, cut, hfb => by
    rw [Expr.fvarB_eq] at hfb; simp only [Expr.fvarRange] at hfb
    rw [abstractPrefix_proj_s4]
    exact abstractPrefix_hasFvar_false_s4 k e cut (Expr.fvarB_eq e ▸ hfb)

private theorem abstractPrefix_looseBVarsBounded_s4 (k : Nat) :
    ∀ (e : Expr .anon) (cut : Nat), e.bvarB ≤ cut → (abstractPrefix k cut e).looseBVarsBounded (cut + k) = true
  | .bvar i, cut, hbb => by
    rw [Expr.bvarB_eq] at hbb; simp only [Expr.bvarBound] at hbb
    rw [abstractPrefix_bvar]; simp only [Expr.looseBVarsBounded, decide_eq_true_eq]; omega
  | .sort _, _, _ => by simp [abstractPrefix_sort, Expr.looseBVarsBounded]
  | .const _ _, _, _ => by simp [abstractPrefix_const, Expr.looseBVarsBounded]
  | .lit l, cut, _ => by rw [abstractPrefix_lit_s4]; rfl
  | .fvar i ty, cut, _ => by
    by_cases hlt : i < k
    · rw [abstractPrefix_fvar_lt k cut i ty hlt]; simp only [Expr.looseBVarsBounded, decide_eq_true_eq]; omega
    · rw [abstractPrefix_fvar_ge k cut i ty (Nat.le_of_not_lt hlt)]; rfl
  | .app f a, cut, hbb => by
    rw [Expr.bvarB_eq] at hbb; simp only [Expr.bvarBound] at hbb
    have hf : f.bvarB ≤ cut := Expr.bvarB_eq f ▸ le_trans (Nat.le_max_left _ _) hbb
    have ha : a.bvarB ≤ cut := Expr.bvarB_eq a ▸ le_trans (Nat.le_max_right _ _) hbb
    rw [abstractPrefix_app]
    simp [Expr.looseBVarsBounded, abstractPrefix_looseBVarsBounded_s4 k f cut hf,
      abstractPrefix_looseBVarsBounded_s4 k a cut ha]
  | .lam t b bm, cut, hbb => by
    rw [Expr.bvarB_eq] at hbb; simp only [Expr.bvarBound] at hbb
    have ht : t.bvarB ≤ cut := Expr.bvarB_eq t ▸ le_trans (Nat.le_max_left _ _) hbb
    have hb0 : b.bvarB - 1 ≤ cut := Expr.bvarB_eq b ▸ le_trans (Nat.le_max_right _ _) hbb
    rw [abstractPrefix_lam]
    have hb := abstractPrefix_looseBVarsBounded_s4 k b (cut + 1) (by omega)
    rw [show cut + 1 + k = cut + k + 1 by omega] at hb
    simp [Expr.looseBVarsBounded, abstractPrefix_looseBVarsBounded_s4 k t cut ht, hb]
  | .forallE t b bm, cut, hbb => by
    rw [Expr.bvarB_eq] at hbb; simp only [Expr.bvarBound] at hbb
    have ht : t.bvarB ≤ cut := Expr.bvarB_eq t ▸ le_trans (Nat.le_max_left _ _) hbb
    have hb0 : b.bvarB - 1 ≤ cut := Expr.bvarB_eq b ▸ le_trans (Nat.le_max_right _ _) hbb
    rw [abstractPrefix_forallE]
    have hb := abstractPrefix_looseBVarsBounded_s4 k b (cut + 1) (by omega)
    rw [show cut + 1 + k = cut + k + 1 by omega] at hb
    simp [Expr.looseBVarsBounded, abstractPrefix_looseBVarsBounded_s4 k t cut ht, hb]
  | .letE t v b lm, cut, hbb => by
    rw [Expr.bvarB_eq] at hbb; simp only [Expr.bvarBound] at hbb
    have htv : max t.bvarBound v.bvarBound ≤ cut := le_trans (Nat.le_max_left _ _) hbb
    have ht : t.bvarB ≤ cut := Expr.bvarB_eq t ▸ le_trans (Nat.le_max_left _ _) htv
    have hv : v.bvarB ≤ cut := Expr.bvarB_eq v ▸ le_trans (Nat.le_max_right _ _) htv
    have hb0 : b.bvarB - 1 ≤ cut := Expr.bvarB_eq b ▸ le_trans (Nat.le_max_right _ _) hbb
    rw [abstractPrefix_letE_s4]
    have hb := abstractPrefix_looseBVarsBounded_s4 k b (cut + 1) (by omega)
    rw [show cut + 1 + k = cut + k + 1 by omega] at hb
    simp [Expr.looseBVarsBounded, abstractPrefix_looseBVarsBounded_s4 k t cut ht,
      abstractPrefix_looseBVarsBounded_s4 k v cut hv, hb]
  | .proj s i e, cut, hbb => by
    rw [Expr.bvarB_eq] at hbb; simp only [Expr.bvarBound] at hbb
    rw [abstractPrefix_proj_s4]
    exact abstractPrefix_looseBVarsBounded_s4 k e cut (Expr.bvarB_eq e ▸ hbb)

private theorem constsResolve_abstractPrefix_s4 {env : Env .anon} (k : Nat) :
    ∀ (e : Expr .anon) (cut : Nat),
      e.constsResolve env = true → (abstractPrefix k cut e).constsResolve env = true
  | .bvar _, _, _ => by simp [abstractPrefix_bvar, Expr.constsResolve]
  | .sort _, _, _ => by simp [abstractPrefix_sort, Expr.constsResolve]
  | .const _ _, _, h => by rwa [abstractPrefix_const]
  | .lit l, cut, h => by rwa [abstractPrefix_lit_s4]
  | .fvar i ty, cut, h => by
    by_cases hlt : i < k
    · rw [abstractPrefix_fvar_lt k cut i ty hlt]; rfl
    · rw [abstractPrefix_fvar_ge k cut i ty (Nat.le_of_not_lt hlt)]; exact h
  | .app f a, cut, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    rw [abstractPrefix_app]
    simp [Expr.constsResolve, constsResolve_abstractPrefix_s4 k f cut h.1,
      constsResolve_abstractPrefix_s4 k a cut h.2]
  | .lam t b bm, cut, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    rw [abstractPrefix_lam]
    simp [Expr.constsResolve, constsResolve_abstractPrefix_s4 k t cut h.1,
      constsResolve_abstractPrefix_s4 k b (cut + 1) h.2]
  | .forallE t b bm, cut, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    rw [abstractPrefix_forallE]
    simp [Expr.constsResolve, constsResolve_abstractPrefix_s4 k t cut h.1,
      constsResolve_abstractPrefix_s4 k b (cut + 1) h.2]
  | .letE t v b lm, cut, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    rw [abstractPrefix_letE_s4]
    simp [Expr.constsResolve, constsResolve_abstractPrefix_s4 k t cut h.1.1,
      constsResolve_abstractPrefix_s4 k v cut h.1.2,
      constsResolve_abstractPrefix_s4 k b (cut + 1) h.2]
  | .proj s i e, cut, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    rw [abstractPrefix_proj_s4]
    simp only [Expr.constsResolve, Bool.and_eq_true]
    exact ⟨h.1, constsResolve_abstractPrefix_s4 k e cut h.2⟩

/-- Unconditional algebraic proof (covering both `form ≠ 2` and `form = 2`) that every rule generated by
`tgtStoredRules` for a `ClassGen` recursor type `classGenRecTy g c = some gty` has `rl.fire ≠ .inert`. -/
theorem ordinaryStage4_genRecTy_fire_ne_inert_final
    {env : Env .anon} {g : ClassGen .anon} {c motSlot : Nat}
    {cv : ConstantVal .anon} {rhss : List (Expr .anon)}
    (hcvTy : classGenRecTy g c = some cv.type)
    (hpreDisp : ∀ b ∈ g.pre, b.2.display = default)
    (hmotSlot : (ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0 = motSlot)
    (hmotLt : g.nP + motSlot < g.pre.length)
    (hmemCase : ∀ m, (g.cls.getD c default).member = some m →
      (g.cls.getD c default).nPc ≤ g.pre.length ∧
      (g.cls.getD c default).ds.length = (g.cls.getD c default).nPc ∧
      (∀ k < (g.cls.getD c default).nPc, ∃ tyK, (g.cls.getD c default).ds[k]? = some (.fvar k tyK)) ∧
      (∀ ct ∈ (g.cls.getD c default).ctors, (g.cls.getD c default).lvls = ct.1.levelParams.map Level.param))
    (hauxCase : (g.cls.getD c default).member = none →
      cv.type.allLevelParamsDefined cv.levelParams = true ∧
      (g.cls.getD c default).ds.length = (g.cls.getD c default).nPc ∧
      ∀ d ∈ (g.cls.getD c default).ds,
        d.bvarB = 0 ∧ d.fvarB ≤ g.pre.length ∧ d.constsResolve env = true) :
    let ci := g.cls.getD c default
    let rP := g.pre.length
    let mI := rP + ci.nIdx
    ∀ rl ∈ tgtStoredRules env.find? (fun e => e.constsResolve env) cv mI rP ci rhss,
      rl.fire ≠ .inert := by
  intro ci rP mI
  obtain ⟨ifs, maj, hmaj, hifsLen, hrm⟩ :=
    classGenRecTy_resetMeta_eq (bm := default) rfl hpreDisp hmotSlot hmotLt hcvTy
  have hstPre := wrapForalls_stripPis_s4 default
    (g.pre.mapIdx fun j b => abstractPrefix j 0 b.1)
    (wrapForalls
      (.forallE
        (Expr.mkAppN (.const ci.ind ci.lvls)
          (ci.ds.map (abstractPrefix (rP + ci.nIdx) 0) ++
            (List.range ci.nIdx).map fun j => .bvar (ci.nIdx - 1 - j)))
        (Expr.mkAppN (.bvar (rP + ci.nIdx - (g.nP + motSlot)))
          ((List.range ci.nIdx).map (fun j => .bvar (ci.nIdx - j)) ++ [.bvar 0]))
        default)
      (ifs.mapIdx fun j fv => abstractPrefix (rP + j) 0 fv.fvarTypeD) default)
  have hstIdx := wrapForalls_stripPis_s4 default
    (ifs.mapIdx fun j fv => abstractPrefix (rP + j) 0 fv.fvarTypeD)
    (.forallE
      (Expr.mkAppN (.const ci.ind ci.lvls)
        (ci.ds.map (abstractPrefix (rP + ci.nIdx) 0) ++
          (List.range ci.nIdx).map fun j => .bvar (ci.nIdx - 1 - j)))
      (Expr.mkAppN (.bvar (rP + ci.nIdx - (g.nP + motSlot)))
        ((List.range ci.nIdx).map (fun j => .bvar (ci.nIdx - j)) ++ [.bvar 0]))
      default)
  have hstWrap := stripPis_add_s4 (g.pre.mapIdx fun j b => abstractPrefix j 0 b.1).length
    (ifs.mapIdx fun j fv => abstractPrefix (rP + j) 0 fv.fvarTypeD).length hstPre hstIdx
  simp only [List.length_mapIdx, hifsLen] at hstWrap
  obtain ⟨bsA, remA, hstA, hrmRem⟩ := stripPis_of_resetMeta_s4 mI hrm hstWrap
  cases remA with
  | forallE domA bodyA bmA =>
    simp only [Expr.resetMeta, Expr.forallE.injEq] at hrmRem
    obtain ⟨hfnRm, hargsRm⟩ := getAppFn_args_of_resetMeta_s4 hrmRem.1
    obtain ⟨hfnRhs, hargsRhs⟩ := getAppArgs_mkAppN_const_s4 ci.ind ci.lvls
      (ci.ds.map (abstractPrefix mI 0) ++ (List.range ci.nIdx).map fun j => .bvar (ci.nIdx - 1 - j))
    rw [hfnRhs] at hfnRm
    rw [hargsRhs] at hargsRm
    have hfnEq : domA.getAppFn = .const ci.ind ci.lvls := by
      cases h : domA.getAppFn <;> simp [h, Expr.resetMeta] at hfnRm
      obtain ⟨rfl, rfl⟩ := hfnRm; rfl
    apply tgtStoredRules_fire_ne_inert
    cases hmem : ci.member with
    | some m =>
      dsimp only
      obtain ⟨hnpcLe, hdsLen, hdsFvar, hlvlsEq⟩ := hmemCase m hmem
      have hnpcLe' : ci.nPc ≤ rP := hnpcLe
      have hdsLen' : ci.ds.length = ci.nPc := hdsLen
      intro ct hct
      unfold Expr.recRulePlain
      simp only [decide_eq_true_eq, Bool.and_eq_true]
      refine ⟨⟨hnpcLe, Nat.le_add_right rP ci.nIdx⟩, ?_⟩
      rw [hstA]; dsimp only; rw [hfnEq]
      simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
      refine ⟨hlvlsEq ct hct, ?_⟩
      have hlenArgs : domA.getAppArgs.length = ci.nPc + ci.nIdx := by
        have h1 := congrArg List.length hargsRm
        simp only [List.length_map, List.length_append, hdsLen', List.length_range] at h1
        exact h1
      apply List.ext_getElem (by simp [List.length_take, hlenArgs])
      intro k hk1 hk2
      have hkLt : k < ci.nPc := by simpa using hk2
      have hrmK := congrArg (fun l => l[k]?) hargsRm
      have hkDom : k < domA.getAppArgs.length := by omega
      rw [List.getElem?_map, List.getElem?_eq_getElem hkDom, List.getElem?_map,
        List.getElem?_append_left (by simp [hdsLen']; exact hkLt), List.getElem?_map] at hrmK
      obtain ⟨tyK, hdsK⟩ := hdsFvar k hkLt
      change ci.ds[k]? = some (.fvar k tyK) at hdsK
      rw [hdsK] at hrmK
      simp only [Option.map_some, Option.some.injEq] at hrmK
      rw [abstractPrefix_fvar_lt mI 0 k tyK (by omega)] at hrmK
      have hbv := resetMeta_eq_bvar_inv_s4 hrmK
      simpa [List.getElem_take, List.getElem_range] using hbv
    | none =>
      dsimp only
      obtain ⟨hdefTy, hdsLen, hdsOk⟩ := hauxCase hmem
      have hdsLen' : ci.ds.length = ci.nPc := hdsLen
      unfold Expr.nestedRuleSyn
      rw [ite_eq_left (Nat.le_add_right rP ci.nIdx), hstA]
      dsimp only
      rw [hfnEq]
      dsimp only
      have hsub : mI - rP = ci.nIdx := Nat.add_sub_cancel_left rP ci.nIdx
      have hlenArgs : domA.getAppArgs.length = ci.nPc + ci.nIdx := by
        have h1 := congrArg List.length hargsRm
        simp only [List.length_map, List.length_append, hdsLen', List.length_range] at h1
        exact h1
      have hdefRem : (Expr.forallE domA bodyA bmA).allLevelParamsDefined cv.levelParams = true :=
        allLevelParamsDefined_of_stripPis_s4 mI hdefTy hstA
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hdefRem
      have hdefDom : domA.allLevelParamsDefined cv.levelParams = true := hdefRem.1.1
      have htakeEq : domA.getAppArgs.take ci.nPc =
          ((domA.getAppArgs.take ci.nPc).map (Expr.lowerBVars (mI - rP) 0)).map
            (Expr.liftLooseBVars (mI - rP) 0) := by
        rw [List.map_map]
        apply List.ext_getElem (by simp)
        intro k hk1 hk2
        have hkLt : k < ci.nPc := by rw [List.length_take] at hk1; omega
        have hkDom : k < domA.getAppArgs.length := by omega
        have hrmK := congrArg (fun l => l[k]?) hargsRm
        rw [List.getElem?_map, List.getElem?_eq_getElem hkDom, List.getElem?_map,
          List.getElem?_append_left (by simp [hdsLen']; exact hkLt), List.getElem?_map] at hrmK
        have hkDs : k < ci.ds.length := hdsLen'.symm ▸ hkLt
        rw [List.getElem?_eq_getElem hkDs] at hrmK
        simp only [Option.map_some, Option.some.injEq] at hrmK
        obtain ⟨hbb, hfb, _⟩ := hdsOk (ci.ds[k]'hkDs) (List.getElem_mem hkDs)
        have hlb : (ci.ds[k]'hkDs).looseBVarsBounded 0 = true :=
          Expr.looseBVarsBounded_iff.mpr (by rw [← Expr.bvarB_eq]; omega)
        have hfvl : FvarsLt rP (ci.ds[k]'hkDs) := fvarsLt_of_fvarB_le_s4 rP _ hfb
        have hlft : abstractPrefix mI 0 (ci.ds[k]'hkDs) =
            (abstractPrefix rP 0 (ci.ds[k]'hkDs)).liftLooseBVars ci.nIdx 0 :=
          (abstractPrefix_lift_of_bounds ci.nIdx (ci.ds[k]'hkDs) rP 0 hlb hfvl).symm
        rw [hlft] at hrmK
        simp only [List.getElem_map, Function.comp_def, List.getElem_take, hsub]
        exact (lift_lower_of_resetMeta_lift_s4 ci.nIdx 0 hrmK).symm
      have hdropEq : domA.getAppArgs.drop ci.nPc =
          (List.range (mI - rP)).map (fun i => Expr.bvar (mI - rP - 1 - i)) := by
        rw [hsub]
        apply List.ext_getElem (by simp [List.length_drop, hlenArgs])
        intro k hk1 hk2
        have hkLt : k < ci.nIdx := by simpa using hk2
        have hkDom : ci.nPc + k < domA.getAppArgs.length := by omega
        have hrmK := congrArg (fun l => l[ci.nPc + k]?) hargsRm
        rw [List.getElem?_map, List.getElem?_eq_getElem hkDom, List.getElem?_map,
          List.getElem?_append_right (by simp [hdsLen']), List.length_map, hdsLen',
          Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hkLt] at hrmK
        simp only [Option.map_some, Option.some.injEq] at hrmK
        simpa [List.getElem_drop, List.getElem_map, List.getElem_range] using
          resetMeta_eq_bvar_inv_s4 hrmK
      have hpinsOk : ((domA.getAppArgs.take ci.nPc).map (Expr.lowerBVars (mI - rP) 0)).all
          (fun q => !q.hasFvar && q.looseBVarsBounded rP && q.constsResolve env &&
            q.allLevelParamsDefined cv.levelParams) = true := by
        rw [List.all_eq_true]
        intro q hq
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
        obtain ⟨k, hk⟩ := List.getElem?_of_mem ha
        have hkLt : k < ci.nPc := by
          have := (List.getElem?_eq_some_iff.mp hk).1; rw [List.length_take] at this; omega
        have hkDom : k < domA.getAppArgs.length := by omega
        rw [List.getElem?_take_of_lt hkLt, List.getElem?_eq_getElem hkDom, Option.some.injEq] at hk
        subst hk
        have hrmK := congrArg (fun l => l[k]?) hargsRm
        rw [List.getElem?_map, List.getElem?_eq_getElem hkDom, List.getElem?_map,
          List.getElem?_append_left (by simp [hdsLen']; exact hkLt), List.getElem?_map] at hrmK
        have hkDs : k < ci.ds.length := hdsLen'.symm ▸ hkLt
        rw [List.getElem?_eq_getElem hkDs] at hrmK
        simp only [Option.map_some, Option.some.injEq] at hrmK
        obtain ⟨hbb, hfb, hres⟩ := hdsOk (ci.ds[k]'hkDs) (List.getElem_mem hkDs)
        have hlb : (ci.ds[k]'hkDs).looseBVarsBounded 0 = true :=
          Expr.looseBVarsBounded_iff.mpr (by rw [← Expr.bvarB_eq]; omega)
        have hfvl : FvarsLt rP (ci.ds[k]'hkDs) := fvarsLt_of_fvarB_le_s4 rP _ hfb
        have hlft : abstractPrefix mI 0 (ci.ds[k]'hkDs) =
            (abstractPrefix rP 0 (ci.ds[k]'hkDs)).liftLooseBVars ci.nIdx 0 :=
          (abstractPrefix_lift_of_bounds ci.nIdx (ci.ds[k]'hkDs) rP 0 hlb hfvl).symm
        rw [hlft] at hrmK
        have hrmLow : (domA.getAppArgs[k].lowerBVars ci.nIdx 0).resetMeta =
            (abstractPrefix rP 0 (ci.ds[k]'hkDs)).resetMeta := by
          rw [resetMeta_lowerBVars_s4, hrmK, ← resetMeta_lowerBVars_s4, lowerBVars_liftLooseBVars_s4]
        have hprops := lowerBVars_props_of_resetMeta_s4 (d := rP) (env := env) hrmLow
        have hdefArg : domA.getAppArgs[k].allLevelParamsDefined cv.levelParams = true :=
          allLevelParamsDefined_getAppArgs_s4 domA hdefDom _ (List.getElem_mem hkDom)
        simp only [Bool.and_eq_true, Bool.not_eq_true', hsub]
        exact ⟨⟨⟨hprops.1 (abstractPrefix_hasFvar_false_s4 rP _ 0 hfb),
          hprops.2.1 (by simpa using abstractPrefix_looseBVarsBounded_s4 rP _ 0 (by omega))⟩,
          hprops.2.2 (constsResolve_abstractPrefix_s4 rP _ 0 hres)⟩,
          allLevelParamsDefined_lowerBVars_s4 ci.nIdx _ 0 hdefArg⟩
      have hlvlsDef : ci.lvls.all (Level.allParamsDefined cv.levelParams) = true := by
        have := allLevelParamsDefined_getAppFn_s4 domA hdefDom
        rw [hfnEq] at this; exact this
      have hcond : domA.getAppArgs.length = ci.nPc + (mI - rP) ∧
          (domA.getAppArgs.take ci.nPc ==
            ((domA.getAppArgs.take ci.nPc).map (Expr.lowerBVars (mI - rP) 0)).map
              (Expr.liftLooseBVars (mI - rP) 0)) = true ∧
          (domA.getAppArgs.drop ci.nPc ==
            (List.range (mI - rP)).map (fun i => Expr.bvar (mI - rP - 1 - i))) = true ∧
          ((domA.getAppArgs.take ci.nPc).map (Expr.lowerBVars (mI - rP) 0)).all
            (fun q => !q.hasFvar && q.looseBVarsBounded rP && q.constsResolve env &&
              q.allLevelParamsDefined cv.levelParams) = true ∧
          ci.lvls.all (Level.allParamsDefined cv.levelParams) = true :=
        ⟨by rw [hsub]; exact hlenArgs, beq_iff_eq.mpr htakeEq, beq_iff_eq.mpr hdropEq, hpinsOk, hlvlsDef⟩
      rw [ite_eq_left hcond]; rfl
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    simp [Expr.resetMeta] at hrmRem

/-! ### Circuit `ScopedMajorFacts` Extraction from `check_family` Slots -/

/-- Extracts `ScopedMajorFacts` from `check_family_slots_and_entries`:
extracts the exact `ScopedMajorFacts` witness at slot `j` directly from `ScopedRecSlotGenFacts`,
combining `Stage4Closure.scopedMajor_member_levels_delta` and
`Stage4Closure.scopedMajor_aux_pins_length_of_auxMajorRead`! -/
theorem ordinaryStage4_majorRaw_from_slot_final
    {calls : List (Call F)} {cS₂ : ScopedCtx}
    {clean ptrBlk locator originals flat own family count np bnl off : SV}
    {hStart hFamEnd : Heap F} {j : Nat} {slotAddr : ByteAddr}
    {p : BlockShape .anon} {nl delta : Nat}
    {entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)}
    (hdelta : delta ≤ 1)
    (hslot : ScopedRecSlotGenFacts calls clean ptrBlk locator originals flat own family count np bnl off
      j slotAddr hStart hFamEnd)
    (hslotMeta : ∀ m₁ m₃ m₄ tyV niV nminV expected aux args levels,
      Heap.Extends hStart m₁ → Heap.Extends m₁ m₃ →
      ScopedMajorFacts calls tyV np count nminV niV expected aux args levels m₃ m₄ →
      ∃ (np_n nmot_n nmin_n ni_n : Nat),
        np = .field (np_n : F) ∧ count = .field (nmot_n : F) ∧
        nminV = .field (nmin_n : F) ∧ niV = .field (ni_n : F) ∧
        np_n + nmot_n + nmin_n + ni_n < 549755813888 ∧
        p.rulePrefixAt j = np_n + nmot_n + nmin_n ∧
        p.majorIdxAt j = np_n + nmot_n + nmin_n + ni_n ∧
        cS₂.tmk 0 Core.FireAux.Γ₀ 0 m₃ (Core.posOf entry.1.levelParams entry.1.type) tyV ∧
        (∀ m, entry.2.1.member = some m →
          aux = .field 0 ∧ entry.2.1.nPc = np_n ∧
          Decl.TmExact cS₂.κ 0 Core.FireAux.Γ₀ m₃ 0 (Core.posOf entry.1.levelParams entry.1.type) tyV ∧
          entry.1.levelParams = Ix.Kernel.Reader.recLps (delta == 1) (List.range nl) ∧
          (∀ ct ∈ entry.2.1.ctors, ct.1.levelParams = List.range nl) ∧
          RepKLevelList m₃ ((List.range nl).map fun i => Level.param (delta + i)) levels) ∧
        (entry.2.1.member = none →
          entry.1.type.constsResolve cS₂.env = true ∧
          entry.1.type.allLevelParamsDefined entry.1.levelParams = true ∧
          ∃ res, auxMajorRead p j entry.2.1.nPc entry.1.levelParams entry.1.type = some res)) :
    ∃ (ty expected aux args levels : SV) (hm hm' : Heap F) (np_n nmot_n nmin_n ni_n : Nat),
      np_n + nmot_n + nmin_n + ni_n < 549755813888 ∧
      p.rulePrefixAt j = np_n + nmot_n + nmin_n ∧
      p.majorIdxAt j = np_n + nmot_n + nmin_n + ni_n ∧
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
        entry.1.type.constsResolve cS₂.env = true ∧
        entry.1.type.allLevelParamsDefined entry.1.levelParams = true ∧
        ∀ lvls pins,
          Ix.Kernel.Tier.nestedPins entry.1.type (p.majorIdxAt j) (p.rulePrefixAt j) pins.length =
            some (lvls, pins) →
          pins.length = entry.2.1.nPc) := by
  obtain ⟨_, _, _, m₁, m₂, m₃, m₄, _, _, _, _, _, _, tyV, niV, nminV, _, _,
    expected, aux, args, levels, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hExt₀, _, _, evCi, _, _, _, ⟨_, evHdr⟩, _, ⟨_, evSel⟩, _, _, hmaj, _⟩ := hslot
  obtain ⟨np_n, nmot_n, nmin_n, ni_n, hnp, hcnt, hnmin, hni, hbnd, hrp, hmi, htmk, hmem, haux⟩ :=
    hslotMeta m₁ m₃ m₄ tyV niV nminV expected aux args levels
      (hExt₀.trans evCi.heap_extends) (evHdr.heap_extends.trans evSel.heap_extends) hmaj
  rw [hnp, hcnt, hnmin, hni] at hmaj
  refine ⟨tyV, expected, aux, args, levels, m₃, m₄, np_n, nmot_n, nmin_n, ni_n,
    hbnd, hrp, hmi, htmk, hmaj, ?_, ?_⟩
  · intro m hmEq
    obtain ⟨haux0, hnpc, htmE, hlpsE, hctLps, hrepLvls⟩ := hmem m hmEq
    refine ⟨haux0, hnpc, htmE, (List.range nl).map (fun i => Level.param (delta + i)), hrepLvls,
      fun ct hct => ?_⟩
    rw [hctLps ct hct, hlpsE]
    exact scopedMajor_member_levels_delta hdelta
  · intro hnone
    obtain ⟨hres, hdef, res, hauxRead⟩ := haux hnone
    exact ⟨hres, hdef, fun lvls pins hnp => scopedMajor_aux_pins_length_of_auxMajorRead hauxRead hnp⟩

/-! ### `hstoredRaw` (`ZetaBindersFuel ∨ WrapBindersFuel`) from `ScopedCanonicalGenFacts` -/

private theorem exprSize_pos_s4 : ∀ (e : Expr .anon), 1 ≤ exprSize e
  | .bvar _ | .sort _ | .const _ _ | .lit _ => le_refl 1
  | .fvar _ _ | .app _ _ | .lam _ _ _ | .forallE _ _ _ | .letE _ _ _ _ | .proj _ _ _ => by
    simp [exprSize]

private theorem hasLeanBinders_replicate_lean_pis_s4 :
    ∀ (n : Nat) (e : Expr .anon),
      n ≤ leadingPis e → HasLeanBinders (List.replicate n .lean) .plain e
  | 0, _, _ => trivial
  | n + 1, .forallE _ b _, h => by
    simp only [leadingPis] at h
    exact ⟨trivial, hasLeanBinders_replicate_lean_pis_s4 n b (by omega)⟩
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .lam _ _ _, h | _ + 1, .letE _ _ _ _, h
  | _ + 1, .lit _, h | _ + 1, .proj _ _ _, h => by simp [leadingPis] at h

private theorem hasLeanBinders_replicate_lean_lams_s4 :
    ∀ (n : Nat) (e : Expr .anon),
      n ≤ leadingLams e → HasLeanBinders (List.replicate n .lean) .plain e
  | 0, _, _ => trivial
  | n + 1, .lam _ b _, h => by
    simp only [leadingLams] at h
    exact ⟨trivial, hasLeanBinders_replicate_lean_lams_s4 n b (by omega)⟩
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .forallE _ _ _, h | _ + 1, .letE _ _ _ _, h
  | _ + 1, .lit _, h | _ + 1, .proj _ _ _, h => by simp [leadingLams] at h

private theorem hasLeanBinders_motivePos_s4 :
    ∀ (e : Expr .anon), 1 ≤ leadingPis e → HasLeanBinders (motivePos e) .plain e := by
  intro e h
  have hgo : ∀ (k : Nat) (x : Expr .anon),
      k + 1 ≤ leadingPis x → HasLeanBinders (List.replicate k .lean ++ [.plain]) .plain x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      cases x with
      | forallE _ _ _ => exact ⟨trivial, trivial⟩
      | _ => simp [leadingPis] at hx
    | succ k ih =>
      intro x hx
      cases x with
      | forallE _ b _ =>
        simp only [leadingPis] at hx
        exact ⟨trivial, ih b (by omega)⟩
      | _ => simp [leadingPis] at hx
  unfold motivePos
  exact hgo (leadingPis e - 1) e (by omega)

private theorem hasLeanBinders_minorPos_s4 (nIh : Nat) :
    ∀ (e : Expr .anon), nIh ≤ leadingPis e → HasLeanBinders (minorPos nIh e) .plain e := by
  intro e h
  have hgo : ∀ (k m : Nat) (x : Expr .anon),
      k + m ≤ leadingPis x →
      HasLeanBinders (List.replicate k .lean ++ List.replicate m .ih) .plain x := by
    intro k
    induction k with
    | zero =>
      intro m
      induction m with
      | zero => intro _ _; trivial
      | succ m ihm =>
        intro x hx
        cases x with
        | forallE _ b _ =>
          simp only [leadingPis] at hx
          exact ⟨trivial, ihm b (by omega)⟩
        | _ => simp [leadingPis] at hx
    | succ k ihk =>
      intro m x hx
      cases x with
      | forallE _ b _ =>
        simp only [leadingPis] at hx
        exact ⟨trivial, ihk m b (by omega)⟩
      | _ => simp [leadingPis] at hx
  unfold minorPos
  exact hgo (leadingPis e - nIh) nIh e (by omega)

/-- Pure fuel-indexed proof that `g.resetMeta = d.resetMeta` implies `ZetaAtFuel` /
`ZetaBindersFuel` / `ZetaSpineFuel` at `z = false` for ANY valid `HasLeanBinders` shape. -/
theorem zetaBindersFuel_of_resetMeta_eq_s4 :
    ∀ (f : Nat),
      (∀ (p : LeanPos) (t t' : Expr .anon),
        2 * exprSize t + 2 ≤ f →
        t.resetMeta = t'.resetMeta →
        HasLeanAt p t →
        ZetaAtFuel false f p t t') ∧
      (∀ (ps : List LeanPos) (e : LeanEnd) (g d : Expr .anon),
        2 * exprSize g + 1 ≤ f →
        g.resetMeta = d.resetMeta →
        HasLeanBinders ps e g →
        ZetaAtFuel.ZetaBindersFuel false f ps e g d) ∧
      (∀ (n : Nat) (g d : Expr .anon),
        2 * exprSize g ≤ f →
        g.resetMeta = d.resetMeta →
        HasLeanSpine n g →
        ZetaAtFuel.ZetaSpineFuel false f n g d)
  | 0 => ⟨fun _ t _ hf _ _ => by have := exprSize_pos_s4 t; omega,
          fun _ _ g _ hf _ _ => by have := exprSize_pos_s4 g; omega,
          fun _ g _ hf _ _ => by have := exprSize_pos_s4 g; omega⟩
  | f + 1 => by
    obtain ⟨ihAt, ihBind, ihSp⟩ := zetaBindersFuel_of_resetMeta_eq_s4 f
    refine ⟨?_, ?_, ?_⟩
    · intro p t t' hf hrm hpos
      cases p with
      | lean => exact hrm
      | plain => exact hrm
      | motive =>
        exact ihBind (motivePos t) .plain t t' (by omega) hrm (hasLeanBinders_motivePos_s4 t hpos)
      | minor n =>
        exact ihBind (minorPos n t) .plain t t' (by omega) hrm (hasLeanBinders_minorPos_s4 n t hpos)
      | ih =>
        exact ihBind (ihPos t) .plain t t' (by omega) hrm
          (hasLeanBinders_replicate_lean_pis_s4 (leadingPis t) t (le_refl _))
    · intro ps e g d hf hrm hhb
      cases ps with
      | nil =>
        cases e with
        | plain => exact hrm
        | spine n => exact ihSp n g d (by omega) hrm hhb
      | cons p ps' =>
        cases g with
        | forallE t b m =>
          cases d with
          | forallE t' b' m' =>
            simp only [Expr.resetMeta, Expr.forallE.injEq] at hrm
            simp only [exprSize] at hf
            have hpt := exprSize_pos_s4 t; have hpb := exprSize_pos_s4 b
            exact ⟨ihAt p t t' (by omega) hrm.1 hhb.1,
              ihBind ps' e b b' (by omega) hrm.2.1 hhb.2⟩
          | _ => simp [Expr.resetMeta] at hrm
        | lam t b m =>
          cases d with
          | lam t' b' m' =>
            simp only [Expr.resetMeta, Expr.lam.injEq] at hrm
            simp only [exprSize] at hf
            have hpt := exprSize_pos_s4 t; have hpb := exprSize_pos_s4 b
            exact ⟨ihAt p t t' (by omega) hrm.1 hhb.1,
              ihBind ps' e b b' (by omega) hrm.2.1 hhb.2⟩
          | _ => simp [Expr.resetMeta] at hrm
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
          exact False.elim hhb
    · intro n g d hf hrm hsp
      cases n with
      | zero => exact hrm
      | succ n' =>
        cases g with
        | app fa a =>
          cases d with
          | app fa' a' =>
            simp only [Expr.resetMeta, Expr.app.injEq] at hrm
            simp only [exprSize] at hf
            have hpfa := exprSize_pos_s4 fa; have hpa := exprSize_pos_s4 a
            exact ⟨ihSp n' fa fa' (by omega) hrm.1 hsp,
              ihBind (List.replicate (leadingLams a) .lean) .plain a a' (by omega) hrm.2
                (hasLeanBinders_replicate_lean_lams_s4 (leadingLams a) a (le_refl _))⟩
          | _ => simp [Expr.resetMeta] at hrm
        | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _
        | letE _ _ _ _ | lit _ | proj _ _ _ => exact False.elim hsp

/-- Per-slot `ZetaBindersFuel` closure for `form ≠ 2` (`kexpr_struct_eq = 1`):
given `g.1.type.resetMeta = e.type.resetMeta` (from `RecsBuilderEq.build_rec_type_struct_eq_classGen`
+ `Stage4Closure.resetMeta_eq_of_posOf_perm`), per-rule `gr.resetMeta = dr.resetMeta` (from
`RecsBuilderEq.classGenRule_resetMeta_of_build_rule_rhs` + `resetMeta_eq_of_posOf_perm`),
`HasLeanBinders`, and the `zeroDepthsBindersFuel` prefix/minor agreement, discharges the exact
`ZetaBindersFuel` arm of `Stage4Closure.storedRecSlot_closure`! -/
theorem ordinaryStage4_storedRaw_zeta_slot_final
    {find? : Key .anon → Option (ConstantInfo .anon)}
    {p : BlockShape .anon} {rd : ClassRead .anon} {j : Nat}
    {e : Eliminator} {g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)}
    {sh : LeanRecShape}
    (hkey : e.key = g.1.name)
    (hparams : e.params = g.1.levelParams)
    (hrulesLen : e.rules.length = g.2.1.ctors.length)
    (hrulesMeta : ∀ (k : Nat) (r : RecRule .anon) (ct : ConstantVal .anon × Nat),
      e.rules[k]? = some r → g.2.1.ctors[k]? = some ct → r.ctor = ct.1.name ∧ r.nfields = ct.2)
    (hsh : storedRecShape p rd j g.2.1 = some sh)
    (hlen1 : sh.rules.length = g.2.2.length)
    (hlen2 : sh.rules.length = (e.rules.map (·.rhs)).length)
    (hty_lf : letFree g.1.type = true)
    (hty_fv : g.1.type.hasFvar = false)
    (hty_lps : g.1.type.allLevelParamsDefined g.1.levelParams = true)
    (hty_rm : g.1.type.resetMeta = e.type.resetMeta)
    (hty_hb : HasLeanBinders ({ sh with lets := false }.typePos g.1.type) .plain g.1.type)
    (hrules : ∀ (k : Nat) (r : Nat × Nat) (gr dr : Expr .anon),
      sh.rules[k]? = some r → g.2.2[k]? = some gr → (e.rules.map (·.rhs))[k]? = some dr →
      ∃ nIh, sh.slots[r.1]? = some (some nIh) ∧
        letFree gr = true ∧ gr.hasFvar = false ∧
        gr.allLevelParamsDefined g.1.levelParams = true ∧
        gr.resetMeta = dr.resetMeta ∧
        HasLeanBinders (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr ∧
        let ct := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel g.1.type)
          ({ sh with lets := false }.typePos g.1.type) .plain g.1.type
        let cr := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel gr)
          (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr
        let rP := sh.nP + sh.slots.length
        cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) :
    ∃ x : ConstantVal .anon × TargetMajor .anon × List (Expr .anon),
      e.key = g.1.name ∧
      e.params = g.1.levelParams ∧
      e.rules.length = g.2.1.ctors.length ∧
      (∀ (k : Nat) (r : RecRule .anon) (ctR : ConstantVal .anon × Nat),
        e.rules[k]? = some r → g.2.1.ctors[k]? = some ctR → r.ctor = ctR.1.name ∧ r.nfields = ctR.2) ∧
      x.2.1 = g.2.1 ∧
      x.1 = { g.1 with type := x.1.type } ∧
      ∃ (sh' : LeanRecShape) (l' : Bool),
        storedRecShape p rd j g.2.1 = some sh' ∧
        leanRecEq find? g.1.levelParams { sh' with lets := l' } g.1.type g.2.2 e.type
          (e.rules.map (·.rhs)) = .ok (x.1.type, x.2.2) ∧
        (g.2.1.member = none →
          auxMajorRead p j g.2.1.nPc g.1.levelParams x.1.type =
            auxMajorRead p j g.2.1.nPc g.1.levelParams g.1.type) := by
  have htyZ : ZetaAtFuel.ZetaBindersFuel false (leanFuel g.1.type)
      ({ sh with lets := false }.typePos g.1.type) .plain g.1.type e.type :=
    (zetaBindersFuel_of_resetMeta_eq_s4 (leanFuel g.1.type)).2.1
      ({ sh with lets := false }.typePos g.1.type) .plain g.1.type e.type
      (by unfold leanFuel; omega) hty_rm hty_hb
  refine ⟨g, storedRecSlot_closure_zeta hkey hparams hrulesLen hrulesMeta hsh
    hlen1 hlen2 hty_lf hty_fv hty_lps htyZ ?_⟩
  intro k r gr dr hr hgr hdr
  obtain ⟨nIh, hsl, hlf, hfv, hlps, hrmR, hhbR, hzd1, hzd2⟩ := hrules k r gr dr hr hgr hdr
  exact ⟨nIh, hsl, hlf, hfv, hlps,
    (zetaBindersFuel_of_resetMeta_eq_s4 (leanFuel gr)).2.1
      (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr dr
      (by unfold leanFuel; omega) hrmR hhbR,
    hzd1, hzd2⟩

/-- Unified `out'` construction across all slots from `ScopedCanonicalGenFacts`:
constructs `out'` of length `out.length` and discharges `storedRecShape`, `leanRecEq`, and
`auxMajorRead` invariance for BOTH `form ≠ 2` (`kexpr_struct_eq = 1` → `ZetaBindersFuel` via
`zetaBindersFuel_of_resetMeta_eq_s4`) AND `form = 2` (`wrap_rel = 1` → `WrapBindersFuel` via
`Stage4Closure.storedRecSlot_closure_wrap`). -/
theorem ordinaryStage4_storedRaw_final
    {find? : Key .anon → Option (ConstantInfo .anon)}
    {p : BlockShape .anon} {rd : ClassRead .anon}
    {es : List Eliminator}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hesLen : es.length = out.length)
    (hslots : ∀ (j : Nat) (e : Eliminator)
        (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      es[j]? = some e → out[j]? = some g →
      ∃ sh : LeanRecShape,
        storedRecShape p rd j g.2.1 = some sh ∧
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
        ((g.1.type.resetMeta = e.type.resetMeta ∧
          HasLeanBinders ({ sh with lets := false }.typePos g.1.type) .plain g.1.type ∧
          ∀ (k : Nat) (r : Nat × Nat) (gr dr : Expr .anon),
            sh.rules[k]? = some r → g.2.2[k]? = some gr → (e.rules.map (·.rhs))[k]? = some dr →
            ∃ nIh, sh.slots[r.1]? = some (some nIh) ∧
              letFree gr = true ∧ gr.hasFvar = false ∧
              gr.allLevelParamsDefined g.1.levelParams = true ∧
              gr.resetMeta = dr.resetMeta ∧
              HasLeanBinders (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr ∧
              let ct := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel g.1.type)
                ({ sh with lets := false }.typePos g.1.type) .plain g.1.type
              let cr := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel gr)
                (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr
              let rP := sh.nP + sh.slots.length
              cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) ∨
         (∃ (l : Bool) (outTy : Expr .anon) (outRhss : List (Expr .anon)) (ct : List (List Nat)),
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
          (g.2.1.member = none → sh.nP + sh.slots.length ≤ p.majorIdxAt j)))) :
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
    obtain ⟨sh, hsh, hkey, hparams, hrulesLen, hrulesMeta, hlen1, hlen2, hlf, hfv, hlps, hmode⟩ :=
      hslots j.1 _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem j.2)
    rcases hmode with ⟨htyRm, htyHb, hrulesZ⟩ | ⟨l, outTy, outRhss, ct, hlen3, htyW, hrulesW, hpis, hrP⟩
    · exact ordinaryStage4_storedRaw_zeta_slot_final hkey hparams hrulesLen hrulesMeta hsh
        hlen1 hlen2 hlf hfv hlps htyRm htyHb hrulesZ
    · exact ⟨({ (out[j.1]'j.2).1 with type := outTy }, (out[j.1]'j.2).2.1, outRhss),
        storedRecSlot_closure_wrap hkey hparams hrulesLen hrulesMeta hsh
          hlen1 hlen2 hlen3 hlf hfv hlps htyW hrulesW hpis hrP⟩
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
    have h1 : out'[j]? = some (Classical.choose (hex ⟨j, hjLt⟩)) := by simp [out', hjLt]
    exact Option.some.inj (hxAt.symm.trans h1)
  subst heEq hgEq hxEq
  exact Classical.choose_spec (hex ⟨j, hjLt⟩)

end IxVM_A.Ordinary

/-! ## Kernel Axiom Guards -/

#guard_kernel_axioms IxVM_A.Ordinary.classStreamRecs_of_scopedRecSlots_ref [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockRec_of_scopedRecSlots_ref [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ScopedRecSlotGenFacts.toScopedRecSlotFacts [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_scoped_generated_recs_gen [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.AuxNonBlockEntry.mono [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.generatedPrefix_nonBlock [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.check_family_slots_and_entries [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.rec_major_pins_rawTm_majorKey [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.check_rec_motive_rawTm_spec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_hauxTargetAgree_shared [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_primary_target_order_final [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_slotHeader_final [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_hnfs_and_classesNfs_final [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_classesCtors_final [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_prefixBinders_final [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.wrapRelLean_to_wrapRelSem_s4 [propext]
#guard_kernel_axioms IxVM_A.Ordinary.defeq_of_wrapRelLean_s4 [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_classRecTysOk_final [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_classRecsRulesOk_final [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_genRecTy_fire_ne_inert_final [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_majorRaw_from_slot_final [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.zetaBindersFuel_of_resetMeta_eq_s4 [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_storedRaw_zeta_slot_final [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_storedRaw_final [propext, Classical.choice, Quot.sound]



