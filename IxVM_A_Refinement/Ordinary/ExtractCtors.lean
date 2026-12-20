import IxVM_A_Refinement.Ordinary.CtorsRun
import IxVM_A_Refinement.Ordinary.OrdinaryBlockParts
import IxVM_A_Refinement.Decl.NativeFront
import IxVM_A_Refinement.StatementRel.LoadedReads

/-! # Extracting `CtorOracleSpec` and `checkBlockCtors` from `KernelCheck::check_modeled_ctors`

Connects observed `KernelCheck::check_modeled_ctors` calls (and `KernelCheck::check_field_universes`
calls) at a store-consistent `ScopedCtx` whose environment `env₁` holds all `k` formers to:
1. `ModeledCtorRun` and `modeled_ctor_runs` (unwinding `KernelCheck::check_modeled_ctors`),
2. `ModeledCtorExtracted` (per-constructor `ConstantValRunJ`, sort witness, `NoTopLetSpine`,
   `stripPis` return-head residual, and `openPisAtFvars` parameter/field opening),
3. `extract_field_sorts_of_check_field_universes` (`FieldSortsJ` at `(isProp, large)`),
4. `CtorOracleSpec` for every constructor of each member,
5. `checkDeclCtors (oracleOps T) env₁ env₁ ... = .ok (ctorsA, sortss)`, and
6. `checkBlockCtors (oracleOps T) env₁ env₁ p.toBlockShape (p.members.zip cvTas) = .ok (ctorsAs, sortsss)`. -/

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (W KExpr KLevel KKey addrTy ixAddr kciEnum kexprEnum kexprListEnum)
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 120000

/-! ## Basic helpers -/

private theorem get_ci_induct_addr {addr ptr : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {a b : Bytes.Address} {nl ty np ni nc u blk : SourceValue F} {i : F}
    (ev : ObsFn W "Ingress::get_ci" [addr] h ptr h' cs) (hbound : Bounded cs)
    (ha : Bytes.RepAddressRef addrTy h a addr)
    (hld : loadValue h' ptr =
      .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, .field i]))
    (hb : Bytes.RepAddressRef addrTy h' b blk) :
    ixAddr a = Core.iprjAddr (ixAddr b) (ZMod.val i) := by
  obtain ⟨rawBytes, blkBytes, cm, cb, xs, ind, b', i', -, haddr, hde, -, -, -, -, -, hb', hidx, -,
    hinfo, -, -, htv⟩ := Ingress.inductRecord_raw_tables_of_get_ci ev hbound ha hld
  have hbb : b' = b := IxVMRep.repAddressRef_det U32.Goldilocks.compatible hb' hb
  rw [hbb] at hinfo
  have hii : i = i' := by injection hidx
  rw [← hii] at hinfo
  have hcan := (LoadedReads.iprj_canonical ind hde htv hinfo).2
  rw [LoadedReads.memberAddr_indc] at hcan
  rw [← haddr, hcan]
  show Core.iprjAddr (ixAddr b) ((ZMod.val i).toUInt64.toNat) = _
  have hu : (((ZMod.val i).toUInt64.toNat).toUInt64 : UInt64) = (ZMod.val i).toUInt64 :=
    UInt64.ofNat_toNat
  unfold Core.iprjAddr
  rw [hu]

private theorem peel_n_foralls_exact_bounded {κ : _root_.Address → KKey} {d : Nat}
    {Γ : Nat → KExpr} :
    ∀ (n : Nat) {k : Nat} {E : KExpr} {pe r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
      n < 18446744069414584321 →
      Decl.TmExact κ d Γ h k E pe →
      ObsFn W "KernelCheck::peel_n_foralls" [pe, .field (n : F)] h r h' cs →
      h' = h ∧ ∃ bs body,
        E.stripPis n = some (bs, body) ∧ bs.length = n ∧ Decl.TmExact κ d Γ h (k + n) body r
  | 0, k, E, pe, r, h, h', cs, _, hE, ev => by
    rcases Obs.«KernelCheck::peel_n_foralls».obs ev with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, hne, _, _, _, _⟩
    · exact ⟨rfl, [], E, rfl, rfl, by simpa using hE⟩
    · exact absurd rfl hne
  | m + 1, k, E, pe, r, h, h', cs, hlt, hE, ev => by
    rcases Obs.«KernelCheck::peel_n_foralls».obs ev with
      ⟨hv, _, _, _⟩ | ⟨_, _, _, _, _, _, ld34, op87, ev64, _⟩
    · exact absurd hv (Decl.succ_field_ne_zero_bounded hlt)
    · obtain ⟨T, B, ℓ, rfl, _, hb, _⟩ := hE.forallE_of_load ld34
      rw [Decl.evalBinOp_sub_succ m op87] at ev64
      obtain ⟨hh, bs, body, hstrip, hlen, hbody⟩ :=
        peel_n_foralls_exact_bounded m (by omega) hb ev64
      refine ⟨hh, (T, Core.bmeta ℓ) :: bs, body, ?_, by simp [hlen], ?_⟩
      · simp [Expr.stripPis, hstrip]
      · rw [show k + (m + 1) = k + 1 + m by omega]
        exact hbody

private theorem collect_spine_const_noTopLetSpine_exact {κ : _root_.Address → KKey}
    {d : Nat} {Γ : Nat → KExpr} {k : Nat} {E : KExpr} {pe hd sp xa xu : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hE : Decl.TmExact κ d Γ h k E pe)
    (ev : ObsFn W "KernelTypes::collect_spine" [pe] h (.tuple [hd, sp]) h' cs)
    (ld_hd : loadValue h' hd = .ok (.construct kexprEnum "Const" [xa, xu])) :
    Decl.NoTopLetSpine 0 h' pe := by
  obtain ⟨ps, hch, -, -⟩ := Core.collect_spine_chain_tup ev
  cases hch with
  | app ld _ =>
    cases hE with
    | app cell _ _ => exact .zero (ev.heap_extends.getElem?_eq cell) (by decide)
    | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ | const cell _ _
    | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _ | litNat cell _ _
    | litStr cell _ _ | proj cell _ _ =>
      exact (Core.load_cell_ne cell ld (by decide)).elim
  | head _ _ =>
    have hE' := hE.mono ev.heap_extends
    cases hE' with
    | const cell _ _ => exact .zero cell (by decide)
    | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ | app cell _ _
    | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _ | litNat cell _ _
    | litStr cell _ _ | proj cell _ _ =>
      exact (Core.load_cell_ne cell ld_hd (by decide)).elim

private theorem peel_n_foralls_noTopLetSpine_exact {κ : _root_.Address → KKey}
    {d : Nat} {Γ : Nat → KExpr} :
    ∀ (m : Nat) {k : Nat} {E : KExpr} {pe r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
      m < 18446744069414584321 →
      Decl.TmExact κ d Γ h k E pe →
      ObsFn W "KernelCheck::peel_n_foralls" [pe, .field (m : F)] h r h' cs →
      ∀ {h₂ : Heap F}, Heap.Extends h' h₂ → Decl.NoTopLetSpine 0 h₂ r →
        Decl.NoTopLetSpine m h₂ pe
  | 0, _, _, pe, r, h, h', cs, _, _, ev, _, _, hs => by
    rcases Obs.«KernelCheck::peel_n_foralls».obs ev with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, hne, _, _, _, _⟩
    · exact hs
    · exact absurd rfl hne
  | m + 1, k, E, pe, r, h, h', cs, hlt, hE, ev, h₂, ext₂, hs => by
    rcases Obs.«KernelCheck::peel_n_foralls».obs ev with
      ⟨hv, _, _, _⟩ | ⟨_, xb, _, _, _, _, ld, op, ev_rec, _⟩
    · exact absurd hv (Decl.succ_field_ne_zero_bounded hlt)
    · rw [Decl.evalBinOp_sub_succ m op] at ev_rec
      cases hE with
      | forallE cell _ hb _ =>
        obtain ⟨-, hxs⟩ := Core.load_cell cell ld
        injection hxs with _ hxs; injection hxs with hbp _; subst hbp
        have hex : Heap.Extends h h₂ := ev_rec.heap_extends.trans ext₂
        exact .succ (hex.getElem?_eq cell)
          (peel_n_foralls_noTopLetSpine_exact m (by omega) hb ev_rec ext₂ hs)
      | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ | const cell _ _
      | app cell _ _ | lam cell _ _ _ | letE cell _ _ _ | litNat cell _ _
      | litStr cell _ _ | proj cell _ _ =>
        exact (Core.load_cell_ne cell ld (by decide)).elim

/-- `KernelCheck::check_ctor_return_type` on an exactly represented constructor type establishes
`NoTopLetSpine (nP + nF)` and the exact residual
`mkAppN (.const (κ (iprjAddr (ixAddr b₀) (ZMod.val i))) (lps.map .param)) (structPsAt nF nP ++ es)`
with `es.length = nIdx`. -/
theorem check_ctor_return_type_exact_spec {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {lps : List LevelParam} {nP nIdx nF : Nat} {cty : KExpr}
    {pcty pblk r : SourceValue F} {i : F} {b₀ : Bytes.Address}
    {h h' : Heap F} {cs : List (Call F)}
    (hbound : Bounded cs)
    (hlps : lps = List.range lps.length)
    (hlps_lt : lps.length < 4294967296)
    (hnPF : nP + nF < 144115188075855872)
    (hnPI : nP + nIdx < 144115188075855872)
    (hcty : Decl.TmExact κ 0 Γ h 0 cty pcty)
    (hblk : Bytes.RepAddressRef addrTy h b₀ pblk)
    (ev : ObsFn W "KernelCheck::check_ctor_return_type"
      [pcty, .field (nP : F), .field (nIdx : F), .field (nF : F),
        .field (lps.length : F), pblk, .field i] h r h' cs) :
    Decl.NoTopLetSpine (nP + nF) h' pcty ∧
    ∃ (cbs : List (KExpr × BinderMeta)) (es : List KExpr),
      cty.stripPis (nP + nF) =
        some (cbs, Expr.mkAppN
          (.const (κ (Core.iprjAddr (ixAddr b₀) (ZMod.val i))) (lps.map .param))
          (structPsAt nF nP ++ es)) ∧
      cbs.length = nP + nF ∧
      es.length = nIdx := by
  match Obs.«KernelCheck::check_ctor_return_type».obs ev with
  | .run (v1 := v1) (m2 := m2) (m41 := m41) (x_head := xhd) (x_args := xargs)
      (m109 := m109) (m147 := m147) (cs157 := cs_lvls) (m197 := m197) (m234 := m234)
      (m279 := m279) (m309 := m309) (m333 := m333)
      (op37 := op_pf) (ev14 := ev_peel) (ev54 := ev_sp) (ld90 := ld_hd)
      (ev121 := ev_par) (ev159 := ev_lvls) (ev207 := ev_len) (op229 := op_pi)
      (heq232 := heq_len) (ev246 := ev_bvars) (ev291 := ev_drop)
      (hm319 := hm309) (hm341 := hm333) (ev369 := ev_any)
      (he396 := hh') (hc397 := hc) .. =>
    subst hc hh'
    rw [Decl.evalBinOp_add_nat nP nF op_pf] at ev_peel
    obtain ⟨hm2, cbs, body, hstrip, hcbs_len, hbody⟩ :=
      peel_n_foralls_exact_bounded (nP + nF) (by omega) hcty ev_peel
    subst hm2
    rw [Nat.zero_add] at hbody
    obtain ⟨hd, sp, H, As, htup, hH, hAs, rfl⟩ := Decl.collect_spine_exact_spec hbody ev_sp
    injection htup with hl; injection hl with h1 hl; injection hl with h2; subst h1 h2
    have ext_sp := ev_sp.heap_extends
    have hsp0 : Decl.NoTopLetSpine 0 m41 v1 :=
      collect_spine_const_noTopLetSpine_exact hbody ev_sp ld_hd
    have hsp_peel : Decl.NoTopLetSpine (nP + nF) m41 pcty :=
      peel_n_foralls_noTopLetSpine_exact (nP + nF) (by omega) hcty ev_peel ext_sp hsp0
    obtain ⟨a_hd, us_hd, rfl, ha_hd, hus_hd⟩ := hH.const_of_load ld_hd
    have hblk41 := Bytes.repAddressRef_heapMono₂ addrTy ext_sp hblk
    have hpar : ixAddr a_hd = Core.iprjAddr (ixAddr b₀) (ZMod.val i) := by
      match Obs.«KernelCheck::assert_return_head_is_parent».obs ev_par with
      | .run (m2 := mp2) (p9 := p9) (cs15 := csp1) (x_ba := xba) (x_ii := xii)
          (ev17 := ev_ci) (ld11 := ld_ind) (ev112 := ev_aeq) (heq135 := heq1)
          (heq163 := heq_ii) (hc168 := hcp) .. =>
        subst hcp
        have hbcs : Bounded csp1 := RomBound.bounded_mono hbound (fun x hx => by simp [hx])
        subst heq_ii
        obtain ⟨-, -, -, -, -, -, b', -, -, -, -, -, -, -, -, -, hb', -⟩ :=
          Ingress.inductRecord_raw_tables_of_get_ci ev_ci hbcs ha_hd ld_ind
        have haddr := get_ci_induct_addr ev_ci hbcs ha_hd ld_ind hb'
        obtain ⟨hv_eq, -⟩ := Lib.address_eq_spec ev_aeq hb'
          (Bytes.repAddressRef_heapMono₂ addrTy ev_ci.heap_extends hblk41)
        rw [heq1] at hv_eq
        by_cases hbe : b' = b₀
        · rw [haddr, hbe]
        · simp [hbe] at hv_eq
    have ext_par := ev_par.heap_extends
    have hbnd_lvls : Bounded cs_lvls :=
      RomBound.bounded_mono hbound (fun x hx => by simp [hx])
    obtain ⟨hus_eq, hm147⟩ := Decl.assert_lvls_are_params_spec lps.length 0 (by omega) hbnd_lvls
      (hus_hd.mono ext_par) ev_lvls
    rw [hm147] at ev_len
    have hus_lps : us_hd = lps.map .param := by
      rw [hus_eq]
      conv_rhs => rw [hlps]
      simp
    have hAs_109 := repList_heapMono₂ kexprListEnum Decl.tmExact_heapMono₂ ext_par hAs
    obtain ⟨hv_len, hm197⟩ := Decl.klength_exact ev_len hAs_109
    rw [hm197] at ev_bvars
    rw [Decl.evalBinOp_add_nat nP nIdx op_pi, hv_len] at heq_len
    have hAs_lt : As.length < 549755813888 :=
      RomBound.bounded_length_lt hbound
        (c := ⟨Obs.Names.«Lists::length<&KernelTypes::KExprNode>», [xargs], m147⟩)
        (by simp)
        List.mem_cons_self
        (by rw [hm147]; exact hAs_109)
    have hAs_len : As.length = nP + nIdx :=
      Decl.nat_eq_of_field_eq_bounded (by omega) (by omega) heq_len
    obtain ⟨hm234, hAs_take⟩ := Decl.assert_first_args_are_param_bvars_bounded_go
      (nP := nP) (nF := nF) (by omega) nP 0 (by omega) (Nat.zero_le nP) hAs_109 ev_bvars
    rw [hm234] at ev_drop
    have hAs_take' : As.take nP = structPsAt nF nP := by
      rw [hAs_take]
      simp [structPsAt, Nat.add_comm nF nP]
    have ext_drop := ev_drop.heap_extends
    have ext_nil : Heap.Extends m279 m333 := by rw [hm333]; exact Heap.Extends.snoc _ _
    have ext_cons : Heap.Extends m333 m309 := by rw [hm309]; exact Heap.Extends.snoc _ _
    have ext_end : Heap.Extends m41 h' :=
      ext_par.trans (ext_drop.trans (ext_nil.trans (ext_cons.trans ev_any.heap_extends)))
    refine ⟨hsp_peel.mono ext_end, cbs, As.drop nP, ?_, hcbs_len, ?_⟩
    · rw [hpar, hus_lps] at hstrip
      have hsplit : As = As.take nP ++ As.drop nP := (List.take_append_drop nP As).symm
      rw [hsplit, hAs_take'] at hstrip
      exact hstrip
    · rw [List.length_drop, hAs_len]
      omega

/-- On a modeled block (`isProp = true → large = false`), `FieldSortsJ` at `large = false`
lifts directly to `(isProp, large)`. -/
theorem fieldSortsJ_of_noPropLarge {env : Env .anon} {isProp large : Bool} {resSort : Level}
    {nP nF : Nat} {xFvs idxArgs : List (Expr .anon)} {sorts : List Level}
    (hisProp : isProp = (Level.isEquiv resSort .zero == some true))
    (hnoPropLarge : isProp = true → large = false)
    (hfs : FieldSortsJ rulesJ env (Level.isEquiv resSort .zero == some true) false resSort
      nP xFvs idxArgs nF sorts) :
    FieldSortsJ rulesJ env isProp large resSort nP xFvs idxArgs nF sorts := by
  refine ⟨hfs.1, fun i hi => ?_⟩
  obtain ⟨fv, ty, u, hfv, hu, hinf, hred, hdata, _⟩ := hfs.2 i hi
  refine ⟨fv, ty, u, hfv, hu, hinf, hred, ?_, ?_⟩
  · intro hisF
    exact hdata (by rw [← hisProp, hisF])
  · intro hisT hlgT
    have hlgF := hnoPropLarge hisT
    rw [hlgF] at hlgT
    exact nomatch hlgT

/-- When a constructor's first `nP` parameter domains syntactically match its former's,
`StructDomsJ` holds unconditionally by reflexivity. -/
theorem structDomsJ_of_same_doms {env : Env .anon} {ta tb : KExpr} {nP : Nat}
    {fvsP tfvs : List KExpr} {crest trest : KExpr}
    {tbs cbs : List (KExpr × BinderMeta)} {tbody cbody : KExpr}
    (hopC : openPisAtFvars nP tb 0 = some (fvsP, crest))
    (hopT : openPisAtFvars nP ta 0 = some (tfvs, trest))
    (hstT : ta.stripPis nP = some (tbs, tbody))
    (hstC : tb.stripPis nP = some (cbs, cbody))
    (hdoms_eq : ∀ i < nP, (cbs.getD i default).1 = (tbs.getD i default).1) :
    StructDomsJ rulesJ env 0 fvsP (tfvs.map Expr.fvarTypeD) nP := by
  have hlenC : fvsP.length = nP := Decl.openPisAtFvars_len nP hopC
  have hlenT : tfvs.length = nP := Decl.openPisAtFvars_len nP hopT
  have hlen_cbs : cbs.length = nP := Expr.stripPis_length nP hstC
  have hlen_tbs : tbs.length = nP := Expr.stripPis_length nP hstT
  have hcharC := (Decl.openPisAtFvars_eq_instOpen nP hstC hopC).2.2
  have hcharT := (Decl.openPisAtFvars_eq_instOpen nP hstT hopT).2.2
  have hget : ∀ t < nP, fvsP[t]? = tfvs[t]? := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t iht =>
      intro ht
      have htake : fvsP.take t = tfvs.take t := by
        apply List.ext_getElem?
        intro s
        by_cases hst : s < t
        · rw [List.getElem?_take_of_lt hst, List.getElem?_take_of_lt hst]
          exact iht s hst (by omega)
        · rw [List.getElem?_take_eq_none (by omega), List.getElem?_take_eq_none (by omega)]
      have htC : t < fvsP.length := by omega
      have htT : t < tfvs.length := by omega
      have htb_c : t < cbs.length := by omega
      have htb_t : t < tbs.length := by omega
      have hfvC := hcharC t cbs[t] fvsP[t] (List.getElem?_eq_getElem htb_c)
        (List.getElem?_eq_getElem htC)
      have hfvT := hcharT t tbs[t] tfvs[t] (List.getElem?_eq_getElem htb_t)
        (List.getElem?_eq_getElem htT)
      have hdom_t : cbs[t].1 = tbs[t].1 := by
        have hd := hdoms_eq t ht
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htb_c, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htb_t, Option.getD_some] at hd
      rw [List.getElem?_eq_getElem htC, List.getElem?_eq_getElem htT, hfvC, hfvT, htake, hdom_t]
  have hfvs_eq : fvsP = tfvs := by
    apply List.ext_getElem?
    intro t
    by_cases ht : t < nP
    · exact hget t ht
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  subst hfvs_eq
  intro i hi
  have hi_lt : i < fvsP.length := by omega
  refine ⟨fvsP[i], fvsP[i].fvarTypeD, List.getElem?_eq_getElem hi_lt, ?_, .refl⟩
  rw [List.getElem?_map, List.getElem?_eq_getElem hi_lt]
  rfl

/-! ## Field universes at any scoped context -/

private theorem check_field_universes_skip_params_staged {c : Core.ScopedCtx} :
    ∀ (m : Nat) {d : Nat} {Γ : Nat → KExpr} {nF : Nat}
      {cty_open : KExpr} {rc pcty pind types r : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      d + m < 144115188075855872 →
      Core.RCRep c.t c.lim h rc →
      Core.TypesRep c.κ Γ h d types →
      Core.GhostScoped Γ d →
      Core.Tm c.κ d Γ h 0 cty_open pcty →
      Decl.NoTopLetSpine (m + nF) h pcty →
      ObsFn W "KernelCheck::check_field_universes_skip_params"
        [rc, pcty, .field (m : F), pind, types] h r h' cs →
      ∃ (fvsP : List KExpr) (crest : KExpr) (Γ' : Nat → KExpr)
        (pcty' types' : SourceValue F) (h₁ : Heap F) (cs_in : List (Call F)),
        openPisAtFvars m cty_open d = some (fvsP, crest) ∧
        Heap.Extends h h₁ ∧
        (∀ x ∈ cs_in, x ∈ cs) ∧
        Core.RCRep c.t c.lim h₁ rc ∧
        Core.TypesRep c.κ Γ' h₁ (d + m) types' ∧
        Core.GhostScoped Γ' (d + m) ∧
        Core.Tm c.κ (d + m) Γ' h₁ 0 crest pcty' ∧
        Decl.NoTopLetSpine nF h₁ pcty' ∧
        ObsFn W "KernelCheck::check_field_universes_inner"
          [rc, pcty', pind, types'] h₁ r h' cs_in
  | 0, d, Γ, nF, cty_open, rc, pcty, pind, types, r, h, h', cs,
      _, hrc, hty, hsc, hcty, hnt, ev => by
    match Obs.«KernelCheck::check_field_universes_skip_params».obs ev with
    | .n0 (cs18 := cs_in) (ev20 := ev_in) (hc53 := hc) .. =>
      subst hc
      rw [Nat.zero_add] at hnt
      rw [Nat.add_zero]
      exact ⟨[], cty_open, Γ, pcty, types, h, cs_in, rfl, Heap.Extends.refl h,
        (fun x hx => by simp [hx]), hrc, hty, hsc, hcty, hnt, ev_in⟩
    | .other (hne54 := hne) .. =>
      exact absurd rfl hne
  | m + 1, d, Γ, nF, cty_open, rc, pcty, pind, types, r, h, h', cs,
      hdm, hrc, hty, hsc, hcty, hnt, ev => by
    match Obs.«KernelCheck::check_field_universes_skip_params».obs ev with
    | .n0 (hv14 := hv0) .. =>
      exact absurd hv0 (Decl.succ_field_ne_zero_bounded (by omega))
    | .other (x_dom := xdom) (x_body := xbody) (cs96 := cs96)
        (m141 := m141) (ld69 := ld) (op131 := op_sub)
        (hm149 := hm141) (ev98 := ev_rec) (hc169 := hc) .. =>
      subst hc
      obtain ⟨D, B, ℓ, rfl, hD, hB, _⟩ := hcty.forallE_of_load ld
      rw [show m + 1 + nF = (m + nF) + 1 by omega] at hnt
      obtain ⟨_, bp, _, hv_nt, hnt_B⟩ := hnt.succ_forall ld
      injection hv_nt with _ _ hxs_nt; injection hxs_nt with _ hxs_nt
      injection hxs_nt with hxb_nt _; subst hxb_nt
      obtain ⟨ext_cons, hty', hsc'⟩ := Decl.push_binder_types hD hty hsc
      rw [← hm141] at ext_cons hty'
      let fv := Expr.fvar (md := .anon) d D
      let Γ₁ := Core.Ghost.extend Γ d D
      have hB_open : Core.Tm c.κ (d + 1) Γ₁ m141 0 (B.instantiate1 fv) xbody :=
        Core.Tm.open_body (Core.Ghost.extend_at Γ d D) (Core.Ghost.extend_below Γ d D)
          (hB.mono ext_cons)
      rw [Decl.evalBinOp_sub_succ m op_sub] at ev_rec
      obtain ⟨fvsP', crest, Γ', pcty', types', h₁, cs_in, hop', ext', hsub',
          hrc', hty'', hsc'', hcrest, hnt', ev_in⟩ :=
        check_field_universes_skip_params_staged m (d := d + 1) (by omega)
          (hrc.mono ext_cons) hty' hsc' hB_open (hnt_B.mono ext_cons) ev_rec
      rw [show d + 1 + m = d + (m + 1) by omega] at hty'' hsc'' hcrest
      refine ⟨fv :: fvsP', crest, Γ', pcty', types', h₁, cs_in, ?_, ext_cons.trans ext',
        (fun x hx => by simp [hsub' x hx]), hrc', hty'', hsc'', hcrest, hnt', ev_in⟩
      simp [openPisAtFvars, fv, hop']

private theorem check_field_universes_inner_staged (hLevels : Levels)
    {c : Core.ScopedCtx} {T : KKey} {us : List KLevel}
    {resSort ind_lvl : KLevel} (hlveq : Core.LvEq resSort ind_lvl) :
    ∀ (m : Nat) {d : Nat} {Γ : Nat → KExpr} {crest : KExpr} {xFvs args : List KExpr}
      {rc pty pind types r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      openPisAtFvars m crest d = some (xFvs, Expr.mkAppN (.const T us) args) →
      Core.RCRep c.t c.lim h rc →
      Core.TypesRep c.κ Γ h d types →
      Core.GhostScoped Γ d →
      Core.CoreEnvFacts c.toCtx →
      Core.ScopedLoadFacts c →
      Core.CoreGood c cs →
      KernelLevels.RepKLevel h ind_lvl pind →
      Core.Tm c.κ d Γ h 0 crest pty →
      Decl.NoTopLetSpine m h pty →
      ObsFn W "KernelCheck::check_field_universes_inner" [rc, pty, pind, types] h r h' cs →
      ∃ sorts : List KLevel,
        sorts.length = m ∧
        ∀ i < m, ∃ fv ty u,
          xFvs[i]? = some fv ∧ sorts[i]? = some u ∧
          Infer c.env .full (d + i) fv.fvarTypeD ty ∧
          Red c.env (d + i) ty (.sort u) ∧
          (∀ φ, Level.eval φ u ≤ Level.eval φ resSort)
  | 0, d, Γ, crest, xFvs, args, rc, pty, pind, types, r, h, h', cs,
      hop, _, _, _, _, _, _, _, hpty, _, ev => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    match Obs.«KernelCheck::check_field_universes_inner».obs ev with
    | .other .. =>
      exact ⟨[], rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | .Forall (ld12 := ld) .. =>
      obtain ⟨D, B, ℓ, heq, _⟩ := hpty.forallE_of_load ld
      exact absurd heq (Decl.mkAppN_const_not_forallE T us args D B (Core.bmeta ℓ))
  | m + 1, d, Γ, crest, xFvs, args, rc, pty, pind, types, r, h, h', cs,
      hop, hrc, hty, hsc, hef, hlf, hgood, hpind, hpty, hnt, ev => by
    match Obs.«KernelCheck::check_field_universes_inner».obs ev with
    | .other (ld12 := ld) (hne183 := hne) .. =>
      exact (hnt.succ_not_other ld hne).elim
    | .Forall (x_dom := xdom) (x_body := xbody) (cs47 := cs_es)
        (v85 := v85) (cs96 := cs_leq) (cs125 := cs_in) (m154 := m154)
        (ld12 := ld) (ev49 := ev_es) (ev98 := ev_leq) (heq121 := hv85)
        (hm162 := hm154) (ev127 := ev_in) (hc182 := hc) .. =>
      subst hc hv85
      obtain ⟨D, B, ℓ, rfl, hD, hB, _⟩ := hpty.forallE_of_load ld
      simp only [openPisAtFvars] at hop
      rcases hop' : openPisAtFvars m (B.instantiate1 (.fvar d D)) (d + 1) with
        _ | ⟨xFvs', o'⟩ <;> rw [hop'] at hop
      · exact nomatch hop
      · simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, rfl⟩ := hop
        have hg_es : Core.CoreGood c cs_es := hgood.sub (fun x hx => by simp [hx])
        have hg_leq : Core.CoreGood c cs_leq := hgood.sub (fun x hx => by simp [hx])
        have hg_in : Core.CoreGood c cs_in := hgood.sub (fun x hx => by simp [hx])
        obtain ⟨sdom, u₀, ℓ_dom, hinf_d, hred_d, hrep_dom, hlveq_dom⟩ :=
          Decl.scoped_core_ensure_sort hrc hty hsc hef hlf hg_es ev_es hD
        have e1 := ev_es.heap_extends
        have e2 := ev_leq.heap_extends
        have hleq_lvl := Decl.levels_leq_one hLevels ev_leq hg_leq.2 hrep_dom
          (KernelLevels.repKLevel_heapMono₂ e1 hpind)
        have hleq_u : ∀ φ, Level.eval φ u₀ ≤ Level.eval φ resSort := by
          intro φ
          rw [hlveq_dom φ, hlveq φ]
          exact hleq_lvl φ
        obtain ⟨ext_cons, hty', hsc'⟩ :=
          Decl.push_binder_types (hD.mono (e1.trans e2)) (hty.mono (e1.trans e2)) hsc
        rw [← hm154] at ext_cons hty'
        have ext_all := e1.trans (e2.trans ext_cons)
        let fv := Expr.fvar (md := .anon) d D
        let Γ' := Core.Ghost.extend Γ d D
        have hB_open : Core.Tm c.κ (d + 1) Γ' m154 0 (B.instantiate1 fv) xbody :=
          Core.Tm.open_body (Core.Ghost.extend_at Γ d D) (Core.Ghost.extend_below Γ d D)
            (hB.mono ext_all)
        obtain ⟨_, bp, _, hv_nt, hnt_B₀⟩ := hnt.succ_forall ld
        injection hv_nt with _ _ hxs_nt; injection hxs_nt with _ hxs_nt
        injection hxs_nt with hxb_nt _; subst hxb_nt
        have hnt_B : Decl.NoTopLetSpine m m154 xbody := hnt_B₀.mono ext_all
        obtain ⟨sorts', hlen', hsorts'⟩ :=
          check_field_universes_inner_staged hLevels hlveq m hop'
            (hrc.mono ext_all) hty' hsc' hef hlf hg_in
            (KernelLevels.repKLevel_heapMono₂ ext_all hpind) hB_open hnt_B ev_in
        refine ⟨u₀ :: sorts', by simp [hlen'], fun i hi => ?_⟩
        cases i with
        | zero =>
          rw [Nat.add_zero]
          exact ⟨fv, sdom, u₀, rfl, rfl, hinf_d, hred_d, hleq_u⟩
        | succ i' =>
          obtain ⟨fv', ty', u', hfv', hu', hinf', hred', hleq'⟩ := hsorts' i' (by omega)
          rw [show d + 1 + i' = d + (i' + 1) by omega] at hinf' hred'
          exact ⟨fv', ty', u', hfv', hu', hinf', hred', hleq'⟩

/-- `KernelCheck::check_field_universes` at any scoped context `cS` establishes `FieldSortsJ` at
`(Level.isEquiv resSort .zero == some true, false)`. -/
theorem check_field_universes_staged (hLevels : Levels)
    {c : Core.ScopedCtx} {T : KKey} {us : List KLevel}
    {resSort ind_lvl : KLevel} {nP nF : Nat} {Γ : Nat → KExpr}
    {cty stype_cty crest : KExpr} {fvsP xFvs idxArgs : List KExpr}
    {rc pcty pind r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hnP : nP < 144115188075855872)
    (hlveq : Core.LvEq resSort ind_lvl)
    (hinf_cty : Infer c.env .full 0 cty stype_cty)
    (hopP : openPisAtFvars nP cty 0 = some (fvsP, crest))
    (hopF : openPisAtFvars nF crest nP =
      some (xFvs, Expr.mkAppN (.const T us) (fvsP ++ idxArgs)))
    (hopAll : openPisAtFvars (nP + nF) cty 0 =
      some (fvsP ++ xFvs, Expr.mkAppN (.const T us) (fvsP ++ idxArgs)))
    (hrc : Core.RCRep c.t c.lim h rc)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c cs)
    (hpind : KernelLevels.RepKLevel h ind_lvl pind)
    (hcty : Core.Tm c.κ 0 Γ h 0 cty pcty)
    (hnt : Decl.NoTopLetSpine (nP + nF) h pcty)
    (ev : ObsFn W "KernelCheck::check_field_universes"
      [rc, pcty, .field (nP : F), pind] h r h' cs) :
    ∃ sorts : List KLevel,
      FieldSortsJ rulesJ c.env (Level.isEquiv resSort .zero == some true) false resSort
        nP xFvs idxArgs nF sorts := by
  match Obs.«KernelCheck::check_field_universes».obs ev with
  | .Zero (ld12 := ld_zero) .. =>
    have hind_zero : ind_lvl = .zero := by
      cases hpind with
      | zero _ => rfl
      | succ cell _ | max cell _ _ | imax cell _ _ | param _ cell =>
        exact (Core.load_cell_ne cell ld_zero (by decide)).elim
    subst hind_zero
    have hisProp : (Level.isEquiv resSort .zero == some true) = true :=
      Decl.isEquiv_zero_of_eval_zero (fun φ => hlveq φ)
    have hfvsP_len : fvsP.length = nP := Decl.openPisAtFvars_len nP hopP
    have hall := Decl.infer_openPisAtFvars_sorts (nP + nF) hinf_cty hopAll
    have hfield : ∀ i : Fin nF, ∃ fv sdom u,
        xFvs[i.1]? = some fv ∧
        Infer c.env .full (nP + i.1) fv.fvarTypeD sdom ∧
        Red c.env (nP + i.1) sdom (.sort u) := by
      intro ⟨i, hi⟩
      obtain ⟨fv, sdom, u, hfv, hinf, hred⟩ := hall (nP + i) (by omega)
      rw [Nat.zero_add] at hinf hred
      rw [List.getElem?_append_right (by omega), hfvsP_len, Nat.add_sub_cancel_left] at hfv
      exact ⟨fv, sdom, u, hfv, hinf, hred⟩
    let sorts : List KLevel := (List.finRange nF).map fun i =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hfield i)))
    refine ⟨sorts, by simp [sorts], fun i hi => ?_⟩
    let fi : Fin nF := ⟨i, hi⟩
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hfield fi)))
    have hs_get : sorts[i]? =
        some (Classical.choose (Classical.choose_spec (Classical.choose_spec (hfield fi)))) := by
      rw [List.getElem?_eq_getElem (by simp [sorts]; exact hi)]
      simp [sorts, fi]
    exact ⟨_, _, _, hspec.1, hs_get, hspec.2.1, hspec.2.2,
      (fun hfalse => by rw [hisProp] at hfalse; exact nomatch hfalse),
      (fun _ hlarge => nomatch hlarge)⟩
  | .other (cs32 := cs_sk) (m69 := m69) (hm77 := hm69) (ev34 := ev_sk) (hc81 := hc) .. =>
    subst hc
    have ext : Heap.Extends h m69 := by rw [hm69]; exact Heap.Extends.snoc h _
    have hty : Core.TypesRep c.κ Γ m69 0 (.ptr (.enum kexprListEnum) h.length) := by
      rw [hm69]; exact Decl.typesRep_alloc_nil c.κ Γ h
    have hg_sk : Core.CoreGood c cs_sk := hgood.sub (fun x hx => by simp [hx])
    obtain ⟨fvsP', crest', Γ', pcty', types', h₁, cs_in, hopP', ext', hsub',
        hrc', hty', hsc', hcrest', hnt', ev_in⟩ :=
      check_field_universes_skip_params_staged (c := c) nP (d := 0) (by omega)
        (hrc.mono ext) hty (Decl.ghostScoped_zero Γ) (hcty.mono ext) (hnt.mono ext) ev_sk
    rw [Nat.zero_add] at hty' hsc' hcrest'
    rw [hopP] at hopP'
    simp only [Option.some.injEq, Prod.mk.injEq] at hopP'
    obtain ⟨rfl, rfl⟩ := hopP'
    obtain ⟨sorts, hlen, hsorts⟩ :=
      check_field_universes_inner_staged hLevels hlveq nF hopF
        hrc' hty' hsc' hef hlf (hg_sk.sub hsub')
        (KernelLevels.repKLevel_heapMono₂ (ext.trans ext') hpind) hcrest' hnt' ev_in
    refine ⟨sorts, hlen, fun i hi => ?_⟩
    obtain ⟨fv, ty, u, hfv, hu, hinf, hred, hleq⟩ := hsorts i hi
    exact ⟨fv, ty, u, hfv, hu, hinf, hred, (fun _ => hleq), (fun _ hlarge => nomatch hlarge)⟩

/-! ## Unwinding `KernelCheck::check_modeled_ctors` -/

/-- One slot of `KernelCheck::check_modeled_ctors`: its `get_ci_cprj` load, header checks,
scope check, sort check, and return-type check. -/
structure ModeledCtorRun (block : Bytes.Address) (indIndex ctorIndex : F)
    (params indices levels : Nat) (safety : F) (rc : SourceValue F) (start : Heap F)
    (calls : List (Call F)) where
  blockArg : SourceValue F
  ptr : SourceValue F
  result : SourceValue F
  before : Heap F
  after : Heap F
  scopeBefore : Heap F
  scopeAfter : Heap F
  loadCalls : List (Call F)
  scopeCalls : List (Call F)
  nl : SourceValue F
  ty : SourceValue F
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
    [nl, ty, parent, member, slot, numParams, numFields, unsafeFlag])
  memberChecked : member = .field indIndex
  slotChecked : slot = .field ctorIndex
  levelsChecked : nl = .field (levels : F)
  paramsChecked : numParams = .field (params : F)
  safetyChecked : unsafeFlag = .field safety
  extended : Heap.Extends after scopeBefore
  scopeRun : ObsFn W "KernelCheck::validate_expr_well_scoped"
    [ty, .field 0, nl] scopeBefore result scopeAfter scopeCalls
  loadSubset : ∀ call ∈ loadCalls, call ∈ calls
  sortBefore : Heap F
  sortResult : SourceValue F
  sortAfter : Heap F
  sortCalls : List (Call F)
  nilTypes : sortBefore = scopeAfter ++ [.construct kexprListEnum "Nil" []]
  sortRun : ObsFn W "KernelInfer::k_ensure_sort"
    [rc, ty, .ptr (.enum kexprListEnum) scopeAfter.length]
    sortBefore sortResult sortAfter sortCalls
  sortSubset : ∀ call ∈ sortCalls, call ∈ calls
  retBefore : Heap F
  sortToRet : Heap.Extends sortAfter retBefore
  retResult : SourceValue F
  retAfter : Heap F
  retCalls : List (Call F)
  retRun : ObsFn W "KernelCheck::check_ctor_return_type"
    [ty, .field (params : F), .field (indices : F), numFields, .field (levels : F), blockArg,
      .field indIndex] retBefore retResult retAfter retCalls
  retSubset : ∀ call ∈ retCalls, call ∈ calls

/-- Unwind `KernelCheck::check_modeled_ctors` to a `ModeledCtorRun` for every slot `k ≤ j < n`. -/
theorem modeled_ctor_runs {b : Bytes.Address} {n levels params indices : Nat} {i safety : F}
    (hn : n < 72057594037927936) {calls : List (Call F)} {rc : SourceValue F}
    {start : Heap F} :
    ∀ (m k : Nat) {blockArg r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      m + k = n → Heap.Extends start h → (∀ cl ∈ cs, cl ∈ calls) →
      Bytes.RepAddressRef addrTy h b blockArg →
      ObsFn W "KernelCheck::check_modeled_ctors"
        [rc, .field (params : F), .field (indices : F), .field (n : F), .field (levels : F),
          blockArg, .field i, .field safety, .field (k : F)] h r h' cs →
      ∀ j, k ≤ j → j < n →
        Nonempty (ModeledCtorRun b i (j : F) params indices levels safety rc start calls) := by
  intro m
  induction m with
  | zero =>
    intro k _ _ _ _ _ hmk _ _ _ _ j hkj hjn
    omega
  | succ m ih =>
    intro k blockArg r h h' cs hmk hst hsub hbp ev j hkj hjn
    match Obs.«KernelCheck::check_modeled_ctors».obs ev with
    | .n0 (op17 := op) .. =>
      have hzero : (.field ((0 : Nat) : F) : SourceValue F) =
          .field (((n - k : Nat) : F)) := by
        simpa using Decl.evalBinOp_sub_nat (by omega : k ≤ n) op
      have := Decl.nat_eq_of_field_eq_bounded (by decide) (by omega) hzero
      omega
    | .other (m34 := after) (p41 := ptr) (cs47 := loadCalls)
        (x_c_nlvls := cnl) (x_cty := cty) (x_c_block := cblk)
        (x_c_ind_idx := cmi) (x_c_cidx := csl) (x_c_np := cnp) (x_c_nf := cnf)
        (x_c_unsafe := cus) (v318 := scopeResult) (m144 := scopeBefore) (m319 := scopeAfter)
        (cs329 := scopeCalls) (m387 := sortBefore) (v355 := sortResult) (m356 := sortAfter)
        (cs366 := sortCalls) (m400 := retBefore) (v429 := retResult) (m430 := retAfter)
        (cs440 := retCalls) (m551 := nextHeap) (cs588 := nextCalls) (v599 := nextIndex)
        (ev49 := loaded) (ld43 := tag) (ev154 := addressEq)
        (heq205 := memberChecked) (heq233 := slotChecked) (heq261 := levelsChecked)
        (heq289 := paramsChecked) (heq317 := safetyChecked) (ev331 := scopeRun)
        (hm395 := nilTypes) (ev368 := sortRun) (ev412 := safetyRun) (ev442 := retRun)
        (op669 := addition) (ev590 := nextRun) (hc671 := allCalls) .. =>
      by_cases hjk : j = k
      · subst hjk
        have retRun' : ObsFn W "KernelCheck::check_ctor_return_type"
            [cty, .field (params : F), .field (indices : F), cnf, .field (levels : F), blockArg,
              .field i] retBefore retResult retAfter retCalls := by
          rw [paramsChecked] at retRun
          exact retRun
        exact ⟨{
          blockArg := blockArg, ptr := ptr, result := scopeResult
          before := h, after := after, scopeBefore := scopeBefore, scopeAfter := scopeAfter
          loadCalls := loadCalls, scopeCalls := scopeCalls
          nl := cnl, ty := cty, parent := cblk, member := cmi, slot := csl
          numParams := cnp, numFields := cnf, unsafeFlag := cus
          fromStart := hst, loaded := loaded, blockRep := hbp, tag := tag
          memberChecked := memberChecked, slotChecked := slotChecked
          levelsChecked := levelsChecked, paramsChecked := paramsChecked
          safetyChecked := safetyChecked
          extended := addressEq.heap_extends
          scopeRun := by simpa only [levelsChecked] using scopeRun
          loadSubset := fun call member => hsub call (by rw [allCalls]; simp [member])
          sortBefore := sortBefore, sortResult := sortResult, sortAfter := sortAfter
          sortCalls := sortCalls
          nilTypes := nilTypes, sortRun := sortRun
          sortSubset := fun call member => hsub call (by rw [allCalls]; simp [member])
          retBefore := retBefore, sortToRet := safetyRun.heap_extends
          retResult := retResult, retAfter := retAfter, retCalls := retCalls
          retRun := retRun'
          retSubset := fun call member => hsub call (by rw [allCalls]; simp [member]) }⟩
      · have added := Decl.evalBinOp_add_nat k 1 addition
        subst nextIndex
        have nextMember : (⟨"KernelCheck::check_modeled_ctors",
            [rc, .field (params : F), .field (indices : F), .field (n : F), .field (levels : F),
              blockArg, .field i, .field safety, .field ((k + 1 : Nat) : F)], nextHeap⟩ :
              Call F) ∈ cs := by
          rw [allCalls]
          simp
        have hb := (ev.call_heap_bounds nextMember).1
        exact ih (k + 1) (by omega) (hst.trans hb)
          (fun cl hcl => hsub cl (by rw [allCalls]; simp [hcl]))
          (Bytes.repAddressRef_heapMono₂ addrTy hb hbp) nextRun j (by omega) hjn

/-! ## Single-constructor extraction from `ModeledCtorRun` -/

/-- All constructor-level judgements extracted from one iteration of `KernelCheck::check_modeled_ctors`
at the post-formers environment `env`. -/
structure ModeledCtorExtracted (env : Env .anon) (Tkey : Key .anon) (lps : List LevelParam)
    (nP nIdx : Nat) (cvC : ConstantVal .anon) (nF : Nat) (cvCa : ConstantVal .anon)
    (hRet : Heap F) (pcty : SourceValue F) : Prop where
  cvRun : ConstantValRunJ rulesJ env cvC cvCa.type
  cvEq : cvCa = { cvC with type := cvCa.type }
  rawLp : cvC.type.allLevelParamsDefined cvC.levelParams = true
  sortWitness : ∃ sty₀ u₀, Infer env .full 0 cvCa.type sty₀ ∧ Red env 0 sty₀ (.sort u₀)
  noTopLet : Decl.NoTopLetSpine (nP + nF) hRet pcty
  strip : ∃ cbs es,
    cvCa.type.stripPis (nP + nF) =
      some (cbs, Expr.mkAppN (.const Tkey (lps.map .param)) (structPsAt nF nP ++ es)) ∧
    es.length = nIdx
  openRes : ∃ fvsP crest xFvs idxArgs,
    openPisAtFvars nP cvCa.type 0 = some (fvsP, crest) ∧
    openPisAtFvars nF crest nP =
      some (xFvs, Expr.mkAppN (.const Tkey (lps.map .param)) (fvsP ++ idxArgs)) ∧
    openPisAtFvars (nP + nF) cvCa.type 0 =
      some (fvsP ++ xFvs, Expr.mkAppN (.const Tkey (lps.map .param)) (fvsP ++ idxArgs)) ∧
    idxArgs.length = nIdx

/-- Extract `ModeledCtorExtracted` from one slot `ModeledCtorRun` of
`KernelCheck::check_modeled_ctors` at a store-consistent scoped context `cS`. -/
theorem extract_modeled_ctor_run {cS : Core.ScopedCtx}
    {b₀ : Bytes.Address} {i : F} {j nP nIdx nF : Nat}
    {Tkey : KKey} {lps : List LevelParam} {cvC cvCa : ConstantVal .anon}
    {rc : SourceValue F} {start : Heap F} {calls : List (Call F)}
    (st : ModeledCtorRun b₀ i (j : F) nP nIdx lps.length 0 rc start calls)
    (hkey : cS.κ (Core.iprjAddr (ixAddr b₀) (ZMod.val i)) = Tkey)
    (hlps : lps = List.range lps.length)
    (hlps_lt : lps.length < 4294967296)
    (hnPF : nP + nF < 144115188075855872)
    (hnPI : nP + nIdx < 144115188075855872)
    (hvs : ValStored cvCa cvC)
    (hlps_c : cvC.levelParams = lps)
    (hlbd : cvC.type.looseBVarsBounded 0 = true)
    (hfv : cvC.type.hasFvar = false)
    (hrawLp : cvC.type.allLevelParamsDefined cvC.levelParams = true)
    (hfresh : cS.env.find? cvC.name = none)
    (hbasis : reservedBasisNames.contains cvC.name = false)
    (hshape : cvC.name.isProjFnShape = false)
    (hv : Decl.ValRepExact cS.κ st.after st.nl st.ty cvCa)
    (hnf : st.numFields = .field (nF : F))
    (hrc : Core.RCRep cS.t cS.lim start rc)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.Good cS.toCtx calls)
    (hall : ∀ call, cS.allowed call) :
    ModeledCtorExtracted cS.env Tkey lps nP nIdx cvC nF cvCa st.retAfter st.ty := by
  have hlps_ca : cvCa.levelParams = List.range lps.length := by
    rw [hvs.2.1, hlps_c]; exact hlps
  have hlps_ca_len : cvCa.levelParams = List.range cvCa.levelParams.length := by
    rw [hlps_ca]; simp
  have e_after_scope : Heap.Extends st.after st.scopeBefore := st.extended
  have e_scope_sort : Heap.Extends st.scopeBefore st.sortBefore := by
    have e1 := st.scopeRun.heap_extends
    rw [st.nilTypes]
    exact e1.trans (Heap.Extends.snoc _ _)
  have e_start_sort : Heap.Extends start st.sortBefore :=
    st.fromStart.trans (st.loaded.heap_extends.trans (e_after_scope.trans e_scope_sort))
  have hv_scope : Decl.ValRepExact cS.κ st.scopeBefore st.nl st.ty cvCa :=
    ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.mono e_after_scope⟩
  have htypes : Core.TypesRep cS.κ (fun _ => default) st.sortBefore 0
      (.ptr (.enum kexprListEnum) st.scopeAfter.length) := by
    rw [st.nilTypes]
    exact Decl.typesRep_alloc_nil cS.κ (fun _ => default) st.scopeAfter
  have hg_sort : Core.CoreGood cS st.sortCalls :=
    Core.CoreGood.ofRaw (hgood.sub st.sortSubset) (fun call _ => hall call)
  obtain ⟨hchk, sty₀, u₀, _, hinf₀, hred₀, _, _⟩ :=
    Decl.constantValCheckJ_of_scoped (c := cS) (Γ := fun _ => default) hvs hv_scope
      hlbd hfv hfresh hbasis hshape hef.store (Decl.PosSortLift.of_range hlps_ca_len)
      st.scopeRun e_scope_sort (hrc.mono e_start_sort) htypes hef hlf hg_sort st.sortRun
  obtain ⟨ty', hcvRun, hcvEq⟩ := hchk
  have hty'_eq : ty' = cvCa.type := (congrArg ConstantVal.type hcvEq).symm
  subst hty'_eq
  rw [hlps_ca, Decl.posOf_range] at hinf₀
  have e_after_ret : Heap.Extends st.after st.retBefore :=
    e_after_scope.trans (e_scope_sort.trans (st.sortRun.heap_extends.trans st.sortToRet))
  have htm_ret : Decl.TmExact cS.κ 0 (fun _ => default) st.retBefore 0 cvCa.type st.ty := by
    have h0 := (hv.2.2.2 0 (fun _ => default)).mono e_after_ret
    rwa [hlps_ca, Decl.posOf_range] at h0
  have hretRun := st.retRun
  rw [hnf] at hretRun
  have hbound_ret : Bounded st.retCalls := (hgood.sub st.retSubset).2
  obtain ⟨hnt, cbs, es, hstrip, _, hesLen⟩ :=
    check_ctor_return_type_exact_spec hbound_ret hlps hlps_lt hnPF hnPI htm_ret
      (Bytes.repAddressRef_heapMono₂ addrTy (st.loaded.heap_extends.trans e_after_ret) st.blockRep)
      hretRun
  rw [hkey] at hstrip
  obtain ⟨fvsP, crest, xFvs, idxArgs, hopP, hopF, hopAll, hidxLen⟩ :=
    Decl.ctor_openPis_residual hstrip hesLen
  exact {
    cvRun := hcvRun
    cvEq := hcvEq
    rawLp := hrawLp
    sortWitness := ⟨sty₀, u₀, hinf₀, hred₀⟩
    noTopLet := hnt
    strip := ⟨cbs, es, hstrip, hesLen⟩
    openRes := ⟨fvsP, crest, xFvs, idxArgs, hopP, hopF, hopAll, hidxLen⟩
  }

/-- Extract `FieldSortsJ` at `(isProp, large)` from an observed `KernelCheck::check_field_universes`
call using `ModeledCtorExtracted` and the modeled-block invariant `isProp = true → large = false`. -/
theorem extract_field_sorts_of_check_field_universes (hLevels : Levels)
    {cS : Core.ScopedCtx} {Tkey : KKey} {lps : List LevelParam} {nP nIdx nF : Nat}
    {resSort ind_lvl : KLevel} {isProp large : Bool}
    {cvC cvCa : ConstantVal .anon} {hRet h_fu h_fu' : Heap F}
    {pcty rc_fu pcty_fu pind r_fu : SourceValue F} {cs_fu : List (Call F)}
    {crest : KExpr} {fvsP xFvs idxArgs : List KExpr}
    (hex : ModeledCtorExtracted cS.env Tkey lps nP nIdx cvC nF cvCa hRet pcty)
    (hnP_lt : nP < 144115188075855872)
    (hlveq : Core.LvEq resSort ind_lvl)
    (hisProp : isProp = (Level.isEquiv resSort .zero == some true))
    (hnoPropLarge : isProp = true → large = false)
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
      FieldSortsJ rulesJ cS.env isProp large resSort nP xFvs idxArgs nF sorts := by
  obtain ⟨sty₀, _, hinf₀, _⟩ := hex.sortWitness
  obtain ⟨sorts, hfs₀⟩ :=
    check_field_universes_staged hLevels hnP_lt hlveq hinf₀ hopP hopF hopAll
      hrc hef hlf hgood hpind hcty hnt ev_fu
  exact ⟨sorts, fieldSortsJ_of_noPropLarge hisProp hnoPropLarge hfs₀⟩

/-- Assemble `CtorOracleSpec` at `env₁` from `ModeledCtorExtracted`, parameter-domain agreement,
field sorts, and `OracleTables` pinning. -/
theorem ctorOracleSpec_of_extracted {T : OracleTables} {env₁ : Env .anon}
    {Tkey : KKey} {lps : List LevelParam} {nP nIdx nF : Nat}
    {resSort : Level} {isProp large : Bool}
    {cvC cvTa cvCa : ConstantVal .anon} {sorts : List Level}
    {hRet : Heap F} {pcty : SourceValue F}
    (hex : ModeledCtorExtracted env₁ Tkey lps nP nIdx cvC nF cvCa hRet pcty)
    (hpinAnn : T.ann env₁ 0 cvC.type = some cvCa.type)
    (hpinInf : ∃ stype, T.inf env₁ 0 cvCa.type = some stype ∧ ∃ u, rulesJ.sort env₁ 0 stype u)
    (hopen : ∀ fvsP crest xFvs idxArgs,
      openPisAtFvars nP cvCa.type 0 = some (fvsP, crest) →
      openPisAtFvars nF crest nP =
        some (xFvs, Expr.mkAppN (.const Tkey (lps.map .param)) (fvsP ++ idxArgs)) →
      idxArgs.length = nIdx →
      (∃ tfvs trest,
        openPisAtFvars nP cvTa.type 0 = some (tfvs, trest) ∧
        StructDomsJ rulesJ env₁ 0 fvsP (tfvs.map Expr.fvarTypeD) nP) ∧
      FieldSortsJ rulesJ env₁ isProp large resSort nP xFvs idxArgs nF sorts ∧
      (∀ i < nF, ∀ fv u, xFvs[i]? = some fv → sorts[i]? = some u →
        ∃ ty, T.inf env₁ (nP + i) fv.fvarTypeD = some ty ∧ T.srt env₁ (nP + i) ty = some u)) :
    CtorOracleSpec T env₁ env₁ Tkey lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts := by
  obtain ⟨stype, hinf, hsrt⟩ := hpinInf
  obtain ⟨u, hu⟩ := oracleOps_sort_ok_of_exists (T := T) hsrt
  obtain ⟨fvsP, crest, xFvs, idxArgs, hopP, hopF, _, hidxLen⟩ := hex.openRes
  obtain ⟨⟨tfvs, trest, hopT, hdoms⟩, hfs, hpinFields⟩ := hopen fvsP crest xFvs idxArgs hopP hopF hidxLen
  exact CtorOracleSpec.ofSameEnv hex.cvRun hex.cvEq hex.rawLp hpinAnn ⟨stype, u, hinf, hu⟩
    hex.strip ⟨fvsP, crest, tfvs, trest, xFvs, idxArgs, hopP, hopT, hdoms, hopF, hidxLen,
      hfs, hpinFields⟩

/-! ## Member-level and block-level extraction from `KernelCheck::check_modeled_ctors` -/

/-- Load contract for `Ingress::get_ci_cprj` over all constructors of member `i` of block `b₀`. -/
def ModeledMemberCtorLoads (κ : _root_.Address → KKey) (b₀ : Bytes.Address) (i : F)
    (nP : Nat) (calls : List (Call F))
    (ctors ctorsA : List (ConstantVal .anon × Nat)) : Prop :=
  ctorsA.length = ctors.length ∧
  ∀ j < ctors.length, ∃ c cvCa,
    ctors[j]? = some c ∧
    ctorsA[j]? = some (cvCa, c.2) ∧
    ValStored cvCa c.1 ∧
    ∀ (bp ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F)),
      (∀ cl ∈ cs, cl ∈ calls) →
      Bytes.RepAddressRef addrTy h b₀ bp →
      ObsFn W "Ingress::get_ci_cprj" [bp, .field i, .field (j : F)] h ptr h' cs →
      ∃ (nl cty cblk cnp cnf : SourceValue F),
        loadValue h' ptr = .ok (.construct kciEnum "Ctor"
          [nl, cty, cblk, .field i, .field (j : F), cnp, cnf, .field 0]) ∧
        Decl.ValRepExact κ h' nl cty cvCa ∧
        cnp = .field (nP : F) ∧
        cnf = .field (c.2 : F)

/-- Extract `ModeledCtorExtracted` for every constructor `j < ctors.length` from an observed
`KernelCheck::check_modeled_ctors` call for member `i`. -/
theorem extract_member_ctors_of_check_modeled_ctors {cS : Core.ScopedCtx}
    {b₀ : Bytes.Address} {i : F} {Tkey : KKey} {lps : List LevelParam}
    {nP nIdx : Nat} {ctors ctorsA : List (ConstantVal .anon × Nat)}
    {rc blockArg r : SourceValue F} {start stop : Heap F} {cs calls : List (Call F)}
    (hkey : cS.κ (Core.iprjAddr (ixAddr b₀) (ZMod.val i)) = Tkey)
    (hlps : lps = List.range lps.length)
    (hlps_lt : lps.length < 4294967296)
    (hnP_lt : nP < 72057594037927936)
    (hnIdx_lt : nIdx < 72057594037927936)
    (hnCtors_lt : ctors.length < 72057594037927936)
    (hnF_lt : ∀ c ∈ ctors, c.2 < 72057594037927936)
    (hloads : ModeledMemberCtorLoads cS.κ b₀ i nP calls ctors ctorsA)
    (hlps_ctors : ∀ c ∈ ctors, c.1.levelParams = lps)
    (hlbd_ctors : ∀ c ∈ ctors, c.1.type.looseBVarsBounded 0 = true)
    (hfv_ctors : ∀ c ∈ ctors, c.1.type.hasFvar = false)
    (hrawLp_ctors : ∀ c ∈ ctors, c.1.type.allLevelParamsDefined c.1.levelParams = true)
    (hfresh_ctors : ∀ c ∈ ctors, cS.env.find? c.1.name = none)
    (hbasis_ctors : ∀ c ∈ ctors, reservedBasisNames.contains c.1.name = false)
    (hshape_ctors : ∀ c ∈ ctors, c.1.name.isProjFnShape = false)
    (hrc : Core.RCRep cS.t cS.lim start rc)
    (hbp : Bytes.RepAddressRef addrTy start b₀ blockArg)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.Good cS.toCtx calls)
    (hall : ∀ call, cS.allowed call)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (ev : ObsFn W "KernelCheck::check_modeled_ctors"
      [rc, .field (nP : F), .field (nIdx : F), .field (ctors.length : F),
        .field (lps.length : F), blockArg, .field i, .field 0, .field 0] start r stop cs) :
    ∀ j < ctors.length, ∃ c cvCa hRet pcty,
      ctors[j]? = some c ∧
      ctorsA[j]? = some (cvCa, c.2) ∧
      ModeledCtorExtracted cS.env Tkey lps nP nIdx c.1 c.2 cvCa hRet pcty := by
  have hruns := modeled_ctor_runs (b := b₀) (n := ctors.length) (levels := lps.length)
    (params := nP) (indices := nIdx) (i := i) (safety := 0) hnCtors_lt (calls := calls)
    (rc := rc) (start := start) ctors.length 0 (Nat.add_zero _) (Heap.Extends.refl start)
    hsub hbp ev
  intro j hj
  obtain ⟨st⟩ := hruns j (Nat.zero_le j) hj
  obtain ⟨c, cvCa, hc, hcA, hvs, hload⟩ := hloads.2 j hj
  have hc_mem : c ∈ ctors := List.mem_of_getElem? hc
  have hnF : c.2 < 72057594037927936 := hnF_lt c hc_mem
  obtain ⟨nl', cty', cblk', cnp', cnf', hld', hv', _, hnf'⟩ :=
    hload st.blockArg st.ptr st.before st.after st.loadCalls st.loadSubset st.blockRep st.loaded
  have htag := st.tag
  rw [hld'] at htag
  injection htag with hval; injection hval with _ _ hxs
  injection hxs with hnl_eq hxs; injection hxs with hcty_eq hxs
  injection hxs with _ hxs; injection hxs with _ hxs
  injection hxs with _ hxs; injection hxs with _ hxs
  injection hxs with hcnf_eq _
  rw [hnl_eq, hcty_eq] at hv'
  have hnf_st : st.numFields = .field (c.2 : F) := hcnf_eq.symm.trans hnf'
  have hex := extract_modeled_ctor_run st hkey hlps hlps_lt (by omega) (by omega) hvs
    (hlps_ctors c hc_mem) (hlbd_ctors c hc_mem) (hfv_ctors c hc_mem) (hrawLp_ctors c hc_mem)
    (hfresh_ctors c hc_mem) (hbasis_ctors c hc_mem) (hshape_ctors c hc_mem)
    hv' hnf_st hrc hef hlf hgood hall
  exact ⟨c, cvCa, st.retAfter, st.ty, hc, hcA, hex⟩

/-- Per-member constructor extraction to `CtorOracleSpec` and `checkDeclCtors (oracleOps T)`
from an observed `KernelCheck::check_modeled_ctors` call. -/
theorem checkDeclCtors_of_check_modeled_ctors {T : OracleTables} {cS : Core.ScopedCtx}
    {b₀ : Bytes.Address} {i : F} {Tkey : KKey} {lps : List LevelParam}
    {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvTa : ConstantVal .anon}
    {ctors ctorsA : List (ConstantVal .anon × Nat)} {sortss : List (List Level)}
    {rc blockArg r : SourceValue F} {start stop : Heap F} {cs calls : List (Call F)}
    (hkey : cS.κ (Core.iprjAddr (ixAddr b₀) (ZMod.val i)) = Tkey)
    (hlps : lps = List.range lps.length)
    (hlps_lt : lps.length < 4294967296)
    (hnP_lt : nP < 72057594037927936)
    (hnIdx_lt : nIdx < 72057594037927936)
    (hnCtors_lt : ctors.length < 72057594037927936)
    (hnF_lt : ∀ c ∈ ctors, c.2 < 72057594037927936)
    (hlenS : sortss.length = ctors.length)
    (hloads : ModeledMemberCtorLoads cS.κ b₀ i nP calls ctors ctorsA)
    (hlps_ctors : ∀ c ∈ ctors, c.1.levelParams = lps)
    (hlbd_ctors : ∀ c ∈ ctors, c.1.type.looseBVarsBounded 0 = true)
    (hfv_ctors : ∀ c ∈ ctors, c.1.type.hasFvar = false)
    (hrawLp_ctors : ∀ c ∈ ctors, c.1.type.allLevelParamsDefined c.1.levelParams = true)
    (hfresh_ctors : ∀ c ∈ ctors, cS.env.find? c.1.name = none)
    (hbasis_ctors : ∀ c ∈ ctors, reservedBasisNames.contains c.1.name = false)
    (hshape_ctors : ∀ c ∈ ctors, c.1.name.isProjFnShape = false)
    (hrc : Core.RCRep cS.t cS.lim start rc)
    (hbp : Bytes.RepAddressRef addrTy start b₀ blockArg)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.Good cS.toCtx calls)
    (hall : ∀ call, cS.allowed call)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (ev : ObsFn W "KernelCheck::check_modeled_ctors"
      [rc, .field (nP : F), .field (nIdx : F), .field (ctors.length : F),
        .field (lps.length : F), blockArg, .field i, .field 0, .field 0] start r stop cs)
    (hguards : ∀ j < ctors.length, ∀ c cvCa sorts,
      ctors[j]? = some c →
      ctorsA[j]? = some (cvCa, c.2) →
      sortss[j]? = some sorts →
      T.ann cS.env 0 c.1.type = some cvCa.type ∧
      (∃ stype, T.inf cS.env 0 cvCa.type = some stype ∧ ∃ u, rulesJ.sort cS.env 0 stype u) ∧
      ∀ fvsP crest xFvs idxArgs,
        openPisAtFvars nP cvCa.type 0 = some (fvsP, crest) →
        openPisAtFvars c.2 crest nP =
          some (xFvs, Expr.mkAppN (.const Tkey (lps.map .param)) (fvsP ++ idxArgs)) →
        idxArgs.length = nIdx →
        (∃ tfvs trest,
          openPisAtFvars nP cvTa.type 0 = some (tfvs, trest) ∧
          StructDomsJ rulesJ cS.env 0 fvsP (tfvs.map Expr.fvarTypeD) nP) ∧
        FieldSortsJ rulesJ cS.env isProp large resSort nP xFvs idxArgs c.2 sorts ∧
        (∀ k < c.2, ∀ fv u, xFvs[k]? = some fv → sorts[k]? = some u →
          ∃ ty, T.inf cS.env (nP + k) fv.fvarTypeD = some ty ∧
            T.srt cS.env (nP + k) ty = some u)) :
    (∀ j < ctors.length, ∃ c cvCa sorts,
      ctors[j]? = some c ∧
      ctorsA[j]? = some (cvCa, c.2) ∧
      sortss[j]? = some sorts ∧
      CtorOracleSpec T cS.env cS.env Tkey lps nP nIdx resSort isProp large
        c.1 c.2 cvTa cvCa sorts) ∧
    checkDeclCtors (oracleOps T) cS.env cS.env Tkey lps nP nIdx resSort isProp large cvTa ctors =
      .ok (ctorsA, sortss) := by
  have hexAll := extract_member_ctors_of_check_modeled_ctors hkey hlps hlps_lt hnP_lt hnIdx_lt
    hnCtors_lt hnF_lt hloads hlps_ctors hlbd_ctors hfv_ctors hrawLp_ctors hfresh_ctors hbasis_ctors
    hshape_ctors hrc hbp hef hlf hgood hall hsub ev
  have hspecs : ∀ j < ctors.length, ∃ c cvCa sorts,
      ctors[j]? = some c ∧
      ctorsA[j]? = some (cvCa, c.2) ∧
      sortss[j]? = some sorts ∧
      CtorOracleSpec T cS.env cS.env Tkey lps nP nIdx resSort isProp large
        c.1 c.2 cvTa cvCa sorts := by
    intro j hj
    obtain ⟨c, cvCa, hRet, pcty, hc, hcA, hex⟩ := hexAll j hj
    have hjS : j < sortss.length := by omega
    let sorts := sortss[j]'hjS
    have hs : sortss[j]? = some sorts := List.getElem?_eq_getElem hjS
    obtain ⟨hpinAnn, hpinInf, hopen⟩ := hguards j hj c cvCa sorts hc hcA hs
    exact ⟨c, cvCa, sorts, hc, hcA, hs,
      ctorOracleSpec_of_extracted hex hpinAnn hpinInf hopen⟩
  exact ⟨hspecs, checkDeclCtors_oracleOps hloads.1 hlenS hspecs⟩

/-- Block-level constructor extraction: connects observed `KernelCheck::check_modeled_ctors` calls
for all members of `p : BlockParts .anon` at a store-consistent `cS : ScopedCtx` (whose
environment `cS.env` holds all `k` formers) to `CtorOracleSpec` for every constructor of every
member and `checkBlockCtors (oracleOps T) cS.env cS.env p.toBlockShape (p.members.zip cvTas) = .ok (ctorsAs, sortsss)`. -/
theorem checkBlockCtors_of_check_modeled_ctors {T : OracleTables} {cS : Core.ScopedCtx}
    {b₀ : Bytes.Address} {p : BlockParts .anon}
    {cvTas : List (ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    {calls : List (Call F)}
    (hlps : p.lps = List.range p.lps.length)
    (hlps_lt : p.lps.length < 4294967296)
    (hnP_lt : p.nP < 72057594037927936)
    (hlenT : cvTas.length = p.members.length)
    (hlenC : ctorsAs.length = p.members.length)
    (hlenS : sortsss.length = p.members.length)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.Good cS.toCtx calls)
    (hall : ∀ call, cS.allowed call)
    (hmembers : ∀ idx < p.members.length,
      ∃ (ms : MemberShape .anon) (cvTa : ConstantVal .anon)
        (ctorsA : List (ConstantVal .anon × Nat)) (sortss : List (List Level))
        (rc blockArg r : SourceValue F) (start stop : Heap F) (cs : List (Call F)),
        p.members[idx]? = some ms ∧
        cvTas[idx]? = some cvTa ∧
        ctorsAs[idx]? = some ctorsA ∧
        sortsss[idx]? = some sortss ∧
        idx < 18446744069414584321 ∧
        cS.κ (Core.iprjAddr (ixAddr b₀) idx) = ms.cvT.name ∧
        ms.nIdx < 72057594037927936 ∧
        ms.ctors.length < 72057594037927936 ∧
        (∀ c ∈ ms.ctors, c.2 < 72057594037927936) ∧
        sortss.length = ms.ctors.length ∧
        ModeledMemberCtorLoads cS.κ b₀ (idx : F) p.nP calls ms.ctors ctorsA ∧
        (∀ c ∈ ms.ctors, c.1.levelParams = p.lps) ∧
        (∀ c ∈ ms.ctors, c.1.type.looseBVarsBounded 0 = true) ∧
        (∀ c ∈ ms.ctors, c.1.type.hasFvar = false) ∧
        (∀ c ∈ ms.ctors, c.1.type.allLevelParamsDefined c.1.levelParams = true) ∧
        (∀ c ∈ ms.ctors, cS.env.find? c.1.name = none) ∧
        (∀ c ∈ ms.ctors, reservedBasisNames.contains c.1.name = false) ∧
        (∀ c ∈ ms.ctors, c.1.name.isProjFnShape = false) ∧
        Core.RCRep cS.t cS.lim start rc ∧
        Bytes.RepAddressRef addrTy start b₀ blockArg ∧
        (∀ cl ∈ cs, cl ∈ calls) ∧
        ObsFn W "KernelCheck::check_modeled_ctors"
          [rc, .field (p.nP : F), .field (ms.nIdx : F), .field (ms.ctors.length : F),
            .field (p.lps.length : F), blockArg, .field (idx : F), .field 0, .field 0]
          start r stop cs ∧
        (∀ j < ms.ctors.length, ∀ c cvCa sorts,
          ms.ctors[j]? = some c →
          ctorsA[j]? = some (cvCa, c.2) →
          sortss[j]? = some sorts →
          T.ann cS.env 0 c.1.type = some cvCa.type ∧
          (∃ stype, T.inf cS.env 0 cvCa.type = some stype ∧ ∃ u, rulesJ.sort cS.env 0 stype u) ∧
          ∀ fvsP crest xFvs idxArgs,
            openPisAtFvars p.nP cvCa.type 0 = some (fvsP, crest) →
            openPisAtFvars c.2 crest p.nP =
              some (xFvs, Expr.mkAppN (.const ms.cvT.name (p.lps.map .param)) (fvsP ++ idxArgs)) →
            idxArgs.length = ms.nIdx →
            (∃ tfvs trest,
              openPisAtFvars p.nP cvTa.type 0 = some (tfvs, trest) ∧
              StructDomsJ rulesJ cS.env 0 fvsP (tfvs.map Expr.fvarTypeD) p.nP) ∧
            FieldSortsJ rulesJ cS.env p.isProp p.large p.resSort p.nP xFvs idxArgs c.2 sorts ∧
            (∀ k < c.2, ∀ fv u, xFvs[k]? = some fv → sorts[k]? = some u →
              ∃ ty, T.inf cS.env (p.nP + k) fv.fvarTypeD = some ty ∧
                T.srt cS.env (p.nP + k) ty = some u))) :
    (∀ idx < p.members.length,
      ∃ ms cvTa ctorsA sortss,
        p.members[idx]? = some ms ∧
        cvTas[idx]? = some cvTa ∧
        ctorsAs[idx]? = some ctorsA ∧
        sortsss[idx]? = some sortss ∧
        ctorsA.length = ms.ctors.length ∧
        sortss.length = ms.ctors.length ∧
        ∀ j < ms.ctors.length,
          ∃ c cvCa sorts,
            ms.ctors[j]? = some c ∧
            ctorsA[j]? = some (cvCa, c.2) ∧
            sortss[j]? = some sorts ∧
            CtorOracleSpec T cS.env cS.env ms.cvT.name p.lps p.nP ms.nIdx
              p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts) ∧
    checkBlockCtors (oracleOps T) cS.env cS.env p.toBlockShape (p.members.zip cvTas) =
      .ok (ctorsAs, sortsss) := by
  have hallSpecs : ∀ idx < p.members.length,
      ∃ ms cvTa ctorsA sortss,
        p.members[idx]? = some ms ∧
        cvTas[idx]? = some cvTa ∧
        ctorsAs[idx]? = some ctorsA ∧
        sortsss[idx]? = some sortss ∧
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
    obtain ⟨ms, cvTa, ctorsA, sortss, rc, blockArg, r, start, stop, cs,
      hms, hcvTa, hcA, hsS, hidxLt, hkey, hnIdx, hnCtors, hnF, hlenS', hloads,
      hlpsC, hlbdC, hfvC, hrawLpC, hfreshC, hbasisC, hshapeC, hrc, hbp, hsub, ev, hguards⟩ :=
      hmembers idx hidx
    have hkey' : cS.κ (Core.iprjAddr (ixAddr b₀) (ZMod.val (idx : F))) = ms.cvT.name := by
      rwa [ZMod.val_natCast_of_lt hidxLt]
    obtain ⟨hspecs, _⟩ :=
      checkDeclCtors_of_check_modeled_ctors (T := T) (cS := cS) (b₀ := b₀) (i := (idx : F))
        hkey' hlps hlps_lt hnP_lt hnIdx hnCtors hnF hlenS' hloads
        hlpsC hlbdC hfvC hrawLpC hfreshC hbasisC hshapeC hrc hbp hef hlf hgood hall hsub ev hguards
    exact ⟨ms, cvTa, ctorsA, sortss, hms, hcvTa, hcA, hsS, hloads.1, hlenS', hspecs⟩
  exact ⟨hallSpecs, checkBlockCtors_oracleOps hlenT hlenC hlenS hallSpecs⟩

#guard_kernel_axioms IxVM_A.Ordinary.check_ctor_return_type_exact_spec
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.fieldSortsJ_of_noPropLarge
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.structDomsJ_of_same_doms
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.check_field_universes_staged
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.modeled_ctor_runs
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_modeled_ctor_run
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_field_sorts_of_check_field_universes
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ctorOracleSpec_of_extracted
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_member_ctors_of_check_modeled_ctors
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkDeclCtors_of_check_modeled_ctors
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockCtors_of_check_modeled_ctors
  [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
