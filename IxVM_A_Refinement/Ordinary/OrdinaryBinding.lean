import IxVM_A_Refinement.Ordinary.WireBlock
import IxVM_A_Refinement.RoleVal.GroupAdmit
import IxVM_A_Refinement.Claim.TopStanding

/-! # Ordinary-locator binding-claim family closure and record gate

Ports the binding-claim family closure (`lim = some (groupValLimit g)` for groups `6 ≤ g < 80`)
and the binding record gate (`Endpoint/RecordGate.lean`) to ordinary locators:
no `runPayload`, no channel-7 advice lists, and no container-recursor witness paths.
-/

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency IxVM.Refinement.Core
open IxVM.Refinement.Claim
open IxVM.Refinement.RoleVal (groupValLimit groupRoles ValidateRoleIn groupOf_lt_80
  mem_groupRoles_groupOf roleSpecKindNat role_bound_addr_uncond role_spec_kind_spec)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 120000

/-! ## Helpers for reference safety and inert exclusion at arbitrary group limits -/

private theorem assert_inner_refs_needOk {calls : List (Call F)} {E₀ : Ixon.Env}
    {t : Ix.Kernel.RoleTable} {bAddr : _root_.Address} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    {refs : List _root_.Address} {idxs : List Nat} {rc rp used r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hsz : refs.length < 8589934592)
    (hrc : RCLimRep t bAddr lim h rc)
    (hrp : RepList Obs.Names.«Lists::Node<&[Field; 32]>» RepAddrElem h refs rp)
    (hidx : RepSortedIdx h idxs used)
    (ev : ObsFn Obs.W "KernelModeled::assert_inner_refs_safe" [rc, rp, used] h r h' cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls) :
    ∀ j, (hj : j < refs.length) → j ∈ idxs →
      RefAllowedIn calls t bAddr lim refs[j] ∧
      (Typing.Covered t refs[j] ∨ Typing.NeedOk E₀ refs[j]) := by
  match Obs.«KernelModeled::assert_inner_refs_safe».obs ev with
  | .run (cs_svbeyhut := csSafe) (cs_xuynpgdd := csNb)
      (ev_mxwoukvn := evSafe) (ev_hemnmxwe := evNb) (hc_sgljalbe := hcs) .. =>
    have hsafeSub : ∀ cl ∈ csSafe, cl ∈ calls :=
      fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])
    have hnbSub : ∀ cl ∈ csNb, cl ∈ calls :=
      fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])
    have hfull := assert_safe_used_refs_full_spec hS refs 0
      (by simpa only [Nat.zero_add] using hsz) hrc hrp hidx evSafe hsafeSub
    have hnb := Typing.assert_used_not_block_spec hS hH refs 0
      (by simpa only [Nat.zero_add] using hsz)
      (repList_heapMono₂ _ repAddrElem_heapMono₂ evSafe.heap_extends hrp)
      (hidx.mono evSafe.heap_extends)
      evNb hnbSub
    intro j hj hm
    have hm0 : 0 + j ∈ idxs := by simpa only [Nat.zero_add] using hm
    obtain ⟨hAllow, hSafe⟩ := hfull j hj hm0
    refine ⟨hAllow, ?_⟩
    by_cases hcov : Typing.Covered t refs[j]
    · exact Or.inl hcov
    · have hss := hSafe (fun hc => hcov (covered_of_coveredAt hc))
      obtain ⟨cx, hcx, hnotb⟩ := hnb j hj hm0
      obtain ⟨hlog, hown⟩ := hss cx hcx
      exact Or.inr ⟨cx, hcx, hnotb, hlog, hown⟩

set_option maxRecDepth 100000 in
private theorem specKind_four_of_inert (ro : Ix.Kernel.Role) (h : ro.inert = true) :
    roleSpecKindNat ro = 4 := by
  cases ro <;> first | rfl | exact absurd h (by decide)

private theorem convert_definition_ne_axiom {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn Obs.W "Convert::convert_definition" [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈] h r h' cs)
    (vs : List (SourceValue F)) : r ≠ .construct "KernelTypes::KConstantInfo" "Axiom" vs := by
  intro hr
  match Obs.«Convert::convert_definition».obs ev with
  | .Definition (he242 := he) .. | .Opaque (he329 := he) .. | .Theorem (he373 := he) .. =>
    rw [hr] at he
    injection he with _ htag _
    exact absurd htag (by decide)

private theorem convert_quotient_ne_axiom {a₁ a₂ a₃ a₄ a₅ a₆ r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn Obs.W "Convert::convert_quotient" [a₁, a₂, a₃, a₄, a₅, a₆] h r h' cs)
    (vs : List (SourceValue F)) : r ≠ .construct "KernelTypes::KConstantInfo" "Axiom" vs := by
  intro hr
  match Obs.«Convert::convert_quotient».obs ev with
  | .run (he107 := he) .. =>
    rw [hr] at he
    injection he with _ htag _
    exact absurd htag (by decide)

private theorem convert_constructor_ne_axiom {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn Obs.W "Convert::convert_constructor" [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉] h r h'
      cs)
    (vs : List (SourceValue F)) : r ≠ .construct "KernelTypes::KConstantInfo" "Axiom" vs := by
  intro hr
  match Obs.«Convert::convert_constructor».obs ev with
  | .run (he134 := he) .. =>
    rw [hr] at he
    injection he with _ htag _
    exact absurd htag (by decide)

private theorem convert_recursor_ne_axiom {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn Obs.W "Convert::convert_recursor" [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉] h r h'
      cs)
    (vs : List (SourceValue F)) : r ≠ .construct "KernelTypes::KConstantInfo" "Axiom" vs := by
  intro hr
  match Obs.«Convert::convert_recursor».obs ev with
  | .run (he237 := he) .. =>
    rw [hr] at he
    injection he with _ htag _
    exact absurd htag (by decide)

private theorem convert_inductive_ne_axiom {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn Obs.W "Convert::convert_inductive" [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉] h r h'
      cs)
    (vs : List (SourceValue F)) : r ≠ .construct "KernelTypes::KConstantInfo" "Axiom" vs := by
  intro hr
  match Obs.«Convert::convert_inductive».obs ev with
  | .run (he128 := he) .. =>
    rw [hr] at he
    injection he with _ htag _
    exact absurd htag (by decide)

private theorem get_ci_axiom_record {a : Bytes.Address} {x_addr r : SourceValue F} {h h' : Heap F}
    {calls : List (Call F)} (ha : Bytes.RepAddressRef Core.addrTy h a x_addr)
    (ev : ObsFn Obs.W "Ingress::get_ci" [x_addr] h r h' calls)
    {nl ty u : SourceValue F}
    (hld : loadValue h' r = .ok (.construct "KernelTypes::KConstantInfo" "Axiom" [nl, ty, u])) :
    ∃ (rawBytes : ByteArray) (c : Ixon.Constant) (ax : Ixon.Axiom),
      Hashed calls rawBytes ∧
      _root_.Address.blake3Pure rawBytes = Core.ixAddr a ∧
      Ixon.deConstantExact rawBytes = .ok c ∧
      c.info = .axio ax ∧ u = Ingress.repBoolField ax.isUnsafe := by
  match Obs.«Ingress::get_ci».obs ev with
  | .Defn_n0 (he219 := hr) (hm218 := hh) (ev225 := conv) .. =>
    rw [hr, hh, loadValue_snoc_self] at hld
    exact absurd (Except.ok.inj hld) (convert_definition_ne_axiom conv _)
  | .Defn_other (he340 := hr) (hm339 := hh) (ev346 := conv) .. =>
    rw [hr, hh, loadValue_snoc_self] at hld
    exact absurd (Except.ok.inj hld) (convert_definition_ne_axiom conv _)
  | .Quot (he532 := hr) (hm531 := hh) (ev538 := conv) .. =>
    rw [hr, hh, loadValue_snoc_self] at hld
    exact absurd (Except.ok.inj hld) (convert_quotient_ne_axiom conv _)
  | .Recr (he981 := hr) (hm980 := hh) (ev987 := conv) .. =>
    rw [hr, hh, loadValue_snoc_self] at hld
    exact absurd (Except.ok.inj hld) (convert_recursor_ne_axiom conv _)
  | .DPrj (ev650 := ev650) .. =>
    match Obs.«Ingress::get_ci_dprj».obs ev650 with
    | .run (he230 := hr) (hm229 := hh) (ev236 := conv) .. =>
      rw [hr, hh, loadValue_snoc_self] at hld
      exact absurd (Except.ok.inj hld) (convert_definition_ne_axiom conv _)
  | .CPrj (ev800 := ev800) .. =>
    match Obs.«Ingress::get_ci_cprj».obs ev800 with
    | .run (he251 := hr) (hm250 := hh) (ev257 := conv) .. =>
      rw [hr, hh, loadValue_snoc_self] at hld
      exact absurd (Except.ok.inj hld) (convert_constructor_ne_axiom conv _)
  | .RPrj (ev896 := ev896) .. =>
    match Obs.«Ingress::get_ci_rprj».obs ev896 with
    | .run (he170 := hr) (hm169 := hh) (ev176 := conv) .. =>
      rw [hr, hh, loadValue_snoc_self] at hld
      exact absurd (Except.ok.inj hld) (convert_recursor_ne_axiom conv _)
  | .IPrj (ev720 := ev720) .. =>
    match Obs.«Ingress::get_ci_iprj».obs ev720 with
    | .run (he170 := hr) (hm169 := hh) (ev176 := conv) .. =>
      rw [hr, hh, loadValue_snoc_self] at hld
      exact absurd (Except.ok.inj hld) (convert_inductive_ne_axiom conv _)
  | .Axio (x_axio := x_axio) (ev14 := ev14) (he441 := hr) (hm440 := hh) (ev447 := conv)
      (hc515 := hc) .. =>
    obtain ⟨-, bytes, c, _, hhs, haddr, hexact, _, -, -, -, -, -, cRep⟩ :=
      Ingress.load_verified_constant_decode_bounded ha ev14
    obtain ⟨infoVal, shPtr, rfPtr, unPtr, bdPtr, hc_eq, hinfo, -, -, -, -⟩ := cRep
    simp only [Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _, _, _, _⟩
    subst infoVal
    obtain ⟨ax, hci, typPtr, hav, -⟩ := Ingress.repConstantInfo_axio_inv hinfo
    rw [hr, hh, loadValue_snoc_self] at hld
    match Obs.«Convert::convert_axiom».obs conv with
    | .run (hv15 := hx) (he107 := he) .. =>
      have hu₁ := hav.symm.trans hx
      injection hu₁ with _ _ hargs₁
      injection hargs₁ with hflag _
      have hv := Except.ok.inj hld
      rw [he] at hv
      injection hv with _ _ hargs₂
      injection hargs₂ with _ hargs₂
      injection hargs₂ with _ hargs₂
      injection hargs₂ with hu _
      refine ⟨⟨bytes.toArray⟩, c, ax,
        Core.hashed_mono (by rw [hc]; intro x hx; simp [hx]) hhs, haddr, hexact, hci, ?_⟩
      rw [← hu, hflag]

private theorem validate_role_inert_info {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} {g : Nat} {ro : Ix.Kernel.Role}
    {x : _root_.Address} {child : Ixon.Constant}
    (hS : LoadedReads.RunStore calls E₀)
    (hv : ValidateRoleIn calls bAddr t g ro)
    (hin : ro.inert = true) (hof : t.addressOf? ro = some x)
    (hchild : recordOf E₀ x = some child) :
    ∃ ax, child.info = .axio ax ∧ ax.isUnsafe = false := by
  have hk := specKind_four_of_inert ro hin
  obtain ⟨h, h', x_rc, x_tbl, res, cs, _, htbl, ev, hsub⟩ := hv
  cases Obs.«KernelRoles::validate_role».obs ev with
  | n0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _ =>
    obtain ⟨hsk_f, _⟩ := role_spec_kind_spec ev124
    rw [hk] at hsk_f
    exact absurd (Value.field.inj hsk_f) (by decide)
  | n4 v1 m2 cs12 v31 m32 p39 cs45 v67 v68 m70 cs78 m90 cs98 m111 cs122 cs332
      ev14 ev47 ld41 ev80 ev100 _ ev124 ev334 hc367 =>
    obtain ⟨-, a, ha_m2, had⟩ := role_bound_addr_uncond htbl.toTableRep ev14
    obtain ⟨ab, hab, rfl⟩ := ha_m2
    have ea : ixAddr ab = x := Option.some.inj (had.symm.trans hof)
    match Obs.«KernelRoles::validate_inert_axiom».obs ev334 with
    | .run (hv15 := hci) (heq58 := hu) .. =>
      rw [hci] at ld41
      obtain ⟨rawBytes, c, ax, hh, hba, hde, hinfo, hu'⟩ := get_ci_axiom_record hab ev47 ld41
      have hsub45 : ∀ cl ∈ cs45, cl ∈ calls :=
        fun cl hm => hsub cl (by rw [hc367]; simp [hm])
      have hr : Ix.Cert.recordAt E₀ (ixAddr ab) = some child := by
        rw [ea]
        exact (hS.recordOf_eq_recordAt x).symm.trans hchild
      have hcc : c = child := hS.record_eq hr (Core.hashed_mono hsub45 hh) hba hde
      subst c
      refine ⟨ax, hinfo, ?_⟩
      cases hb : ax.isUnsafe with
      | false => rfl
      | true =>
        rw [hb, hu] at hu'
        exact absurd (Value.field.inj hu') zero_ne_one

private theorem sub_one_roleNum {ro : Ix.Kernel.Role} {v : SourceValue F}
    (op : evalBinOp .sub (.field (roleNum ro + 1)) (.field 1) = .ok v) :
    v = .field (roleNum ro) := by
  simp only [evalBinOp, add_sub_cancel_right, Except.ok.injEq] at op
  exact op.symm

private theorem role_of_nonzero_lt {t : Ix.Kernel.RoleTable} {bAddr a : _root_.Address}
    {n : Nat} {ro : Ix.Kernel.Role} {x_rc x_a r : SourceValue F} {h h' : Heap F}
    {calls : List (Call F)}
    (hrc : RCLimRep t bAddr (some n) h x_rc) (ha : BaseSeams.addr h x_a a)
    (hof : t.addressOf? ro = some a)
    (ev : ObsFn Obs.W "KernelRoles::role_of" [x_rc, x_a] h r h' calls)
    (hne : r ≠ .field 0) :
    Ix.SpecDigest.groupOf ro < n := by
  obtain ⟨tbl, htbl, ⟨n', heq, hn, hl⟩ | ⟨hnone, -⟩⟩ := hrc.cases
  · obtain rfl := Option.some.inj heq
    have hwf := htbl.1
    match Obs.«KernelRoles::role_of».obs ev with
    | .Mk_n0 (he100 := he) .. | .Mk_other_other (he222 := he) .. =>
      exact absurd he hne
    | .Mk_other_n1 (ld12 := ld12) (ev71 := ev71) (ev49 := ev49) (hne103 := hne103)
        (op150 := op150) (ev135 := ev135) (ev121 := ev121) .. =>
      rw [hl] at ld12
      injection ld12 with hv
      injection hv with _ _ hargs
      simp only [List.cons.injEq] at hargs
      obtain ⟨rfl, rfl, -⟩ := hargs
      obtain ⟨rfl, rfl, hlk⟩ := addr_index_lookup htbl ha ev71 ev49
      rcases hlk with ⟨rfl, -⟩ | ⟨ro', rfl, hof'⟩
      · exact absurd rfl hne103
      · have hro : ro' = ro :=
          Ix.Kernel.RoleTable.addressOf?_inj (RoleClosure.check_ok_of_wf hwf) hof' hof
        subst hro
        rw [sub_one_roleNum op150] at ev135
        obtain ⟨rfl, rfl⟩ := RolesAux.role_group_spec ev135
        obtain ⟨-, -, hlt_iff, -, -⟩ := Lib.less_than_fields_field ev121
        have hlt := hlt_iff.mp rfl
        rw [RolesAux.val_groupOf, RolesAux.val_natCast (Nat.lt_trans hn (by decide))] at hlt
        exact hlt
    | .Assumed (ld12 := ld12) .. | .MkEval_n0 (ld12 := ld12) ..
    | .MkEval_other_n1 (ld12 := ld12) .. | .MkEval_other_other (ld12 := ld12) ..
    | .AssumedEval (ld12 := ld12) .. => rw [hl] at ld12; simp at ld12
  · cases hnone

private theorem checkedLimAt_axiom_lt {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ : Ixon.Env} {bAddr a : _root_.Address} {n : Nat} {c : Ixon.Constant} {ax : Ixon.Axiom}
    {ro : Ix.Kernel.Role}
    (hS : LoadedReads.RunStore calls E₀) (hc : recordOf E₀ a = some c)
    (hinfo : c.info = .axio ax) (hsafe : ax.isUnsafe = false)
    (hof : t.addressOf? ro = some a)
    (hchk : CheckedLimAt calls bAddr t a (some n)) :
    Ix.SpecDigest.groupOf ro < n := by
  obtain ⟨h_pre, m_chk, h'_chk, rc, ap, ptr, v, r_chk, cs_load, cs_chk,
    _, hrc, ha_pre, ha_chk, ev_ld, _, hsub_ld, hld, ev_chk, _, _⟩ := hchk
  obtain ⟨ab, hab, rfl⟩ := ha_pre
  obtain ⟨bytes, c', hh, hba, hde, htrace⟩ := Ingress.get_ci_trace_spec hab ev_ld
  have hr : Ix.Cert.recordAt E₀ (ixAddr ab) = some c :=
    (hS.recordOf_eq_recordAt _).symm.trans hc
  have hcc : c' = c := hS.record_eq hr (Core.hashed_mono hsub_ld hh) hba hde
  subst c'
  simp only [Ingress.GetCITraceResult, hinfo] at htrace
  obtain ⟨_, _, v', _, _, hld', htr⟩ := htrace
  have hv : v' = v := Except.ok.inj (hld'.symm.trans hld)
  subst v'
  obtain ⟨_, tp, _, hv, _⟩ := htr
  rw [hv] at ev_chk
  simp only [hsafe, Ingress.repBoolField] at ev_chk
  obtain ⟨_, _, _, vstand, mscope, _, malloc, _, _, _, _, _, _, evscope, hm,
    evsort, evsafe, evstand, hne, _⟩ := Decl.check_const_axiom_inv ev_chk
  have ext : Heap.Extends mscope malloc := by rw [hm]; exact Heap.Extends.snoc _ _
  have ext' := evscope.heap_extends.trans (ext.trans (evsort.heap_extends.trans evsafe.heap_extends))
  have hrc' := hrc.mono ext'
  have ha' := BaseSeams.addr_mono ext' ha_chk
  match Obs.«KernelRoles::axiom_standing».obs evstand with
  | .n0 (ev14 := ev14) (ev58 := ev58) (ev36 := ev36) (ev114 := ev114) (ev92 := ev92) .. =>
    obtain ⟨rfl, htbl⟩ := role_ctx_table_lim_spec hrc' ev14
    obtain ⟨rfl, rfl, -⟩ := addr_index_lookup htbl ha' ev58 ev36
    obtain ⟨rfl, rfl, -⟩ := Decl.role_ctx_axioms_nil hrc'.axiomsNil ev114
    rw [← Obs.Names.«RBTreeMap::rbtree_map_lookup_or_default<Field>».symbol] at ev92
    match Obs.«RBTreeMap::rbtree_map_lookup_or_default».obs ev92 with
    | .Nil (he18 := he) .. => exact (hne he).elim
    | .Node_n0 (hv_yxogouup := hv) .. => simp [addrMapEnum] at hv
    | .Node_n1 (hv_yxogouup := hv) .. => simp [addrMapEnum] at hv
    | .Node_other (hv_yxogouup := hv) .. => simp [addrMapEnum] at hv
  | .other_n0 (he170 := he) .. => exact (hne he).elim
  | .other_other_n0 (he212 := he) .. => exact (hne he).elim
  | .other_other_other (ev14 := ev14) (ev58 := ev58) (ev36 := ev36)
      (ev147 := ev147) (ev191 := ev191) (hne215 := hne215) .. =>
    obtain ⟨rfl, htbl⟩ := role_ctx_table_lim_spec hrc' ev14
    obtain ⟨rfl, rfl, -⟩ := addr_index_lookup htbl ha' ev58 ev36
    have ext1 := ev147.heap_extends
    exact role_of_nonzero_lt (hrc'.mono ext1) (BaseSeams.addr_mono ext1 ha') hof ev191 hne215

private theorem ordinaryRef_not_inert {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} {g : Nat}
    {recs : List (TopRec calls bAddr t (some (groupValLimit g)))}
    {owner : ByteAddr} {x : _root_.Address} {child : Ixon.Constant}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hval : ∀ k, k < 80 → ∀ r ∈ groupRoles k, ValidateRoleIn calls bAddr t k r)
    (hal : RefAllowedIn calls t bAddr (some (groupValLimit g)) x)
    (hchild : recordOf E₀ x = some child)
    (hpath : LocalMemberGetCI calls child (ixAddr owner) x ∨ CoveredAt t (some (groupValLimit g)) x ∨
      x ∈ recs.map (·.addr)) :
    ¬ InertAt t x := by
  rintro ⟨ro, hin, hof⟩
  have hv := hval _ (groupOf_lt_80 ro) ro (mem_groupRoles_groupOf ro)
  have hwf : t.wf = true := by
    obtain ⟨_, _, _, _, _, _, _, htbl, _, _⟩ := hv
    exact htbl.1
  obtain ⟨n, hn, hle⟩ := refAllowed_inert hal hin hof
  have e : n = groupValLimit g := (Option.some.inj hn).symm
  rw [e] at hle
  obtain ⟨ax, hinfo, hsafe⟩ := validate_role_inert_info hS hv hin hof hchild
  rcases hpath with ⟨hlocal, _⟩ | ⟨r, had, ⟨-, hlt⟩ | ⟨hnone, -⟩⟩ | hmem
  · rcases hlocal with ⟨p, hp, -⟩ | ⟨p, hp, -⟩ <;> (rw [hinfo] at hp; cases hp)
  · have e' : r = ro :=
      Ix.Kernel.RoleTable.addressOf?_inj (RoleClosure.check_ok_of_wf hwf) had hof
    have hlt' := hlt _ rfl
    rw [e'] at hlt'
    exact absurd hlt' (Nat.not_lt.mpr hle)
  · cases hnone
  · obtain ⟨y', -, hya'⟩ := List.mem_map.mp hmem
    have hyc : y'.c = child := by
      have h1 := recordOf_hashed hS hH y'.hhashed y'.hsz y'.hde y'.hdeExact
      rw [y'.hblake, hya', hchild] at h1
      exact (Option.some.inj h1).symm
    have hchk : CheckedLimAt calls bAddr t x (some (groupValLimit g)) := by
      rcases y'.hchecked with ⟨ms, hms, -⟩ | hck
      · rw [hyc, hinfo] at hms
        cases hms
      · rw [hya'] at hck
        exact hck
    have hlt := checkedLimAt_axiom_lt hS hchild hinfo hsafe hof hchk
    exact absurd hlt (Nat.not_lt.mpr hle)

private theorem ownerStored_binding {calls cs : List (Call F)} {env : Ixon.Env}
    {rc block output : SV} {a : ByteAddr} {h last : Heap F}
    (stored : LoadedReads.HashedRecordsStored calls env)
    (base : AddressRef h a block) (inside : ∀ cl ∈ cs, cl ∈ calls)
    (observed : ObsFn Obs.W "KernelModeled::check_modeled_block" [rc, block] h output last cs) :
    ∃ source, recordOf env (ixAddr a) = some source := by
  match Obs.«KernelModeled::check_modeled_block».obs observed with
  | .run (ev_wnggyske := hint) (ev55 := check) (hc80 := parts) .. =>
    match Obs.«KernelModeled::check_family».obs check with
    | .run (ev_spdgszmw := clean) (ev_yqjbwijz := order) (ev_tffdhkaf := load)
        (hc1474 := children) .. =>
      have earlier := hint.heap_extends.trans (clean.heap_extends.trans order.heap_extends)
      obtain ⟨_, bs, c, size, hash, key, exactRead, read, _⟩ :=
        Ingress.load_verified_constant_decode_bounded
          (Bytes.repAddressRef_heapMono₂ addrTy earlier base) load
      have hashed := Core.hashed_mono (fun cl hit => inside cl (by rw [parts, children]; simp [hit])) hash
      obtain ⟨lc, get, bytes, _⟩ := stored _ _ hashed
        (by simpa only [ByteArray.size, List.size_toArray] using size) read exactRead
      rw [key] at get
      change env.consts.get? (Core.ixAddr a) = some lc at get
      exact ⟨c, by rw [recordOf, get, Option.bind_some, bytes, exactRead]; rfl⟩

private theorem deConstant_of_exact {bytes : ByteArray} {c : Ixon.Constant}
    (h : Ixon.deConstantExact bytes = .ok c) : Ixon.deConstant bytes = .ok c := by
  unfold Ixon.deConstantExact Ixon.runGetExact at h
  unfold Ixon.deConstant Ixon.runGet
  cases hr : Ixon.getConstant.run { idx := 0, bytes } with
  | error e s => rw [hr] at h; cases h
  | ok a s =>
    rw [hr] at h
    by_cases hidx : s.idx = bytes.size
    · simp only [hidx, ↓reduceIte] at h
      exact h
    · simp only [hidx, ↓reduceIte] at h
      cases h

/-! ## Ordinary-locator family selection and group closure -/

/-- An observed `KernelClaim::run_check_transitive` call in `calls` at `(t, b, lim)` starting
at address `a`, with subcall trace `cs` (`∀ cl ∈ cs, cl ∈ calls`). -/
def WalkCallIn (calls : List (Call F)) (b : _root_.Address) (t : Ix.Kernel.RoleTable)
    (lim : Option Nat) (a : _root_.Address) (cs : List (Call F)) : Prop :=
  ∃ (rc xa r : SV) (h h' : Heap F),
    RCLimRep t b lim h rc ∧
    BaseSeams.addr h xa a ∧
    ObsFn Obs.W "KernelClaim::run_check_transitive" [rc, xa] h r h' cs ∧
    (∀ cl ∈ cs, cl ∈ calls)

open Classical in
/-- Minimum call-list size of any `run_check_transitive` call on `a` at `(t, b, lim)` in `calls`
(or `0` when none exists). -/
noncomputable def minWalkSize (calls : List (Call F)) (b : _root_.Address)
    (t : Ix.Kernel.RoleTable) (lim : Option Nat) (a : _root_.Address) : Nat :=
  if h : ∃ n, ∃ cs, cs.length = n ∧ WalkCallIn calls b t lim a cs
  then Nat.find h
  else 0

theorem minWalkSize_le {calls : List (Call F)} {b : _root_.Address} {t : Ix.Kernel.RoleTable}
    {lim : Option Nat} {a : _root_.Address} {cs : List (Call F)}
    (h : WalkCallIn calls b t lim a cs) :
    minWalkSize calls b t lim a ≤ cs.length := by
  classical
  have hex : ∃ n, ∃ cs', cs'.length = n ∧ WalkCallIn calls b t lim a cs' :=
    ⟨cs.length, cs, rfl, h⟩
  unfold minWalkSize
  rw [dite_eq_left hex]
  exact Nat.find_min' hex ⟨cs, rfl, h⟩

theorem minWalkSize_spec {calls : List (Call F)} {b : _root_.Address} {t : Ix.Kernel.RoleTable}
    {lim : Option Nat} {a : _root_.Address}
    (hex : ∃ cs, WalkCallIn calls b t lim a cs) :
    ∃ cs, cs.length = minWalkSize calls b t lim a ∧ WalkCallIn calls b t lim a cs := by
  classical
  obtain ⟨cs₀, h₀⟩ := hex
  have hex' : ∃ n, ∃ cs, cs.length = n ∧ WalkCallIn calls b t lim a cs :=
    ⟨cs₀.length, cs₀, rfl, h₀⟩
  unfold minWalkSize
  rw [dite_eq_left hex']
  exact Nat.find_spec hex'

/-- An ordinary-locator modeled-block check of block `B` returning recursor block `rb`
at group `g`'s validation limit (`some (groupValLimit g)`). -/
def OrdinaryFamCallAt (calls : List (Call F)) (bAddr : _root_.Address)
    (t : Ix.Kernel.RoleTable) (g : Nat) (B rb : _root_.Address) : Prop :=
  ∃ (rc block : SV) (h : Heap F) (locator : SV) (mid after : Heap F) (owner recAddr : ByteAddr),
    RCLimRep t bAddr (some (groupValLimit g)) h rc ∧
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls ∧
    Observed "KernelModeled::family_locator" [block] h locator mid ∧
    AddressRef h owner block ∧ ixAddr owner = B ∧
    AddressRef mid recAddr locator ∧ ixAddr recAddr = rb ∧
    CheckedRecord calls block locator recAddr owner after ∧
    (∃ (recBytes : ByteArray) (c : Ixon.Constant),
      Hashed calls recBytes ∧ _root_.Address.blake3Pure recBytes = rb ∧
      recBytes.size < 4294967296 ∧ Ixon.deConstantExact recBytes = .ok c) ∧
    ∃ (out : SV) (cs_fam : List (Call F)),
      (⟨"KernelModeled::check_family", [rc, block, locator], mid⟩ : Call F) ∈ calls ∧
      ObsFn Obs.W "KernelModeled::check_family" [rc, block, locator] mid out after cs_fam ∧
      (∀ cl ∈ cs_fam, cl ∈ calls)

/-- An `OrdinaryFamCallAt` whose `KernelModeled::check_modeled_block` call occurs inside a
minimum-size `run_check_transitive` call for `B` at group `g`'s validation limit. -/
def OrdinaryFamCallAtMin (calls : List (Call F)) (bAddr : _root_.Address)
    (t : Ix.Kernel.RoleTable) (g : Nat) (B rb : _root_.Address) : Prop :=
  ∃ (rc block : SV) (h : Heap F) (locator : SV) (mid after : Heap F) (owner recAddr : ByteAddr)
    (cs_min : List (Call F)),
    cs_min.length = minWalkSize calls bAddr t (some (groupValLimit g)) B ∧
    WalkCallIn calls bAddr t (some (groupValLimit g)) B cs_min ∧
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ cs_min ∧
    RCLimRep t bAddr (some (groupValLimit g)) h rc ∧
    Observed "KernelModeled::family_locator" [block] h locator mid ∧
    AddressRef h owner block ∧ ixAddr owner = B ∧
    AddressRef mid recAddr locator ∧ ixAddr recAddr = rb ∧
    CheckedRecord calls block locator recAddr owner after ∧
    (∃ (recBytes : ByteArray) (c : Ixon.Constant),
      Hashed calls recBytes ∧ _root_.Address.blake3Pure recBytes = rb ∧
      recBytes.size < 4294967296 ∧ Ixon.deConstantExact recBytes = .ok c) ∧
    ∃ (out : SV) (cs_fam : List (Call F)),
      (⟨"KernelModeled::check_family", [rc, block, locator], mid⟩ : Call F) ∈ calls ∧
      ObsFn Obs.W "KernelModeled::check_family" [rc, block, locator] mid out after cs_fam ∧
      (∀ cl ∈ cs_fam, cl ∈ calls) ∧
      cs_fam.length < cs_min.length

theorem OrdinaryFamCallAtMin.toCall {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {g : Nat} {B rb : _root_.Address}
    (h : OrdinaryFamCallAtMin calls bAddr t g B rb) :
    OrdinaryFamCallAt calls bAddr t g B rb := by
  obtain ⟨rc, block, h₀, locator, mid, after, owner, recAddr, cs_min, _, hw, hmem,
    hrc, hloc, hown, hB, hrec, hrb, hchk, hbytes, out, cs_fam, hcfMem, ev_fam, hsub_fam, _⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, hsub⟩ := hw
  exact ⟨rc, block, h₀, locator, mid, after, owner, recAddr, hrc, hsub _ hmem,
    hloc, hown, hB, hrec, hrb, hchk, hbytes, out, cs_fam, hcfMem, ev_fam, hsub_fam⟩

open Classical in
/-- The ordinary-locator binding family map of group `g`: prefers an authenticated ordinary
recursor block `rb` selected inside `B`'s minimum-size `run_check_transitive` call
(`OrdinaryFamCallAtMin`), falling back to any `OrdinaryFamCallAt` otherwise. -/
noncomputable def ordinaryFamOf (calls : List (Call F)) (bAddr : _root_.Address)
    (t : Ix.Kernel.RoleTable) (g : Nat) (B : _root_.Address) : Option _root_.Address :=
  if hmin : 6 ≤ g ∧ g < 80 ∧ ∃ rb, OrdinaryFamCallAtMin calls bAddr t g B rb then
    some (Classical.choose hmin.2.2)
  else if h : 6 ≤ g ∧ g < 80 ∧ ∃ rb, OrdinaryFamCallAt calls bAddr t g B rb then
    some (Classical.choose h.2.2)
  else none

theorem ordinaryFamOf_spec {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {g : Nat} {B rb : _root_.Address}
    (h : ordinaryFamOf calls bAddr t g B = some rb) :
    6 ≤ g ∧ g < 80 ∧ OrdinaryFamCallAt calls bAddr t g B rb := by
  unfold ordinaryFamOf at h
  split at h
  · rename_i hc
    have e := Option.some.inj h
    subst e
    exact ⟨hc.1, hc.2.1, (Classical.choose_spec hc.2.2).toCall⟩
  · split at h
    · rename_i _ hc
      have e := Option.some.inj h
      subst e
      exact ⟨hc.1, hc.2.1, Classical.choose_spec hc.2.2⟩
    · cases h

theorem ordinaryFamOf_min_spec {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {g : Nat} {B rb : _root_.Address}
    (h : ordinaryFamOf calls bAddr t g B = some rb)
    (hmin : ∃ rb', OrdinaryFamCallAtMin calls bAddr t g B rb') :
    OrdinaryFamCallAtMin calls bAddr t g B rb := by
  obtain ⟨hg6, hg, _⟩ := ordinaryFamOf_spec h
  have hc : 6 ≤ g ∧ g < 80 ∧ ∃ rb', OrdinaryFamCallAtMin calls bAddr t g B rb' := ⟨hg6, hg, hmin⟩
  unfold ordinaryFamOf at h
  rw [dite_eq_left hc] at h
  have e := Option.some.inj h
  subst e
  exact Classical.choose_spec hc.2.2

theorem ordinaryFamOf_some_of_call {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {g : Nat} {B rb : _root_.Address}
    (hg6 : 6 ≤ g) (hg : g < 80) (hcall : OrdinaryFamCallAt calls bAddr t g B rb) :
    ∃ rb', ordinaryFamOf calls bAddr t g B = some rb' := by
  unfold ordinaryFamOf
  split
  · exact ⟨_, rfl⟩
  · have h : 6 ≤ g ∧ g < 80 ∧ ∃ rb, OrdinaryFamCallAt calls bAddr t g B rb := ⟨hg6, hg, rb, hcall⟩
    rw [dite_eq_left h]
    exact ⟨_, rfl⟩

/-- Closure of group `g`'s ordinary-locator modeled-block checks at `lim = some (groupValLimit g)`:
every modeled-block call authenticates its ordinary recursor record `recAddr` (`CheckedRecord` +
`recordOf E₀ (ixAddr recAddr) = some c`) and closes every `UsedRef` of `recAddr` as allowed at
`some (groupValLimit g)`, non-inert, `Covered ∨ NeedOk`, and either a `LocalMember` of `owner`,
`Covered` by the role table, or walked in the closed list `recs`. -/
structure OrdinaryGroupClosure (calls : List (Call F)) (bAddr : _root_.Address)
    (t : Ix.Kernel.RoleTable) (E₀ : Ixon.Env) (g : Nat)
    (recs : List (TopRec calls bAddr t (some (groupValLimit g)))) : Prop where
  closed : TopRecsClosed recs
  stored : ∀ r ∈ recs, recordOf E₀ r.addr = some r.c
  modeled : ∀ rc block h, RCLimRep t bAddr (some (groupValLimit g)) h rc →
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls →
    ∃ locator mid after recAddr owner c,
      Observed "KernelModeled::family_locator" [block] h locator mid ∧
      AddressRef mid recAddr locator ∧ AddressRef h owner block ∧
      CheckedRecord calls block locator recAddr owner after ∧
      recordOf E₀ (ixAddr recAddr) = some c ∧
      ∀ x, Typing.UsedRef E₀ (ixAddr recAddr) x →
        RefAllowedIn calls t bAddr (some (groupValLimit g)) x ∧
        ¬ InertAt t x ∧
        (Typing.Covered t x ∨ Typing.NeedOk E₀ x) ∧
        ∃ child, recordOf E₀ x = some child ∧
          (LocalMemberGetCI calls child (ixAddr owner) x ∨
            CoveredAt t (some (groupValLimit g)) x ∨ x ∈ recs.map (·.addr))

/-- From `LimitedFamilies`, every group `g` (`6 ≤ g < 80`) of a collision-free binding run
has an `OrdinaryGroupClosure` at `lim = some (groupValLimit g)`. -/
theorem ordinaryGroupClosure_of_limited {calls : List (Call F)} {d : Digest}
    {bAddr : _root_.Address} {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} {g : Nat}
    (families : LimitedFamilies calls d)
    (store : WalkedClaim calls t E₀ [])
    (hS : LoadedReads.RunStore calls E₀)
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hval : ∀ k, k < 80 → ∀ r ∈ groupRoles k, ValidateRoleIn calls bAddr t k r) :
    ∃ recs, OrdinaryGroupClosure calls bAddr t E₀ g recs := by
  have no : ¬ HashConflict calls := by
    rintro ⟨x, y, hx, hy, ne, eq⟩
    exact ne (hS.hashed_inj hx hy eq)
  obtain ⟨rs, rsClosed, rsStored, refs⟩ :=
    families.2 no t E₀ [] store bAddr (some (groupValLimit g))
  refine ⟨rs, rsClosed, rsStored, ?_⟩
  intro rc block h role present
  obtain ⟨loc, mid, last, recAddr, owner, c, hint, ptr, baseRef, checked, recAt,
    guardTrace, children⟩ := refs rc block h role present
  refine ⟨loc, mid, last, recAddr, owner, c, hint, ptr, baseRef, checked, recAt, ?_⟩
  rintro x ⟨c', i, found, used, lookup⟩
  cases Option.some.inj (found.symm.trans recAt)
  rw [← IxVM.Refinement.Assembly.usedRefIdxs_eq] at used
  obtain ⟨allowed, child, stored, path⟩ := children i used x lookup
  obtain ⟨_, _, _, _, _, toGuard, small, list, sorted, _, guardRun, guardCalls⟩ := guardTrace
  have safe := assert_inner_refs_needOk hS hH small (role.mono toGuard) list sorted guardRun guardCalls
  obtain ⟨hi, hx⟩ := Array.getElem?_eq_some_iff.mp lookup
  have facts := safe i (by simpa using hi) used
  rw [Array.getElem_toList, hx] at facts
  have notInert := ordinaryRef_not_inert hS hH hval allowed stored path
  refine ⟨allowed, notInert, facts.2, child, stored, path⟩

/-- Specialization of `ordinaryGroupClosure_of_limited` to `Claim.runEnv ⟨a, tb⟩ (t := t) calls`
for any admitted binding table `admitBinding = .ok t` and collision-free run. -/
theorem ordinaryGroupClosure_of_binding {calls : List (Call F)} {d : Digest}
    {a : _root_.Address} {tb : ByteArray} {t : Ix.Kernel.RoleTable} {g : Nat}
    {V : View} {extra : List ByteArray}
    (families : LimitedFamilies calls d)
    (hno : ¬ V.HashedCollision extra calls)
    (hadm : Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨a, tb⟩ = .ok t)
    (hval : ∀ k, k < 80 → ∀ r ∈ groupRoles k, ValidateRoleIn calls a t k r) :
    ∃ recs, OrdinaryGroupClosure calls a t (runEnv ⟨a, tb⟩ (t := t) calls) g recs := by
  have hnoColl : ∀ b₁ b₂ : ByteArray, Hashed calls b₁ → Hashed calls b₂ →
      _root_.Address.blake3Pure b₁ = _root_.Address.blake3Pure b₂ → b₁ = b₂ := by
    rcases noColl_or_hashedCollision V extra calls with h | h
    · exact absurd h hno
    · exact h
  have store : WalkedClaim calls t (runEnv ⟨a, tb⟩ (t := t) calls) [] :=
    walkedClaim_envOfRecs (seeds := []) hnoColl [] hadm (by simp) (by intro r hr; cases hr)
  have loaded : LoadedBy calls (runEnv ⟨a, tb⟩ (t := t) calls) :=
    envOfRecs_loadedBy (t := t) ⟨a, tb⟩ calls []
  have hS := LoadedReads.RunStore.of_walkedClaim loaded store
  have hH := LoadedReads.hashedRecordsStored_of_walkedClaim store
  exact ordinaryGroupClosure_of_limited families store hS hH hval

/-! ## Ordinary-locator binding record gate -/

/-- An ordinary-locator selected block `B` and its recursor record `rb` satisfy
the complete wire gate (`WireGateAt`, `StoredGate`, and `Declared.BlockAt`) in `E`. -/
def OrdinaryGateAt (calls : List (Call F)) (t : Ix.Kernel.RoleTable) (E : Ixon.Env)
    (B rb : _root_.Address) : Prop :=
  ∃ (rc block : SV) (h : Heap F) (locator : SV) (mid : Heap F) (owner recAddr : ByteAddr),
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls ∧
    Observed "KernelModeled::family_locator" [block] h locator mid ∧
    AddressRef h owner block ∧ ixAddr owner = B ∧
    AddressRef mid recAddr locator ∧ ixAddr recAddr = rb ∧
    WireGateAt calls block h owner recAddr locator mid ∧
    StoredGate calls t E owner recAddr block ∧
    Declared.BlockAt calls t E owner recAddr block

/-- Ordinary-locator replacement for `Endpoint.BindingRecordGate`:
for any admitted, group-validated binding table without a genuine hash collision,
every group `6 ≤ g < 80` has an `OrdinaryGroupClosure` at `some (groupValLimit g)`
and every block selected by `ordinaryFamOf` satisfies `OrdinaryGateAt` (`WireGateAt`,
`StoredGate`, and `Declared.BlockAt`). -/
def OrdinaryBindingRecordGate (calls : List (Call F)) (_ : Digest) : Prop :=
  ∀ (a : _root_.Address) (tb : ByteArray) (t : Ix.Kernel.RoleTable),
    Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨a, tb⟩ = .ok t →
    (∀ k, k < 80 → ∀ r ∈ groupRoles k, ValidateRoleIn calls a t k r) →
    ∀ (V : View) (extra : List ByteArray), SelfHashed V →
    GenuineCollision V extra calls ∨
    let E := runEnv ⟨a, tb⟩ (t := t) calls
    LoadedBy calls E ∧
    ∀ g, 6 ≤ g → g < 80 →
      (∃ recs, OrdinaryGroupClosure calls a t E g recs) ∧
      ∀ B rb, ordinaryFamOf calls a t g B = some rb → OrdinaryGateAt calls t E B rb

theorem ordinaryRecordGate_source : SourceSoundBounded OrdinaryBindingRecordGate := by
  intro d value heap calls run bound a tb t admitted validations V extra self
  have families := limitedFamilies_source d value heap calls run bound
  have checkedBlocks := checkedBlocks_source d value heap calls run bound
  rcases noColl_or_hashedCollision V extra calls with col | consistent
  · exact .inl (hashedCollision_genuine self col)
  by_cases col : V.HashedCollision extra calls
  · exact .inl (hashedCollision_genuine self col)
  let E := runEnv ⟨a, tb⟩ (t := t) calls
  have walk : WalkedClaim calls t E [] :=
    walkedClaim_envOfRecs (seeds := []) consistent [] admitted (by simp)
      (by intro r hr; cases hr)
  have loaded : LoadedBy calls E := envOfRecs_loadedBy (t := t) ⟨a, tb⟩ calls []
  have store := LoadedReads.RunStore.of_walkedClaim loaded walk
  have hashedStored := LoadedReads.hashedRecordsStored_of_walkedClaim walk
  have unique : ¬ HashConflict calls := by
    rintro ⟨x, y, hx, hy, ne, eq⟩
    exact ne (store.hashed_inj hx hy eq)
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp admitted).wellFormed
  have origChecks := checkedBlocks.2.resolve_left unique
  refine .inr ⟨loaded, ?_⟩
  intro g _ _
  refine ⟨ordinaryGroupClosure_of_limited families walk store hashedStored validations, ?_⟩
  intro B rb chosen
  obtain ⟨_, _, rc, block, h, locator, mid, after, owner, recAddr, _, member, hint, base, hB,
    ref, hrb, rec, ⟨recBytes, familyRec, recHashed, recKey, recSmall, recExact⟩, _⟩ :=
    ordinaryFamOf_spec chosen
  obtain ⟨out, stop, cs, obsRun, sub⟩ := run.call_observed member
  change ObsFn Obs.W "KernelModeled::check_modeled_block" [rc, block] h out stop cs at obsRun
  obtain ⟨ownerRec, atBlock⟩ := ownerStored_binding hashedStored base sub obsRun
  have original := origChecks rc block h owner base member
  have selected := CheckedRecord.selection bound unique hint ref base
    (original.primary bound unique) rec
  have gate := selected.wireGateAt unique original
  have atRec : recordOf E (ixAddr recAddr) = some familyRec := by
    rw [hrb]
    exact (fromHash walk recHashed recKey recSmall (deConstant_of_exact recExact) recExact).1
  have storedGate := gate.stored ht store atBlock atRec
  have blockAt := Declared.blockAt ht store storedGate rec
  exact ⟨rc, block, h, locator, mid, owner, recAddr, member, hint, base, hB, ref, hrb,
    gate, storedGate, blockAt⟩

theorem ordinaryRecordGate_circuit : CircuitSound OrdinaryBindingRecordGate :=
  circuitSound_of_bounded circuitToSource ordinaryRecordGate_source

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.ordinaryFamOf_spec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryFamOf_some_of_call [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryGroupClosure_of_limited [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryGroupClosure_of_binding [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryRecordGate_source [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryRecordGate_circuit [propext, Classical.choice, Quot.sound]
