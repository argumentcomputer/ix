import IxVM_A_Refinement.Ordinary.Refs

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 100000

def LocalMember (c : Ixon.Constant) (block : _root_.Address) : Prop :=
  (∃ p, c.info = .iPrj p ∧ p.block = block) ∨ (∃ p, c.info = .cPrj p ∧ p.block = block)

private theorem localMember {h h' : Heap F} {c : Ixon.Constant} {x_c r : SourceValue F}
    {cs : List (Call F)}
    (hrep : Claim.RepConstant h c x_c) (shape : LocalKind x_c)
    (ev : ObsFn Obs.W "KernelModeled::projection_block" [x_c] h r h' cs) :
    h' = h ∧ ∃ b : Bytes.Address, AddressRef h b r ∧ LocalMember c (Core.ixAddr b) := by
  obtain ⟨infoVal, _, _, _, _, rfl, hinfo, -, -, -, -⟩ := hrep
  match Obs.«KernelModeled::projection_block».obs ev with
  | .IPrj (hv15 := hv) (he95 := hr) (he96 := hh) .. =>
    injection hv with _ _ hargs
    simp only [List.cons.injEq] at hargs
    rw [hargs.1] at hinfo
    cases hc : c.info with
    | iPrj p =>
      rw [hc] at hinfo
      obtain ⟨pv, hpv, blkPtr, hmk, b, hb_rep, hb_eq⟩ := hinfo
      injection hpv with _ _ hpa; simp only [List.cons.injEq, and_true] at hpa
      rw [← hpa] at hmk; injection hmk with _ _ hpa2; simp only [List.cons.injEq, and_true] at hpa2
      rw [← hpa2.2] at hb_rep; subst hr
      exact ⟨hh, b, hb_rep, .inl ⟨p, hc, by rw [hb_eq]⟩⟩
    | defn _ | recr _ | axio _ | quot _ | cPrj _ | rPrj _ | dPrj _ | muts _ =>
      rw [hc] at hinfo; obtain ⟨_, hbad, -⟩ := hinfo; simp at hbad
  | .CPrj (hv15 := hv) (he145 := hr) (he146 := hh) .. =>
    injection hv with _ _ hargs
    simp only [List.cons.injEq] at hargs
    rw [hargs.1] at hinfo
    cases hc : c.info with
    | cPrj p =>
      rw [hc] at hinfo
      obtain ⟨pv, hpv, blkPtr, hmk, b, hb_rep, hb_eq⟩ := hinfo
      injection hpv with _ _ hpa; simp only [List.cons.injEq, and_true] at hpa
      rw [← hpa] at hmk; injection hmk with _ _ hpa2; simp only [List.cons.injEq, and_true] at hpa2
      rw [← hpa2.2.2] at hb_rep; subst hr
      exact ⟨hh, b, hb_rep, .inr ⟨p, hc, by rw [hb_eq]⟩⟩
    | defn _ | recr _ | axio _ | quot _ | iPrj _ | rPrj _ | dPrj _ | muts _ =>
      rw [hc] at hinfo; obtain ⟨_, hbad, -⟩ := hinfo; simp at hbad
  | .RPrj (hv15 := hv) .. | .DPrj (hv15 := hv) .. =>
    rw [hv] at shape
    obtain ⟨_, _, _, _, _, eq | eq⟩ := shape <;> simp at eq

def Handled (calls : List (Call F)) (rc block a : SV) (h : Heap F)
    (origin target : _root_.Address) (c : Ixon.Constant) : Prop :=
  (LocalMember c origin ∧ ∃ m ptr after, Heap.Extends h m ∧
    Observed "Ingress::get_ci" [a] m ptr after) ∨
  (∃ m v n, Heap.Extends h m ∧ Observed "KernelRoles::walk_covered" [rc, a] m v n ∧ v ≠ .field 0) ∨
  ∃ m n next q r last, Heap.Extends h m ∧
    Observed "KernelRoles::walk_covered" [rc, a] m (.field 0) n ∧
    Observed "KernelRoles::walk_ctx" [rc, a] n next q ∧
    Inside calls "KernelClaim::run_check_transitive" [next, a] q r last ∧
    BaseSeams.addr q a target ∧ BaseSeams.addr q block origin

def CheckedRef (calls : List (Call F)) (rc block : SV) (start : Heap F)
    (origin target : _root_.Address) : Prop :=
  ∃ h ptr v m raw c,
    Heap.Extends start h ∧ BaseSeams.addr h ptr target ∧
    Inside calls "KernelRoles::assert_ref_allowed" [rc, ptr] h v m ∧
    Hashed calls raw ∧ _root_.Address.blake3Pure raw = target ∧
    raw.size < 4294967296 ∧ Ixon.deConstant raw = .ok c ∧
    Ixon.deConstantExact raw = .ok c ∧ Handled calls rc block ptr m origin target c

theorem Visited.checked {calls : List (Call F)} {rc block : SV} {start : Heap F}
    {origin target : _root_.Address}
    (base : BaseSeams.addr start block origin) (visit : Visited calls rc block start target) :
    CheckedRef calls rc block start origin target := by
  obtain ⟨h, ptr, ext, ha, v, m, recVal, n, allowed, ⟨_, load, sub⟩, action⟩ := visit
  obtain ⟨_, permit, inRun⟩ := allowed
  have addr := BaseSeams.addr_mono permit.heap_extends ha
  have parent := BaseSeams.addr_mono (ext.trans permit.heap_extends) base
  obtain ⟨step, raw, c, small, hashed, hash, loaded, decoded, rep, _⟩ := Claim.load_verified_constant_de addr load
  refine ⟨h, ptr, v, m, raw, c, ext, ha, ⟨_, permit, inRun⟩, Core.hashed_mono sub hashed, hash, small, loaded, decoded, ?_⟩
  cases action with
  | current shape projection same loaded =>
    obtain ⟨_, proj⟩ := projection
    obtain ⟨_, eq⟩ := same
    obtain ⟨rfl, b, held, member⟩ := localMember rep shape proj
    obtain ⟨a, actual, rfl⟩ := BaseSeams.addr_mono step parent
    have comparison := (Lib.address_eq_spec eq held actual).1
    have equal : b = a := by
      by_cases test : b = a
      · exact test
      · rw [ite_eq_right test] at comparison
        exact (one_ne_zero (Value.field.inj comparison)).elim
    subst b
    exact .inl ⟨member, _, _, _, step.trans eq.heap_extends, loaded⟩
  | earlier next covered yes => exact .inr (.inl ⟨_, _, _, step.trans next, covered, yes⟩)
  | checked next uncovered ctx recurse =>
    obtain ⟨_, cov⟩ := uncovered
    obtain ⟨_, walk⟩ := ctx
    have through := (step.trans next).trans (cov.heap_extends.trans walk.heap_extends)
    exact .inr (.inr ⟨_, _, _, _, _, _, step.trans next, ⟨_, cov⟩, ⟨_, walk⟩, recurse,
      BaseSeams.addr_mono through addr, BaseSeams.addr_mono through parent⟩)

end IxVM_A.Ordinary

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core

set_option autoImplicit false

def Reached (calls : List (Call F)) (t : Ix.Kernel.RoleTable) (binding target : _root_.Address) : Prop :=
  ∃ recs : List (Claim.WalkedRec calls binding t),
    target ∈ recs.map (·.addr) ∧ Claim.RecsClosed recs

/-- A full role context has no assumption frontier. Thus each reference
is either a member of this block or covered by a complete recursive walk. -/
theorem CheckedRef.full {calls : List (Call F)} {rc block : SV} {start : Heap F}
    {origin target binding : _root_.Address} {t : Ix.Kernel.RoleTable} {lim : Nat}
    (full : Claim.RCFullRep t binding lim start rc)
    (edge : CheckedRef calls rc block start origin target) :
    ∃ raw c, Hashed calls raw ∧ _root_.Address.blake3Pure raw = target ∧
      Ixon.deConstantExact raw = .ok c ∧ (LocalMember c origin ∨ Reached calls t binding target) := by
  obtain ⟨_, _, _, _, raw, c, ext, _, ⟨_, permit, _⟩, hash, id, _, _, read, action⟩ := edge
  refine ⟨_, _, hash, id, read, ?_⟩
  have hrc := full.mono (ext.trans permit.heap_extends)
  rcases action with ⟨here, _⟩ | ⟨_, _, _, lift, ⟨_, cov⟩, ne⟩ |
    ⟨_, _, _, _, _, _, lift, ⟨_, cov⟩, ⟨_, ctx⟩, ⟨_, recursed, sub⟩, addr, _⟩
  · exact .inl here
  · exact (ne (Claim.walk_covered_spec (hrc.mono lift) cov).1).elim
  · obtain ⟨_, _, next⟩ := Claim.walk_ctx_spec (hrc.mono (lift.trans cov.heap_extends)) ctx
    obtain ⟨_, walked, member, closed, _⟩ := Claim.run_check_transitive_spec next addr recursed
    refine .inr ⟨walked.map (Claim.WalkedRec.mono sub), ?_, closed.mono sub⟩
    rwa [Claim.map_addr_walkedRec_mono]

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.Visited.checked [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.CheckedRef.full [propext, Classical.choice, Quot.sound]

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- A local member projection (`IPrj` or `CPrj`) of `origin` at `target` whose
`Ingress::get_ci` call occurred inside `calls`. -/
def LocalMemberGetCI (calls : List (Call F)) (c : Ixon.Constant)
    (origin target : _root_.Address) : Prop :=
  LocalMember c origin ∧
  ∃ (ax : ByteAddr) (ptr r : SV) (h h' : Heap F) (cs : List (Call F)),
    AddressRef h ax ptr ∧ ixAddr ax = target ∧
    (∀ cl ∈ cs, cl ∈ calls) ∧
    ObsFn Obs.W "Ingress::get_ci" [ptr] h r h' cs

inductive RefActionIn (calls : List (Call F)) (rc block a record : SV) (h : Heap F) : Prop where
  | current {owner m n ptr last} (kind : LocalKind record)
      (projection : Observed "KernelModeled::projection_block" [record] h owner m)
      (same : Observed "Bytes::address_eq" [owner, block] m (.field 1) n)
      (loaded : Inside calls "Ingress::get_ci" [a] n ptr last) :
      RefActionIn calls rc block a record h
  | earlier {m value n}
      (ext : Heap.Extends h m)
      (covered : Observed "KernelRoles::walk_covered" [rc, a] m value n)
      (yes : value ≠ .field 0) : RefActionIn calls rc block a record h
  | checked {m n next q r last}
      (ext : Heap.Extends h m)
      (uncovered : Observed "KernelRoles::walk_covered" [rc, a] m (.field 0) n)
      (ctx : Observed "KernelRoles::walk_ctx" [rc, a] n next q)
      (recurse : Inside calls "KernelClaim::run_check_transitive" [next, a] q r last) :
      RefActionIn calls rc block a record h

def ChildIn (calls : List (Call F)) (rc block a : SV) (h : Heap F) : Prop :=
  ∃ v m record n,
    Inside calls "KernelRoles::assert_ref_allowed" [rc, a] h v m ∧
    Inside calls "Ingress::load_verified_constant" [a] m record n ∧
    RefActionIn calls rc block a record n

def VisitedIn (calls : List (Call F)) (rc block : SV) (start : Heap F) (a : _root_.Address) : Prop :=
  ∃ (h : Heap F) (ptr : SV), Heap.Extends start h ∧ BaseSeams.addr h ptr a ∧
    ChildIn calls rc block ptr h

private theorem segmentIn {calls cs : List (Call F)}
    {hit pending a rest rc block refs used i r : SV} {h m : Heap F}
    (sub : ∀ cl ∈ cs, cl ∈ calls)
    (ev : Obs.«KernelModeled::check_family_refs_from».Seg_fokxpuhl
      hit pending a rest rc block refs used i h r m cs) :
    Heap.Extends h m ∧ (hit = .field 1 → ChildIn calls rc block a h) := by
  match ev with
  | .n1_IPrj_n1 (ev_icqlvczq := allowed) (ev_mkofklti := load) (ev_jekfurcv := proj)
      (ev_evdntviv := eq) (ev_pdwwvmqu := get) (he_tdidpmgr := endHeap)
      (hc_vbttvlrf := parts) .. =>
    rw [endHeap]
    have ext := allowed.heap_extends.trans <| load.heap_extends.trans <|
      proj.heap_extends.trans <| eq.heap_extends.trans <| get.heap_extends
    refine ⟨ext, fun _ => ⟨_, _, _, _, ⟨_, allowed, ?_⟩, ⟨_, load, ?_⟩, ?_⟩⟩
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact .current ⟨_, _, _, _, _, .inl rfl⟩ ⟨_, proj⟩ ⟨_, eq⟩
        ⟨_, get, fun cl mem => sub cl (by rw [parts]; simp [mem])⟩
  | .n1_IPrj_other_n0 (ev_icqlvczq := allowed) (ev_mkofklti := load) (ev_jekfurcv := proj)
      (ev_evdntviv := eq) (ev_asuqxcfl := cov) (ev_niyocvrr := ctx)
      (ev_rvyzaitg := recursed) (hc_lzfhsbsa := parts) .. =>
    have ext := allowed.heap_extends.trans <| load.heap_extends.trans <|
      proj.heap_extends.trans <| eq.heap_extends.trans <| cov.heap_extends.trans <|
      ctx.heap_extends.trans <| recursed.heap_extends
    refine ⟨ext, fun _ => ⟨_, _, _, _, ⟨_, allowed, ?_⟩, ⟨_, load, ?_⟩, ?_⟩⟩
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact .checked (proj.heap_extends.trans eq.heap_extends) ⟨_, cov⟩ ⟨_, ctx⟩
        ⟨_, recursed, fun cl mem => sub cl (by rw [parts]; simp [mem])⟩
  | .n1_IPrj_other_other (ev_icqlvczq := allowed) (ev_mkofklti := load) (ev_jekfurcv := proj)
      (ev_evdntviv := eq) (ev_asuqxcfl := cov) (hne_isbppksl := nonzero)
      (he_wgnnyyvb := endHeap) (hc_tlpjpvdk := parts) .. =>
    rw [endHeap]
    have ext := allowed.heap_extends.trans <| load.heap_extends.trans <|
      proj.heap_extends.trans <| eq.heap_extends.trans <| cov.heap_extends
    refine ⟨ext, fun _ => ⟨_, _, _, _, ⟨_, allowed, ?_⟩, ⟨_, load, ?_⟩, ?_⟩⟩
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact .earlier (proj.heap_extends.trans eq.heap_extends) ⟨_, cov⟩ nonzero
  | .n1_CPrj_n1 (ev_icqlvczq := allowed) (ev_mkofklti := load) (ev_ogqbglyq := proj)
      (ev_mlkabjcr := eq) (ev_wrapoprg := get) (he_hysqhcqs := endHeap)
      (hc_tolrqqxc := parts) .. =>
    rw [endHeap]
    have ext := allowed.heap_extends.trans <| load.heap_extends.trans <|
      proj.heap_extends.trans <| eq.heap_extends.trans <| get.heap_extends
    refine ⟨ext, fun _ => ⟨_, _, _, _, ⟨_, allowed, ?_⟩, ⟨_, load, ?_⟩, ?_⟩⟩
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact .current ⟨_, _, _, _, _, .inr rfl⟩ ⟨_, proj⟩ ⟨_, eq⟩
        ⟨_, get, fun cl mem => sub cl (by rw [parts]; simp [mem])⟩
  | .n1_CPrj_other_n0 (ev_icqlvczq := allowed) (ev_mkofklti := load) (ev_ogqbglyq := proj)
      (ev_mlkabjcr := eq) (ev_hrnqzlnx := cov) (ev_qhivnsqn := ctx)
      (ev_bayujvru := recursed) (hc_mdogjxmx := parts) .. =>
    have ext := allowed.heap_extends.trans <| load.heap_extends.trans <|
      proj.heap_extends.trans <| eq.heap_extends.trans <| cov.heap_extends.trans <|
      ctx.heap_extends.trans <| recursed.heap_extends
    refine ⟨ext, fun _ => ⟨_, _, _, _, ⟨_, allowed, ?_⟩, ⟨_, load, ?_⟩, ?_⟩⟩
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact .checked (proj.heap_extends.trans eq.heap_extends) ⟨_, cov⟩ ⟨_, ctx⟩
        ⟨_, recursed, fun cl mem => sub cl (by rw [parts]; simp [mem])⟩
  | .n1_CPrj_other_other (ev_icqlvczq := allowed) (ev_mkofklti := load) (ev_ogqbglyq := proj)
      (ev_mlkabjcr := eq) (ev_hrnqzlnx := cov) (hne_ifuijhli := nonzero)
      (he_qqsilipx := endHeap) (hc_xfveckxt := parts) .. =>
    rw [endHeap]
    have ext := allowed.heap_extends.trans <| load.heap_extends.trans <|
      proj.heap_extends.trans <| eq.heap_extends.trans <| cov.heap_extends
    refine ⟨ext, fun _ => ⟨_, _, _, _, ⟨_, allowed, ?_⟩, ⟨_, load, ?_⟩, ?_⟩⟩
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact .earlier (proj.heap_extends.trans eq.heap_extends) ⟨_, cov⟩ nonzero
  | .n1_other_other_n0 (ev_icqlvczq := allowed) (ev_mkofklti := load) (ev_vpcrwfvg := cov)
      (ev_lgopuymf := ctx) (ev_eefiocap := recursed) (hc_ukzoqrpk := parts) .. =>
    have ext := allowed.heap_extends.trans <| load.heap_extends.trans <|
      cov.heap_extends.trans <| ctx.heap_extends.trans <| recursed.heap_extends
    refine ⟨ext, fun _ => ⟨_, _, _, _, ⟨_, allowed, ?_⟩, ⟨_, load, ?_⟩, ?_⟩⟩
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact .checked (Heap.Extends.refl _) ⟨_, cov⟩ ⟨_, ctx⟩
        ⟨_, recursed, fun cl mem => sub cl (by rw [parts]; simp [mem])⟩
  | .n1_other_other_other (ev_icqlvczq := allowed) (ev_mkofklti := load) (ev_vpcrwfvg := cov)
      (hne_icgudccs := nonzero) (he_rykqoiox := endHeap) (hc_saacnrrk := parts) .. =>
    rw [endHeap]
    have ext := allowed.heap_extends.trans <| load.heap_extends.trans <| cov.heap_extends
    refine ⟨ext, fun _ => ⟨_, _, _, _, ⟨_, allowed, ?_⟩, ⟨_, load, ?_⟩, ?_⟩⟩
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact .earlier (Heap.Extends.refl _) ⟨_, cov⟩ nonzero
  | .other (hne_yeueqpng := miss) (he_eemargwo := endHeap) .. =>
    rw [endHeap]
    exact ⟨Heap.Extends.refl _, fun h => (miss h).elim⟩

theorem usedRefsIn {calls : List (Call F)} {rc block : SV} (refs : List _root_.Address) :
    ∀ (i : Nat) {idxs : List Nat} {rp used r : SV} {h m : Heap F} {cs : List (Call F)},
      i + refs.length < 8589934592 →
      RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem h refs rp →
      Claim.RepSortedIdxFrom h idxs i used →
      ObsFn Obs.W "KernelModeled::check_family_refs_from" [rc, block, rp, used, .field (i : F)] h r m cs →
      (∀ cl ∈ cs, cl ∈ calls) →
      ∀ j, (hj : j < refs.length) → i + j ∈ idxs → VisitedIn calls rc block h refs[j] := by
  induction refs with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj; cases hj
  | cons a rest ih =>
    intro i idxs rp used r h m cs size hrefs hused ev sub
    match Obs.«KernelModeled::check_family_refs_from».obs ev with
    | .Nil (ld_bolbylmd := nil) .. => cases Lib.rep_nil_of_load hrefs nil
    | .Cons (ld_bolbylmd := cons) (ev_wwwxraaz := pop)
        (sg_opqpxwys := seg) (op_sfthdhtg := inc) (ev_auidqgnf := later) (hc_gtnunfxa := parts) .. =>
      obtain ⟨_, _, he, ha, tail⟩ := Lib.rep_cons_of_load hrefs cons
      injection he with first last
      subst first last
      obtain ⟨rfl, hit, pending⟩ := Claim.sorted_pop_spec idxs (by simp at size; omega) hused pop
      obtain ⟨ext, checked⟩ := segmentIn (calls := calls)
        (fun cl mem => sub cl (by rw [parts]; simp [mem])) seg
      intro j hj usedJ
      cases j with
      | zero => exact ⟨_, _, Heap.Extends.refl _, ha, checked (hit.mpr usedJ)⟩
      | succ j =>
        simp only [evalBinOp, Except.ok.injEq] at inc
        subst inc
        have plus : (i : F) + 1 = ((i + 1 : Nat) : F) := by push_cast; rfl
        rw [plus] at later
        have mem : i + 1 + j ∈ idxs := by rw [show i + 1 + j = i + (j + 1) by omega]; exact usedJ
        obtain ⟨_, _, lifted, rep, path⟩ := ih (i + 1) (by simp at size; omega)
          (repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ ext tail) (pending.mono ext) later
          (fun cl mem => sub cl (by rw [parts]; simp [mem])) j (by simpa using hj) mem
        exact ⟨_, _, ext.trans lifted, rep, path⟩

def HandledIn (calls : List (Call F)) (rc block a : SV) (h : Heap F)
    (origin target : _root_.Address) (c : Ixon.Constant) : Prop :=
  LocalMemberGetCI calls c origin target ∨
  (∃ m v n, Heap.Extends h m ∧ Observed "KernelRoles::walk_covered" [rc, a] m v n ∧ v ≠ .field 0) ∨
  ∃ m n next q r last, Heap.Extends h m ∧
    Observed "KernelRoles::walk_covered" [rc, a] m (.field 0) n ∧
    Observed "KernelRoles::walk_ctx" [rc, a] n next q ∧
    Inside calls "KernelClaim::run_check_transitive" [next, a] q r last ∧
    BaseSeams.addr q a target ∧ BaseSeams.addr q block origin

def CheckedRefIn (calls : List (Call F)) (rc block : SV) (start : Heap F)
    (origin target : _root_.Address) : Prop :=
  ∃ h ptr v m raw c,
    Heap.Extends start h ∧ BaseSeams.addr h ptr target ∧
    Inside calls "KernelRoles::assert_ref_allowed" [rc, ptr] h v m ∧
    Hashed calls raw ∧ _root_.Address.blake3Pure raw = target ∧
    raw.size < 4294967296 ∧ Ixon.deConstant raw = .ok c ∧
    Ixon.deConstantExact raw = .ok c ∧ HandledIn calls rc block ptr m origin target c

theorem VisitedIn.checked {calls : List (Call F)} {rc block : SV} {start : Heap F}
    {origin target : _root_.Address}
    (base : BaseSeams.addr start block origin) (visit : VisitedIn calls rc block start target) :
    CheckedRefIn calls rc block start origin target := by
  obtain ⟨h, ptr, ext, ha, v, m, recVal, n, allowed, ⟨_, load, sub⟩, action⟩ := visit
  obtain ⟨_, permit, inRun⟩ := allowed
  have addr := BaseSeams.addr_mono permit.heap_extends ha
  have parent := BaseSeams.addr_mono (ext.trans permit.heap_extends) base
  obtain ⟨step, raw, c, small, hashed, hash, loaded, decoded, rep, _⟩ :=
    Claim.load_verified_constant_de addr load
  refine ⟨h, ptr, v, m, raw, c, ext, ha, ⟨_, permit, inRun⟩, Core.hashed_mono sub hashed,
    hash, small, loaded, decoded, ?_⟩
  cases action with
  | current shape projection same loadedCi =>
    obtain ⟨_, proj⟩ := projection
    obtain ⟨_, eq⟩ := same
    obtain ⟨csCi, evCi, subCi⟩ := loadedCi
    obtain ⟨rfl, b, held, member⟩ := localMember rep shape proj
    obtain ⟨a, actual, rfl⟩ := BaseSeams.addr_mono step parent
    have comparison := (Lib.address_eq_spec eq held actual).1
    have equal : b = a := by
      by_cases test : b = a
      · exact test
      · rw [ite_eq_right test] at comparison
        exact (one_ne_zero (Value.field.inj comparison)).elim
    subst b
    obtain ⟨ax, hax, htarget⟩ := BaseSeams.addr_mono (step.trans eq.heap_extends) addr
    exact .inl ⟨member, ax, ptr, _, _, _, csCi, hax, htarget, subCi, evCi⟩
  | earlier next covered yes => exact .inr (.inl ⟨_, _, _, step.trans next, covered, yes⟩)
  | checked next uncovered ctx recurse =>
    obtain ⟨_, cov⟩ := uncovered
    obtain ⟨_, walk⟩ := ctx
    have through := (step.trans next).trans (cov.heap_extends.trans walk.heap_extends)
    exact .inr (.inr ⟨_, _, _, _, _, _, step.trans next, ⟨_, cov⟩, ⟨_, walk⟩, recurse,
      BaseSeams.addr_mono through addr, BaseSeams.addr_mono through parent⟩)

/-- Extracts `CheckedRefIn` (preserving `Ingress::get_ci` inside `calls` on the local-member arm)
for every used reference of the recursor block checked by `KernelModeled::check_family_refs`. -/
theorem check_family_refs_checkedIn {calls cs : List (Call F)} {rc block locator out : SV}
    {h m : Heap F} {origin address : _root_.Address}
    (base : BaseSeams.addr h block origin) (loc : BaseSeams.addr h locator address)
    (sub : ∀ cl ∈ cs, cl ∈ calls)
    (ev : ObsFn Obs.W "KernelModeled::check_family_refs" [rc, block, locator] h out m cs) :
    ∃ raw c, Hashed calls raw ∧ _root_.Address.blake3Pure raw = address ∧
      raw.size < 4294967296 ∧ Ixon.deConstant raw = .ok c ∧
      Ixon.deConstantExact raw = .ok c ∧
      ∀ i ∈ BaseSeams.usedRefIdxs c, ∀ child, c.refs[i]? = some child →
        CheckedRefIn calls rc block h origin child := by
  match Obs.«KernelModeled::check_family_refs».obs ev with
  | .run (m_ykagbojo := hm) (x_refs := rp) (ev_crkizsgj := read) (ev_hrjqjhbj := idxs)
      (ev_cibsergi := safe) (ev_gpjwpkhv := walk) (hc_sgljalbe := parts) .. =>
    obtain ⟨ext, bytes, c, small, hashed, digest, unpacked, exactBytes, rep, _⟩ :=
      Claim.load_verified_constant_de loc read
    obtain ⟨next, sorted⟩ := Claim.const_idxs_of_spec rep idxs
    have order := next.trans safe.heap_extends
    have refs : RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem hm
        c.refs.toList rp := by
      obtain ⟨_, _, _, _, _, eq, _, _, hrefs, _, _⟩ := rep
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at eq
      rcases eq with ⟨_, _, e, _, _⟩
      rw [← e] at hrefs
      exact repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ next hrefs
    have span := Ixon.Verify.ConstantBounds.deConstantExact_resource_bound bytes c exactBytes
    have bound : 0 + c.refs.toList.length < 8589934592 := by
      have : c.refs.size ≤ c.resourceSize := by dsimp [Ixon.Constant.resourceSize]; omega
      rw [Array.length_toList]; omega
    refine ⟨bytes, c, Core.hashed_mono (fun cl mem => sub cl (by rw [parts]; simp [mem])) hashed,
      digest, small, unpacked, exactBytes, ?_⟩
    intro i used child atI
    obtain ⟨hi, eq⟩ := Array.getElem?_eq_some_iff.mp atI
    have visited := usedRefsIn (calls := calls) c.refs.toList 0 bound
      (repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ safe.heap_extends refs)
      (sorted.mono safe.heap_extends) walk (fun cl mem => sub cl (by rw [parts]; simp [mem]))
      i (by simpa using hi) (by simpa using used)
    rw [Array.getElem_toList, eq] at visited
    obtain ⟨_, _, lift, addr, action⟩ := visited
    exact VisitedIn.checked base ⟨_, _, (ext.trans order).trans lift, addr, action⟩

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.VisitedIn.checked [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.check_family_refs_checkedIn [propext, Classical.choice, Quot.sound]
