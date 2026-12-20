import IxVM_A_Refinement.Ordinary.Limited
import IxVM_A_Refinement.Assembly.RefChecks
import IxVM_A_Refinement.Claim.TopWalk
import IxVM_A_Refinement.Claim.TopWalkEnv

/-! # Closure of the ordinary family walk at the typing claim's limit -/

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency IxVM.Refinement.Core
open IxVM.Refinement.Claim

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 100000

def OrdinaryTop (calls : List (Call F)) (b : _root_.Address) (t : Ix.Kernel.RoleTable)
    (seeds : List _root_.Address) (env : Ixon.Env) (lim : Option Nat)
    (Top : _root_.Address → Prop) (rank : _root_.Address → Nat) : Prop :=
  TopWalkCore calls b t seeds env lim Top rank ∧
  ∀ rc block h, RCLimRep t b lim h rc →
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls →
    ∃ locator mid after recAddr owner c,
      Observed "KernelModeled::family_locator" [block] h locator mid ∧
      AddressRef mid recAddr locator ∧ AddressRef h owner block ∧
      CheckedRecord calls block locator recAddr owner after ∧
      recordOf env (ixAddr recAddr) = some c ∧
      ∀ x, Typing.UsedRef env (ixAddr recAddr) x →
        RefAllowedIn calls t b lim x ∧ ¬ InertAt t x ∧
        (Typing.Covered t x ∨ Typing.NeedOk env x) ∧
        ∃ child, recordOf env x = some child ∧
          (LocalMember child (ixAddr owner) ∨ Typing.Covered t x ∨ Top x)

private theorem ofWalk {calls : List (Call F)} {d : Digest}
    {b : Ix.Kernel.Admission.Binding} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    (families : LimitedFamilies calls d)
    (unique : ∀ x y : ByteArray, Hashed calls x → Hashed calls y →
      _root_.Address.blake3Pure x = _root_.Address.blake3Pure y → x = y)
    (hadm : Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash b = .ok t)
    (limit : lim = some 80 ∨ lim = none)
    (rs : List (TopRec calls b.address t lim)) (closed : TopRecsClosed rs)
    {seeds : List _root_.Address} (included : ∀ a ∈ seeds, a ∈ rs.map (·.addr))
    (valid : ∀ a ∈ seeds, ClaimableSeed calls t a) :
    ∃ Top rank, OrdinaryTop calls b.address t seeds (runEnv b (t := t) calls) lim Top rank := by
  have store : WalkedClaim calls t (runEnv b (t := t) calls) [] :=
    walkedClaim_envOfRecs (seeds := []) unique [] hadm (by simp) (by intro r hr; cases hr)
  have no : ¬ HashConflict calls := by
    rintro ⟨x, y, hx, hy, ne, eq⟩
    exact ne (unique x y hx hy eq)
  obtain ⟨more, extra, _, refs⟩ := families.2 no t _ _ store b.address lim
  have all := closed.append extra
  have seedsOk : ∀ a ∈ seeds, a ∈ (rs ++ more).map (·.addr) := by
    intro a ha
    rw [List.map_append]
    exact List.mem_append_left _ (included _ ha)
  have walk := topWalkCore_of_recs unique hadm limit _ all seedsOk valid
  refine ⟨_, _, walk, ?_⟩
  intro rc block h role present
  obtain ⟨loc, mid, last, recAddr, owner, c, hint, ptr, base, checked, recAt, guardTrace, children⟩ :=
    refs rc block h role present
  refine ⟨loc, mid, last, recAddr, owner, c, hint, ptr, base, checked, recAt, ?_⟩
  rintro x ⟨c', i, found, used, lookup⟩
  cases Option.some.inj (found.symm.trans recAt)
  rw [← Assembly.usedRefIdxs_eq] at used
  obtain ⟨allowed, child, stored, path⟩ := children i used x lookup
  obtain ⟨_, _, _, _, _, toGuard, small, list, sorted, _, guardRun, guardCalls⟩ := guardTrace
  have safe := Typing.assert_inner_refs_safe_spec walk.runStore walk.hashedStored limit
    small (role.mono toGuard) list sorted guardRun guardCalls
  obtain ⟨hi, hx⟩ := Array.getElem?_eq_some_iff.mp lookup
  have facts := safe i (by simpa using hi) used
  rw [Array.getElem_toList, hx] at facts
  refine ⟨allowed, facts.1, facts.2, child, stored, ?_⟩
  rcases path with here | covered | visited
  · exact .inl here.1
  · exact .inr (.inl (covered_of_coveredAt covered))
  · obtain ⟨r, member, addr⟩ := List.mem_map.mp visited
    exact .inr (.inr ⟨r, List.mem_append_right _ member, addr⟩)

def OrdinaryWalk (calls : List (Call F)) (d : Digest) : Prop :=
  ∀ bytes c, Ix.Claim.de bytes = .ok c → packDigest (_root_.Address.blake3Pure bytes) = d →
    InScopeTyping c → ∀ V seeds, ClaimSeeds c V seeds →
    ∀ ctx, c.context? = some ctx → ∀ tb t,
      Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨ctx.binding, tb⟩ = .ok t →
      V.HashedCollision (bytes :: tb :: committedFootprint) calls ∨
      ∃ lim Top rank, OrdinaryTop calls ctx.binding t seeds
        (runEnv ⟨ctx.binding, tb⟩ (t := t) calls) lim Top rank

theorem ordinaryWalk_source : SourceSoundBounded OrdinaryWalk := by
  intro d value heap calls ev bound bytes c hde hpack hscope V seeds hseeds ctx hctx tb t hadm
  have families := limitedFamilies_source d value heap calls ev bound
  rcases verify_claim_decode_typing_spec ev hde hpack hscope hseeds hctx hadm with
    collision | ⟨lim, limit, branch⟩
  · exact .inl collision
  rcases noColl_or_hashedCollision V (bytes :: tb :: committedFootprint) calls with
    collision | unique
  · exact .inl collision
  rcases branch with
    ⟨a, _, _, _, _, _, _, _, _, _, rfl, rc, address, accept, walk, _, _, subA, subW⟩ |
    ⟨as, _, _, _, _, _, _, _, mapping, rc, leaves, walk, _, subW⟩
  · obtain ⟨lift, seed⟩ := assert_claimable_lim_spec rc address accept
    obtain ⟨_, rows, mem, closed, _⟩ :=
      run_check_transitive_lim_spec (rc.mono lift) (BaseSeams.addr_mono lift address) walk
    refine .inr ⟨lim, ofWalk (b := ⟨ctx.binding, tb⟩) families unique hadm limit
      (rows.map (TopRec.mono subW)) (closed.mono subW) ?_ ?_⟩
    · intro x hx
      cases List.mem_singleton.mp hx
      simpa only [map_addr_topRec_mono] using mem
    · intro x hx
      cases List.mem_singleton.mp hx
      exact seed.mono subA
  · rcases walk_leaves_owned_lim_spec (V := V) (extra := bytes :: tb :: committedFootprint)
        (b := ⟨ctx.binding, tb⟩) hadm (by simp) limit as rc leaves walk with
      collision | ⟨_, seed, rows, mem, closed, _⟩
    · exact .inl (Claim.hashedCollision_mono subW collision)
    refine .inr ⟨lim, ofWalk (b := ⟨ctx.binding, tb⟩) families unique hadm limit
      (rows.map (TopRec.mono subW)) (closed.mono subW) ?_ ?_⟩
    · intro x hx
      rw [← mapping] at hx
      simpa only [map_addr_topRec_mono] using mem x hx
    · intro x hx
      rw [← mapping] at hx
      exact (seed x hx).mono subW

theorem ordinaryWalk_circuit : CircuitSound OrdinaryWalk :=
  circuitSound_of_bounded circuitToSource ordinaryWalk_source

/-! ## Call-tracked seed walks (`EnvWalkCallIn`, `TopWalkCallIn`) -/

/-- An observed `KernelClaim::env_walk_all` call at `(b, t, lim)` on `a` with subcalls `cs ⊆ calls`. -/
def EnvWalkCallIn (calls : List (Call F)) (b : _root_.Address) (t : Ix.Kernel.RoleTable)
    (lim : Option Nat) (a : _root_.Address) (cs : List (Call F)) : Prop :=
  ∃ (rc xa r : SourceValue F) (h h' : Heap F),
    RCLimRep t b lim h rc ∧
    BaseSeams.addr h xa a ∧
    ObsFn W "KernelClaim::env_walk_all" [rc, xa] h r h' cs ∧
    (∀ cl ∈ cs, cl ∈ calls)

/-- Either an observed `KernelClaim::run_check_transitive` call or an observed
`KernelClaim::env_walk_all` call at `(b, t, lim)` on `a` with subcalls `cs ⊆ calls`. -/
def TopWalkCallIn (calls : List (Call F)) (b : _root_.Address) (t : Ix.Kernel.RoleTable)
    (lim : Option Nat) (a : _root_.Address) (cs : List (Call F)) : Prop :=
  (∃ (rc xa r : SourceValue F) (h h' : Heap F),
    RCLimRep t b lim h rc ∧
    BaseSeams.addr h xa a ∧
    ObsFn W "KernelClaim::run_check_transitive" [rc, xa] h r h' cs ∧
    (∀ cl ∈ cs, cl ∈ calls)) ∨
  EnvWalkCallIn calls b t lim a cs

theorem TopWalkCallIn.mono {cs₁ cs₂ : List (Call F)} {b : _root_.Address}
    {t : Ix.Kernel.RoleTable} {lim : Option Nat} {a : _root_.Address} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs₁, cl ∈ cs₂) (h : TopWalkCallIn cs₁ b t lim a cs) :
    TopWalkCallIn cs₂ b t lim a cs := by
  rcases h with ⟨rc, xa, r, h0, h', hrc, ha, ev, hsc⟩ | ⟨rc, xa, r, h0, h', hrc, ha, ev, hsc⟩
  · exact .inl ⟨rc, xa, r, h0, h', hrc, ha, ev, fun cl hcl => hsub cl (hsc cl hcl)⟩
  · exact .inr ⟨rc, xa, r, h0, h', hrc, ha, ev, fun cl hcl => hsub cl (hsc cl hcl)⟩

private theorem addrVal_of_load_ow {h : Heap F} {p v : SourceValue F} {a : _root_.Address}
    (ha : BaseSeams.addr h p a) (hl : Aiur.loadValue h p = .ok v) :
    ∃ d : Bytes.Address, v = Ingress.digestV d ∧ ixAddr d = a := by
  obtain ⟨d, hd, hix⟩ := ha
  exact ⟨d, Ingress.load_repAddressRef hd hl, hix⟩

private theorem addr_of_snoc_ow {h : Heap F} {d : Bytes.Address} {a : _root_.Address}
    (hix : ixAddr d = a) :
    BaseSeams.addr (h ++ [Ingress.digestV d]) (.ptr (Ingress.digestV d).type h.length) a :=
  ⟨d, Ingress.repAddressRef_of_load_digestV (Ingress.loadValue_snoc h (Ingress.digestV d)), hix⟩

private theorem rcLim_of_validator_ow {t : Ix.Kernel.RoleTable} {bAddr : _root_.Address}
    {lim : Option Nat} (hlim : lim = some 80 ∨ lim = none) {x_v rc : SourceValue F} {h : Heap F}
    (hv : ((∃ n, lim = some n) ∧ x_v = .field 3) ∨ (lim = none ∧ x_v = .field 4))
    (hrc : (x_v = .field 3 ∧ RCLimRep t bAddr (some 80) h rc) ∨
      (x_v = .field 4 ∧ RCLimRep t bAddr none h rc)) :
    RCLimRep t bAddr lim h rc := by
  rcases hv with ⟨⟨n, rfl⟩, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hlim with hl | hl
    · cases hl
      rcases hrc with ⟨-, hr⟩ | ⟨h34, -⟩
      · exact hr
      · exact absurd (Aiur.Value.field.inj h34) (by decide)
    · cases hl
  · rcases hrc with ⟨h43, -⟩ | ⟨-, hr⟩
    · exact absurd (Aiur.Value.field.inj h43) (by decide)
    · exact hr

theorem check_owned_envWalkCallIn {V : View} {extra : List ByteArray}
    {b : Ix.Kernel.Admission.Binding} {t : Ix.Kernel.RoleTable}
    (hadm : Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash b = .ok t)
    (hb_extra : b.bytes ∈ extra) {lim : Option Nat} (hlim : lim = some 80 ∨ lim = none)
    {d_b d_a : Bytes.Address} {x_v r : SourceValue F} {addr : _root_.Address}
    {h h' : Heap F} {calls : List (Call F)}
    (hix_b : ixAddr d_b = b.address) (hix_a : ixAddr d_a = addr)
    (hv : ((∃ n, lim = some n) ∧ x_v = .field 3) ∨ (lim = none ∧ x_v = .field 4))
    (ev : ObsFn W "IxVMCompat::check_owned" [Ingress.digestV d_b, x_v, Ingress.digestV d_a] h r h' calls) :
    V.HashedCollision extra calls ∨
    (Heap.Extends h h' ∧ ∃ cs, cs.length < calls.length ∧ EnvWalkCallIn calls b.address t lim addr cs) := by
  obtain ⟨v1, m2, cs12, m18, v35, m36, cs46, m59, cs72, m85,
    rfl, ev14, rfl, ev48, rfl, ev74, hc95⟩ := Obs.«IxVMCompat::check_owned».obs ev
  have ext_s1 := Heap.Extends.snoc h (Ingress.digestV d_b)
  rcases role_ctx_for_validator_lim_spec (V := V) hadm hb_extra (addr_of_snoc_ow hix_b) ev14 with
    hcoll | ⟨ext_rc, hrc_v⟩
  · exact .inl (Claim.hashedCollision_mono (fun cl hcl => by rw [hc95]; simp [hcl]) hcoll)
  have hrc := rcLim_of_validator_ow hlim hv hrc_v
  have ext_s2 := Heap.Extends.snoc m2 (Ingress.digestV d_a)
  obtain ⟨ext_ac, _⟩ := assert_claimable_lim_spec (hrc.mono ext_s2) (addr_of_snoc_ow hix_a) ev48
  have ext_s3 := Heap.Extends.snoc m36 (Ingress.digestV d_a)
  have hlt : cs72.length < calls.length := by
    rw [hc95]; simp only [List.length_cons, List.length_append]; omega
  refine .inr ⟨ext_s1.trans (ext_rc.trans (ext_s2.trans (ext_ac.trans (ext_s3.trans ev74.heap_extends)))),
    cs72, hlt, v1, _, r, _, h', hrc.mono (ext_s2.trans (ext_ac.trans ext_s3)),
    addr_of_snoc_ow hix_a, ev74, fun cl hcl => by rw [hc95]; simp [hcl]⟩

private theorem walk_leaves_owned_seedCalls {V : View} {extra : List ByteArray}
    {b : Ix.Kernel.Admission.Binding} {t : Ix.Kernel.RoleTable}
    (hadm : Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash b = .ok t)
    (hb_extra : b.bytes ∈ extra) {lim : Option Nat} (hlim : lim = some 80 ∨ lim = none)
    (as : List Bytes.Address) :
    ∀ {x_rc x_leaves r : SourceValue F} {h h' : Heap F} {calls : List (Call F)},
      RCLimRep t b.address lim h x_rc →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h as x_leaves →
      ObsFn W "KernelClaim::walk_leaves_owned" [x_rc, x_leaves] h r h' calls →
      V.HashedCollision extra calls ∨
      ∀ a ∈ as.map ixAddr, ∃ cs, TopWalkCallIn calls b.address t lim a cs := by
  induction as with
  | nil =>
    intro x_rc x_leaves r h h' calls hrc hl ev
    exact .inr (fun _ hm => by simp at hm)
  | cons aB rest ih =>
    intro x_rc x_leaves r h h' calls hrc hl ev
    match Obs.«KernelClaim::walk_leaves_owned».obs ev with
    | .Nil (ld12 := ld12) .. => cases Lib.rep_nil_of_load hl ld12
    | .Cons (cs53 := cs53) (cs115 := cs115) (ld12 := ld12) (ev73 := ev73) (ld67 := ld67)
        (ev93 := ev93) (ld110 := ld110) (ev55 := ev55) (ev117 := ev117) (hc134 := hc134) .. =>
      obtain ⟨aB', rest', heq, ha_ref, hrest⟩ := Lib.rep_cons_of_load hl ld12
      injection heq with he1 he2
      subst he1 he2
      obtain ⟨rfl, hp_b⟩ := role_ctx_binding_lim_spec hrc ev73
      obtain ⟨d_b, rfl, hix_b⟩ := addrVal_of_load_ow hp_b ld67
      obtain ⟨rfl, hv⟩ := role_ctx_validator_lim_spec hrc ev93
      have hv58 := Ingress.load_repAddressRef ha_ref ld110
      subst hv58
      rcases check_owned_envWalkCallIn (V := V) hadm hb_extra hlim hix_b rfl hv ev55 with
        hcoll | ⟨ext1, csHd, _, hhd⟩
      · exact .inl (Claim.hashedCollision_mono (fun cl hcl => by rw [hc134]; simp [hcl]) hcoll)
      rcases ih (hrc.mono ext1)
          (repList_heapMono₂ _ (Bytes.repAddressRef_heapMono₂ addrTy) ext1 hrest) ev117 with
        hcoll | htl
      · exact .inl (Claim.hashedCollision_mono (fun cl hcl => by rw [hc134]; simp [hcl]) hcoll)
      have hsub₁ : ∀ cl ∈ cs53, cl ∈ calls := fun cl hcl => by rw [hc134]; simp [hcl]
      have hsub₂ : ∀ cl ∈ cs115, cl ∈ calls := fun cl hcl => by rw [hc134]; simp [hcl]
      refine .inr fun a ha => ?_
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact ⟨csHd, (TopWalkCallIn.mono hsub₁ (.inr hhd))⟩
      · obtain ⟨csTl, htw⟩ := htl a hmem
        exact ⟨csTl, TopWalkCallIn.mono hsub₂ htw⟩

private theorem hashedCollision_of_emptyView_singleton {V : View} {tb : ByteArray}
    {extra : List ByteArray} {calls : List (Call F)}
    (htb : tb ∈ extra)
    (h : ({ env := ({} : Ixon.Env), trees := [] } : View).HashedCollision [tb] calls) :
    V.HashedCollision extra calls := by
  have hempPre : ∀ a b, ¬ ({ env := ({} : Ixon.Env), trees := [] } : View).Preimage a b := by
    intro a b hp
    rcases hp with ⟨lc, hget, _⟩ | hblob | ⟨rb, hrb, _⟩ | ⟨tr, htr, _⟩
    · rw [Std.HashMap.get?_eq_getElem?] at hget
      change (Std.HashMap.emptyWithCapacity 8 : Std.HashMap _root_.Address Ixon.LazyConstant)[a]? = some lc at hget
      rw [Std.HashMap.getElem?_emptyWithCapacity] at hget
      cases hget
    · rw [Std.HashMap.get?_eq_getElem?] at hblob
      change (Std.HashMap.emptyWithCapacity 8 : Std.HashMap _root_.Address ByteArray)[a]? = some b at hblob
      rw [Std.HashMap.getElem?_emptyWithCapacity] at hblob
      cases hblob
    · cases hrb
    · cases htr
  rcases h with ⟨a, b₁, b₂, hsrc, hh, hne, hblk⟩ |
    ⟨a, b₁, img, blk, cb, ms, hsrc, hb, hdec, hms, himg, hne, hblk⟩ |
    ⟨bs, hsrc, hpad⟩
  · refine .inl ⟨a, b₁, b₂, ?_, hh, hne, hblk⟩
    rcases hsrc with hp | ⟨hm, hbl⟩ | hh'
    · exact (hempPre a b₁ hp).elim
    · cases List.mem_singleton.mp hm
      exact .inr (.inl ⟨htb, hbl⟩)
    · exact .inr (.inr hh')
  · refine .inr (.inl ⟨a, b₁, img, blk, cb, ms, ?_, hb, hdec, hms, himg, hne, hblk⟩)
    rcases hsrc with hp | ⟨hm, hbl⟩ | hh'
    · exact (hempPre a b₁ hp).elim
    · cases List.mem_singleton.mp hm
      exact .inr (.inl ⟨htb, hbl⟩)
    · exact .inr (.inr hh')
  · refine .inr (.inr ⟨bs, ?_, hpad⟩)
    rcases hsrc with hp | hh'
    · exact (hempPre _ _ hp).elim
    · exact .inr hh'

/-- Call-tracked extension of `OrdinaryWalk`: additionally exposes `TopWalkCallIn` for every seed
and empty-view binding collision freedom for `[tb]`. -/
def OrdinaryWalkWithCalls (calls : List (Call F)) (d : Digest) : Prop :=
  ∀ bytes c, Ix.Claim.de bytes = .ok c → packDigest (_root_.Address.blake3Pure bytes) = d →
    InScopeTyping c → ∀ V seeds, ClaimSeeds c V seeds →
    ∀ ctx, c.context? = some ctx → ∀ tb t,
      Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨ctx.binding, tb⟩ = .ok t →
      V.HashedCollision (bytes :: tb :: committedFootprint) calls ∨
      (∃ lim Top rank,
        OrdinaryTop calls ctx.binding t seeds (runEnv ⟨ctx.binding, tb⟩ (t := t) calls) lim Top rank ∧
        (∀ a ∈ seeds, ∃ cs, TopWalkCallIn calls ctx.binding t lim a cs) ∧
        ¬ ({ env := ({} : Ixon.Env), trees := [] } : View).HashedCollision [tb] calls)

theorem ordinaryWalkWithCalls_source : SourceSoundBounded OrdinaryWalkWithCalls := by
  intro d value heap calls ev bound bytes c hde hpack hscope V seeds hseeds ctx hctx tb t hadm
  have families := limitedFamilies_source d value heap calls ev bound
  rcases verify_claim_decode_typing_spec ev hde hpack hscope hseeds hctx hadm with
    collision | ⟨lim, limit, branch⟩
  · exact .inl collision
  rcases noColl_or_hashedCollision V (bytes :: tb :: committedFootprint) calls with
    collision | unique
  · exact .inl collision
  by_cases hbindColl : ({ env := ({} : Ixon.Env), trees := [] } : View).HashedCollision [tb] calls
  · exact .inl (hashedCollision_of_emptyView_singleton (by simp) hbindColl)
  rcases branch with
    ⟨a, _, _, _, _, _, _, _, _, _, rfl, rc, address, accept, walk, _, _, subA, subW⟩ |
    ⟨as, _, _, _, _, _, _, _, mapping, rc, leaves, walk, _, subW⟩
  · obtain ⟨lift, seed⟩ := assert_claimable_lim_spec rc address accept
    obtain ⟨_, rows, mem, closed, _⟩ :=
      run_check_transitive_lim_spec (rc.mono lift) (BaseSeams.addr_mono lift address) walk
    obtain ⟨Top, rank, hOrd⟩ := ofWalk (b := ⟨ctx.binding, tb⟩) families unique hadm limit
      (rows.map (TopRec.mono subW)) (closed.mono subW)
      (fun x hx => by cases List.mem_singleton.mp hx; simpa only [map_addr_topRec_mono] using mem)
      (fun x hx => by cases List.mem_singleton.mp hx; exact seed.mono subA)
    refine .inr ⟨lim, Top, rank, hOrd, ?_, hbindColl⟩
    intro x hx
    cases List.mem_singleton.mp hx
    exact ⟨_, .inl ⟨_, _, _, _, _, rc.mono lift, BaseSeams.addr_mono lift address, walk, subW⟩⟩
  · rcases walk_leaves_owned_lim_spec (V := V) (extra := bytes :: tb :: committedFootprint)
        (b := ⟨ctx.binding, tb⟩) hadm (by simp) limit as rc leaves walk with
      collision | ⟨_, seed, rows, mem, closed, _⟩
    · exact .inl (Claim.hashedCollision_mono subW collision)
    rcases walk_leaves_owned_seedCalls (V := V) (extra := bytes :: tb :: committedFootprint)
        (b := ⟨ctx.binding, tb⟩) hadm (by simp) limit as rc leaves walk with
      collision | hseedCalls
    · exact .inl (Claim.hashedCollision_mono subW collision)
    obtain ⟨Top, rank, hOrd⟩ := ofWalk (b := ⟨ctx.binding, tb⟩) (seeds := seeds) families unique hadm limit
      (rows.map (TopRec.mono subW)) (closed.mono subW)
      (fun x hx => by rw [← mapping] at hx; simpa only [map_addr_topRec_mono] using mem x hx)
      (fun x hx => by rw [← mapping] at hx; exact (seed x hx).mono subW)
    refine .inr ⟨lim, Top, rank, hOrd, ?_, hbindColl⟩
    intro x hx
    rw [← mapping] at hx
    obtain ⟨cs, htw⟩ := hseedCalls x hx
    exact ⟨cs, TopWalkCallIn.mono subW htw⟩

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.ordinaryWalk_circuit [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryWalkWithCalls_source [propext, Classical.choice, Quot.sound]
