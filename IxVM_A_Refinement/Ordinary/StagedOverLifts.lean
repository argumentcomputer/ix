import IxVM_A_Refinement.Decl.UniformPrefixInv
import IxVM_A_Refinement.Decl.StagedLoads
import IxVM_A_Refinement.Assembly.NativeBlockFormer
import IxVM_A_Refinement.Assembly.NativeBlockLoads
import IxVM_A_Refinement.Ordinary.OrdinaryStageHooksClosed
import IxVM_A_Refinement.Ordinary.OrdinaryTypingDischarge

/-! # Staged-Over Keying Lifts for Ordinary Modeled Blocks

Canonical `Core.Ctx.stored` / `Core.Ctx.stagedOver` keying lifts for the ordinary modeled-block
pipeline:

1. **Rekeying & `expr_mentions_block` exclusion**: `RawTmExact.rekey`, `CIRep` / `CIPtrRep`
   rekeying with `ProjIn`-scoped permission, and arbitrary-member `expr_mentions_block = 0`
   exclusion (`peer_zero_not_member`, `rawConvExpr_refUsed_of_mentions_block_zero`).
2. **Stage 1→2 `ScopedLoadFacts` lift across `consBlockInds`**:
   `stagedLoads_consBlockInds` and `scopedLoadFacts_stagedOver_consBlockInds`, producing full
   `Core.ScopedLoadFacts (Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env)` without `TableKeyed`.
3. **Stage 2→3 load lift across `consBlockCtors`**:
   `ScopedLoadFactsPerm` (matching `Core.ScopedLoadFacts` on `projTablesAt`, with the
   eta-recursor witness on `ctorIndPerm`), `stagedLoadsPerm_consBlockCtors`, and
   `scopedLoadFactsPerm_stagedOver_consBlockCtors` for all ordinary modeled blocks; plus
   `stagedLoads_consBlockCtors_of_notFew` and `scopedLoadFacts_stagedOver_consBlockCtors_mutual`
   producing direct `Core.ScopedLoadFacts (Core.Ctx.stagedOver ⟨E₀, env_ctors, t, lim⟩ env)` for
   mutual blocks (`dataRest ≠ []`). On 1-member nested modeled blocks (`dataRest = []`),
   `Core.FewInductives` holds at the fresh block address, so discharging `Core.ScopedLoadFacts`
   uniformly there requires refining `Core.ScopedLoadBase.ctorIndPerm`'s right disjunct from
   `FewInductives` to `block_is_modeled = 0` (which `DefEq/Rescue.lean` already observes).
4. **Stage 1 under `Core.Ctx.stored`**: `stage1_stagedOver_uncond`, proving `BlockIndsRunJ`,
   `FormerCanonAlignedAt`, `checkBlockIdxSorts`, and `Core.ScopedLoadFacts cS₁` directly from
   `Decl.UniformPrefixInv` and `UsedRefsStored`.
5. **Stage 2 under `Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env`**: `stage2_stagedOver_uncond`
   (producing `ScopedLoadFactsPerm cS₂` for all ordinary modeled blocks) and
   `stage2_stagedOver_uncond_mutual` (producing direct `Core.ScopedLoadFacts cS₂` for mutual
   blocks `dataRest ≠ []`).
6. **Post-block `Decl.UniformPrefixInv` preservation**: `uniformPrefixInv_of_ordinaryBlock`. -/

universe u

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 120000
set_option linter.unusedVariables false

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue evalBinOp)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Core (W KExpr KKey KLevel addrTy addrListEnum kexprListEnum kciEnum ixAddr
  ScopedCtx)
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList)
open IxVM.Refinement.Core.Specs
open IxVM.Refinement.Typing
open IxVM.Refinement.Decl.Uniform
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model
open IxVM_A.Ordinary.Declared (Member Eliminator FieldRow)

/-! ## Section 1: Rekeying, `expr_mentions_block` Exclusion, and `stagedOver` Helpers -/

/-- Exact raw-and-erased heap representation under another keying agreeing on all address cells
and preserving projection permission on all projection heads. -/
theorem RawTmExact.rekey {κ₁ κ₂ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {R E : KExpr} {p : SV}
    (rep : Decl.RawTmExact κ₁ d Γ h k R E p) :
    (∀ a, Core.AddrIn h p a → κ₂ (ixAddr a) = κ₁ (ixAddr a)) →
    (∀ a, Core.ProjIn h p a → Core.ProjPermitted κ₁ (ixAddr a) →
      Core.ProjPermitted κ₂ (ixAddr a)) →
      Decl.RawTmExact κ₂ d Γ h k R E p := by
  induction rep with
  | bvarLocal cell hs hi => exact fun _ _ => .bvarLocal cell hs hi
  | bvarFree cell hs hk hd => exact fun _ _ => .bvarFree cell hs hk hd
  | sort cell rl => exact fun _ _ => .sort cell rl
  | @const k addr ap lsp a ls res cell ra rls =>
    intro agree _
    have e := agree a (.const cell ra)
    have : Core.Resolved (κ₂ (ixAddr a)) := ⟨by rw [e]; exact res.ne⟩
    rw [← e]
    exact .const cell ra rls
  | app cell _ _ ihf iha =>
    exact fun agree perm => .app cell
      (ihf (fun a m => agree a (.appFn cell m)) (fun a m => perm a (.appFn cell m)))
      (iha (fun a m => agree a (.appArg cell m)) (fun a m => perm a (.appArg cell m)))
  | lam cell _ _ rl iht ihb =>
    exact fun agree perm => .lam cell
      (iht (fun a m => agree a (.lamTy cell m)) (fun a m => perm a (.lamTy cell m)))
      (ihb (fun a m => agree a (.lamBody cell m)) (fun a m => perm a (.lamBody cell m))) rl
  | forallE cell _ _ rl iht ihb =>
    exact fun agree perm => .forallE cell
      (iht (fun a m => agree a (.forallTy cell m)) (fun a m => perm a (.forallTy cell m)))
      (ihb (fun a m => agree a (.forallBody cell m)) (fun a m => perm a (.forallBody cell m))) rl
  | letE cell _ _ _ iht ihv ihb =>
    exact fun agree perm => .letE cell
      (iht (fun a m => agree a (.letTy cell m)) (fun a m => perm a (.letTy cell m)))
      (ihv (fun a m => agree a (.letVal cell m)) (fun a m => perm a (.letVal cell m)))
      (ihb (fun a m => agree a (.letBody cell m)) (fun a m => perm a (.letBody cell m)))
  | litNat cell rl hc => exact fun _ _ => .litNat cell rl hc
  | litStr cell rb hs => exact fun _ _ => .litStr cell rb hs
  | @proj k addr ap ep a i RE E res pm cell ra _ ih =>
    intro agree perm
    have e := agree a (.projHead cell ra)
    have : Core.Resolved (κ₂ (ixAddr a)) := ⟨by rw [e]; exact res.ne⟩
    have : Core.ProjPermitted κ₂ (ixAddr a) := perm a (.head cell ra) pm
    rw [← e]
    exact .proj cell ra
      (ih (fun a m => agree a (.projArg cell m)) (fun a m => perm a (.projArg cell m)))

private theorem loadValue_ctor_ne {h : Heap F} {p : SV} {e c₁ c₂ : String} {xs₁ xs₂ : List SV}
    (h₁ : loadValue h p = .ok (.construct e c₁ xs₁))
    (h₂ : loadValue h p = .ok (.construct e c₂ xs₂)) (hne : c₁ ≠ c₂) : False :=
  hne (Aiur.Value.construct.inj (Except.ok.inj (h₁.symm.trans h₂))).2.1

/-- Rekeys an inductive `CIPtrRep` with `ProjIn`-scoped projection permission. -/
theorem ciPtrRep_induct_rekey {κ₁ κ₂ : _root_.Address → KKey} {h : Heap F} {p : SV}
    {nl ty np ni nc u blk idx : SV}
    {cv : ConstantVal .anon} {caps : IndCaps .anon}
    (rep : Core.CIPtrRep κ₁ h p (.indInfo cv caps))
    (hld : loadValue h p = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, idx]))
    (hname : ∀ x, cv.name = κ₁ x → κ₂ x = κ₁ x)
    (agree : ∀ a, Core.AddrIn h ty a → κ₂ (ixAddr a) = κ₁ (ixAddr a))
    (perm : ∀ a, Core.ProjIn h ty a → Core.ProjPermitted κ₁ (ixAddr a) →
      Core.ProjPermitted κ₂ (ixAddr a)) :
    Core.CIPtrRep κ₂ h p (.indInfo cv caps) := by
  obtain ⟨v, hld', hrep⟩ := rep
  cases hrep with
  | quot _ _ => exact (loadValue_ctor_ne hld' hld (by decide)).elim
  | induct hv hcounts hkey =>
    rw [hld] at hld'; injection hld' with hvEq; injection hvEq with _ _ hxs
    simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hxs
    obtain ⟨b, i, hb, hidx, hn⟩ := hkey
    exact ⟨_, hld, .induct (hv.rekey agree perm) hcounts
      ⟨b, i, hb, hidx, hn.trans (hname _ hn).symm⟩⟩

/-- Rekeys a constructor `CIPtrRep` with `ProjIn`-scoped projection permission, preserving
the constructor's name when `κ₁` and `κ₂` agree at its projection address. -/
theorem ciPtrRep_ctor_rekey {κ₁ κ₂ : _root_.Address → KKey} {h : Heap F} {p : SV}
    {nl ty blk ind cidx np nf u : SV}
    {cv : ConstantVal .anon} {nP nF : Nat}
    (rep : Core.CIPtrRep κ₁ h p (.ctorInfo cv nP nF))
    (hld : loadValue h p = .ok (.construct kciEnum "Ctor" [nl, ty, blk, ind, cidx, np, nf, u]))
    (hname : ∀ x, cv.name = κ₁ x → κ₂ x = κ₁ x)
    (agree : ∀ a, Core.AddrIn h ty a → κ₂ (ixAddr a) = κ₁ (ixAddr a))
    (perm : ∀ a, Core.ProjIn h ty a → Core.ProjPermitted κ₁ (ixAddr a) →
      Core.ProjPermitted κ₂ (ixAddr a)) :
    Core.CIPtrRep κ₂ h p (.ctorInfo cv nP nF) := by
  obtain ⟨v, hld', hrep⟩ := rep
  cases hrep with
  | quot _ _ => exact (loadValue_ctor_ne hld' hld (by decide)).elim
  | ctor hv hnp hnf hcounts hkey =>
    rw [hld] at hld'; injection hld' with hvEq; injection hvEq with _ _ hxs
    simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hxs
    obtain ⟨b, i, j, hb, hind, hcidx, hn⟩ := hkey
    exact ⟨_, hld, .ctor (hv.rekey agree perm) hnp hnf hcounts
      ⟨b, i, j, hb, hind, hcidx, hn.trans (hname _ hn).symm⟩⟩

/-- Rekeys a constructor `CIPtrRep` to an existential `CIPtrRep` under `κ₂` without requiring
`κ₂` to agree on the constructor's own name (used before constructors are installed). -/
theorem ciPtrRep_ctor_rekey_exists {κ₁ κ₂ : _root_.Address → KKey} {h : Heap F} {p : SV}
    {nl ty blk ind cidx np nf u : SV}
    {cv : ConstantVal .anon} {nP nF : Nat}
    (rep : Core.CIPtrRep κ₁ h p (.ctorInfo cv nP nF))
    (hld : loadValue h p = .ok (.construct kciEnum "Ctor" [nl, ty, blk, ind, cidx, np, nf, u]))
    (agree : ∀ a, Core.AddrIn h ty a → κ₂ (ixAddr a) = κ₁ (ixAddr a))
    (perm : ∀ a, Core.ProjIn h ty a → Core.ProjPermitted κ₁ (ixAddr a) →
      Core.ProjPermitted κ₂ (ixAddr a)) :
    ∃ ci', Core.CIPtrRep κ₂ h p ci' := by
  obtain ⟨v, hld', hrep⟩ := rep
  cases hrep with
  | quot _ _ => exact (loadValue_ctor_ne hld' hld (by decide)).elim
  | ctor hv hnp hnf hcounts hkey =>
    rw [hld] at hld'; injection hld' with hvEq; injection hvEq with _ _ hxs
    simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hxs
    obtain ⟨b, i, j, hb, hind, hcidx, _⟩ := hkey
    let cv' : ConstantVal .anon :=
      ⟨κ₂ (Core.cprjAddr (ixAddr b) (ZMod.val i) (ZMod.val j)), cv.levelParams, cv.type⟩
    have hv' : Core.ValRep κ₂ h _ _ cv' :=
      ⟨hv.1, hv.2.1, hv.2.2.1, Core.TmC.rekey hv.2.2.2 agree perm⟩
    exact ⟨.ctorInfo cv' nP nF, _, hld,
      .ctor hv' hnp hnf hcounts ⟨b, i, j, hb, hind, hcidx, rfl⟩⟩

/-- A constant for which `KernelCheck::caddr_is_peer` returns `0` against `[b₀]` cannot be
any inductive member projection `iprjAddr B j` of the block `B = ixAddr b₀`. -/
theorem peer_zero_not_member {c : Core.Ctx} {B : _root_.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {b₀ : Bytes.Address}
    (hdec : Ingress.EnvDecoded c.E)
    (hblock : recordOf c.E B = some cb) (hmuts : cb.info = .muts ms)
    (hsmall : ms.size < UInt64.size)
    (hproj : ∀ j ind, ms[j]? = some (.indc ind) →
      recordOf c.E (Core.iprjAddr B j) = some (memberProjection B j (.indc ind)))
    (hb₀ : ixAddr b₀ = B)
    {a : Bytes.Address} {ca bas : SV} {m m' : Heap F} {cs : List (Call F)}
    (ha : Bytes.RepAddressRef addrTy m a ca)
    (hbas : RepList addrListEnum (Bytes.RepAddressRef addrTy) m [b₀] bas)
    (ev : ObsFn W "KernelCheck::caddr_is_peer" [ca, bas] m (.field 0) m' cs)
    (hg : Core.Good c cs) :
    ∀ j ind, ms[j]? = some (.indc ind) → ixAddr a ≠ Core.iprjAddr B j := by
  intro j ind hmsJ hx
  have hjLt : j < UInt64.size := Nat.lt_trans (Array.getElem?_eq_some_iff.mp hmsJ).1 hsmall
  have hj64 : j.toUInt64.toNat = j := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hjLt
  have hprojJ := hproj j ind hmsJ
  have hrecA : Ix.Cert.recordAt c.E (ixAddr a) = some (memberProjection B j (.indc ind)) := by
    rw [hx]; exact recordAt_of_recordOf hdec hprojJ
  have hdecA : ∀ lc, c.E.consts.get? (ixAddr a) = some lc →
      Ixon.deConstantExact lc.rawBytes = .ok (memberProjection B j (.indc ind)) := by
    rw [hx]; exact decoded_at_of_recordOf hprojJ
  have hmemJ : ms[(⟨j.toUInt64, B⟩ : Ixon.InductiveProj).idx.toNat]? = some (.indc ind) := by
    simpa only [hj64] using hmsJ
  match Obs.«KernelCheck::caddr_is_peer».obs ev with
  | .Induct (cs15 := cs15) (ev17 := ev_ci) (ld11 := ld) (ev94 := ev_in) (hc111 := hc) .. =>
    subst hc
    have hg1 : Core.Good c cs15 := hg.sub (fun x hx => by simp [hx])
    obtain ⟨nl', ty', u', blk', b', hld', hb', hbB', -, -⟩ :=
      Ingress.indRecord_of_deConstantExact (c := c) (p := ⟨j.toUInt64, B⟩) hdecA
        (decoded_at_of_recordOf hblock) ev_ci hg1 ha hrecA rfl
        (recordAt_of_recordOf hdec hblock) hmuts hmemJ
    rw [hld'] at ld
    have same := Except.ok.inj ld
    simp only [Aiur.Value.construct.injEq, List.cons.injEq, true_and, and_true] at same
    obtain ⟨-, -, -, -, -, -, hblkEq, -⟩ := same
    rw [← hblkEq] at ev_in
    have hbas' := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
      ev_ci.heap_extends hbas
    obtain ⟨-, hres⟩ := Decl.addr_list_contains_singleton_spec hbas' hb' ev_in
    rcases hres with ⟨hr1, -⟩ | ⟨-, hne⟩
    · exact nomatch hr1
    · exact hne (hbB'.trans hb₀.symm)
  | .other (cs15 := cs15) (ev17 := ev_ci) (ld11 := ld) (hne112 := hne_ind) (hc118 := hc) .. =>
    subst hc
    have hg1 : Core.Good c cs15 := hg.sub (fun x hx => by simp [hx])
    obtain ⟨nl', ty', u', blk', b', hld', -, -, -, -⟩ :=
      Ingress.indRecord_of_deConstantExact (c := c) (p := ⟨j.toUInt64, B⟩) hdecA
        (decoded_at_of_recordOf hblock) ev_ci hg1 ha hrecA rfl
        (recordAt_of_recordOf hdec hblock) hmuts hmemJ
    rw [ld] at hld'
    injection hld' with hv1
    exact hne_ind [_, _, _, _, _, _, _, _] rfl hv1

private theorem mentions_block_zero_cases {pe bas : SV} {m m' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelCheck::expr_mentions_block" [pe, bas] m (.field 0) m' cs) :
    (∀ ap lsp, loadValue m pe = .ok (.construct Core.kexprEnum "Const" [ap, lsp]) →
      ∃ cs1, (∀ cl ∈ cs1, cl ∈ cs) ∧
        ObsFn W "KernelCheck::caddr_is_peer" [ap, bas] m (.field 0) m' cs1) ∧
    (∀ ap fi ip, loadValue m pe = .ok (.construct Core.kexprEnum "Proj" [ap, fi, ip]) →
      ∃ cs1, (∀ cl ∈ cs1, cl ∈ cs) ∧
        ObsFn W "KernelCheck::expr_mentions_block" [ip, bas] m (.field 0) m' cs1) ∧
    (∀ fp ap, loadValue m pe = .ok (.construct Core.kexprEnum "App" [fp, ap]) →
      ∃ m1 cs1 cs2, (∀ cl ∈ cs1, cl ∈ cs) ∧ (∀ cl ∈ cs2, cl ∈ cs) ∧
        ObsFn W "KernelCheck::expr_mentions_block" [fp, bas] m (.field 0) m1 cs1 ∧
        ObsFn W "KernelCheck::expr_mentions_block" [ap, bas] m1 (.field 0) m' cs2) ∧
    (∀ tp bp lp, loadValue m pe = .ok (.construct Core.kexprEnum "Lam" [tp, bp, lp]) →
      ∃ m1 cs1 cs2, (∀ cl ∈ cs1, cl ∈ cs) ∧ (∀ cl ∈ cs2, cl ∈ cs) ∧
        ObsFn W "KernelCheck::expr_mentions_block" [tp, bas] m (.field 0) m1 cs1 ∧
        ObsFn W "KernelCheck::expr_mentions_block" [bp, bas] m1 (.field 0) m' cs2) ∧
    (∀ tp bp lp, loadValue m pe = .ok (.construct Core.kexprEnum "Forall" [tp, bp, lp]) →
      ∃ m1 cs1 cs2, (∀ cl ∈ cs1, cl ∈ cs) ∧ (∀ cl ∈ cs2, cl ∈ cs) ∧
        ObsFn W "KernelCheck::expr_mentions_block" [tp, bas] m (.field 0) m1 cs1 ∧
        ObsFn W "KernelCheck::expr_mentions_block" [bp, bas] m1 (.field 0) m' cs2) ∧
    (∀ tp vp bp, loadValue m pe = .ok (.construct Core.kexprEnum "Let" [tp, vp, bp]) →
      ∃ m1 m2 cs1 cs2 cs3,
        (∀ cl ∈ cs1, cl ∈ cs) ∧ (∀ cl ∈ cs2, cl ∈ cs) ∧ (∀ cl ∈ cs3, cl ∈ cs) ∧
        ObsFn W "KernelCheck::expr_mentions_block" [tp, bas] m (.field 0) m1 cs1 ∧
        ObsFn W "KernelCheck::expr_mentions_block" [vp, bas] m1 (.field 0) m2 cs2 ∧
        ObsFn W "KernelCheck::expr_mentions_block" [bp, bas] m2 (.field 0) m' cs3) := by
  match Obs.«KernelCheck::expr_mentions_block».obs ev with
  | .BVar (ld12 := ld) .. =>
    exact ⟨fun _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim⟩
  | .Srt (ld12 := ld) .. =>
    exact ⟨fun _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim⟩
  | .Lit (ld12 := ld) .. =>
    exact ⟨fun _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim⟩
  | .Const (cs66 := cs1) (ld12 := ld) (ev68 := ev_peer) (hc85 := hc) .. =>
    refine ⟨fun ap lsp h => ?_,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim⟩
    rw [ld] at h; injection h with hv; injection hv with _ _ hxs
    injection hxs with hap _; subst hap
    exact ⟨cs1, fun cl hcl => by rw [hc]; simp [hcl], ev_peer⟩
  | .App_n1 (he138 := hr) .. => exact nomatch hr
  | .App_other (cs115 := cs1) (cs148 := cs2) (ld12 := ld) (ev117 := ev1) (hne141 := hne1)
      (ev150 := ev2) (hc167 := hc) .. =>
    refine ⟨fun _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun fp ap h => ?_,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim⟩
    rw [ld] at h; injection h with hv; injection hv with _ _ hxs
    simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨rfl, rfl⟩ := hxs
    rw [(Decl.expr_mentions_block_ret_bit ev1).resolve_right hne1] at ev1
    exact ⟨_, cs1, cs2, fun cl hcl => by rw [hc]; simp [hcl],
      fun cl hcl => by rw [hc]; simp [hcl], ev1, ev2⟩
  | .Lam_n1 (he226 := hr) .. => exact nomatch hr
  | .Lam_other (cs203 := cs1) (cs236 := cs2) (ld12 := ld) (ev205 := ev1) (hne229 := hne1)
      (ev238 := ev2) (hc255 := hc) .. =>
    refine ⟨fun _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun tp bp lp h => ?_,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim⟩
    rw [ld] at h; injection h with hv; injection hv with _ _ hxs
    simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨rfl, rfl, -⟩ := hxs
    rw [(Decl.expr_mentions_block_ret_bit ev1).resolve_right hne1] at ev1
    exact ⟨_, cs1, cs2, fun cl hcl => by rw [hc]; simp [hcl],
      fun cl hcl => by rw [hc]; simp [hcl], ev1, ev2⟩
  | .Forall_n1 (he314 := hr) .. => exact nomatch hr
  | .Forall_other (cs291 := cs1) (cs324 := cs2) (ld12 := ld) (ev293 := ev1) (hne317 := hne1)
      (ev326 := ev2) (hc343 := hc) .. =>
    refine ⟨fun _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun tp bp lp h => ?_,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim⟩
    rw [ld] at h; injection h with hv; injection hv with _ _ hxs
    simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨rfl, rfl, -⟩ := hxs
    rw [(Decl.expr_mentions_block_ret_bit ev1).resolve_right hne1] at ev1
    exact ⟨_, cs1, cs2, fun cl hcl => by rw [hc]; simp [hcl],
      fun cl hcl => by rw [hc]; simp [hcl], ev1, ev2⟩
  | .Let_n1 (he401 := hr) .. => exact nomatch hr
  | .Let_other_n1 (he443 := hr) .. => exact nomatch hr
  | .Let_other_other (cs378 := cs1) (cs420 := cs2) (cs453 := cs3) (ld12 := ld) (ev380 := ev1)
      (hne404 := hne1) (ev422 := ev2) (hne446 := hne2) (ev455 := ev3) (hc472 := hc) .. =>
    refine ⟨fun _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun tp vp bp h => ?_⟩
    rw [ld] at h; injection h with hv; injection hv with _ _ hxs
    simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨rfl, rfl, rfl⟩ := hxs
    rw [(Decl.expr_mentions_block_ret_bit ev1).resolve_right hne1] at ev1
    rw [(Decl.expr_mentions_block_ret_bit ev2).resolve_right hne2] at ev2
    exact ⟨_, _, cs1, cs2, cs3, fun cl hcl => by rw [hc]; simp [hcl],
      fun cl hcl => by rw [hc]; simp [hcl], fun cl hcl => by rw [hc]; simp [hcl], ev1, ev2, ev3⟩
  | .Proj (cs516 := cs1) (ld12 := ld) (ev518 := ev1) (hc535 := hc) .. =>
    refine ⟨fun _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun ap fi ip h => ?_,
      fun _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim,
      fun _ _ _ h => (loadValue_ctor_ne ld h (by decide)).elim⟩
    rw [ld] at h; injection h with hv; injection hv with _ _ hxs
    simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨-, -, rfl⟩ := hxs
    exact ⟨cs1, fun cl hcl => by rw [hc]; simp [hcl], ev1⟩

private theorem cell_ctor_ne {h : Heap F} {addr : Nat} {e c₁ c₂ : String} {xs₁ xs₂ : List SV}
    (h₁ : h[addr]? = some (.construct e c₁ xs₁))
    (h₂ : h[addr]? = some (.construct e c₂ xs₂)) (hne : c₁ ≠ c₂) : False :=
  hne (Aiur.Value.construct.inj (Option.some.inj (h₁.symm.trans h₂))).2.1

/-- If `KernelCheck::expr_mentions_block` returns `0` on a raw converted expression `p₁` of `e`
against `[b₀]`, then EVERY address cell in ANY raw conversion `p₂` of the same Ixon expression `e`
(including loads in later heaps such as `peers_agree`) is a `RefUsed` reference of `cb`. -/
theorem rawConvExpr_refUsed_of_mentions_block_zero {c : Core.Ctx} {B : _root_.Address}
    {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {b₀ : Bytes.Address}
    (hdec : Ingress.EnvDecoded c.E)
    (hblock : recordOf c.E B = some cb) (hmuts : cb.info = .muts ms)
    (hsmall : ms.size < UInt64.size)
    (hindcs : ∀ m ∈ ms.toList, ∃ ind, m = .indc ind)
    (hproj : ∀ j ind, ms[j]? = some (.indc ind) →
      recordOf c.E (Core.iprjAddr B j) = some (memberProjection B j (.indc ind)))
    (hb₀ : ixAddr b₀ = B)
    {blobs₁ : List (_root_.Address × ByteArray)} {h₁ : Heap F} {bound : Nat}
    {e : Ixon.Expr} {p₁ : SV}
    (raw₁ : Ingress.RawConvExpr cb.refs.toList (Ingress.blockRecurAddrs B ms.toList)
      cb.univs.toList cb.sharing.toList blobs₁ h₁ bound e p₁) :
    ∀ {m m' : Heap F} {bas : SV} {cs : List (Call F)},
      Heap.Extends h₁ m →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) m [b₀] bas →
      ObsFn W "KernelCheck::expr_mentions_block" [p₁, bas] m (.field 0) m' cs →
      Core.Good c cs →
      ∀ {blobs₂ : List (_root_.Address × ByteArray)} {h₂ : Heap F} {p₂ : SV} {a : Bytes.Address},
        Ingress.RawConvExpr cb.refs.toList (Ingress.blockRecurAddrs B ms.toList)
          cb.univs.toList cb.sharing.toList blobs₂ h₂ bound e p₂ →
        Core.AddrIn h₂ p₂ a →
        Ingress.RefUsed cb.refs.toList cb.sharing.toList e (ixAddr a) := by
  induction raw₁ with
  | var _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ raw₂ hin
    cases raw₂ with
    | var _ cell₂ =>
      cases hin with
      | const c2 _ | projHead c2 _ | projArg c2 _ | appFn c2 _ | appArg c2 _
      | lamTy c2 _ | lamBody c2 _ | forallTy c2 _ | forallBody c2 _
      | letTy c2 _ | letVal c2 _ | letBody c2 _ =>
        exact (cell_ctor_ne cell₂ c2 (by decide)).elim
  | sort _ _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ raw₂ hin
    cases raw₂ with
    | sort _ _ _ cell₂ =>
      cases hin with
      | const c2 _ | projHead c2 _ | projArg c2 _ | appFn c2 _ | appArg c2 _
      | lamTy c2 _ | lamBody c2 _ | forallTy c2 _ | forallBody c2 _
      | letTy c2 _ | letVal c2 _ | letBody c2 _ =>
        exact (cell_ctor_ne cell₂ c2 (by decide)).elim
  | str _ _ _ _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ raw₂ hin
    cases raw₂ with
    | str _ _ _ _ _ cell₂ =>
      cases hin with
      | const c2 _ | projHead c2 _ | projArg c2 _ | appFn c2 _ | appArg c2 _
      | lamTy c2 _ | lamBody c2 _ | forallTy c2 _ | forallBody c2 _
      | letTy c2 _ | letVal c2 _ | letBody c2 _ =>
        exact (cell_ctor_ne cell₂ c2 (by decide)).elim
  | nat _ _ _ _ _ _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ raw₂ hin
    cases raw₂ with
    | nat _ _ _ _ _ _ _ cell₂ =>
      cases hin with
      | const c2 _ | projHead c2 _ | projArg c2 _ | appFn c2 _ | appArg c2 _
      | lamTy c2 _ | lamBody c2 _ | forallTy c2 _ | forallBody c2 _
      | letTy c2 _ | letVal c2 _ | letBody c2 _ =>
        exact (cell_ctor_ne cell₂ c2 (by decide)).elim
  | ref _ href₁ _ _ _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ raw₂ hin
    cases raw₂ with
    | ref _ href₂ hd₂ ra₂ _ _ cell₂ =>
      cases hin with
      | const c2 ra' =>
        rw [cell₂] at c2
        injection c2 with hv; injection hv with _ _ hxs
        injection hxs with hap _; subst hap
        have haEq := Decl.repAddressRef_ixAddr_unique ra₂ ra'
        rw [← haEq, hd₂]
        exact ⟨_, Or.inl (by simp [IxVM.Consistency.exprRefIdxs]), href₂⟩
      | projHead c2 _ | projArg c2 _ | appFn c2 _ | appArg c2 _
      | lamTy c2 _ | lamBody c2 _ | forallTy c2 _ | forallBody c2 _
      | letTy c2 _ | letVal c2 _ | letBody c2 _ =>
        exact (cell_ctor_ne cell₂ c2 (by decide)).elim
  | @recur bound addr rIdx uIdxs a₁ d₁ ap₁ lsp₁ ls₁ hrIdx hrec₁ hd₁ ra₁ hls₁ rls₁ cell₁ =>
    intro m m' bas cs ext hbas ev hg _ _ _ _ _ _
    exfalso
    obtain ⟨cs1, hsub1, ev_peer⟩ :=
      (mentions_block_zero_cases ev).1 _ _ (Core.loadValue_enum_cell (ext.getElem?_eq cell₁))
    rw [Ingress.blockRecurAddrs_eq_mapIdx, List.getElem?_mapIdx] at hrec₁
    cases hm : ms.toList[rIdx.toNat]? with
    | none => rw [hm] at hrec₁; cases hrec₁
    | some m0 =>
      rw [hm] at hrec₁
      obtain ⟨ind, rfl⟩ := hindcs m0 (List.mem_of_getElem? hm)
      simp only [Option.map_some, Option.some.injEq] at hrec₁
      have hmsJ : ms[rIdx.toNat]? = some (.indc ind) := by
        rwa [← Array.getElem?_toList]
      have ha1 : ixAddr d₁ = Core.iprjAddr B rIdx.toNat := by
        rw [hd₁, ← hrec₁]; rfl
      exact peer_zero_not_member hdec hblock hmuts hsmall hproj hb₀
        (Bytes.repAddressRef_heapMono₂ addrTy ext ra₁) hbas ev_peer (hg.sub hsub1)
        rIdx.toNat ind hmsJ ha1
  | prj _ _ _ _ _ _ cell₁ ih =>
    intro m m' bas cs ext hbas ev hg _ _ _ _ raw₂ hin
    obtain ⟨cs1, hsub1, ev1⟩ :=
      (mentions_block_zero_cases ev).2.1 _ _ _ (Core.loadValue_enum_cell (ext.getElem?_eq cell₁))
    cases raw₂ with
    | prj _ _ href₂ hd₂ ra₂ rin₂ cell₂ =>
      cases hin with
      | projHead c2 ra' =>
        rw [cell₂] at c2
        injection c2 with hv; injection hv with _ _ hxs
        injection hxs with hap _; subst hap
        have haEq := Decl.repAddressRef_ixAddr_unique ra₂ ra'
        rw [← haEq, hd₂]
        exact ⟨_, Or.inl (by simp [IxVM.Consistency.exprRefIdxs]), href₂⟩
      | projArg c2 hin' =>
        rw [cell₂] at c2
        injection c2 with hv; injection hv with _ _ hxs
        simp only [List.cons.injEq, and_true] at hxs
        obtain ⟨-, -, hip⟩ := hxs; subst hip
        obtain ⟨i, hi | hs, hr⟩ := ih ext hbas ev1 (hg.sub hsub1) rin₂ hin'
        · exact ⟨i, Or.inl (by simp [IxVM.Consistency.exprRefIdxs, hi]), hr⟩
        · exact ⟨i, Or.inr hs, hr⟩
      | const c2 _ | appFn c2 _ | appArg c2 _ | lamTy c2 _ | lamBody c2 _
      | forallTy c2 _ | forallBody c2 _ | letTy c2 _ | letVal c2 _ | letBody c2 _ =>
        exact (cell_ctor_ne cell₂ c2 (by decide)).elim
  | app _ _ cell₁ ihf iha =>
    intro m m' bas cs ext hbas ev hg _ _ _ _ raw₂ hin
    obtain ⟨m1, cs1, cs2, hsub1, hsub2, ev1, ev2⟩ :=
      (mentions_block_zero_cases ev).2.2.1 _ _ (Core.loadValue_enum_cell (ext.getElem?_eq cell₁))
    have hbas2 := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
      ev1.heap_extends hbas
    cases raw₂ with
    | app rf₂ ra₂ cell₂ =>
      cases hin with
      | appFn c2 hin' =>
        rw [cell₂] at c2
        injection c2 with hv; injection hv with _ _ hxs
        injection hxs with hfp _; subst hfp
        obtain ⟨i, hi | hs, hr⟩ := ihf ext hbas ev1 (hg.sub hsub1) rf₂ hin'
        · exact ⟨i, Or.inl (by simp [IxVM.Consistency.exprRefIdxs, hi]), hr⟩
        · exact ⟨i, Or.inr hs, hr⟩
      | appArg c2 hin' =>
        rw [cell₂] at c2
        injection c2 with hv; injection hv with _ _ hxs
        simp only [List.cons.injEq, and_true] at hxs
        obtain ⟨-, hap⟩ := hxs; subst hap
        obtain ⟨i, hi | hs, hr⟩ := iha (ext.trans ev1.heap_extends) hbas2 ev2 (hg.sub hsub2) ra₂ hin'
        · exact ⟨i, Or.inl (by simp [IxVM.Consistency.exprRefIdxs, hi]), hr⟩
        · exact ⟨i, Or.inr hs, hr⟩
      | const c2 _ | projHead c2 _ | projArg c2 _ | lamTy c2 _ | lamBody c2 _
      | forallTy c2 _ | forallBody c2 _ | letTy c2 _ | letVal c2 _ | letBody c2 _ =>
        exact (cell_ctor_ne cell₂ c2 (by decide)).elim
  | lam _ _ _ cell₁ iht ihb =>
    intro m m' bas cs ext hbas ev hg _ _ _ _ raw₂ hin
    obtain ⟨m1, cs1, cs2, hsub1, hsub2, ev1, ev2⟩ :=
      (mentions_block_zero_cases ev).2.2.2.1 _ _ _ (Core.loadValue_enum_cell (ext.getElem?_eq cell₁))
    have hbas2 := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
      ev1.heap_extends hbas
    cases raw₂ with
    | lam _ rt₂ rb₂ cell₂ =>
      cases hin with
      | lamTy c2 hin' =>
        rw [cell₂] at c2
        injection c2 with hv; injection hv with _ _ hxs
        injection hxs with htp _; subst htp
        obtain ⟨i, hi | hs, hr⟩ := iht ext hbas ev1 (hg.sub hsub1) rt₂ hin'
        · exact ⟨i, Or.inl (by simp [IxVM.Consistency.exprRefIdxs, hi]), hr⟩
        · exact ⟨i, Or.inr hs, hr⟩
      | lamBody c2 hin' =>
        rw [cell₂] at c2
        injection c2 with hv; injection hv with _ _ hxs
        simp only [List.cons.injEq, and_true] at hxs
        obtain ⟨-, hbp, -⟩ := hxs; subst hbp
        obtain ⟨i, hi | hs, hr⟩ := ihb (ext.trans ev1.heap_extends) hbas2 ev2 (hg.sub hsub2) rb₂ hin'
        · exact ⟨i, Or.inl (by simp [IxVM.Consistency.exprRefIdxs, hi]), hr⟩
        · exact ⟨i, Or.inr hs, hr⟩
      | const c2 _ | projHead c2 _ | projArg c2 _ | appFn c2 _ | appArg c2 _
      | forallTy c2 _ | forallBody c2 _ | letTy c2 _ | letVal c2 _ | letBody c2 _ =>
        exact (cell_ctor_ne cell₂ c2 (by decide)).elim
  | all _ _ _ cell₁ iht ihb =>
    intro m m' bas cs ext hbas ev hg _ _ _ _ raw₂ hin
    obtain ⟨m1, cs1, cs2, hsub1, hsub2, ev1, ev2⟩ :=
      (mentions_block_zero_cases ev).2.2.2.2.1 _ _ _ (Core.loadValue_enum_cell (ext.getElem?_eq cell₁))
    have hbas2 := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
      ev1.heap_extends hbas
    cases raw₂ with
    | all _ rt₂ rb₂ cell₂ =>
      cases hin with
      | forallTy c2 hin' =>
        rw [cell₂] at c2
        injection c2 with hv; injection hv with _ _ hxs
        injection hxs with htp _; subst htp
        obtain ⟨i, hi | hs, hr⟩ := iht ext hbas ev1 (hg.sub hsub1) rt₂ hin'
        · exact ⟨i, Or.inl (by simp [IxVM.Consistency.exprRefIdxs, hi]), hr⟩
        · exact ⟨i, Or.inr hs, hr⟩
      | forallBody c2 hin' =>
        rw [cell₂] at c2
        injection c2 with hv; injection hv with _ _ hxs
        simp only [List.cons.injEq, and_true] at hxs
        obtain ⟨-, hbp, -⟩ := hxs; subst hbp
        obtain ⟨i, hi | hs, hr⟩ := ihb (ext.trans ev1.heap_extends) hbas2 ev2 (hg.sub hsub2) rb₂ hin'
        · exact ⟨i, Or.inl (by simp [IxVM.Consistency.exprRefIdxs, hi]), hr⟩
        · exact ⟨i, Or.inr hs, hr⟩
      | const c2 _ | projHead c2 _ | projArg c2 _ | appFn c2 _ | appArg c2 _
      | lamTy c2 _ | lamBody c2 _ | letTy c2 _ | letVal c2 _ | letBody c2 _ =>
        exact (cell_ctor_ne cell₂ c2 (by decide)).elim
  | letE _ _ _ cell₁ iht ihv ihb =>
    intro m m' bas cs ext hbas ev hg _ _ _ _ raw₂ hin
    obtain ⟨m1, m2, cs1, cs2, cs3, hsub1, hsub2, hsub3, ev1, ev2, ev3⟩ :=
      (mentions_block_zero_cases ev).2.2.2.2.2 _ _ _ (Core.loadValue_enum_cell (ext.getElem?_eq cell₁))
    have hbas2 := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
      ev1.heap_extends hbas
    have hbas3 := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
      ev2.heap_extends hbas2
    cases raw₂ with
    | letE rt₂ rv₂ rb₂ cell₂ =>
      cases hin with
      | letTy c2 hin' =>
        rw [cell₂] at c2
        injection c2 with hv; injection hv with _ _ hxs
        injection hxs with htp _; subst htp
        obtain ⟨i, hi | hs, hr⟩ := iht ext hbas ev1 (hg.sub hsub1) rt₂ hin'
        · exact ⟨i, Or.inl (by simp [IxVM.Consistency.exprRefIdxs, hi]), hr⟩
        · exact ⟨i, Or.inr hs, hr⟩
      | letVal c2 hin' =>
        rw [cell₂] at c2
        injection c2 with hv; injection hv with _ _ hxs
        simp only [List.cons.injEq, and_true] at hxs
        obtain ⟨-, hvp, -⟩ := hxs; subst hvp
        obtain ⟨i, hi | hs, hr⟩ := ihv (ext.trans ev1.heap_extends) hbas2 ev2 (hg.sub hsub2) rv₂ hin'
        · exact ⟨i, Or.inl (by simp [IxVM.Consistency.exprRefIdxs, hi]), hr⟩
        · exact ⟨i, Or.inr hs, hr⟩
      | letBody c2 hin' =>
        rw [cell₂] at c2
        injection c2 with hv; injection hv with _ _ hxs
        simp only [List.cons.injEq, and_true] at hxs
        obtain ⟨-, -, hbp⟩ := hxs; subst hbp
        obtain ⟨i, hi | hs, hr⟩ :=
          ihb (ext.trans (ev1.heap_extends.trans ev2.heap_extends)) hbas3 ev3 (hg.sub hsub3) rb₂ hin'
        · exact ⟨i, Or.inl (by simp [IxVM.Consistency.exprRefIdxs, hi]), hr⟩
        · exact ⟨i, Or.inr hs, hr⟩
      | const c2 _ | projHead c2 _ | projArg c2 _ | appFn c2 _ | appArg c2 _
      | lamTy c2 _ | lamBody c2 _ | forallTy c2 _ | forallBody c2 _ =>
        exact (cell_ctor_ne cell₂ c2 (by decide)).elim
  | share hidx₁ hsh₁ _ ih =>
    intro m m' bas cs ext hbas ev hg _ _ _ _ raw₂ hin
    cases raw₂ with
    | share _ hsh₂ rs₂ =>
      have hsEq := Option.some.inj (hsh₁.symm.trans hsh₂)
      subst hsEq
      obtain ⟨i, hi | hs, hr⟩ := ih ext hbas ev hg rs₂ hin
      · exact ⟨i, Or.inr ⟨_, List.mem_of_getElem? hsh₁, hi⟩, hr⟩
      · exact ⟨i, Or.inr hs, hr⟩

/-- Any `RefUsed` address of a sub-expression of `cb` is stored in `env` under `UsedRefsStored`. -/
theorem usedRefsStored_of_refUsed {t : RoleTable} {env : Env .anon} {cb : Ixon.Constant}
    {e : Ixon.Expr} {x : _root_.Address}
    (hused : Decl.UsedRefsStored t env cb)
    (he : ∀ i, i ∈ IxVM.Consistency.exprRefIdxs e → i ∈ IxVM.Consistency.usedRefIdxs cb)
    (hr : Ingress.RefUsed cb.refs.toList cb.sharing.toList e x) :
    ∃ ci, env.find? (Core.keyOf t x) = some ci := by
  obtain ⟨i, hi | ⟨s, hs, his⟩, href⟩ := hr
  · exact hused i (he i hi) x href
  · have hmem : i ∈ IxVM.Consistency.usedRefIdxs cb := by
      unfold IxVM.Consistency.usedRefIdxs
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hs, his⟩)
    exact hused i hmem x href

/-- Every reference index in a member inductive's type is a used reference index of its block. -/
theorem exprRefIdxs_ind_subset {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    {j : Nat} {ind : Ixon.Inductive}
    (hmuts : cb.info = .muts ms) (hms : ms[j]? = some (.indc ind)) :
    ∀ i, i ∈ IxVM.Consistency.exprRefIdxs ind.typ → i ∈ IxVM.Consistency.usedRefIdxs cb := by
  intro i hi
  unfold IxVM.Consistency.usedRefIdxs
  rw [hmuts]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨.indc ind, ?_, ?_⟩)
  · exact List.mem_of_getElem? (by simpa using hms)
  · simp [IxVM.Consistency.mutRefIdxs, hi]

/-- Every reference index in a member constructor's type is a used reference index of its block. -/
theorem exprRefIdxs_ctor_subset {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    {j k : Nat} {ind : Ixon.Inductive} {ct : Ixon.Constructor}
    (hmuts : cb.info = .muts ms) (hms : ms[j]? = some (.indc ind)) (hct : ind.ctors[k]? = some ct) :
    ∀ i, i ∈ IxVM.Consistency.exprRefIdxs ct.typ → i ∈ IxVM.Consistency.usedRefIdxs cb := by
  intro i hi
  unfold IxVM.Consistency.usedRefIdxs
  rw [hmuts]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨.indc ind, ?_, ?_⟩)
  · exact List.mem_of_getElem? (by simpa using hms)
  · simp only [IxVM.Consistency.mutRefIdxs, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨ct, List.mem_of_getElem? (by simpa using hct), hi⟩

/-- Keying agreement and projection permission on a raw converted expression under
`Core.Ctx.stagedOver ⟨E₀, env', t, lim⟩ env` when all `RefUsed` references are in `env`
and all `blockRecurAddrs` are in `env'`. -/
theorem stagedOver_rawConvExpr_key_perm {E₀ : Ixon.Env} {t : RoleTable} {lim : Option Nat}
    {env env' : Env .anon} {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    {blobs : List (_root_.Address × ByteArray)} {h : Heap F} {bound : Nat}
    {e : Ixon.Expr} {p : SV}
    (hext : EnvExt env env')
    (hused : Decl.UsedRefsStored t env cb)
    (he : ∀ i, i ∈ IxVM.Consistency.exprRefIdxs e → i ∈ IxVM.Consistency.usedRefIdxs cb)
    (hblockStored : ∀ x ∈ Ingress.blockRecurAddrs B ms.toList,
      ∃ ci, env'.find? (Core.keyOf t x) = some ci)
    (raw : Ingress.RawConvExpr cb.refs.toList (Ingress.blockRecurAddrs B ms.toList)
      cb.univs.toList cb.sharing.toList blobs h bound e p) :
    (∀ a, Core.AddrIn h p a →
      (Core.Ctx.stagedOver ⟨E₀, env', t, lim⟩ env).κ (ixAddr a) = Core.keyOf t (ixAddr a)) ∧
    (∀ a, Core.ProjIn h p a →
      Core.ProjPermitted (Core.Ctx.stagedOver ⟨E₀, env', t, lim⟩ env).κ (ixAddr a)) := by
  constructor
  · intro a hin
    rcases raw.addrIn_used a hin with href | hrec
    · obtain ⟨ci, hci⟩ := usedRefsStored_of_refUsed hused he href
      exact Core.Ctx.stagedOver_key_of_find (c := ⟨E₀, env', t, lim⟩) (pre := env) (hext.find hci)
    · obtain ⟨ci, hci⟩ := hblockStored (ixAddr a) hrec
      exact Core.Ctx.stagedOver_key_of_find (c := ⟨E₀, env', t, lim⟩) (pre := env) hci
  · intro a hpin
    obtain ⟨ci, hci⟩ := usedRefsStored_of_refUsed hused he (raw.projIn_used a hpin)
    exact Core.Ctx.stagedOver_projPermitted_of_find (c := ⟨E₀, env', t, lim⟩) (pre := env) hci

/-- Appending constants whose keys are not keys of `projMarker f` preserves
`env.find? (Core.keyOf t (Core.projMarker f)) = none`. -/
theorem find?_projMarker_none_of_append {t : RoleTable} {env : Env .anon}
    {added : List (ConstantInfo .anon)} {f : _root_.Address}
    (hpre : env.find? (Core.keyOf t (Core.projMarker f)) = none)
    (hadded : ∀ ci ∈ added, ci.name ≠ Core.keyOf t (Core.projMarker f)) :
    (⟨added ++ env.consts⟩ : Env .anon).find? (Core.keyOf t (Core.projMarker f)) = none := by
  unfold Env.find? at hpre ⊢
  rw [List.find?_append]
  have hnone : added.find? (fun c => c.name == Core.keyOf t (Core.projMarker f)) = none := by
    rw [List.find?_eq_none]
    intro ci hci
    simp only [beq_iff_eq]
    exact hadded ci hci
  rw [hnone]
  exact hpre

/-- A key of a 32-byte address cannot equal the key of a `projMarker` (whose hash has 33 bytes). -/
theorem keyOf_ne_projMarker_of_size {t : RoleTable} (htwf : t.wf = true)
    {x f : _root_.Address} (hsz : x.hash.size = 32) :
    Core.keyOf t x ≠ Core.keyOf t (Core.projMarker f) := by
  intro h
  have hx := Core.keyOf_inj htwf h
  exact Core.not_isProjMarker_of_size hsz ⟨f, hx⟩

/-- Decomposition of `consBlockInds` into an appended prefix `added` whose elements are exactly
the `.indInfo (cvTas[j]) (blockCapsAt p₁ (base + j) isRec)` in reverse order. -/
theorem consBlockInds_append (p₁ : BlockShape .anon) (isRec : Bool) :
    ∀ (cvs : List (ConstantVal .anon)) (base : Nat) (env : Env .anon),
      ∃ added : List (ConstantInfo .anon),
        consBlockInds p₁ isRec cvs base env = ⟨added ++ env.consts⟩ ∧
        added.map (·.name) = (cvs.map (·.name)).reverse ∧
        (∀ ci ∈ added, ∃ j, ∃ hj : j < cvs.length,
          ci = .indInfo (cvs[j]'hj) (blockCapsAt p₁ (base + j) isRec)) ∧
        (∀ j (hj : j < cvs.length),
          ConstantInfo.indInfo (cvs[j]'hj) (blockCapsAt p₁ (base + j) isRec) ∈ added)
  | [], _, env => ⟨[], rfl, rfl, (fun _ h => nomatch h), (fun _ hj => nomatch hj)⟩
  | cv :: rest, base, env => by
    obtain ⟨ad, hEq, hNames, hAll, hMem⟩ :=
      consBlockInds_append p₁ isRec rest (base + 1) ⟨.indInfo cv (blockCapsAt p₁ base isRec) :: env.consts⟩
    refine ⟨ad ++ [.indInfo cv (blockCapsAt p₁ base isRec)], ?_, ?_, ?_, ?_⟩
    · simpa [consBlockInds, List.append_assoc] using hEq
    · simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_cons, hNames]
      rfl
    · intro ci hci
      rcases List.mem_append.mp hci with h1 | h2
      · obtain ⟨j, hj, rfl⟩ := hAll ci h1
        exact ⟨j + 1, Nat.succ_lt_succ hj, by
          show ConstantInfo.indInfo (rest[j]'hj) (blockCapsAt p₁ (base + 1 + j) isRec) =
            ConstantInfo.indInfo (rest[j]'hj) (blockCapsAt p₁ (base + (j + 1)) isRec)
          rw [show base + 1 + j = base + (j + 1) by omega]⟩
      · simp only [List.mem_singleton] at h2
        exact ⟨0, Nat.zero_lt_succ _, by simpa using h2⟩
    · intro j hj
      cases j with
      | zero => exact List.mem_append_right _ (List.mem_singleton_self _)
      | succ j' =>
        have h1 := hMem j' (Nat.lt_of_succ_lt_succ hj)
        exact List.mem_append_left _ (by
          simpa only [List.getElem_cons_succ, show base + 1 + j' = base + (j' + 1) by omega] using h1)

/-- Every address in `Ingress.blockRecurAddrs B ms.toList` is stored in `env₁` after
`consBlockInds` when `cvTas` names match `keyOf t (iprjAddr B j)`. -/
theorem blockRecurAddrs_stored_of_consBlockInds {t : RoleTable} {env : Env .anon}
    {B : _root_.Address} {ms : Array Ixon.MutConst}
    {p₁ : BlockShape .anon} {isRec : Bool} {cvTas : List (ConstantVal .anon)}
    (hlen : cvTas.length = ms.size)
    (hindcs : ∀ m ∈ ms.toList, ∃ ind, m = .indc ind)
    (hmemAddr : ∀ j (hj : j < cvTas.length),
      (cvTas[j]'hj).name = Core.keyOf t (Core.iprjAddr B j)) :
    ∀ x ∈ Ingress.blockRecurAddrs B ms.toList,
      ∃ ci, (consBlockInds p₁ isRec cvTas 0 env).find? (Core.keyOf t x) = some ci := by
  intro x hx
  rw [Ingress.blockRecurAddrs_eq_mapIdx] at hx
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
  rw [List.getElem?_mapIdx] at hj
  cases hm : ms.toList[j]? with
  | none => rw [hm] at hj; cases hj
  | some m0 =>
    rw [hm] at hj
    obtain ⟨ind, rfl⟩ := hindcs m0 (List.mem_of_getElem? hm)
    simp only [Option.map_some, Option.some.injEq] at hj
    have hjLt : j < cvTas.length := by
      rw [hlen, ← Array.length_toList]
      exact (List.getElem?_eq_some_iff.mp hm).1
    have hname : (cvTas[j]'hjLt).name = Core.keyOf t x := by
      rw [← hj]
      exact hmemAddr j hjLt
    have hmemC : (ConstantInfo.indInfo (cvTas[j]'hjLt) (blockCapsAt p₁ j isRec)) ∈
        (consBlockInds p₁ isRec cvTas 0 env).consts := by
      obtain ⟨added, hEq, _, _, hMem⟩ := consBlockInds_append p₁ isRec cvTas 0 env
      rw [hEq]
      exact List.mem_append_left _ (by simpa only [Nat.zero_add] using hMem j hjLt)
    have hSome : ((consBlockInds p₁ isRec cvTas 0 env).find? (Core.keyOf t x)).isSome = true := by
      unfold Env.find?
      rw [List.find?_isSome]
      exact ⟨.indInfo (cvTas[j]'hjLt) (blockCapsAt p₁ j isRec), hmemC, beq_iff_eq.mpr hname⟩
    exact Option.isSome_iff_exists.mp hSome

/-! ## Section 2: Stage 1→2 `ScopedLoadFacts` Lift Across `consBlockInds` (`env → env₁`) -/

/-- Staged-over rekeying of `LoadedReads.get_ci_iprj_canon` from `Core.keyOf t` to
`(Core.Ctx.stagedOver ⟨E, env', t, lim⟩ env).κ`. -/
theorem get_ci_iprj_canon_stagedOver {t : RoleTable} (ht : t.check = .ok ()) (htwf : t.wf = true)
    {E : Ixon.Env} {env env' : Env .anon} {lim : Option Nat} {cs : List (Call F)}
    (hext : EnvExt env env')
    (hnc : ¬ View.HashedCollision { env := E } [] cs) (hbound : Bounded cs)
    {a : Bytes.Address} {addr ptr : SV} {h h' : Heap F}
    (ha : Bytes.RepAddressRef addrTy h a addr)
    (ev : ObsFn W "Ingress::get_ci" [addr] h ptr h' cs) {c cb : Ixon.Constant}
    {p : Ixon.InductiveProj} {ms : Array Ixon.MutConst} {ind : Ixon.Inductive}
    (hrec : recordOf E (ixAddr a) = some c) (hinfo : c.info = .iPrj p)
    (hblock : recordOf E p.block = some cb) (hmuts : cb.info = .muts ms)
    (hmem : ms[p.idx.toNat]? = some (.indc ind))
    (hused : Decl.UsedRefsStored t env cb)
    (hblockStored : ∀ x ∈ Ingress.blockRecurAddrs p.block ms.toList,
      ∃ ci, env'.find? (Core.keyOf t x) = some ci)
    (hselfStored : ∃ ci, env'.find? (Core.keyOf t (ixAddr a)) = some ci)
    {ty₀ : Expr .anon}
    (hty : (exprReader t (fun x => E.blobs.get? x) cb id
      (blockSelf t p.block ms)).read ind.typ = .ok ty₀)
    (hty_lbb : ty₀.looseBVarsBounded 0 = true)
    (hty_def : ty₀.allLevelParamsDefined (List.range ind.lvls.toNat) = true) :
    ixAddr a = memberAddr p.block p.idx.toNat (.indc ind) ∧
    ∃ ty' : Expr .anon,
      LoadedReads.canonAnn cb (List.range ind.lvls.toNat)
        ((Ingress.mutsRootOffset ms.toList p.idx.toNat : Nat) : F) ind.typ ty₀ = some ty' ∧
      Annotates ty' ty₀ ∧
      ∀ caps : IndCaps .anon,
        Core.CIPtrRep (Core.Ctx.stagedOver ⟨E, env', t, lim⟩ env).κ h' ptr
          (.indInfo ⟨Core.keyOf t (ixAddr a), List.range ind.lvls.toNat, ty'⟩ caps) := by
  obtain ⟨haMem, ty', hcan, hann, hrepKey, _⟩ :=
    LoadedReads.get_ci_iprj_canon ht hnc hbound ha ev hrec hinfo hblock hmuts hmem hty hty_lbb hty_def
  obtain ⟨rawBytes, c', hh, haddr, hex, _, hres⟩ := Ingress.get_ci_block_trace_spec hbound ha ev
  obtain ⟨lc, hget, hdec⟩ := LoadedReads.recordOf_inv hrec
  have hb : rawBytes = lc.rawBytes := Core.load_escape hget hnc rawBytes hh haddr
  have hcEq : c = c' := by rw [hb, hdec] at hex; exact Except.ok.inj hex
  subst hcEq
  simp only [Ingress.GetCIBlockTraceResult, hinfo] at hres
  obtain ⟨_, blkBytes, cb', ms', ind', blobs, _, _, v, hhB, haB, hexB, hcb, hms, _, _, _, hld,
    hraw, _⟩ := hres
  obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hblock
  have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB hnc blkBytes hhB haB
  have hcbEq : cb = cb' := by rw [hbB, hdecB] at hexB; exact Except.ok.inj hexB
  subst hcbEq
  have hmsEq : ms = ms' := Ixon.ConstantInfo.muts.inj (hmuts.symm.trans hcb)
  subst hmsEq
  have hindEq : ind = ind' := Ixon.MutConst.indc.inj (Option.some.inj (hmem.symm.trans (by simpa using hms)))
  subst hindEq
  obtain ⟨_, _, _, _, _, tyP, _, _, _, _, hshape, hrawTy⟩ := hraw
  rw [hshape] at hld
  have ⟨hagree, hperm⟩ := stagedOver_rawConvExpr_key_perm (E₀ := E) (lim := lim) hext hused
    (exprRefIdxs_ind_subset hmuts hmem) hblockStored hrawTy
  refine ⟨haMem, ty', hcan, hann, fun caps => ?_⟩
  have hκEq : keyOf t = Core.keyOf t := funext (fun x => (LoadedReads.keyOf_eq t x).symm)
  refine ciPtrRep_induct_rekey (hκEq ▸ hrepKey caps) hld ?_ hagree (fun x hp _ => hperm x hp)
  intro x hx
  have hxa : ixAddr a = x := Core.keyOf_inj htwf hx
  rw [← hxa]
  obtain ⟨ci, hci⟩ := hselfStored
  exact Core.Ctx.stagedOver_key_of_find (c := ⟨E, env', t, lim⟩) (pre := env) hci

/-- Staged-over rekeying of `LoadedReads.get_ci_iprj_load_canon` from `Core.keyOf t` to
`(Core.Ctx.stagedOver ⟨E, env', t, lim⟩ env).κ`. -/
theorem get_ci_iprj_load_canon_stagedOver {t : RoleTable} (ht : t.check = .ok ()) (htwf : t.wf = true)
    {E : Ixon.Env} {env env' : Env .anon} {lim : Option Nat} {cs : List (Call F)}
    (hext : EnvExt env env')
    (hnc : ¬ View.HashedCollision { env := E } [] cs) (hbound : Bounded cs)
    {b : Bytes.Address} {blkArg ptr : SV} {i : F} {h h' : Heap F}
    (hb : Bytes.RepAddressRef addrTy h b blkArg)
    (ev : ObsFn W "Ingress::get_ci_iprj" [blkArg, .field i] h ptr h' cs)
    {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {ind : Ixon.Inductive}
    (hblock : recordOf E (ixAddr b) = some cb) (hmuts : cb.info = .muts ms)
    (hmem : ms[ZMod.val i]? = some (.indc ind))
    (hused : Decl.UsedRefsStored t env cb)
    (hblockStored : ∀ x ∈ Ingress.blockRecurAddrs (ixAddr b) ms.toList,
      ∃ ci, env'.find? (Core.keyOf t x) = some ci)
    (hselfStored : ∃ ci, env'.find? (Core.keyOf t (Core.iprjAddr (ixAddr b) (ZMod.val i))) = some ci)
    {ty₀ : Expr .anon}
    (hty : (exprReader t (fun x => E.blobs.get? x) cb id
      (blockSelf t (ixAddr b) ms)).read ind.typ = .ok ty₀)
    (hty_lbb : ty₀.looseBVarsBounded 0 = true)
    (hty_def : ty₀.allLevelParamsDefined (List.range ind.lvls.toNat) = true) :
    ∃ ty' : Expr .anon,
      LoadedReads.canonAnn cb (List.range ind.lvls.toNat)
        ((Ingress.mutsRootOffset ms.toList (ZMod.val i) : Nat) : F) ind.typ ty₀ = some ty' ∧
      Annotates ty' ty₀ ∧
      ∀ caps : IndCaps .anon,
        Core.CIPtrRep (Core.Ctx.stagedOver ⟨E, env', t, lim⟩ env).κ h' ptr
          (.indInfo ⟨Core.keyOf t (Core.iprjAddr (ixAddr b) (ZMod.val i)),
            List.range ind.lvls.toNat, ty'⟩ caps) := by
  obtain ⟨ty', hcan, hann, hrepKey, _⟩ :=
    LoadedReads.get_ci_iprj_load_canon ht hnc hbound hb ev hblock hmuts hmem hty hty_lbb hty_def
  obtain ⟨-, -, blkBytes, cb', ms', ind', blobs, v, hhB, haB, hexB, _, hcb, hms, _, hld,
    hraw, _, _, _, _, _⟩ := Ingress.get_ci_iprj_origin_spec hbound hb ev
  obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hblock
  have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB hnc blkBytes hhB haB
  have hcbEq : cb = cb' := by rw [hbB, hdecB] at hexB; exact Except.ok.inj hexB
  subst hcbEq
  have hmsEq : ms = ms' := Ixon.ConstantInfo.muts.inj (hmuts.symm.trans hcb)
  subst hmsEq
  have hindEq : ind = ind' := Ixon.MutConst.indc.inj (Option.some.inj (hmem.symm.trans (by simpa using hms)))
  subst hindEq
  obtain ⟨_, _, _, _, _, tyP, _, _, _, _, hshape, hrawTy⟩ := hraw
  rw [hshape] at hld
  have ⟨hagree, hperm⟩ := stagedOver_rawConvExpr_key_perm (E₀ := E) (lim := lim) hext hused
    (exprRefIdxs_ind_subset hmuts hmem) hblockStored hrawTy
  refine ⟨ty', hcan, hann, fun caps => ?_⟩
  refine ciPtrRep_induct_rekey (hrepKey caps) hld ?_ hagree (fun x hp _ => hperm x hp)
  intro x hx
  have hxa := Core.keyOf_inj htwf hx
  rw [← hxa]
  obtain ⟨ci, hci⟩ := hselfStored
  exact Core.Ctx.stagedOver_key_of_find (c := ⟨E, env', t, lim⟩) (pre := env) hci

/-- Staged-over rekeying of `LoadedReads.get_ci_cprj_load_canon` to an existential `CIPtrRep`
(used at Stage 1 before constructors are installed). -/
theorem get_ci_cprj_load_canon_stagedOver_exists {t : RoleTable} (ht : t.check = .ok ())
    {E : Ixon.Env} {env env' : Env .anon} {lim : Option Nat} {cs : List (Call F)}
    (hext : EnvExt env env')
    (hnc : ¬ View.HashedCollision { env := E } [] cs) (hbound : Bounded cs)
    {b : Bytes.Address} {blkArg ptr : SV} {i j : F} {h h' : Heap F}
    (hb : Bytes.RepAddressRef addrTy h b blkArg)
    (ev : ObsFn W "Ingress::get_ci_cprj" [blkArg, .field i, .field j] h ptr h' cs)
    {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {ind : Ixon.Inductive} {ct : Ixon.Constructor}
    (hblock : recordOf E (ixAddr b) = some cb) (hmuts : cb.info = .muts ms)
    (hmem : ms[ZMod.val i]? = some (.indc ind)) (hct : ind.ctors[ZMod.val j]? = some ct)
    (hcidx : ct.cidx.toNat = ZMod.val j)
    (hused : Decl.UsedRefsStored t env cb)
    (hblockStored : ∀ x ∈ Ingress.blockRecurAddrs (ixAddr b) ms.toList,
      ∃ ci, env'.find? (Core.keyOf t x) = some ci)
    {ty₀ : Expr .anon}
    (hty : (exprReader t (fun x => E.blobs.get? x) cb id
      (blockSelf t (ixAddr b) ms)).read ct.typ = .ok ty₀)
    (hty_lbb : ty₀.looseBVarsBounded 0 = true)
    (hty_def : ty₀.allLevelParamsDefined (List.range ct.lvls.toNat) = true) :
    ∃ ci₀, Core.CIPtrRep (Core.Ctx.stagedOver ⟨E, env', t, lim⟩ env).κ h' ptr ci₀ := by
  obtain ⟨ty', _, _, hrepKey, _⟩ :=
    LoadedReads.get_ci_cprj_load_canon ht hnc hbound hb ev hblock hmuts hmem hct hcidx hty hty_lbb hty_def
  obtain ⟨-, -, -, blkBytes, cb', ms', ind', ct', blobs, v, hhB, haB, hexB, _, hcb, hms, hcts,
    _, hld, hraw, _, _, _, _, _⟩ := Ingress.get_ci_cprj_origin_spec hbound hb ev
  obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hblock
  have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB hnc blkBytes hhB haB
  have hcbEq : cb = cb' := by rw [hbB, hdecB] at hexB; exact Except.ok.inj hexB
  subst hcbEq
  have hmsEq : ms = ms' := Ixon.ConstantInfo.muts.inj (hmuts.symm.trans hcb)
  subst hmsEq
  have hindEq : ind = ind' := Ixon.MutConst.indc.inj (Option.some.inj (hmem.symm.trans (by simpa using hms)))
  subst hindEq
  have hctEq : ct = ct' := Option.some.inj (hct.symm.trans (by simpa using hcts))
  subst hctEq
  obtain ⟨_, _, _, _, _, tyP, _, _, _, _, hshape, hrawTy⟩ := hraw
  rw [hshape] at hld
  have ⟨hagree, hperm⟩ := stagedOver_rawConvExpr_key_perm (E₀ := E) (lim := lim) hext hused
    (exprRefIdxs_ctor_subset hmuts hmem hct) hblockStored hrawTy
  exact ciPtrRep_ctor_rekey_exists hrepKey hld hagree (fun x hp _ => hperm x hp)

/-- Staged-over rekeying of `LoadedReads.get_ci_cprj_load_canon` preserving the constructor's
exact `ConstantInfo` once stored in `env'`. -/
theorem get_ci_cprj_load_canon_stagedOver {t : RoleTable} (ht : t.check = .ok ()) (htwf : t.wf = true)
    {E : Ixon.Env} {env env' : Env .anon} {lim : Option Nat} {cs : List (Call F)}
    (hext : EnvExt env env')
    (hnc : ¬ View.HashedCollision { env := E } [] cs) (hbound : Bounded cs)
    {b : Bytes.Address} {blkArg ptr : SV} {i j : F} {h h' : Heap F}
    (hb : Bytes.RepAddressRef addrTy h b blkArg)
    (ev : ObsFn W "Ingress::get_ci_cprj" [blkArg, .field i, .field j] h ptr h' cs)
    {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {ind : Ixon.Inductive} {ct : Ixon.Constructor}
    (hblock : recordOf E (ixAddr b) = some cb) (hmuts : cb.info = .muts ms)
    (hmem : ms[ZMod.val i]? = some (.indc ind)) (hct : ind.ctors[ZMod.val j]? = some ct)
    (hcidx : ct.cidx.toNat = ZMod.val j)
    (hused : Decl.UsedRefsStored t env cb)
    (hblockStored : ∀ x ∈ Ingress.blockRecurAddrs (ixAddr b) ms.toList,
      ∃ ci, env'.find? (Core.keyOf t x) = some ci)
    (hctorStored : ∃ ci, env'.find? (Core.keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) (ZMod.val j))) = some ci)
    {ty₀ : Expr .anon}
    (hty : (exprReader t (fun x => E.blobs.get? x) cb id
      (blockSelf t (ixAddr b) ms)).read ct.typ = .ok ty₀)
    (hty_lbb : ty₀.looseBVarsBounded 0 = true)
    (hty_def : ty₀.allLevelParamsDefined (List.range ct.lvls.toNat) = true) :
    ∃ ty' : Expr .anon,
      LoadedReads.canonAnn cb (List.range ct.lvls.toNat)
        (((Ingress.mutsRootOffset ms.toList (ZMod.val i) : Nat) : F) + 1 + ((ZMod.val j : Nat) : F))
        ct.typ ty₀ = some ty' ∧
      Annotates ty' ty₀ ∧
      Core.CIPtrRep (Core.Ctx.stagedOver ⟨E, env', t, lim⟩ env).κ h' ptr
        (.ctorInfo ⟨Core.keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) (ZMod.val j)),
          List.range ct.lvls.toNat, ty'⟩ ct.params.toNat ct.fields.toNat) := by
  obtain ⟨ty', hcan, hann, hrepKey, _⟩ :=
    LoadedReads.get_ci_cprj_load_canon ht hnc hbound hb ev hblock hmuts hmem hct hcidx hty hty_lbb hty_def
  obtain ⟨-, -, -, blkBytes, cb', ms', ind', ct', blobs, v, hhB, haB, hexB, _, hcb, hms, hcts,
    _, hld, hraw, _, _, _, _, _⟩ := Ingress.get_ci_cprj_origin_spec hbound hb ev
  obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hblock
  have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB hnc blkBytes hhB haB
  have hcbEq : cb = cb' := by rw [hbB, hdecB] at hexB; exact Except.ok.inj hexB
  subst hcbEq
  have hmsEq : ms = ms' := Ixon.ConstantInfo.muts.inj (hmuts.symm.trans hcb)
  subst hmsEq
  have hindEq : ind = ind' := Ixon.MutConst.indc.inj (Option.some.inj (hmem.symm.trans (by simpa using hms)))
  subst hindEq
  have hctEq : ct = ct' := Option.some.inj (hct.symm.trans (by simpa using hcts))
  subst hctEq
  obtain ⟨_, _, _, _, _, tyP, _, _, _, _, hshape, hrawTy⟩ := hraw
  rw [hshape] at hld
  have ⟨hagree, hperm⟩ := stagedOver_rawConvExpr_key_perm (E₀ := E) (lim := lim) hext hused
    (exprRefIdxs_ctor_subset hmuts hmem hct) hblockStored hrawTy
  refine ⟨ty', hcan, hann, ciPtrRep_ctor_rekey hrepKey hld ?_ hagree (fun x hp _ => hperm x hp)⟩
  intro x hx
  have hxa := Core.keyOf_inj htwf hx
  rw [← hxa]
  obtain ⟨ci, hci⟩ := hctorStored
  exact Core.Ctx.stagedOver_key_of_find (c := ⟨E, env', t, lim⟩) (pre := env) hci

/-- Staged-over rekeying of `LoadedReads.get_ci_cprj_canon` preserving the constructor's exact
`ConstantInfo` once stored in `env'`. -/
theorem get_ci_cprj_canon_stagedOver {t : RoleTable} (ht : t.check = .ok ()) (htwf : t.wf = true)
    {E : Ixon.Env} {env env' : Env .anon} {lim : Option Nat} {cs : List (Call F)}
    (hext : EnvExt env env')
    (hnc : ¬ View.HashedCollision { env := E } [] cs) (hbound : Bounded cs)
    {a : Bytes.Address} {addr ptr : SV} {h h' : Heap F}
    (ha : Bytes.RepAddressRef addrTy h a addr)
    (ev : ObsFn W "Ingress::get_ci" [addr] h ptr h' cs) {c cb : Ixon.Constant}
    {p : Ixon.ConstructorProj} {ms : Array Ixon.MutConst} {ind : Ixon.Inductive}
    {ct : Ixon.Constructor}
    (hrec : recordOf E (ixAddr a) = some c) (hinfo : c.info = .cPrj p)
    (hblock : recordOf E p.block = some cb) (hmuts : cb.info = .muts ms)
    (hmem : ms[p.idx.toNat]? = some (.indc ind)) (hct : ind.ctors[p.cidx.toNat]? = some ct)
    (hcidx : ct.cidx.toNat = p.cidx.toNat)
    (hused : Decl.UsedRefsStored t env cb)
    (hblockStored : ∀ x ∈ Ingress.blockRecurAddrs p.block ms.toList,
      ∃ ci, env'.find? (Core.keyOf t x) = some ci)
    (hctorStored : ∃ ci, env'.find? (Core.keyOf t (ixAddr a)) = some ci)
    {ty₀ : Expr .anon}
    (hty : (exprReader t (fun x => E.blobs.get? x) cb id
      (blockSelf t p.block ms)).read ct.typ = .ok ty₀)
    (hty_lbb : ty₀.looseBVarsBounded 0 = true)
    (hty_def : ty₀.allLevelParamsDefined (List.range ct.lvls.toNat) = true) :
    ixAddr a = ctorAddr p.block p.idx.toNat p.cidx.toNat ∧
    ∃ ty' : Expr .anon,
      LoadedReads.canonAnn cb (List.range ct.lvls.toNat)
        (((Ingress.mutsRootOffset ms.toList p.idx.toNat : Nat) : F) + 1 + ((p.cidx.toNat : Nat) : F))
        ct.typ ty₀ = some ty' ∧
      Annotates ty' ty₀ ∧
      Core.CIPtrRep (Core.Ctx.stagedOver ⟨E, env', t, lim⟩ env).κ h' ptr
        (.ctorInfo ⟨Core.keyOf t (ixAddr a), List.range ct.lvls.toNat, ty'⟩
          ct.params.toNat ct.fields.toNat) := by
  obtain ⟨haCtor, ty', hcan, hann, hrepKey, _⟩ :=
    LoadedReads.get_ci_cprj_canon ht hnc hbound ha ev hrec hinfo hblock hmuts hmem hct hcidx hty hty_lbb hty_def
  obtain ⟨rawBytes, c', hh, haddr, hex, _, hres⟩ := Ingress.get_ci_block_trace_spec hbound ha ev
  obtain ⟨lc, hget, hdec⟩ := LoadedReads.recordOf_inv hrec
  have hb : rawBytes = lc.rawBytes := Core.load_escape hget hnc rawBytes hh haddr
  have hcEq : c = c' := by rw [hb, hdec] at hex; exact Except.ok.inj hex
  subst hcEq
  simp only [Ingress.GetCIBlockTraceResult, hinfo] at hres
  obtain ⟨_, _, blkBytes, cb', ms', ind', ct', blobs, _, _, v, hhB, haB, hexB, hcb, hms, hcts,
    _, _, _, hld, hraw, _⟩ := hres
  obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hblock
  have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB hnc blkBytes hhB haB
  have hcbEq : cb = cb' := by rw [hbB, hdecB] at hexB; exact Except.ok.inj hexB
  subst hcbEq
  have hmsEq : ms = ms' := Ixon.ConstantInfo.muts.inj (hmuts.symm.trans hcb)
  subst hmsEq
  have hindEq : ind = ind' := Ixon.MutConst.indc.inj (Option.some.inj (hmem.symm.trans (by simpa using hms)))
  subst hindEq
  have hctEq : ct = ct' := Option.some.inj (hct.symm.trans (by simpa using hcts))
  subst hctEq
  obtain ⟨_, _, _, _, _, tyP, _, _, _, _, hshape, hrawTy⟩ := hraw
  rw [hshape] at hld
  have ⟨hagree, hperm⟩ := stagedOver_rawConvExpr_key_perm (E₀ := E) (lim := lim) hext hused
    (exprRefIdxs_ctor_subset hmuts hmem hct) hblockStored hrawTy
  have hκEq : keyOf t = Core.keyOf t := funext (fun x => (LoadedReads.keyOf_eq t x).symm)
  refine ⟨haCtor, ty', hcan, hann,
    ciPtrRep_ctor_rekey (hκEq ▸ hrepKey) hld ?_ hagree (fun x hp _ => hperm x hp)⟩
  intro x hx
  have hxa := Core.keyOf_inj htwf hx
  rw [← hxa]
  obtain ⟨ci, hci⟩ := hctorStored
  exact Core.Ctx.stagedOver_key_of_find (c := ⟨E, env', t, lim⟩) (pre := env) hci

/-- Multi-member former-stage load facts on the newly staged inductive constants `added`.
Generalizes `Decl.FormerLoads` from a single former to an arbitrary block of formers. -/
structure BlockFormerLoads (c : Core.Ctx) (added : List (ConstantInfo .anon)) : Prop where
  getCI : ∀ (addr ptr : SV) (h h' : Heap F) (cs : List (Call F)) (a : Bytes.Address)
      (ci : ConstantInfo .anon),
    ci ∈ added →
    ObsFn W "Ingress::get_ci" [addr] h ptr h' cs → Core.Good c cs →
    Bytes.RepAddressRef addrTy h a addr → Core.keyOf c.t (ixAddr a) = ci.name →
    Core.CIPtrRep (Core.Ctx.stagedOver ⟨c.E, ⟨added ++ c.env.consts⟩, c.t, c.lim⟩ c.env).κ h' ptr ci
  getIprj : ∀ (bp ptr : SV) (i : F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (ci : ConstantInfo .anon),
    ci ∈ added →
    ObsFn W "Ingress::get_ci_iprj" [bp, .field i] h ptr h' cs → Core.Good c cs →
    Bytes.RepAddressRef addrTy h b bp →
    Core.keyOf c.t (Core.iprjAddr (ixAddr b) (ZMod.val i)) = ci.name →
    Core.CIPtrRep (Core.Ctx.stagedOver ⟨c.E, ⟨added ++ c.env.consts⟩, c.t, c.lim⟩ c.env).κ h' ptr ci
  getCprj : ∀ (bp ptr : SV) (i j : F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (ci : ConstantInfo .anon),
    ci ∈ added →
    ObsFn W "Ingress::get_ci_cprj" [bp, .field i, .field j] h ptr h' cs → Core.Good c cs →
    Bytes.RepAddressRef addrTy h b bp →
    Core.keyOf c.t (Core.iprjAddr (ixAddr b) (ZMod.val i)) = ci.name →
    ∃ ci₀, Core.CIPtrRep (Core.Ctx.stagedOver ⟨c.E, ⟨added ++ c.env.consts⟩, c.t, c.lim⟩ c.env).κ h' ptr ci₀
  inductRecord : ∀ (addr ptr : SV) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (nl ty np ni nc u blk idx : SV) (ci : ConstantInfo .anon),
    ci ∈ added →
    ObsFn W "Ingress::get_ci" [addr] h ptr h' cs → Core.Good c cs →
    Bytes.RepAddressRef addrTy h a addr → Core.keyOf c.t (ixAddr a) = ci.name →
    loadValue h' ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, idx]) →
    ∃ (cm : Ixon.Constant) (b : Bytes.Address) (i : F),
      Ix.Cert.recordAt c.E (ixAddr a) = some cm ∧ Bytes.RepAddressRef addrTy h' b blk ∧
      idx = .field i ∧ cm.info = .iPrj ⟨(ZMod.val i).toUInt64, ixAddr b⟩
  inductBlock : ∀ (addr ptr : SV) (h h' : Heap F) (cs : List (Call F))
      (a b : Bytes.Address) (nl ty np ni nc u blk : SV) (i : F) (ci : ConstantInfo .anon),
    ci ∈ added →
    ObsFn W "Ingress::get_ci" [addr] h ptr h' cs → Core.Good c cs →
    Bytes.RepAddressRef addrTy h a addr → Core.keyOf c.t (ixAddr a) = ci.name →
    loadValue h' ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h' b blk →
    ∃ (cb : Ixon.Constant) (xs : Array Ixon.MutConst) (ind : Ixon.Inductive),
      Ix.Cert.recordAt c.E (ixAddr b) = some cb ∧ cb.info = .muts xs ∧
      xs[ZMod.val i]? = some (.indc ind)
  unitLikeRaw : ∀ (ap ptr : SV) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (nl ty u blk : SV) (p i : F) (b : Bytes.Address)
      (cvF : ConstantVal .anon) (caps : IndCaps .anon),
    ConstantInfo.indInfo cvF caps ∈ added →
    ObsFn W "Ingress::get_ci" [ap] h ptr h' cs → Core.Good c cs →
    Bytes.RepAddressRef addrTy h a ap → Core.keyOf c.t (ixAddr a) = cvF.name →
    loadValue h' ptr = .ok (.construct kciEnum "Induct"
      [nl, ty, .field p, .field 0, .field 1, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h' b blk → Core.FewInductives c (ixAddr b) →
    Core.ZeroFieldCtorLoad (Core.Ctx.stagedOver ⟨c.E, ⟨added ++ c.env.consts⟩, c.t, c.lim⟩ c.env) b i →
    Core.NonrecursiveLoad (Core.Ctx.stagedOver ⟨c.E, ⟨added ++ c.env.consts⟩, c.t, c.lim⟩ c.env) a →
    caps.unitlike = true ∧ caps.unitParams = ZMod.val p ∧
      (reservedBasisNames.contains cvF.name = false ∨
        (ZMod.val p = 0 ∧ ∀ us, isUnitLikeTy ⟨added ++ c.env.consts⟩ (.const cvF.name us) = true))

private theorem find?_append_split {env : Env .anon} {added : List (ConstantInfo .anon)}
    {k : KKey} {y : ConstantInfo .anon}
    (hf : (⟨added ++ env.consts⟩ : Env .anon).find? k = some y) :
    (y ∈ added ∧ y.name = k) ∨ ((∀ ci ∈ added, ci.name ≠ k) ∧ env.find? k = some y) := by
  unfold Env.find? at hf ⊢
  rw [List.find?_append] at hf
  cases ha : added.find? (fun c => c.name == k) with
  | some c =>
    rw [ha] at hf
    change some c = some y at hf
    injection hf with hcy; subst hcy
    exact Or.inl ⟨List.mem_of_find?_eq_some ha, beq_iff_eq.mp (by simpa using List.find?_some ha)⟩
  | none =>
    rw [ha] at hf
    change env.consts.find? (fun c => c.name == k) = some y at hf
    refine Or.inr ⟨fun ci hci heq => ?_, hf⟩
    have hnone := List.find?_eq_none.mp ha ci hci
    exact hnone (beq_iff_eq.mpr heq)

private theorem find?_append_of_mem_nodup {env : Env .anon} {added : List (ConstantInfo .anon)}
    (hnd : (added.map (·.name)).Nodup) {ci : ConstantInfo .anon} (hci : ci ∈ added) :
    (⟨added ++ env.consts⟩ : Env .anon).find? ci.name = some ci := by
  unfold Env.find?
  rw [List.find?_append]
  have hmem : ∃ c, added.find? (fun x => x.name == ci.name) = some c :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨ci, hci, beq_iff_eq.mpr rfl⟩)
  obtain ⟨c, hc⟩ := hmem
  rw [hc]
  change some c = some ci
  congr 1
  have hcMem := List.mem_of_find?_eq_some hc
  have hcEq : c.name = ci.name := beq_iff_eq.mp (by simpa using List.find?_some hc)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcMem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hci
  have hij : i = j := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hnd i j (by simpa using hi) (by simpa using hj) hlt
        (by simpa using hcEq)
    · exact List.pairwise_iff_getElem.mp hnd j i (by simpa using hj) (by simpa using hi) hgt
        (by simpa using hcEq.symm)
  subst hij; rfl

/-- **Stage 1→2 abstract `ScopedLoadFacts` lift across `consBlockInds`**: lifts
`Core.ScopedLoadFacts c.stored` to `Core.ScopedLoadFacts (c₁.stagedOver c.env)` when `added`
consists solely of fresh `.indInfo` entries with distinct keys of 32-byte addresses whose
projection markers are fresh in `c.env`. -/
theorem stagedLoads_consBlockInds {c : Core.Ctx} {added : List (ConstantInfo .anon)}
    (h₁ : Core.ScopedLoadFacts c.stored)
    (htwf : c.t.wf = true)
    (hext : EnvExt c.env ⟨added ++ c.env.consts⟩)
    (hnd : (added.map (·.name)).Nodup)
    (hfresh : ∀ ci ∈ added, c.env.find? ci.name = none)
    (honlyInd : ∀ ci ∈ added, ∃ cv caps f,
      ci = .indInfo cv caps ∧ cv.name = Core.keyOf c.t f ∧
      c.env.find? (Core.keyOf c.t (Core.projMarker f)) = none ∧ f.hash.size = 32)
    (heta : Decl.EtaStable c.env)
    (hformers : BlockFormerLoads c added) :
    Core.ScopedLoadFacts (Core.Ctx.stagedOver ⟨c.E, ⟨added ++ c.env.consts⟩, c.t, c.lim⟩ c.env) := by
  let c₁ : Core.Ctx := ⟨c.E, ⟨added ++ c.env.consts⟩, c.t, c.lim⟩
  let cS₁ : ScopedCtx := c₁.stagedOver c.env
  have keep : ∀ x, c.stored.κ x ≠ Core.unresolvedKey → cS₁.κ x = c.stored.κ x := fun x hx =>
    Decl.stagedOver_keep (c₁ := c) (c₂ := c₁) (pre₁ := c.env) (pre₂ := c.env)
      rfl (fun hf => ⟨_, hext.find hf⟩) (fun hf => ⟨_, hf⟩) x hx
  have storedNe : ∀ {x : _root_.Address} {ci : ConstantInfo .anon},
      c.env.find? (c.stored.κ x) = some ci → ci.name ≠ Core.unresolvedKey := fun hf => by
    rw [Core.WhnfAux.name_of_find hf]; exact h₁.findRes _ _ hf
  have haddedNeUnres : ∀ ci ∈ added, ci.name ≠ Core.unresolvedKey := by
    intro ci hci
    obtain ⟨cv, caps, f, rfl, hfn, _, _⟩ := honlyInd ci hci
    change cv.name ≠ Core.unresolvedKey
    rw [hfn]; exact Core.Resolved.ne
  have haddedNotMarker : ∀ ci ∈ added, ∀ g : _root_.Address,
      ci.name ≠ Core.keyOf c.t (Core.projMarker g) := by
    intro ci hci g
    obtain ⟨cv, caps, f, rfl, hfn, _, hsz⟩ := honlyInd ci hci
    change cv.name ≠ Core.keyOf c.t (Core.projMarker g)
    rw [hfn]
    exact keyOf_ne_projMarker_of_size htwf hsz
  have splitKey : ∀ x, ¬ Core.IsProjMarker x → cS₁.κ x ≠ Core.unresolvedKey →
      (∃ ci ∈ added, Core.keyOf c.t x = ci.name) ∨ c.stored.κ x ≠ Core.unresolvedKey := by
    intro x hm h
    obtain ⟨ci, hci⟩ := Core.Ctx.stagedOver_key_ne (c := c₁) (pre := c.env) h hm
    rcases find?_append_split hci with ⟨hmem, hnm⟩ | ⟨_, hold⟩
    · exact Or.inl ⟨ci, hmem, hnm.symm⟩
    · exact Or.inr (by rw [Core.Ctx.stored_key_of_find hold]; exact Core.Resolved.ne)
  have old : ∀ {x : _root_.Address} {y : ConstantInfo .anon},
      cS₁.env.find? (cS₁.κ x) = some y → y ∉ added →
      c.env.find? (c.stored.κ x) = some y ∧ cS₁.κ x = c.stored.κ x := by
    intro x y hf hnotMem
    rcases find?_append_split hf with ⟨hmem, _⟩ | ⟨_, hfo⟩
    · exact (hnotMem hmem).elim
    · by_cases hr₂ : cS₁.κ x = Core.unresolvedKey
      · exfalso
        have hr₁ : c.stored.κ x = Core.unresolvedKey := by
          by_contra hr
          exact hr ((keep x hr).symm.trans hr₂)
        rw [hr₂, ← hr₁] at hfo
        exact h₁.findRes x y hfo hr₁
      · have e₂ : cS₁.κ x = Core.keyOf c.t x := cS₁.key_eq hr₂
        rw [e₂] at hfo
        have e₁ : c.stored.κ x = Core.keyOf c.t x := Core.Ctx.stored_key_of_find hfo
        exact ⟨by rw [e₁]; exact hfo, e₂.trans e₁.symm⟩
  have ctorOld : ∀ {x : _root_.Address} {cv : ConstantVal .anon} {nP nF : Nat},
      cS₁.env.find? (cS₁.κ x) = some (.ctorInfo cv nP nF) →
      c.env.find? (c.stored.κ x) = some (.ctorInfo cv nP nF) ∧ cS₁.κ x = c.stored.κ x := by
    intro x cv nP nF hf
    refine old hf fun hmem => ?_
    obtain ⟨_, _, _, hEq, _, _, _⟩ := honlyInd _ hmem
    cases hEq
  have projOld : ∀ {k : KKey} {tbl : ProjTable .anon},
      cS₁.env.find? k = some (.projInfo tbl) → c.env.find? k = some (.projInfo tbl) := by
    intro k tbl hf
    rcases find?_append_split hf with ⟨hmem, _⟩ | ⟨_, hold⟩
    · obtain ⟨_, _, _, hEq, _, _, _⟩ := honlyInd _ hmem; cases hEq
    · exact hold
  have notAdded : ∀ {x : _root_.Address}, ¬ Core.IsProjMarker x → c.stored.κ x ≠ Core.unresolvedKey →
      ∀ ci ∈ added, Core.keyOf c.t x ≠ ci.name := by
    intro x hm hr ci hci e
    obtain ⟨ci', hci'⟩ := Core.Ctx.stored_key_ne hr hm
    rw [e, hfresh ci hci] at hci'
    cases hci'
  have addedKey : ∀ {x : _root_.Address} {ci : ConstantInfo .anon},
      ci ∈ added → cS₁.env.find? (cS₁.κ x) = some ci → Core.keyOf c.t x = ci.name := by
    intro x ci hci hf
    have hn : ci.name = cS₁.κ x := Core.WhnfAux.name_of_find hf
    have hr : cS₁.κ x ≠ Core.unresolvedKey := by rw [← hn]; exact haddedNeUnres ci hci
    exact (cS₁.key_eq hr).symm.trans hn.symm
  have addedNoProj : ∀ {x : _root_.Address} {ci : ConstantInfo .anon},
      ci ∈ added → Core.keyOf c.t x = ci.name → ¬ Core.IsProjMarker x →
      ¬ Core.ProjPermitted cS₁.κ x := by
    intro x ci hci hx hm
    obtain ⟨cv, caps, f, rfl, hfn, hmark, _⟩ := honlyInd ci hci
    change Core.keyOf c.t x = cv.name at hx
    have hxf : x = f := Core.keyOf_inj htwf (hx.trans hfn)
    have hpre : c.env.find? (Core.keyOf c.t x) = none := by
      rw [hx]; exact hfresh (.indInfo cv caps) hci
    have hmk : c₁.env.find? (Core.keyOf c.t (Core.projMarker x)) = none :=
      find?_projMarker_none_of_append (hxf ▸ hmark) (fun c' hc' => haddedNotMarker c' hc' x)
    exact Core.Ctx.stagedOver_not_projPermitted (c := c₁) (pre := c.env) hpre hmk
  have addedMember : ∀ {ap ptr : SV} {h h' : Heap F} {cs : List (Call F)}
      {a : Bytes.Address} {nl ty np ni nc u blk : SV} {b : Bytes.Address} {i : F}
      {ci : ConstantInfo .anon},
      ci ∈ added →
      ObsFn W "Ingress::get_ci" [ap] h ptr h' cs → Core.Good c cs →
      Bytes.RepAddressRef addrTy h a ap → Core.keyOf c.t (ixAddr a) = ci.name →
      loadValue h' ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, .field i]) →
      Bytes.RepAddressRef addrTy h' b blk →
      Core.keyOf c.t (Core.iprjAddr (ixAddr b) (ZMod.val i)) = ci.name := by
    intro ap ptr h h' cs a nl ty np ni nc u blk b i ci hci ev good ha hnew hld hb
    obtain ⟨cvF, capsF, _, rfl, _, _, _⟩ := honlyInd ci hci
    obtain ⟨v, hv, hciRep⟩ := hformers.getCI ap ptr h h' cs a _ hci ev good ha hnew
    have hv' := Except.ok.inj (hld.symm.trans hv)
    subst hv'
    obtain ⟨cv, caps', _, _, _, e, -, -, -, -, -, -, -, b', i', hb', hidx, hn⟩ :=
      Core.WhnfAux.ind_inv hciRep
    have e1 : cvF = cv := (ConstantInfo.indInfo.inj e).1
    have hbb : b' = b := Bytes.repAddressRef_inj U32.Goldilocks.compatible hb' hb
    have hii : i = i' := Aiur.Value.field.inj hidx
    rw [hbb, ← hii, ← e1] at hn
    have hr : cS₁.κ (Core.iprjAddr (ixAddr b) (ZMod.val i)) ≠ Core.unresolvedKey := by
      rw [← hn]; exact haddedNeUnres (.indInfo cvF capsF) hci
    exact (cS₁.key_eq hr).symm.trans hn.symm
  have fam : ∀ {b : _root_.Address} {i : Nat}, cS₁.FamAt b i →
      (∀ ci ∈ added, Core.keyOf c.t (Core.iprjAddr b i) ≠ ci.name) → c.stored.FamAt b i := by
    intro b i hfam hne
    rcases hfam with ⟨cv, caps', hf⟩ | ⟨j, cv, nP, nF, hf⟩
    · refine Or.inl ⟨cv, caps', (old hf fun hmem => ?_).1⟩
      exact hne _ hmem (addedKey hmem hf)
    · exact Or.inr ⟨j, cv, nP, nF, (ctorOld hf).1⟩
  have famPerm : ∀ {b : _root_.Address} {i : Nat}, Core.HashedBlockAt c.E b → c.stored.FamAt b i →
      Core.ProjPermitted c.stored.κ (Core.iprjAddr b i) := by
    intro b i hbh hfam
    have hr : c.stored.κ (Core.iprjAddr b i) ≠ Core.unresolvedKey := by
      rcases hfam with ⟨cv, caps', hf⟩ | ⟨j, cv, nP, nF, hf⟩
      · exact h₁.findRes _ _ hf
      · exact h₁.ctorIndRes _ _ _ _ _ _ hbh hf
    obtain ⟨ci, hci⟩ := Core.Ctx.stored_key_ne hr (Core.iprjAddr_not_marker _ _)
    exact Core.Ctx.stored_projPermitted_of_find hci
  have good₁ : ∀ {cs : List (Call F)}, Core.CoreGood cS₁ cs → Core.CoreGood c.stored cs :=
    fun g => ⟨g.noCollision, g.bounded, fun _ _ => trivial⟩
  exact
    { getCI := by
        intro addr ptr h h' cs a ev _ res good ha
        rcases splitKey (ixAddr a) (Core.ixAddr_not_marker a) res with ⟨ci, hci, hnew⟩ | hold
        · have hf0 : cS₁.env.find? (Core.keyOf c.t (ixAddr a)) = some ci := by
            rw [hnew]; exact find?_append_of_mem_nodup hnd hci
          refine ⟨ci, ?_, hformers.getCI addr ptr h h' cs a ci hci ev good.raw ha hnew⟩
          rw [cS₁.key_eq res]; exact hf0
        · obtain ⟨ci, hf, hrep⟩ := h₁.getCI addr ptr h h' cs a ev trivial hold (good₁ good) ha
          refine ⟨ci, ?_, hrep.rekey_mono keep (storedNe hf)⟩
          rw [keep _ hold]; exact hext.find hf
      getCprj := by
        intro bp ptr i j h h' cs b ev _ hfam good hb
        by_cases hnew : ∃ ci ∈ added, Core.keyOf c.t (Core.iprjAddr (ixAddr b) (ZMod.val i)) = ci.name
        · obtain ⟨ci, hci, hnm⟩ := hnew
          refine ⟨hformers.getCprj bp ptr i j h h' cs b ci hci ev good.raw hb hnm,
            fun cv nP nF hf => ?_⟩
          exfalso
          obtain ⟨hf₁, -⟩ := ctorOld hf
          exact notAdded (Core.iprjAddr_not_marker _ _)
            (h₁.ctorIndRes _ _ _ _ _ _ (Ingress.hashedBlockAt_of_get_ci_cprj good.raw hb ev) hf₁)
            ci hci hnm
        · push Not at hnew
          obtain ⟨⟨ci₀, hrep₀⟩, hall⟩ :=
            h₁.getCprj bp ptr i j h h' cs b ev trivial (fam hfam hnew) (good₁ good) hb
          refine ⟨hrep₀.rekey_exists keep, fun cv nP nF hf => ?_⟩
          obtain ⟨hf₁, -⟩ := ctorOld hf
          exact (hall cv nP nF hf₁).rekey_mono keep (storedNe hf₁)
      getIprj := by
        intro bp ptr i h h' cs b ev _ hfam good hb
        by_cases hnew : ∃ ci ∈ added, Core.keyOf c.t (Core.iprjAddr (ixAddr b) (ZMod.val i)) = ci.name
        · obtain ⟨ci, hci, hnm⟩ := hnew
          have hf0 : cS₁.env.find? (Core.keyOf c.t (Core.iprjAddr (ixAddr b) (ZMod.val i))) = some ci := by
            rw [hnm]; exact find?_append_of_mem_nodup hnd hci
          have e : cS₁.κ (Core.iprjAddr (ixAddr b) (ZMod.val i)) =
              Core.keyOf c.t (Core.iprjAddr (ixAddr b) (ZMod.val i)) :=
            Core.Ctx.stagedOver_key_of_find (c := c₁) (pre := c.env) hf0
          refine ⟨ci, ?_, hformers.getIprj bp ptr i h h' cs b ci hci ev good.raw hb hnm⟩
          rw [e]; exact hf0
        · push Not at hnew
          obtain ⟨ci, hf, hrep⟩ :=
            h₁.getIprj bp ptr i h h' cs b ev trivial (fam hfam hnew) (good₁ good) hb
          refine ⟨ci, ?_, hrep.rekey_mono keep (storedNe hf)⟩
          rw [keep _ (h₁.findRes _ _ hf)]; exact hext.find hf
      indRecord := h₁.indRecord
      inductRecord := by
        intro addr ptr h h' cs a nl ty np ni nc u blk idx ev _ res good ha hld
        rcases splitKey (ixAddr a) (Core.ixAddr_not_marker a) res with ⟨ci, hci, hnew⟩ | hold
        · exact hformers.inductRecord addr ptr h h' cs a nl ty np ni nc u blk idx ci hci ev good ha hnew hld
        · exact h₁.inductRecord addr ptr h h' cs a nl ty np ni nc u blk idx ev trivial hold good ha hld
      projTables := by
        intro bp ip ptr h h' cs b i ev _ good hb hip hfam hperm
        by_cases hnew : ∃ ci ∈ added, Core.keyOf c.t (Core.iprjAddr (ixAddr b) (ZMod.val i)) = ci.name
        · obtain ⟨ci, hci, hnm⟩ := hnew
          exact absurd hperm (addedNoProj hci hnm (Core.iprjAddr_not_marker _ _))
        · push Not at hnew
          obtain ⟨⟨ci, hf, hrep⟩, htab⟩ :=
            h₁.projTables bp ip ptr h h' cs b i ev trivial good hb hip (fam hfam hnew)
              (famPerm (Ingress.hashedBlockAt_of_proj_ctor good ev hb hip) (fam hfam hnew))
          refine ⟨⟨ci, ?_, hrep.rekey_mono keep (storedNe hf)⟩, ?_⟩
          · rw [keep _ (h₁.findRes _ _ hf)]; exact hext.find hf
          · intro sap sptr nl ty np u blk h1 h2 cs1 s evS gS hsS hldS hbS j cvC nP nF hctor' hbind
            obtain ⟨hc₁, ek⟩ := ctorOld hctor'
            obtain ⟨tbl, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11⟩ :=
              htab sap sptr nl ty np u blk h1 h2 cs1 s evS gS hsS hldS hbS j cvC nP nF hc₁ hbind
            have ei := keep _
              (h₁.ctorIndRes _ _ _ _ _ _ (Ingress.hashedBlockAt_of_proj_ctor good ev hb hip) hc₁)
            refine ⟨tbl, ?_, ?_, ?_, ht4, ht5, ht6, ht7, ?_, ht9, ht10, ht11⟩
            · rw [ei]; exact hext.find ht1
            · rw [ei]; exact ht2
            · rw [ek]; exact ht3
            · intro f' hf'
              obtain ⟨hp, hth⟩ := ht8 f' hf'
              exact ⟨hext.findProj? hp, hth.mono (fun _ _ _ hfind => hext.find hfind)⟩
      projTablesAt := by
        intro bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i evM hall hgM hb _ evG hgG hs hld hblk
          j cvC nP nF hctor' hnF
        obtain ⟨hc₁, ek⟩ := ctorOld hctor'
        have hrI := h₁.ctorIndRes _ _ _ _ _ _
          (Ingress.hashedBlockAt_of_get_ci_induct hgG evG hs hld hblk) hc₁
        obtain ⟨ciI, hciI⟩ := Core.Ctx.stored_key_ne hrI (Core.iprjAddr_not_marker _ _)
        obtain ⟨tbl, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11⟩ :=
          h₁.projTablesAt bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i evM hall hgM hb
            (Core.Ctx.stored_projPermitted_of_find hciI) evG hgG hs hld hblk j cvC nP nF hc₁ hnF
        have ei := keep _ hrI
        refine ⟨tbl, ?_, ?_, ?_, ht4, ht5, ht6, ht7, ?_, ht9, ht10, ht11⟩
        · rw [ei]; exact hext.find ht1
        · rw [ei]; exact ht2
        · rw [ek]; exact ht3
        · intro f' hf'
          obtain ⟨hp, hth⟩ := ht8 f' hf'
          exact ⟨hext.findProj? hp, hth.mono (fun _ _ _ hfind => hext.find hfind)⟩
      unitLike := by
        intro ap ptr h h' cs a nl ty u blk p i b cvT caps' cvC nPc ev good ha hld hb hfT hfew hfC
        obtain ⟨hC₁, -⟩ := ctorOld hfC
        have hnotMem : ConstantInfo.indInfo cvT caps' ∉ added := by
          intro hmem
          exact notAdded (Core.iprjAddr_not_marker _ _)
            (h₁.ctorIndRes _ _ _ _ _ _ (Ingress.hashedBlockAt_of_get_ci_induct good ev ha hld hb) hC₁)
            _ hmem (addedMember hmem ev good ha (addedKey hmem hfT) hld hb)
        obtain ⟨hT₁, eT⟩ := old hfT hnotMem
        obtain ⟨hu1, hu2, hu3⟩ := h₁.unitLike ap ptr h h' cs a nl ty u blk p i b cvT caps' cvC
          nPc ev good ha hld hb hT₁ hfew hC₁
        refine ⟨hu1, hu2, ?_⟩
        rw [eT]
        exact hu3.imp id (fun hr => ⟨hr.1, fun us => hext.isUnitLikeTy_mono (hr.2 us)⟩)
      unitLikeRaw := by
        intro ap ptr h h' cs a nl ty u blk p i b cvT caps' ev _ _ good ha hld hb hfT hfew hz hn
        by_cases hmem : ConstantInfo.indInfo cvT caps' ∈ added
        · have hnm : cvT.name = cS₁.κ (ixAddr a) := Core.WhnfAux.name_of_find hfT
          rw [← hnm]
          exact hformers.unitLikeRaw ap ptr h h' cs a nl ty u blk p i b cvT caps' hmem ev good ha
            (addedKey hmem hfT) hld hb hfew hz hn
        · obtain ⟨hT₁, eT⟩ := old hfT hmem
          obtain ⟨hu1, hu2, hu3⟩ := h₁.unitLikeRaw ap ptr h h' cs a nl ty u blk p i b cvT caps'
            ev trivial (h₁.findRes _ _ hT₁) good ha hld hb hT₁ hfew
            ⟨hz.bp, hz.ptr, hz.before, hz.after, hz.calls, hz.observed, trivial, hz.good,
              hz.blockRep, hz.zeroFields⟩
            ⟨hn.ap, hn.before, hn.after, hn.calls, hn.observed, trivial, hn.good, hn.parentRep⟩
          refine ⟨hu1, hu2, ?_⟩
          rw [eT]
          exact hu3.imp id (fun hr => ⟨hr.1, fun us => hext.isUnitLikeTy_mono (hr.2 us)⟩)
      eta := by
        intro ac b sa i j cvc cvT caps' cnP cnF us l bp ptr nl ty np u blk idx h1 h2 cs1
          hfC hnm hpos ev good hb hld hfT hmod hsort hnz hrec hsa
        obtain ⟨hC₁, eC⟩ := ctorOld hfC
        have hnC : cvc.name = cS₁.κ (ixAddr ac) := Core.WhnfAux.name_of_find hfC
        have hfC' : cS₁.env.find? (cS₁.κ (Core.cprjAddr (ixAddr b) (ZMod.val i) j)) =
            some (.ctorInfo cvc cnP cnF) := by
          rw [← hnm, hnC]; exact hfC
        obtain ⟨hCj, eN⟩ := ctorOld hfC'
        have hrI := h₁.ctorIndRes _ _ _ _ _ _ (Ingress.hashedBlockAt_of_get_ci_iprj good hb ev) hCj
        have hnotMem : ConstantInfo.indInfo cvT caps' ∉ added := fun hmem =>
          notAdded (Core.iprjAddr_not_marker _ _) hrI _ hmem (addedKey hmem hfT)
        obtain ⟨hT₁, eT⟩ := old hfT hnotMem
        obtain ⟨⟨he1, he2, he3, he4, he5⟩, huse⟩ := h₁.eta ac b sa i j cvc cvT caps' cnP cnF us
          l bp ptr nl ty np u blk idx h1 h2 cs1 hC₁ (hnm.trans eN) hpos ev good hb hld hT₁ hmod
          hsort hnz hrec hsa
        refine ⟨⟨he1, by rw [eC]; exact he2, he3, he4, he5⟩, ?_⟩
        rw [eT, eC]
        exact ⟨(hext.towerSlotsAll_eq hT₁ _).trans huse.towers, huse.sort,
          heta _ _ cvT cvc caps' cnP cnF hT₁ he1 he2 hC₁ _ hext, huse.ctorHead_mono hext hC₁⟩
      etaIota := by
        intro pp ptr nl ty u blk h1 h2 cs1 pa b i m cvT cvc caps' cnP cnF us l ev good hpa hld hb
          hfT hfC hmul hrec hsort hnz
        obtain ⟨hC₁, eC⟩ := ctorOld hfC
        have hnotMem : ConstantInfo.indInfo cvT caps' ∉ added := fun hmem =>
          notAdded (Core.iprjAddr_not_marker _ _)
            (h₁.ctorIndRes _ _ _ _ _ _ (Ingress.hashedBlockAt_of_get_ci_induct good ev hpa hld hb) hC₁)
            _ hmem (addedMember hmem ev good hpa (addedKey hmem hfT) hld hb)
        obtain ⟨hT₁, eT⟩ := old hfT hnotMem
        obtain ⟨⟨he1, he2, he3, he4, he5, he6⟩, huse⟩ := h₁.etaIota pp ptr nl ty u blk h1 h2 cs1
          pa b i m cvT cvc caps' cnP cnF us l ev good hpa hld hb hT₁ hC₁ hmul hrec hsort hnz
        refine ⟨⟨he1, by rw [eC]; exact he2, he3, he4, he5, he6⟩, ?_⟩
        rw [eT, eC]
        exact ⟨(hext.towerSlotsAll_eq hT₁ _).trans huse.towers, huse.sort,
          heta _ _ cvT cvc caps' cnP cnF hT₁ he1 he2 hC₁ _ hext, huse.ctorHead_mono hext hC₁⟩
      recordShape := h₁.recordShape
      inductBlock := by
        intro addr ptr h h' cs a b nl ty np ni nc u blk i ev _ res good ha hld hblk
        rcases splitKey (ixAddr a) (Core.ixAddr_not_marker a) res with ⟨ci, hci, hnew⟩ | hold
        · exact hformers.inductBlock addr ptr h h' cs a b nl ty np ni nc u blk i ci hci ev good ha hnew hld hblk
        · exact h₁.inductBlock addr ptr h h' cs a b nl ty np ni nc u blk i ev trivial hold good ha hld hblk
      projCtorTele := by
        intro bp ip ptr h h' cs b i ev good hb hip j cvC nP nF tbl hctor' htbl
        obtain ⟨hc₁, -⟩ := ctorOld hctor'
        have ei := keep _
          (h₁.ctorIndRes _ _ _ _ _ _ (Ingress.hashedBlockAt_of_proj_ctor good ev hb hip) hc₁)
        rw [ei] at htbl
        exact h₁.projCtorTele bp ip ptr h h' cs b i ev good hb hip j cvC nP nF tbl hc₁ (projOld htbl)
      projFire := h₁.projFire.keep (fun _ _ hf => hext.find hf) (fun _ _ htbl => projOld htbl)
      canonical := h₁.canonical
      storedRes := by
        intro a ci hf
        have e : cS₁.κ a = Core.keyOf c.t a :=
          Core.Ctx.stagedOver_key_of_find (c := c₁) (pre := c.env) hf
        rw [e]; exact Core.Resolved.ne
      findRes := by
        intro a ci hf
        by_cases hmem : ci ∈ added
        · rw [← Core.WhnfAux.name_of_find hf]; exact haddedNeUnres ci hmem
        · rw [(old hf hmem).2]; exact h₁.findRes a ci (old hf hmem).1
      ctorIndRes := by
        intro b i j cv nP nF hbh hf
        obtain ⟨hf₁, -⟩ := ctorOld hf
        have hr := h₁.ctorIndRes b i j cv nP nF hbh hf₁
        rw [keep _ hr]; exact hr
      ctorIndPerm := by
        intro a b i j cvT caps' cv nP nF hbh hf hnI hfC hwit
        obtain ⟨hC₁, -⟩ := ctorOld hfC
        have hrI := h₁.ctorIndRes b i j cv nP nF hbh hC₁
        have hnotMem : ConstantInfo.indInfo cvT caps' ∉ added := by
          intro hmem
          have e3 : cS₁.κ (Core.iprjAddr b i) = Core.keyOf c.t (Core.iprjAddr b i) :=
            (keep _ hrI).trans (c.stored.key_eq hrI)
          exact notAdded (Core.iprjAddr_not_marker b i) hrI _ hmem (e3.symm.trans hnI.symm)
        obtain ⟨hT₁, -⟩ := old hf hnotMem
        have hwit₁ : (∃ k cvR mI rP rl, c.stored.env.find? k = some (.recInfo cvR mI rP [rl]) ∧
            rl.eta = true ∧ rl.ctor = cv.name) ∨ Core.FewInductives c.stored.toCtx b :=
          hwit.imp (fun ⟨k, cvR, mI, rP, rl, hfr, heta, hct⟩ => by
            rcases find?_append_split hfr with ⟨hmem, _⟩ | ⟨_, hold⟩
            · obtain ⟨_, _, _, hEq, _, _, _⟩ := honlyInd _ hmem; cases hEq
            · exact ⟨k, cvR, mI, rP, rl, hold, heta, hct⟩) id
        exact Core.ProjPermitted.of_keep keep
          (h₁.ctorIndPerm a b i j cvT caps' cv nP nF hbh hT₁ (hnI.trans (keep _ hrI)) hC₁ hwit₁)
      roleRes := by
        intro r a hf hi hb
        have hr := h₁.roleRes r a hf hi hb
        rw [keep _ hr]; exact hr }

private theorem readsBlock_single_member_of_few {calls : List (Call F)} {t : RoleTable}
    {E₀ : Ixon.Env} {A : _root_.Address} {c : Ixon.Constant} {lim : Option Nat}
    {env : Env .anon} {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    (hrecA : recordOf E₀ A = some c) (hb₀ : ixAddr b₀ = A)
    (hS : LoadedReads.RunStore calls E₀)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (hfew : Core.FewInductives ⟨E₀, env, t, lim⟩ A) :
    ∃ ind : Ixon.Inductive, c.info = .muts #[.indc ind] ∧ dataRest = [] := by
  obtain ⟨source, members, first, inds, _, _, _, _, _, _, _,
    hsrcR, hmutsR, hfirstR, horderR, _, _, _, _, _, _, _, _, _, _, hdeclR, _, _, _, _, _⟩ := hread
  have hrecA' : recordOf E₀ (ixAddr b₀) = some c := hb₀.symm ▸ hrecA
  have hsrcEq : source = c := Option.some.inj (hsrcR.symm.trans hrecA')
  subst source
  have hrecAt : Ix.Cert.recordAt E₀ A = some c := (hS.recordOf_eq_recordAt A).symm.trans hrecA
  have hle : members.size ≤ 1 := by
    have h1 := hfew c members hrecAt hmutsR
    have hfilt : ∀ xs : List Ixon.Inductive,
        (List.filter Core.isIndc (xs.map Ixon.MutConst.indc)).length = xs.length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons _ rest ih =>
        show (List.filter Core.isIndc (Ixon.MutConst.indc _ :: rest.map Ixon.MutConst.indc)).length = _
        rw [List.filter_cons_of_pos (by rfl), List.length_cons, ih]; rfl
    have hcnt : (List.filter Core.isIndc members.toList).length = members.size := by
      rw [← Array.length_toList, horderR, hfilt, List.length_map]
    omega
  have hpos : 0 < members.size := (Array.getElem?_eq_some_iff.mp hfirstR).1
  have hsz1 : members.size = 1 := by omega
  have hmsEq : members = #[.indc first] := by
    obtain ⟨x, hx⟩ := Claim.array_of_size_one members hsz1
    rw [hx] at hfirstR
    have hxf : x = .indc first := by simpa using hfirstR
    rw [hx, hxf]
  have hinds1 : inds = [first] := by
    have h1 : inds.map Ixon.MutConst.indc = [.indc first] := by rw [← horderR, hmsEq]
    cases inds with
    | nil => simp at h1
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, Ixon.MutConst.indc.injEq, and_true] at h1
        rw [h1]
      | cons _ _ => simp at h1
  subst hinds1
  have hnil : dataRest = [] := by
    cases hdeclR with
    | cons _ _ hrest =>
      cases hrest with
      | nil => rfl
  exact ⟨first, hmsEq ▸ hmutsR, hnil⟩

private theorem induct_zeroIdx_oneCtor_of_ci {E₀ : Ixon.Env} {A : _root_.Address}
    {c : Ixon.Constant} {ind : Ixon.Inductive}
    {ap ptr nl ty u blk : SV} {npF i : F} {h h' : Heap F} {cs : List (Call F)}
    {a b : Bytes.Address}
    (hrecA : recordOf E₀ A = some c) (hmuts : c.info = .muts #[.indc ind])
    (hnc : ¬ View.HashedCollision { env := E₀ } [] cs) (hbd : Bounded cs)
    (ha : Bytes.RepAddressRef addrTy h a ap)
    (ev : ObsFn W "Ingress::get_ci" [ap] h ptr h' cs)
    (hld : loadValue h' ptr = .ok (.construct kciEnum "Induct"
      [nl, ty, .field npF, .field 0, .field 1, u, blk, .field i]))
    (hb : Bytes.RepAddressRef addrTy h' b blk) (hbA : ixAddr b = A) :
    ind.indices.toNat = 0 ∧ ind.ctors.size = 1 := by
  obtain ⟨_, _, cm, _, _, _, _, _, _, _, hres⟩ := Ingress.get_ci_spec hbd ha ev
  rcases Route.getCIRaw_isInduct hres hld with ⟨hiPrj, _⟩ | ⟨_, hno⟩
  · cases hcm : cm.info with
    | iPrj p =>
      dsimp only [Ingress.GetCIRawResult] at hres
      rw [hcm] at hres
      dsimp only [Ingress.RawInductValRep] at hres
      obtain ⟨_, blkBytes, cb', ms', ind', v', hhB, haB, hexB, _, hcb', hms', hld',
        _, _, hi56, hc56, _, _, blkPtr, b', hb'Eq, hb'Rep, hv', _⟩ := hres
      have hvEq : v' = .construct kciEnum "Induct"
          [nl, ty, .field npF, .field 0, .field 1, u, blk, .field i] :=
        Except.ok.inj (hld'.symm.trans hld)
      rw [hv'] at hvEq
      injection hvEq with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨-, -, -, hniEq, hncEq, -, hblkEq, _⟩ := hargs
      subst hblkEq
      have hbEq' : b' = b := Bytes.repAddressRef_inj U32.Goldilocks.compatible hb'Rep hb
      subst hbEq'
      obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hrecA
      have hblkBytesEq : blkBytes = lcB.rawBytes :=
        Core.load_escape hgetB hnc blkBytes hhB (haB.trans (hb'Eq.symm.trans hbA))
      have hcb'Eq : cb' = c := by rw [hblkBytesEq, hdecB] at hexB; exact (Except.ok.inj hexB).symm
      subst cb'
      have hms'Eq : ms' = #[.indc ind] := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hmuts)
      subst ms'
      have hind'Eq : ind' = ind := by
        cases hp0 : p.idx.toNat with
        | zero =>
          rw [hp0] at hms'
          exact Ixon.MutConst.indc.inj (Option.some.inj hms'.symm)
        | succ k => rw [hp0] at hms'; simp at hms'
      subst ind'
      have hniVal := congrArg ZMod.val (Aiur.Value.field.inj hniEq)
      have hncVal := congrArg ZMod.val (Aiur.Value.field.inj hncEq)
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt (Nat.lt_trans hi56 (by decide))] at hniVal
      rw [ZMod.val_one, ZMod.val_natCast_of_lt (Nat.lt_trans hc56 (by decide))] at hncVal
      exact ⟨hniVal, hncVal⟩
    | defn _ | recr _ | axio _ | quot _ | cPrj _ | rPrj _ | dPrj _ | muts _ =>
      unfold Route.isIPrj at hiPrj; rw [hcm] at hiPrj; cases hiPrj
  · exact (hno _ rfl).elim

private theorem not_hashConflict_of_runStore_so {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) : ¬ HashConflict calls := by
  rintro ⟨_, _, h1, h2, hne, hEq⟩
  exact hne (hS.hashed_inj h1 h2 hEq)

private theorem traversal_at_so {calls : List (Call F)} {ind : Ixon.Inductive}
    {b₀ : Bytes.Address} {xrc xni xblk : SV} {k : Nat}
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
      exact traversal_at_so hnc rem (c + 1) (by omega)
        (Bytes.repAddressRef_heapMono₂ addrTy ext hbp) hrest j (by omega) hjn

private theorem list_mapM_mem_isSome {α β : Type _} {f : α → Option β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = some ys → ∀ a ∈ l, ∃ b, f a = some b
  | [], _, _, _, h => nomatch h
  | x :: xs, ys, hm, a, ha => by
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases hx : f x with
    | none => rw [hx] at hm; cases hm
    | some b =>
      rw [hx] at hm
      cases hxs : xs.mapM f with
      | none => rw [hxs] at hm; cases hm
      | some bs =>
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact ⟨b, hx⟩
        · exact list_mapM_mem_isSome hxs a hmem

private theorem declaredMembers_length_eq {t : RoleTable} {E : Ixon.Env} {B : _root_.Address}
    {src : Ixon.Constant} {ms : Array Ixon.MutConst} :
    ∀ {k : Nat} {inds : List Ixon.Inductive} {cs : List (List (Inductives.Gate.CtorRecord .anon))}
      {ds : List Member},
      Declared.DeclaredMembers t E B src ms k inds cs ds → inds.length = ds.length
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons _ _ hrest => congrArg Nat.succ (declaredMembers_length_eq hrest)

/-- **Concrete Stage 1→2 `ScopedLoadFacts` lift across `consBlockInds` (`env → env₁`)**:
produces full `Core.ScopedLoadFacts (Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env)` directly from
`Core.ScopedLoadFacts (Core.Ctx.stored ⟨E₀, env, t, lim⟩)`, `OrdinaryGateTrace`, `BlockIndsRunJ`,
`FormerCanonAlignedAt`, `UsedRefsStored`, and freshness of the block's formers and their
projection markers in `env` (zero `TableKeyed`, zero `noBlockProjScopedCtx`, zero `hnoProjAllowed`). -/
theorem scopedLoadFacts_stagedOver_consBlockInds
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat} {env : Env .anon} {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon} {cvTas : List (ConstantVal .anon)}
    (hlf : Core.ScopedLoadFacts (Core.Ctx.stored ⟨E₀, env, t, lim⟩))
    (heta : Decl.EtaStable env)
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
    (hparts : blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀)
    (hpMembers : p₀.members = (m0 :: dataRest).map Member.shape)
    (hInd : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀) env₁ cvTas p₁)
    (hformerAligned : FormerCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) cvTas)
    (hused : Decl.UsedRefsStored t env c)
    (hmarkFresh : ∀ j < (m0 :: dataRest).length,
      env.find? (Core.keyOf t (Core.projMarker (Core.iprjAddr (ixAddr b₀) j))) = none) :
    Core.ScopedLoadFacts
      (Core.Ctx.stagedOver ⟨E₀, consBlockInds p₁ (blockRawRec p₀) cvTas 0 env, t, lim⟩ env) := by
  let isRec := blockRawRec p₀
  let env₁ := consBlockInds p₁ isRec cvTas 0 env
  have hroute : Route.blockRoute E₀ A = some true :=
    blockRoute_true_of_famCallsModeled_gate htrace.callMem htrace.ownerRef htrace.ownerEq
      hnoCol hbound hcov hobs hfamMod
  have hrecA' : recordOf E₀ (ixAddr b₀) = some c := hb₀.symm ▸ hrecA
  have hFamRec' : OrdinaryFamRecRecord E₀ (ixAddr bRec) crb rs := hbRec.symm ▸ hFamRec
  have hmembersA' : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr (ixAddr b₀) i m) = some (memberProjection (ixAddr b₀) i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr (ixAddr b₀) i j) = some (constructorProjection (ixAddr b₀) i j) := by
    simpa only [hb₀] using hmembersA
  have hreadCopy := hread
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
  obtain ⟨_, _, hmemBds⟩ :=
    stage2_member_bounds_and_traces htrace hrecA hS hbound hresC_mem hb₀ hread
  obtain ⟨_, ⟨s0, ss0, hp1Eq⟩, hcvNames, hfreshAndShape⟩ := blockIndsRunJ_freshAt hInd
  obtain ⟨_, _, _, _, hformInd⟩ := front_blockIndsRunJ_formers hInd
  have hcvLenData : cvTas.length = (m0 :: dataRest).length := by
    have h1 := congrArg List.length hcvNames
    simp only [List.length_map] at h1
    rw [hpMembers, List.length_map] at h1
    exact h1
  have hcvNamesData : cvTas.map (·.name) = (m0 :: dataRest).map Member.key := by
    rw [hcvNames]; change p₀.members.map (·.cvT.name) = _; rw [hpMembers, List.map_map]; rfl
  have hmemAddr : ∀ j (hj : j < cvTas.length),
      (cvTas[j]'hj).name = Core.keyOf t (Core.iprjAddr (ixAddr b₀) j) := by
    intro j hj
    have hjD : j < (m0 :: dataRest).length := hcvLenData ▸ hj
    have h0 := congrArg (fun l => l[j]?) hcvNamesData
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjD,
      Option.map_some, Option.some.injEq] at h0
    have hkeyEq : keyOf t (Core.iprjAddr (ixAddr b₀) j) = ((m0 :: dataRest)[j]'hjD).key :=
      (hmemBds j hjD).2.1
    rw [h0, ← hkeyEq]
    exact (LoadedReads.keyOf_eq t _).symm
  have hndCv : (cvTas.map (·.name)).Nodup := by
    rw [hcvNamesData]
    unfold Declared.block at hblockNd
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
    simpa [List.map_map, Function.comp_def, ConstantInfo.name, ConstantInfo.toConstantVal, Member.cv]
      using hblockNd.1.1
  have hfreshCv : ∀ cv ∈ cvTas, env.find? cv.name = none :=
    fun cv hcv => (hfreshAndShape cv hcv).1
  have hntCv : ∀ cv ∈ cvTas, ∀ T : KKey, cv.name ≠ projTableName T := by
    intro cv hcv T heq
    have hshapeFalse : cv.name.isProjFnShape = false := (hfreshAndShape cv hcv).2
    rw [heq] at hshapeFalse
    unfold projTableName auxKey at hshapeFalse
    cases hshapeFalse
  have hext₁ : EnvExt env env₁ := envExt_consBlockInds_of_fresh hfreshCv hntCv
  obtain ⟨source, members, _, inds, _, _, _, _, _, _, _,
    hsrcR, hmutsR, _, horderR, _, _, _, _, _, _, _, _, _, _, hdeclR, _, _, _, _, _⟩ := hread
  have hsrcEq : source = c := Option.some.inj (hsrcR.symm.trans hrecA')
  subst source
  have hmsSize : members.size = (m0 :: dataRest).length := by
    have h1 : inds.length = (m0 :: dataRest).length := declaredMembers_length_eq hdeclR
    have h2 : members.size = inds.length := by
      have := congrArg List.length horderR
      simpa using this
    exact h2.trans h1
  have hindcs : ∀ m ∈ members.toList, ∃ ind, m = .indc ind := by
    intro m hm
    rw [horderR] at hm
    obtain ⟨ind, _, rfl⟩ := List.mem_map.mp hm
    exact ⟨ind, rfl⟩
  have hblockStored : ∀ x ∈ Ingress.blockRecurAddrs (ixAddr b₀) members.toList,
      ∃ ci, env₁.find? (Core.keyOf t x) = some ci :=
    blockRecurAddrs_stored_of_consBlockInds (hcvLenData.trans hmsSize.symm) hindcs hmemAddr
  obtain ⟨added, hEnv₁Eq, hAddedNames, hAddedAll, hAddedMem⟩ := consBlockInds_append p₁ isRec cvTas 0 env
  have hndAdded : (added.map (·.name)).Nodup := by
    rw [hAddedNames]; exact List.nodup_reverse.mpr hndCv
  have hfreshAdded : ∀ ci ∈ added, env.find? ci.name = none := by
    intro ci hci
    obtain ⟨j, hj, rfl⟩ := hAddedAll ci hci
    exact hfreshCv (cvTas[j]'hj) (List.getElem_mem hj)
  have honlyInd : ∀ ci ∈ added, ∃ cv caps f,
      ci = .indInfo cv caps ∧ cv.name = Core.keyOf t f ∧
      env.find? (Core.keyOf t (Core.projMarker f)) = none ∧ f.hash.size = 32 := by
    intro ci hci
    obtain ⟨j, hj, rfl⟩ := hAddedAll ci hci
    exact ⟨cvTas[j]'hj, blockCapsAt p₁ (0 + j) isRec, Core.iprjAddr (ixAddr b₀) j, rfl,
      hmemAddr j hj, hmarkFresh j (hcvLenData ▸ hj), Core.projAddr_size _⟩
  have hrecA_tr : recordOf E₀ (ixAddr htrace.b₀) = some c := by
    rw [htrace.ownerEq]; exact hrecA
  have hb₀ByteEq : htrace.b₀ = b₀ := Decl.ixAddr_inj (htrace.ownerEq.trans hb₀.symm)
  have hb₀TrEq : ixAddr htrace.b₀ = ixAddr b₀ := htrace.ownerEq.trans hb₀.symm
  have unique : ¬ HashConflict calls := not_hashConflict_of_runStore_so hS
  have horigRows := originalRows hbound htrace.subFam
    (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.obsFam
  have hchkOrig := OriginalRows.checked hbound horigRows unique
  obtain ⟨bytesA, cA, msA, cleanA, _, _, hashA, keyA, deA, mutsA, _, smallA, _, everyA⟩ := hchkOrig
  have hcAEq : cA = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hashA keyA deA
  subst cA
  have hmsAEq : msA = members := Ixon.ConstantInfo.muts.inj (mutsA.symm.trans hmutsR)
  subst msA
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
    have hjI : j < inds.length := by rw [declaredMembers_length_eq hdeclR]; exact hjD
    have hindsJ : inds[j]? = some (inds[j]'hjI) := List.getElem?_eq_getElem hjI
    obtain ⟨indTy, xsM, hmAt, hreadM, _⟩ := hdeclR.atMember hindsJ
    rw [Nat.zero_add] at hmAt
    have hmEq : (m0 :: dataRest)[j]'hjD = Declared.fromRecord t (ixAddr b₀) j (inds[j]'hjI) indTy xsM :=
      Option.some.inj ((List.getElem?_eq_getElem hjD).symm.trans hmAt)
    have hmsJ : members[j]? = some (.indc (inds[j]'hjI)) := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindsJ]; rfl
    have hmsP0 : p₀.members[j]? = some ((m0 :: dataRest)[j]'hjD).shape := by
      rw [hpMembers, List.getElem?_map, List.getElem?_eq_getElem hjD]; rfl
    obtain ⟨_, cv', _, hcv', _, _, hlpsCvT, hcheck, _, _⟩ := hformInd j _ hmsP0
    have hcvEq : cv' = cvTas[j]'hj := Option.some.inj (hcv'.symm.trans (List.getElem?_eq_getElem hj))
    obtain ⟨tyA', _, hcvEqC⟩ := hcheck
    have hlpsCvEq : (cvTas[j]'hj).levelParams = ((m0 :: dataRest)[j]'hjD).shape.cvT.levelParams := by
      rw [← hcvEq, hcvEqC]; exact hlpsCvT
    have hlpsRaw : ((m0 :: dataRest)[j]'hjD).shape.cvT.levelParams = List.range (inds[j]'hjI).lvls.toNat := by
      simp [Member.shape, Member.cv, hmEq, Declared.fromRecord, Ix.Kernel.Reader.indRecordOf]
    have htyRaw : ((m0 :: dataRest)[j]'hjD).type = indTy := by rw [hmEq]; rfl
    obtain ⟨declaredJ, _, _, _, hreadJ, hbdJ, hdefJ, _⟩ := (everyA j (inds[j]'hjI) hmsJ).former ht hS.blobs hbound
    rw [hb₀ByteEq] at hreadJ
    have hdeclJEq : declaredJ = ((m0 :: dataRest)[j]'hjD).type := by
      rw [htyRaw]; exact Except.ok.inj (hreadJ.symm.trans hreadM)
    rw [hdeclJEq] at hbdJ hdefJ
    have hrecAt : Ix.Cert.recordAt E₀ (ixAddr b₀) = some c :=
      (hS.recordOf_eq_recordAt _).symm.trans hrecA'
    have hcanonB := hformerAligned c members hrecAt hmutsR j hjD hj (inds[j]'hjI) hmsJ
    refine ⟨inds[j]'hjI, ((m0 :: dataRest)[j]'hjD).type, hmsJ, htyRaw ▸ hreadM, hbdJ,
      hdefJ, hlpsCvEq.trans hlpsRaw, canonAnn_of_canonBinderAnn hcanonB⟩
  have hformers : BlockFormerLoads ⟨E₀, env, t, lim⟩ added :=
    { getCI := by
        intro addr ptr h h' cs a ci hci ev good ha hnm
        obtain ⟨j, hj, rfl⟩ := hAddedAll ci hci
        obtain ⟨ind, rawTy, hmsJ, hreadM, hbdM, hdefM, hlpsCv, hcanonM⟩ := hmemberCanonFacts j hj
        have haEq : ixAddr a = Core.iprjAddr (ixAddr b₀) j :=
          Core.keyOf_inj htwf (hnm.trans (hmemAddr j hj))
        have hjLtU64 : j < UInt64.size := Nat.lt_trans (hcvLenData ▸ hj) hmemLt
        have hj64 : j.toUInt64.toNat = j := by
          rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hjLtU64
        have hrecI : recordOf E₀ (ixAddr a) = some (memberProjection (ixAddr b₀) j (.indc ind)) := by
          rw [haEq]; exact (hmembersA' members hmutsR j (.indc ind) hmsJ).1
        have hselfStored : ∃ ci', (⟨added ++ env.consts⟩ : Env .anon).find? (Core.keyOf t (ixAddr a)) = some ci' := by
          refine ⟨.indInfo (cvTas[j]'hj) (blockCapsAt p₁ (0 + j) isRec), ?_⟩
          rw [hnm]; exact find?_append_of_mem_nodup hndAdded hci
        obtain ⟨_, ty', hcan', _, hrep⟩ :=
          get_ci_iprj_canon_stagedOver ht htwf (env' := ⟨added ++ env.consts⟩) (lim := lim)
            (hEnv₁Eq ▸ hext₁) good.1 good.2 ha ev hrecI rfl hrecA' hmutsR (by rw [hj64]; exact hmsJ)
            hused (hEnv₁Eq ▸ hblockStored) hselfStored hreadM hbdM hdefM
        rw [hj64] at hcan'
        have htyEq : ty' = (cvTas[j]'hj).type := Option.some.inj (hcan'.symm.trans hcanonM)
        have hcvEq : (⟨Core.keyOf t (ixAddr a), List.range ind.lvls.toNat, ty'⟩ : ConstantVal .anon) =
            cvTas[j]'hj := by
          cases hcv : cvTas[j]'hj with
          | mk nm lps ty =>
            rw [hcv] at hnm hlpsCv htyEq
            dsimp only at hnm hlpsCv htyEq
            rw [hnm, ← hlpsCv, htyEq]; rfl
        simpa only [hcvEq] using hrep (blockCapsAt p₁ (0 + j) isRec)
      getIprj := by
        intro bp ptr i h h' cs b ci hci ev good hb hnm
        obtain ⟨j, hj, rfl⟩ := hAddedAll ci hci
        have hheld := hheld_of_runStore hS
        have hpairEq : Core.iprjAddr (ixAddr b) (ZMod.val i) = Core.iprjAddr (ixAddr b₀) j :=
          Core.keyOf_inj htwf (hnm.trans (hmemAddr j hj))
        have hbh : Core.HashedBlockAt E₀ (ixAddr b) :=
          Ingress.hashedBlockAt_of_get_ci_iprj good hb ev
        have hjLtU64 : j < UInt64.size := Nat.lt_trans (hcvLenData ▸ hj) hmemLt
        have hj64 : j.toUInt64.toNat = j := by
          rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hjLtU64
        obtain ⟨ind, rawTy, hmsJ, hreadM, hbdM, hdefM, hlpsCv, hcanonM⟩ := hmemberCanonFacts j hj
        have hrecP : recordOf E₀ (Core.iprjAddr (ixAddr b₀) j) =
            some (memberProjection (ixAddr b₀) j (.indc ind)) :=
          (hmembersA' members hmutsR j (.indc ind) hmsJ).1
        have hcmAt : Ix.Cert.recordAt E₀ (Core.iprjAddr (ixAddr b) (ZMod.val i)) =
            some (memberProjection (ixAddr b₀) j (.indc ind)) := by
          rw [hpairEq]; exact (hS.recordOf_eq_recordAt _).symm.trans hrecP
        have hcmInfo := hheld (ixAddr b) hbh (ZMod.val i) _ hcmAt
        have hipEq := Ixon.ConstantInfo.iPrj.inj hcmInfo
        have hbEq : ixAddr b = ixAddr b₀ := (Ixon.InductiveProj.mk.inj hipEq).2.symm
        have hiEq : (ZMod.val i).toUInt64 = j.toUInt64 := (Ixon.InductiveProj.mk.inj hipEq).1.symm
        have hiNat : ZMod.val i = j := by
          have h1 := congrArg UInt64.toNat hiEq
          rw [hj64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt i) (by decide))] at h1
          exact h1
        have hselfStored : ∃ ci', (⟨added ++ env.consts⟩ : Env .anon).find?
            (Core.keyOf t (Core.iprjAddr (ixAddr b) (ZMod.val i))) = some ci' := by
          refine ⟨.indInfo (cvTas[j]'hj) (blockCapsAt p₁ (0 + j) isRec), ?_⟩
          rw [hnm]; exact find?_append_of_mem_nodup hndAdded hci
        obtain ⟨ty', hcan', _, hrep⟩ :=
          get_ci_iprj_load_canon_stagedOver ht htwf (env' := ⟨added ++ env.consts⟩) (lim := lim)
            (hEnv₁Eq ▸ hext₁) good.1 good.2 hb ev (hbEq ▸ hrecA') hmutsR (hiNat ▸ hmsJ)
            hused (hbEq ▸ hEnv₁Eq ▸ hblockStored) hselfStored (hbEq ▸ hreadM) hbdM hdefM
        rw [hiNat] at hcan'
        have htyEq : ty' = (cvTas[j]'hj).type := Option.some.inj (hcan'.symm.trans hcanonM)
        have hcvEq : (⟨Core.keyOf t (Core.iprjAddr (ixAddr b) (ZMod.val i)),
            List.range ind.lvls.toNat, ty'⟩ : ConstantVal .anon) = cvTas[j]'hj := by
          cases hcv : cvTas[j]'hj with
          | mk nm lps ty =>
            rw [hcv] at hnm hlpsCv htyEq
            dsimp only at hnm hlpsCv htyEq
            rw [hnm, ← hlpsCv, htyEq]; rfl
        simpa only [hcvEq] using hrep (blockCapsAt p₁ (0 + j) isRec)
      getCprj := by
        intro bp ptr i j h h' cs b ci hci ev good hb hnm
        obtain ⟨idx, hidx, rfl⟩ := hAddedAll ci hci
        have hheld := hheld_of_runStore hS
        have hpairEq : Core.iprjAddr (ixAddr b) (ZMod.val i) = Core.iprjAddr (ixAddr b₀) idx :=
          Core.keyOf_inj htwf (hnm.trans (hmemAddr idx hidx))
        have hbh : Core.HashedBlockAt E₀ (ixAddr b) :=
          Ingress.hashedBlockAt_of_get_ci_cprj good hb ev
        have hidxLtU64 : idx < UInt64.size := Nat.lt_trans (hcvLenData ▸ hidx) hmemLt
        have hidx64 : idx.toUInt64.toNat = idx := by
          rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hidxLtU64
        obtain ⟨ind, _, hmsIdx, _, _, _, _, _⟩ := hmemberCanonFacts idx hidx
        have hrecP : recordOf E₀ (Core.iprjAddr (ixAddr b₀) idx) =
            some (memberProjection (ixAddr b₀) idx (.indc ind)) :=
          (hmembersA' members hmutsR idx (.indc ind) hmsIdx).1
        have hcmAt : Ix.Cert.recordAt E₀ (Core.iprjAddr (ixAddr b) (ZMod.val i)) =
            some (memberProjection (ixAddr b₀) idx (.indc ind)) := by
          rw [hpairEq]; exact (hS.recordOf_eq_recordAt _).symm.trans hrecP
        have hcmInfo := hheld (ixAddr b) hbh (ZMod.val i) _ hcmAt
        have hipEq := Ixon.ConstantInfo.iPrj.inj hcmInfo
        have hbEq : ixAddr b = ixAddr b₀ := (Ixon.InductiveProj.mk.inj hipEq).2.symm
        have hiNat : ZMod.val i = idx := by
          have h1 := congrArg UInt64.toNat (Ixon.InductiveProj.mk.inj hipEq).1.symm
          rw [hidx64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt i) (by decide))] at h1
          exact h1
        obtain ⟨_, _, _, blkBytes, cb', ms', ind', ct', _, _,
          hhB, haB, hexB, _, hcb', hms', hct', _, _, _⟩ :=
          Ingress.get_ci_cprj_spec good.2 hb ev
        obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv (hbEq ▸ hrecA')
        have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB good.1 blkBytes hhB haB
        have hcbEq : cb' = c := by rw [hbB, hdecB] at hexB; exact (Except.ok.inj hexB).symm
        subst cb'
        have hmsEq : ms' = members := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hmutsR)
        subst ms'
        have hindEq : ind' = ind := by
          have h1 : members.toList[ZMod.val i]? = some (.indc ind) := by
            rw [Array.getElem?_toList, hiNat]; exact hmsIdx
          exact Ixon.MutConst.indc.inj (Option.some.inj (hms'.symm.trans h1))
        subst ind'
        have hctJ : ind.ctors[ZMod.val j]? = some ct' := by rwa [← Array.getElem?_toList]
        have hchk := everyA idx ind hmsIdx
        obtain ⟨_, rfl, rfl, hnl, hp, _, hc, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, base, child, constructors⟩ := hchk
        have hidxLtM : idx < members.size := (Array.getElem?_eq_some_iff.mp hmsIdx).1
        have hidx56 : idx < 72057594037927936 := Nat.lt_trans (Nat.lt_trans hidxLtM smallA) (by decide)
        have htr : Traversal calls ind cleanA (.field (ind.indices.toNat : F)) htrace.ptrBlk idx 0 _ :=
          ⟨_, _, _, child, by simpa using constructors⟩
        have hjLtC : ZMod.val j < ind.ctors.size := (Array.getElem?_eq_some_iff.mp hctJ).1
        obtain ⟨h_j, ptrJ, tyJ, blkJ, iJ, nfJ, mJ, cs_j, _, _, _, _, _, _, _, _,
          hbp_j, hsub_j, hload_j, hld_j, _, _, hmpre, hmem_j, hval_j⟩ :=
          traversal_at_so hc ind.ctors.size 0 (Nat.zero_add _) base htr (ZMod.val j) (Nat.zero_le _) hjLtC
        obtain ⟨_, _, _, bytesJ, srcJ, msJ, indJ, ctJ, blobsJ, valJ, hhBJ, haBJ, hdeBJ, -, hmsJ,
          hindJ, hctJ', hhpJ, hldJ', hrawJ, _, _, _, _, _⟩ :=
          Ingress.get_ci_cprj_origin_spec (RomBound.bounded_mono hbound hsub_j) hbp_j hload_j
        have hsrcJEq : srcJ = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr)
          (Core.hashed_mono hsub_j hhBJ) haBJ hdeBJ
        subst srcJ
        have hmsJEq : msJ = members := Ixon.ConstantInfo.muts.inj (hmsJ.symm.trans hmutsR)
        subst msJ
        have hvalIdx56 : ZMod.val (idx : F) = idx := Ingress.val_cast_u56_ing hidx56
        have hvalJ56 : ZMod.val ((ZMod.val j : Nat) : F) = ZMod.val j :=
          Ingress.val_cast_u56_ing (Nat.lt_trans hjLtC hc)
        rw [hvalIdx56, Array.getElem?_toList] at hindJ
        have hindJEq : indJ = ind := Ixon.MutConst.indc.inj (Option.some.inj (hindJ.symm.trans hmsIdx))
        subst indJ
        rw [hvalJ56, Array.getElem?_toList] at hctJ'
        have hctJEq : ctJ = ct' := Option.some.inj (hctJ'.symm.trans hctJ)
        subst ctJ
        obtain ⟨hcnlB, hcidx56, _, _, _, tyPtrJ, _, _, _, _, hvJEq, hrawTyJ⟩ := hrawJ
        rw [hvJEq] at hldJ'
        rw [hldJ'] at hld_j
        injection hld_j with hvalEqJ; injection hvalEqJ with _ _ hargsJ
        simp only [List.cons.injEq, and_true] at hargsJ
        obtain ⟨hnlJEq, htyJEq, _, _, hcidxJEq, _⟩ := hargsJ
        subst htyJEq
        have hctLvlsEq : ct'.lvls.toNat = ind.lvls.toNat := by
          have h1 := congrArg ZMod.val (Aiur.Value.field.inj hnlJEq)
          rw [ZMod.val_natCast_of_lt (Nat.lt_trans hcnlB (by decide)),
            ZMod.val_natCast_of_lt (Nat.lt_trans hnl (by decide))] at h1
          exact h1
        have hcidxEq : ct'.cidx.toNat = ZMod.val j := by
          have h1 := congrArg ZMod.val (Aiur.Value.field.inj hcidxJEq)
          rw [ZMod.val_natCast_of_lt (Nat.lt_trans hcidx56 (by decide)),
            ZMod.val_natCast_of_lt (Nat.lt_trans (Nat.lt_trans hjLtC hc) (by decide))] at h1
          exact h1
        have hidxD : idx < (m0 :: dataRest).length := hcvLenData ▸ hidx
        have hidxI : idx < inds.length := by rw [declaredMembers_length_eq hdeclR]; exact hidxD
        have hindsIdx : inds[idx]? = some (inds[idx]'hidxI) := List.getElem?_eq_getElem hidxI
        have hindIdxEq : inds[idx]'hidxI = ind := by
          have h1 : members[idx]? = some (.indc (inds[idx]'hidxI)) := by
            rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindsIdx]; rfl
          exact Ixon.MutConst.indc.inj (Option.some.inj (h1.symm.trans hmsIdx))
        obtain ⟨_, xsIdx, _, _, hmapM⟩ := hdeclR.atMember hindsIdx
        rw [hindIdxEq] at hmapM
        have hctMem : ct' ∈ ind.ctors.toList := List.mem_of_getElem? (by simpa using hctJ)
        obtain ⟨xCt, hxCt⟩ := list_mapM_mem_isSome hmapM ct' hctMem
        unfold ctorWireAt at hxCt
        cases hreadC : (exprReader t (fun x => E₀.blobs.get? x) c id
            (blockSelf t (ixAddr b₀) members)).read ct'.typ with
        | error _ => rw [hreadC] at hxCt; simp [Except.toOption] at hxCt
        | ok declared =>
          have hreadC_tr : (exprReader t (fun x => E₀.blobs.get? x) c id
              (blockSelf t (ixAddr htrace.b₀) members)).read ct'.typ = .ok declared := by
            rwa [hb₀TrEq]
          rw [← hctLvlsEq] at hval_j hmem_j
          obtain ⟨_, hbdC, hdefC⟩ :=
            Assembly.validate_expr_well_scoped_spec hbound hcnlB hrawTyJ hmpre hreadC_tr hval_j hmem_j
          rw [← hbEq] at hreadC
          exact get_ci_cprj_load_canon_stagedOver_exists ht (env' := ⟨added ++ env.consts⟩) (lim := lim)
            (hEnv₁Eq ▸ hext₁) good.1 good.2 hb ev (hbEq ▸ hrecA') hmutsR (hiNat ▸ hmsIdx) hctJ hcidxEq
            hused (hbEq ▸ hEnv₁Eq ▸ hblockStored) hreadC hbdC hdefC
      inductRecord := by
        intro addr ptr h h' cs a nl ty np ni nc u blk idx ci hci ev good ha hnm hld
        obtain ⟨j, hj, rfl⟩ := hAddedAll ci hci
        obtain ⟨ind, _, hmsJ, _, _, _, _, _⟩ := hmemberCanonFacts j hj
        have haEq : ixAddr a = Core.iprjAddr (ixAddr b₀) j :=
          Core.keyOf_inj htwf (hnm.trans (hmemAddr j hj))
        have hjLtU64 : j < UInt64.size := Nat.lt_trans (hcvLenData ▸ hj) hmemLt
        have hj64 : j.toUInt64.toNat = j := by
          rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hjLtU64
        have hrecI : recordOf E₀ (ixAddr a) = some (memberProjection (ixAddr b₀) j (.indc ind)) := by
          rw [haEq]; exact (hmembersA' members hmutsR j (.indc ind) hmsJ).1
        obtain ⟨_, _, _, _, b', hld', hb', hbB', _, _⟩ :=
          Ingress.indRecord_of_deConstantExact (c := ⟨E₀, env, t, lim⟩)
            (p := ⟨j.toUInt64, ixAddr b₀⟩)
            (decoded_at_of_recordOf hrecI) (decoded_at_of_recordOf hrecA') ev good ha
            (recordAt_of_recordOf hS.decoded hrecI) rfl
            (recordAt_of_recordOf hS.decoded hrecA') hmutsR (by rw [hj64]; exact hmsJ)
        rw [hld] at hld'
        injection hld' with hv; injection hv with _ _ hxs
        simp only [List.cons.injEq, and_true] at hxs
        obtain ⟨-, -, -, -, -, -, hblkEq, hidxEq⟩ := hxs
        subst hblkEq
        rw [hj64] at hidxEq
        refine ⟨memberProjection (ixAddr b₀) j (.indc ind), b', (j : F),
          recordAt_of_recordOf hS.decoded hrecI, hb', hidxEq, ?_⟩
        have hvalJ : ZMod.val (j : F) = j := by
          have hjLtM : j < 2 ^ 39 := Nat.lt_trans (by omega) smallA
          rw [ZMod.val_natCast_of_lt (Nat.lt_trans hjLtM (by decide))]
        rw [hvalJ, hbB']; rfl
      inductBlock := by
        intro addr ptr h h' cs a b nl ty np ni nc u blk i ci hci ev good ha hnm hld hb
        obtain ⟨j, hj, rfl⟩ := hAddedAll ci hci
        obtain ⟨ind, _, hmsJ, _, _, _, _, _⟩ := hmemberCanonFacts j hj
        have haEq : ixAddr a = Core.iprjAddr (ixAddr b₀) j :=
          Core.keyOf_inj htwf (hnm.trans (hmemAddr j hj))
        have hjLtU64 : j < UInt64.size := Nat.lt_trans (hcvLenData ▸ hj) hmemLt
        have hj64 : j.toUInt64.toNat = j := by
          rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hjLtU64
        have hrecI : recordOf E₀ (ixAddr a) = some (memberProjection (ixAddr b₀) j (.indc ind)) := by
          rw [haEq]; exact (hmembersA' members hmutsR j (.indc ind) hmsJ).1
        obtain ⟨_, _, _, _, b', hld', hb', hbB', _, _⟩ :=
          Ingress.indRecord_of_deConstantExact (c := ⟨E₀, env, t, lim⟩)
            (p := ⟨j.toUInt64, ixAddr b₀⟩)
            (decoded_at_of_recordOf hrecI) (decoded_at_of_recordOf hrecA') ev good ha
            (recordAt_of_recordOf hS.decoded hrecI) rfl
            (recordAt_of_recordOf hS.decoded hrecA') hmutsR (by rw [hj64]; exact hmsJ)
        rw [hld] at hld'
        injection hld' with hv; injection hv with _ _ hxs
        simp only [List.cons.injEq, and_true] at hxs
        obtain ⟨-, -, -, -, -, -, hblkEq, hidxEq⟩ := hxs
        subst hblkEq
        have hbEq : b' = b := Bytes.repAddressRef_inj U32.Goldilocks.compatible hb' hb
        subst hbEq
        have hiEq : (j : F) = i := by
          rw [hj64] at hidxEq
          exact Aiur.Value.field.inj hidxEq.symm
        have hiVal : ZMod.val i = j := by
          have hjLtM : j < 2 ^ 39 := Nat.lt_trans (by omega) smallA
          rw [← hiEq, ZMod.val_natCast_of_lt (Nat.lt_trans hjLtM (by decide))]
        refine ⟨c, members, ind, hbB'.symm ▸ recordAt_of_recordOf hS.decoded hrecA', hmutsR,
          hiVal.symm ▸ hmsJ⟩
      unitLikeRaw := by
        intro ap ptr h h' cs a nl ty u blk p i b cvF caps hmem ev good ha hnm hld hb hfew hz _
        exfalso
        obtain ⟨j, hj, hEq⟩ := hAddedAll _ hmem
        obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj hEq
        obtain ⟨ind0, _, hmsJ, _, _, _, _, _⟩ := hmemberCanonFacts j hj
        have haEq : ixAddr a = Core.iprjAddr (ixAddr b₀) j :=
          Core.keyOf_inj htwf (hnm.trans (hmemAddr j hj))
        have hjLtU64 : j < UInt64.size := Nat.lt_trans (hcvLenData ▸ hj) hmemLt
        have hj64 : j.toUInt64.toNat = j := by
          rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hjLtU64
        have hrecI : recordOf E₀ (ixAddr a) = some (memberProjection (ixAddr b₀) j (.indc ind0)) := by
          rw [haEq]; exact (hmembersA' members hmutsR j (.indc ind0) hmsJ).1
        obtain ⟨_, _, _, _, b', hld', hb', hbB', _, _⟩ :=
          Ingress.indRecord_of_deConstantExact (c := ⟨E₀, env, t, lim⟩)
            (p := ⟨j.toUInt64, ixAddr b₀⟩)
            (decoded_at_of_recordOf hrecI) (decoded_at_of_recordOf hrecA') ev good ha
            (recordAt_of_recordOf hS.decoded hrecI) rfl
            (recordAt_of_recordOf hS.decoded hrecA') hmutsR (by rw [hj64]; exact hmsJ)
        rw [hld] at hld'
        injection hld' with hv; injection hv with _ _ hxs
        simp only [List.cons.injEq, and_true] at hxs
        obtain ⟨-, -, -, -, -, -, hblkEq, hidxEq⟩ := hxs
        subst hblkEq
        have hbEq : b' = b := Bytes.repAddressRef_inj U32.Goldilocks.compatible hb' hb
        subst hbEq
        have hbA : ixAddr b' = A := hbB'.trans hb₀
        have hfewA : Core.FewInductives ⟨E₀, env, t, lim⟩ A := hbA ▸ hfew
        obtain ⟨ind, hmuts1, hdataNil⟩ :=
          readsBlock_single_member_of_few hrecA hb₀ hS hreadCopy hfewA
        subst hdataNil
        have hmsEq1 : members = #[.indc ind] := Ixon.ConstantInfo.muts.inj (hmutsR.symm.trans hmuts1)
        subst hmsEq1
        have hj0 : j = 0 := by
          have hj1 : j < ([m0] : List Member).length := by rw [← hcvLenData]; exact hj
          simp only [List.length_singleton] at hj1
          omega
        subst hj0
        have hiVal0 : ZMod.val i = 0 := by
          have hiEq : ((0 : Nat) : F) = i := by
            rw [hj64] at hidxEq
            exact Aiur.Value.field.inj hidxEq.symm
          rw [← hiEq]; simp
        obtain ⟨hidx0, hsz1⟩ :=
          induct_zeroIdx_oneCtor_of_ci hrecA hmuts1 good.1 good.2 ha ev hld hb hbA
        have hownerMid := Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef
        have hshape :=
          oneMember_ctor_return_tree_of_checkFamily htrace.obsFam htrace.subFam hownerMid
            htrace.ownerEq hrecA hS hbound hmuts1 hsz1
        refine zeroField_oneMember_false hrecA hmuts1 hroute hidx0 hsz1 hshape ?_
        intro ct_raw hct0
        obtain ⟨_, _, _, blkBytes, cb', ms', ind', ct', _, v',
          hhB, haB, hexB, _, hcb', hms', hct', _, hldv, hraw⟩ :=
          Ingress.get_ci_cprj_spec hz.good.2 hz.blockRep hz.observed
        obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv (hbA.symm ▸ hrecA)
        have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB hz.good.1 blkBytes hhB haB
        have hcbEq : cb' = c := by rw [hbB, hdecB] at hexB; exact (Except.ok.inj hexB).symm
        subst cb'
        have hmsEq' : ms' = #[.indc ind] := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hmuts1)
        subst hmsEq'
        rw [hiVal0] at hms'
        have hindEq' : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj hms'.symm)
        subst ind'
        rw [ZMod.val_zero, Array.getElem?_toList] at hct'
        have hctEq' : ct' = ct_raw := Option.some.inj (hct'.symm.trans hct0)
        subst ct'
        obtain ⟨nl', ty', blk', idx', cidx', np', u', hz0⟩ := hz.zeroFields
        rw [hldv] at hz0
        obtain ⟨_, _, _, hnf56, _, _, _, _, _, _, hvC, _⟩ := hraw
        rw [hvC] at hz0
        have hv0 := Except.ok.inj hz0
        injection hv0 with _ _ hargs
        simp only [List.cons.injEq] at hargs
        have hnfField : (ct_raw.fields.toNat : F) = (0 : F) :=
          Aiur.Value.field.inj hargs.2.2.2.2.2.2.1
        have hnfVal := congrArg ZMod.val hnfField
        rw [ZMod.val_natCast_of_lt (Nat.lt_trans hnf56 (by decide)), ZMod.val_zero] at hnfVal
        exact hnfVal }
  simpa only [env₁, isRec, hEnv₁Eq] using
    stagedLoads_consBlockInds hlf htwf (hEnv₁Eq ▸ hext₁) hndAdded hfreshAdded honlyInd heta hformers

/-! ## Section 3: Stage 2→3 Load Lift Across `consBlockCtors` (`env₁ → env_ctors`) -/

/-- Mirror of `Core.ScopedLoadFacts c` whose `projTablesAt_of_perm` matches
`Core.ScopedLoadFacts.projTablesAt` and whose `ctorIndPerm_of_recEta` carries the stored
eta-recursor witness (left disjunct of `Core.ScopedLoadFacts.ctorIndPerm`).
Converts to `Core.ScopedLoadFacts c` via `ScopedLoadFactsPerm.toScopedLoadFacts` whenever the
`FewInductives` disjunct holds (automatic for mutual blocks `dataRest ≠ []`; on 1-member nested
modeled blocks `FewInductives` holds at the fresh block address, so full `Core.ScopedLoadFacts`
there requires strengthening `Core.ScopedLoadBase.ctorIndPerm`'s right disjunct from
`FewInductives` to `block_is_modeled = 0`). -/
structure ScopedLoadFactsPerm (c : ScopedCtx) : Prop where
  getCI : ∀ (addr ptr : SV) (h h' : Heap F) (cs : List (Call F)) (a : Bytes.Address),
    ObsFn W "Ingress::get_ci" [addr] h ptr h' cs → c.allowedTop "Ingress::get_ci" [addr] h →
    c.κ (ixAddr a) ≠ Core.unresolvedKey → Core.CoreGood c cs → Bytes.RepAddressRef addrTy h a addr →
    ∃ ci, c.env.find? (c.κ (ixAddr a)) = some ci ∧ Core.CIPtrRep c.κ h' ptr ci
  getCprj : ∀ (bp ptr : SV) (i j : F) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address),
    ObsFn W "Ingress::get_ci_cprj" [bp, .field i, .field j] h ptr h' cs →
    c.allowedTop "Ingress::get_ci_cprj" [bp, .field i, .field j] h →
    c.FamAt (ixAddr b) (ZMod.val i) → Core.CoreGood c cs → Bytes.RepAddressRef addrTy h b bp →
    (∃ ci₀, Core.CIPtrRep c.κ h' ptr ci₀) ∧
      ∀ (cv : ConstantVal .anon) (nP nF : Nat),
        c.env.find? (c.κ (Core.cprjAddr (ixAddr b) (ZMod.val i) (ZMod.val j))) =
          some (.ctorInfo cv nP nF) →
        Core.CIPtrRep c.κ h' ptr (.ctorInfo cv nP nF)
  getIprj : ∀ (bp ptr : SV) (i : F) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address),
    ObsFn W "Ingress::get_ci_iprj" [bp, .field i] h ptr h' cs →
    c.allowedTop "Ingress::get_ci_iprj" [bp, .field i] h →
    c.FamAt (ixAddr b) (ZMod.val i) → Core.CoreGood c cs → Bytes.RepAddressRef addrTy h b bp →
    ∃ ci, c.env.find? (c.κ (Core.iprjAddr (ixAddr b) (ZMod.val i))) = some ci ∧
      Core.CIPtrRep c.κ h' ptr ci
  indRecord : ∀ (addr ptr : SV) (h h' : Heap F) (cs : List (Call F)) (a : Bytes.Address)
      (cm cb : Ixon.Constant) (p : Ixon.InductiveProj) (xs : Array Ixon.MutConst)
      (ind : Ixon.Inductive),
    ObsFn W "Ingress::get_ci" [addr] h ptr h' cs → Core.Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h a addr →
    Ix.Cert.recordAt c.E (ixAddr a) = some cm → cm.info = .iPrj p →
    Ix.Cert.recordAt c.E p.block = some cb → cb.info = .muts xs →
    xs[p.idx.toNat]? = some (.indc ind) →
    ∃ nl ty u blk b,
      loadValue h' ptr = .ok (.construct kciEnum "Induct"
        [nl, ty, .field (ind.params.toNat : F), .field (ind.indices.toNat : F),
          .field (ind.ctors.size : F), u, blk, .field (p.idx.toNat : F)]) ∧
      Bytes.RepAddressRef addrTy h' b blk ∧ ixAddr b = p.block ∧
      p.idx.toNat < 2 ^ 56 ∧ ind.ctors.size < 2 ^ 56
  inductRecord : ∀ (addr ptr : SV) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (nl ty np ni nc u blk idx : SV),
    ObsFn W "Ingress::get_ci" [addr] h ptr h' cs → c.allowedTop "Ingress::get_ci" [addr] h →
    c.κ (ixAddr a) ≠ Core.unresolvedKey → Core.Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h a addr →
    loadValue h' ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, idx]) →
    ∃ (cm : Ixon.Constant) (b : Bytes.Address) (i : F),
      Ix.Cert.recordAt c.E (ixAddr a) = some cm ∧ Bytes.RepAddressRef addrTy h' b blk ∧
      idx = .field i ∧ cm.info = .iPrj ⟨(ZMod.val i).toUInt64, ixAddr b⟩
  projTables : ∀ (bp ip ptr : SV) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (i : F),
    ObsFn W "KernelModeled::proj_ctor" [bp, ip] h ptr h' cs →
    c.allowedTop "KernelModeled::proj_ctor" [bp, ip] h → Core.Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h b bp → ip = .field i →
    c.FamAt (ixAddr b) (ZMod.val i) → Core.ProjPermitted c.κ (Core.iprjAddr (ixAddr b) (ZMod.val i)) →
    (∃ ci, c.env.find? (c.κ (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) = some ci ∧
      Core.CIPtrRep c.κ h' ptr ci) ∧
    ∀ (sap sptr nl ty np u blk : SV) (h1 h2 : Heap F) (cs1 : List (Call F)) (s : Bytes.Address),
      ObsFn W "Ingress::get_ci" [sap] h1 sptr h2 cs1 → Core.Good c.toCtx cs1 →
      Bytes.RepAddressRef addrTy h1 s sap →
      loadValue h2 sptr = .ok (.construct kciEnum "Induct" [nl, ty, np, .field 0, .field 1, u, blk, .field i]) →
      Bytes.RepAddressRef addrTy h2 b blk →
      ∀ (j : Nat) (cvC : ConstantVal .anon) (nP nF : Nat),
        c.env.find? (c.κ (Core.cprjAddr (ixAddr b) (ZMod.val i) j)) = some (.ctorInfo cvC nP nF) →
        (cvC.type.stripPis 1).isSome = true →
        ∃ tbl : ProjTable .anon,
          c.env.find? (projTableName (c.κ (Core.iprjAddr (ixAddr b) (ZMod.val i)))) = some (.projInfo tbl) ∧
          tbl.structName = c.κ (Core.iprjAddr (ixAddr b) (ZMod.val i)) ∧
          tbl.ctor = c.κ (Core.cprjAddr (ixAddr b) (ZMod.val i) j) ∧ tbl.numParams = nP ∧
          tbl.numFields = nF ∧ tbl.levelParams = cvC.levelParams ∧
          (∀ cb xs ind, Ix.Cert.recordAt c.E (ixAddr b) = some cb → cb.info = .muts xs →
            xs[ZMod.val i]? = some (.indc ind) → nP = ind.params.toNat) ∧
          (∀ f, f < nF → c.env.findProj? tbl.structName f = some (tbl.entry f) ∧
            TowerHead c.env (tbl.entry f)) ∧
          structProjBodies tbl.structName nP nF cvC.type = some tbl.bodies ∧
          (∃ sorts : List Level, sorts.length = nF ∧
            tbl.guards = structProjGuards cvC.type nP nF sorts) ∧
          ∃ bs body, cvC.type.stripPis (nP + nF) = some (bs, body) ∧
            ∀ bm ∈ bs, bm.2.pw = Level.zeronessOf tbl.structSort
  projTablesAt_of_perm : ∀ (bp sap ptr nl ty np u blk : SV) (h h' h1 h2 : Heap F)
      (cs cs1 : List (Call F)) (b s : Bytes.Address) (i : F),
    ObsFn W "KernelModeled::proj_allowed_at" [bp, .field i] h (.field 1) h' cs →
    c.allowedTop "KernelModeled::proj_allowed_at" [bp, .field i] h → Core.Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h b bp →
    Core.ProjPermitted c.κ (Core.iprjAddr (ixAddr b) (ZMod.val i)) →
    ObsFn W "Ingress::get_ci" [sap] h1 ptr h2 cs1 → Core.Good c.toCtx cs1 →
    Bytes.RepAddressRef addrTy h1 s sap →
    loadValue h2 ptr =
      .ok (.construct kciEnum "Induct" [nl, ty, np, .field 0, .field 1, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h2 b blk →
    ∀ (j : Nat) (cvC : ConstantVal .anon) (nP nF : Nat),
      c.env.find? (c.κ (Core.cprjAddr (ixAddr b) (ZMod.val i) j)) = some (.ctorInfo cvC nP nF) →
      0 < nF →
      ∃ tbl : ProjTable .anon,
        c.env.find? (projTableName (c.κ (Core.iprjAddr (ixAddr b) (ZMod.val i)))) = some (.projInfo tbl) ∧
        tbl.structName = c.κ (Core.iprjAddr (ixAddr b) (ZMod.val i)) ∧
        tbl.ctor = c.κ (Core.cprjAddr (ixAddr b) (ZMod.val i) j) ∧ tbl.numParams = nP ∧
        tbl.numFields = nF ∧ tbl.levelParams = cvC.levelParams ∧
        (∀ cb xs ind, Ix.Cert.recordAt c.E (ixAddr b) = some cb → cb.info = .muts xs →
          xs[ZMod.val i]? = some (.indc ind) → nP = ind.params.toNat) ∧
        (∀ f, f < nF → c.env.findProj? tbl.structName f = some (tbl.entry f) ∧
          TowerHead c.env (tbl.entry f)) ∧
        structProjBodies tbl.structName nP nF cvC.type = some tbl.bodies ∧
        (∃ sorts : List Level, sorts.length = nF ∧
          tbl.guards = structProjGuards cvC.type nP nF sorts) ∧
        ∃ bs body, cvC.type.stripPis (nP + nF) = some (bs, body) ∧
          ∀ bm ∈ bs, bm.2.pw = Level.zeronessOf tbl.structSort
  unitLike : ∀ (ap ptr : SV) (h h' : Heap F) (cs : List (Call F)) (a : Bytes.Address)
      (nl ty u blk : SV) (p i : F) (b : Bytes.Address)
      (cvT : ConstantVal .anon) (caps : IndCaps .anon) (cvC : ConstantVal .anon) (nPc : Nat),
    ObsFn W "Ingress::get_ci" [ap] h ptr h' cs → Core.Good c.toCtx cs → Bytes.RepAddressRef addrTy h a ap →
    loadValue h' ptr = .ok (.construct kciEnum "Induct"
      [nl, ty, .field p, .field 0, .field 1, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h' b blk →
    c.env.find? (c.κ (ixAddr a)) = some (.indInfo cvT caps) →
    Core.FewInductives c.toCtx (ixAddr b) →
    c.env.find? (c.κ (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) = some (.ctorInfo cvC nPc 0) →
    caps.unitlike = true ∧ caps.unitParams = ZMod.val p ∧
      (reservedBasisNames.contains (c.κ (ixAddr a)) = false ∨
        (ZMod.val p = 0 ∧ ∀ us, isUnitLikeTy c.env (.const (c.κ (ixAddr a)) us) = true))
  unitLikeRaw : ∀ (ap ptr : SV) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (nl ty u blk : SV) (p i : F) (b : Bytes.Address)
      (cvT : ConstantVal .anon) (caps : IndCaps .anon),
    ObsFn W "Ingress::get_ci" [ap] h ptr h' cs → c.allowedTop "Ingress::get_ci" [ap] h →
    c.κ (ixAddr a) ≠ Core.unresolvedKey → Core.Good c.toCtx cs → Bytes.RepAddressRef addrTy h a ap →
    loadValue h' ptr = .ok (.construct kciEnum "Induct"
      [nl, ty, .field p, .field 0, .field 1, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h' b blk →
    c.env.find? (c.κ (ixAddr a)) = some (.indInfo cvT caps) → Core.FewInductives c.toCtx (ixAddr b) →
    Core.ZeroFieldCtorLoad c b i → Core.NonrecursiveLoad c a →
    caps.unitlike = true ∧ caps.unitParams = ZMod.val p ∧
      (reservedBasisNames.contains (c.κ (ixAddr a)) = false ∨
        (ZMod.val p = 0 ∧ ∀ us, isUnitLikeTy c.env (.const (c.κ (ixAddr a)) us) = true))
  eta : ∀ (ac b sa : Bytes.Address) (i : F) (j : Nat) (cvc cvT : ConstantVal .anon)
      (caps : IndCaps .anon) (cnP cnF : Nat) (us : List KLevel) (l : KLevel)
      (bp ptr nl ty np u blk idx : SV) (h1 h2 : Heap F) (cs1 : List (Call F)),
    c.env.find? (c.κ (ixAddr ac)) = some (.ctorInfo cvc cnP cnF) →
    cvc.name = c.κ (Core.cprjAddr (ixAddr b) (ZMod.val i) j) → 0 < cnF →
    ObsFn W "Ingress::get_ci_iprj" [bp, .field i] h1 ptr h2 cs1 → Core.Good c.toCtx cs1 →
    Bytes.RepAddressRef addrTy h1 b bp →
    loadValue h2 ptr =
      .ok (.construct kciEnum "Induct" [nl, ty, np, .field 0, .field 1, u, blk, idx]) →
    c.env.find? (c.κ (Core.iprjAddr (ixAddr b) (ZMod.val i))) = some (.indInfo cvT caps) →
    (∃ (bq : SV) (h3 h4 : Heap F) (cs3 : List (Call F)),
      ObsFn W "KernelModeled::block_is_modeled" [bq] h3 (.field 0) h4 cs3 ∧ Core.Good c.toCtx cs3 ∧
        Bytes.RepAddressRef addrTy h3 b bq) →
    Core.piSortAt cnP (Core.posOf cvT.levelParams cvT.type) = some l →
    (¬ ∀ φ, Level.eval φ (Level.subst (List.range us.length) us l) = 0) →
    (∃ (sp v : SV) (h5 h6 : Heap F) (cs5 : List (Call F)),
      ObsFn W "KernelWhnf::struct_is_rec" [sp] h5 v h6 cs5 ∧ v ≠ .field 1 ∧ Core.Good c.toCtx cs5 ∧
        Bytes.RepAddressRef addrTy h5 sa sp) →
    ixAddr sa = Core.iprjAddr (ixAddr b) (ZMod.val i) →
    (caps.eta = true ∧ caps.etaCtor = some (c.κ (ixAddr ac)) ∧ caps.etaFields = cnF ∧
      caps.etaParams = cnP ∧ cvc.levelParams = cvT.levelParams) ∧
      Core.EtaUseFacts c.env (c.κ (Core.iprjAddr (ixAddr b) (ZMod.val i)))
      (c.κ (ixAddr ac)) cvT caps cnP cnF
  etaIota : ∀ (pp ptr nl ty u blk : SV) (h1 h2 : Heap F) (cs1 : List (Call F))
      (pa b : Bytes.Address) (i m : F) (cvT cvc : ConstantVal .anon)
      (caps : IndCaps .anon) (cnP cnF : Nat) (us : List KLevel) (l : KLevel),
    ObsFn W "Ingress::get_ci" [pp] h1 ptr h2 cs1 → Core.Good c.toCtx cs1 →
    Bytes.RepAddressRef addrTy h1 pa pp →
    loadValue h2 ptr = .ok (.construct kciEnum "Induct"
      [nl, ty, .field m, .field 0, .field 1, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h2 b blk →
    c.env.find? (c.κ (ixAddr pa)) = some (.indInfo cvT caps) →
    c.env.find? (c.κ (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) = some (.ctorInfo cvc cnP cnF) →
    (∃ (bq : SV) (h3 h4 : Heap F) (cs3 : List (Call F)),
      ObsFn W "KernelModeled::block_is_multi" [bq] h3 (.field 0) h4 cs3 ∧ Core.Good c.toCtx cs3 ∧
        Bytes.RepAddressRef addrTy h3 b bq) →
    (∃ (sp v : SV) (h5 h6 : Heap F) (cs5 : List (Call F)),
      ObsFn W "KernelWhnf::struct_is_rec" [sp] h5 v h6 cs5 ∧ v ≠ .field 1 ∧ Core.Good c.toCtx cs5 ∧
        Bytes.RepAddressRef addrTy h5 pa sp) →
    Core.piSortAt (ZMod.val m) (Core.posOf cvT.levelParams cvT.type) = some l →
    (Level.subst (List.range us.length) us l).isNeverZero = true →
    (caps.eta = true ∧
      caps.etaCtor = some (c.κ (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) ∧ caps.etaFields = cnF ∧
      caps.etaParams = cnP ∧ cnP = ZMod.val m ∧ cvc.levelParams = cvT.levelParams) ∧
      Core.EtaUseFacts c.env (c.κ (ixAddr pa))
      (c.κ (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) cvT caps cnP cnF
  recordShape : ∀ (ap r : SV) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (cst : Ixon.Constant),
    ObsFn W "Ingress::load_verified_constant" [ap] h r h' cs → Core.Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h a ap →
    Ix.Cert.recordAt c.E (ixAddr a) = some cst →
    Callees.ConstShapeRep h' cst r
  inductBlock : ∀ (addr ptr : SV) (h h' : Heap F) (cs : List (Call F))
      (a b : Bytes.Address) (nl ty np ni nc u blk : SV) (i : F),
    ObsFn W "Ingress::get_ci" [addr] h ptr h' cs → c.allowedTop "Ingress::get_ci" [addr] h →
      c.κ (ixAddr a) ≠ Core.unresolvedKey → Core.Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h a addr →
    loadValue h' ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h' b blk →
    ∃ (cb : Ixon.Constant) (xs : Array Ixon.MutConst) (ind : Ixon.Inductive),
      Ix.Cert.recordAt c.E (ixAddr b) = some cb ∧ cb.info = .muts xs ∧
      xs[ZMod.val i]? = some (.indc ind)
  projCtorTele : ∀ (bp ip ptr : SV) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (i : F),
    ObsFn W "KernelModeled::proj_ctor" [bp, ip] h ptr h' cs → Core.Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h b bp → ip = .field i →
    ∀ (j : Nat) (cvC : ConstantVal .anon) (nP nF : Nat) (tbl : ProjTable .anon),
      c.env.find? (c.κ (Core.cprjAddr (ixAddr b) (ZMod.val i) j)) = some (.ctorInfo cvC nP nF) →
      c.env.find? (projTableName (c.κ (Core.iprjAddr (ixAddr b) (ZMod.val i)))) =
        some (.projInfo tbl) →
      Expr.ctorTeleOk cvC.type (nP + nF) = true
  projFire : Core.ProjTablesFire c.t c.E c.env
  canonical : ∀ (x : _root_.Address) (lc : Ixon.LazyConstant) (info : Ixon.ConstantInfo),
    (⟨info, #[], #[], #[], #[]⟩ : Ixon.Constant).wireWF →
    c.E.consts.get? x = some lc → lc.rawBytes = Ixon.serConstant ⟨info, #[], #[], #[], #[]⟩ →
      ∀ cm, lc.get? = some cm → cm.info = info
  storedRes : ∀ (a : _root_.Address) (ci : ConstantInfo .anon),
    c.env.find? (Core.keyOf c.t a) = some ci → c.κ a ≠ Core.unresolvedKey
  findRes : ∀ (a : _root_.Address) (ci : ConstantInfo .anon),
    c.env.find? (c.κ a) = some ci → c.κ a ≠ Core.unresolvedKey
  ctorIndRes : ∀ (b : _root_.Address) (i j : Nat) (cv : ConstantVal .anon) (nP nF : Nat),
    Core.HashedBlockAt c.E b →
    c.env.find? (c.κ (Core.cprjAddr b i j)) = some (.ctorInfo cv nP nF) →
    c.κ (Core.iprjAddr b i) ≠ Core.unresolvedKey
  ctorIndPerm_of_recEta : ∀ (a b : _root_.Address) (i j : Nat) (cvT : ConstantVal .anon)
      (caps : IndCaps .anon) (cv : ConstantVal .anon) (nP nF : Nat),
    Core.HashedBlockAt c.E b →
    c.env.find? (c.κ a) = some (.indInfo cvT caps) → cvT.name = c.κ (Core.iprjAddr b i) →
    c.env.find? (c.κ (Core.cprjAddr b i j)) = some (.ctorInfo cv nP nF) →
    (∃ k cvR mI rP rl, c.env.find? k = some (.recInfo cvR mI rP [rl]) ∧
      rl.eta = true ∧ rl.ctor = cv.name) →
    Core.ProjPermitted c.κ a
  roleRes : ∀ (r : Role) (a : _root_.Address), c.inForce r → Core.fabricatedRole r = true →
    c.t.addressOf? r = some a → c.κ a ≠ Core.unresolvedKey

/-- Package a `ScopedLoadFactsPerm c` together with the `FewInductives` branch of `ctorIndPerm`
into a full `Core.ScopedLoadFacts c`. -/
theorem ScopedLoadFactsPerm.toScopedLoadFacts {c : ScopedCtx} (h : ScopedLoadFactsPerm c)
    (hctorFew : ∀ (a b : _root_.Address) (i j : Nat) (cvT : ConstantVal .anon)
      (caps : IndCaps .anon) (cv : ConstantVal .anon) (nP nF : Nat),
      Core.HashedBlockAt c.E b →
      c.env.find? (c.κ a) = some (.indInfo cvT caps) → cvT.name = c.κ (Core.iprjAddr b i) →
      c.env.find? (c.κ (Core.cprjAddr b i j)) = some (.ctorInfo cv nP nF) →
      Core.FewInductives c.toCtx b → Core.ProjPermitted c.κ a) :
    Core.ScopedLoadFacts c :=
  { getCI := h.getCI
    getCprj := h.getCprj
    getIprj := h.getIprj
    indRecord := h.indRecord
    inductRecord := h.inductRecord
    projTables := h.projTables
    projTablesAt := h.projTablesAt_of_perm
    unitLike := h.unitLike
    unitLikeRaw := h.unitLikeRaw
    eta := h.eta
    etaIota := h.etaIota
    recordShape := h.recordShape
    inductBlock := h.inductBlock
    projCtorTele := h.projCtorTele
    projFire := h.projFire
    canonical := h.canonical
    storedRes := h.storedRes
    findRes := h.findRes
    ctorIndRes := h.ctorIndRes
    ctorIndPerm := fun a b i j cvT caps cv nP nF hbh hfI hnI hfC hwit =>
      hwit.elim
        (h.ctorIndPerm_of_recEta a b i j cvT caps cv nP nF hbh hfI hnI hfC)
        (hctorFew a b i j cvT caps cv nP nF hbh hfI hnI hfC)
    roleRes := h.roleRes }

/-- Multi-member constructor-stage load facts on the newly staged constructor constants `added`
over `c₁ = ⟨E₀, env₁, t, lim⟩` staged over `pre = env`. -/
structure BlockCtorLoads (c₁ : Core.Ctx) (pre : Env .anon) (added : List (ConstantInfo .anon)) : Prop where
  getCI : ∀ (addr ptr : SV) (h h' : Heap F) (cs : List (Call F)) (a : Bytes.Address)
      (ci : ConstantInfo .anon),
    ci ∈ added →
    ObsFn W "Ingress::get_ci" [addr] h ptr h' cs → Core.Good c₁ cs →
    Bytes.RepAddressRef addrTy h a addr → Core.keyOf c₁.t (ixAddr a) = ci.name →
    Core.CIPtrRep (Core.Ctx.stagedOver ⟨c₁.E, ⟨added ++ c₁.env.consts⟩, c₁.t, c₁.lim⟩ pre).κ h' ptr ci
  getCprj : ∀ (bp ptr : SV) (i j : F) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address)
      (cv : ConstantVal .anon) (nP nF : Nat),
    ConstantInfo.ctorInfo cv nP nF ∈ added →
    ObsFn W "Ingress::get_ci_cprj" [bp, .field i, .field j] h ptr h' cs → Core.Good c₁ cs →
    Bytes.RepAddressRef addrTy h b bp →
    Core.keyOf c₁.t (Core.cprjAddr (ixAddr b) (ZMod.val i) (ZMod.val j)) = cv.name →
    Core.CIPtrRep (Core.Ctx.stagedOver ⟨c₁.E, ⟨added ++ c₁.env.consts⟩, c₁.t, c₁.lim⟩ pre).κ h' ptr
      (.ctorInfo cv nP nF)
  indStored : ∀ (b : _root_.Address) (i j : Nat) (cv : ConstantVal .anon) (nP nF : Nat),
    ConstantInfo.ctorInfo cv nP nF ∈ added →
    Core.HashedBlockAt c₁.E b →
    Core.keyOf c₁.t (Core.cprjAddr b i j) = cv.name →
    (∃ cvT caps, c₁.env.find? (Core.keyOf c₁.t (Core.iprjAddr b i)) = some (.indInfo cvT caps)) ∧
    pre.find? (Core.keyOf c₁.t (Core.iprjAddr b i)) = none ∧
    c₁.env.find? (Core.keyOf c₁.t (Core.projMarker (Core.iprjAddr b i))) = none
  unitLike : ∀ (ap ptr : SV) (h h' : Heap F) (cs : List (Call F)) (a : Bytes.Address)
      (nl ty u blk : SV) (p i : F) (b : Bytes.Address)
      (cvT : ConstantVal .anon) (caps : IndCaps .anon) (cvC : ConstantVal .anon) (nPc : Nat),
    ConstantInfo.ctorInfo cvC nPc 0 ∈ added →
    ObsFn W "Ingress::get_ci" [ap] h ptr h' cs → Core.Good c₁ cs → Bytes.RepAddressRef addrTy h a ap →
    loadValue h' ptr = .ok (.construct kciEnum "Induct"
      [nl, ty, .field p, .field 0, .field 1, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h' b blk →
    c₁.env.find? (Core.keyOf c₁.t (ixAddr a)) = some (.indInfo cvT caps) →
    Core.FewInductives c₁ (ixAddr b) →
    Core.keyOf c₁.t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0) = cvC.name →
    False
  eta : ∀ (ac b sa : Bytes.Address) (i : F) (j : Nat) (cvc cvT : ConstantVal .anon)
      (caps : IndCaps .anon) (cnP cnF : Nat) (bp ptr : SV) (h1 h2 : Heap F) (cs1 : List (Call F)),
    ConstantInfo.ctorInfo cvc cnP cnF ∈ added →
    Core.keyOf c₁.t (Core.cprjAddr (ixAddr b) (ZMod.val i) j) = cvc.name →
    ObsFn W "Ingress::get_ci_iprj" [bp, .field i] h1 ptr h2 cs1 → Core.Good c₁ cs1 →
    Bytes.RepAddressRef addrTy h1 b bp →
    (∃ (bq : SV) (h3 h4 : Heap F) (cs3 : List (Call F)),
      ObsFn W "KernelModeled::block_is_modeled" [bq] h3 (.field 0) h4 cs3 ∧ Core.Good c₁ cs3 ∧
        Bytes.RepAddressRef addrTy h3 b bq) →
    False
  etaIota : ∀ (pp ptr nl ty u blk : SV) (h1 h2 : Heap F) (cs1 : List (Call F))
      (pa b : Bytes.Address) (i m : F) (cvT cvc : ConstantVal .anon)
      (caps : IndCaps .anon) (cnP cnF : Nat),
    ConstantInfo.ctorInfo cvc cnP cnF ∈ added →
    ObsFn W "Ingress::get_ci" [pp] h1 ptr h2 cs1 → Core.Good c₁ cs1 →
    Bytes.RepAddressRef addrTy h1 pa pp →
    loadValue h2 ptr = .ok (.construct kciEnum "Induct"
      [nl, ty, .field m, .field 0, .field 1, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h2 b blk →
    c₁.env.find? ((c₁.stagedOver pre).κ (ixAddr pa)) = some (.indInfo cvT caps) →
    Core.keyOf c₁.t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0) = cvc.name →
    (∃ (bq : SV) (h3 h4 : Heap F) (cs3 : List (Call F)),
      ObsFn W "KernelModeled::block_is_multi" [bq] h3 (.field 0) h4 cs3 ∧ Core.Good c₁ cs3 ∧
        Bytes.RepAddressRef addrTy h3 b bq) →
    (∃ (sp v : SV) (h5 h6 : Heap F) (cs5 : List (Call F)),
      ObsFn W "KernelWhnf::struct_is_rec" [sp] h5 v h6 cs5 ∧ v ≠ .field 1 ∧ Core.Good c₁ cs5 ∧
        Bytes.RepAddressRef addrTy h5 pa sp) →
    False
  projCtorTele : ∀ (cvC : ConstantVal .anon) (nP nF : Nat),
    ConstantInfo.ctorInfo cvC nP nF ∈ added →
    Expr.ctorTeleOk cvC.type (nP + nF) = true

/-- **Stage 2→3 abstract `ScopedLoadFactsPerm` lift across `consBlockCtors`**: lifts
`Core.ScopedLoadFacts (c₁.stagedOver pre)` to `ScopedLoadFactsPerm (c₂.stagedOver pre)` when
`added` consists solely of fresh `.ctorInfo` entries with distinct 32-byte keys. -/
theorem stagedLoadsPerm_consBlockCtors {c₁ : Core.Ctx} {pre : Env .anon}
    {added : List (ConstantInfo .anon)}
    (hlf₁ : Core.ScopedLoadFacts (c₁.stagedOver pre))
    (htwf : c₁.t.wf = true)
    (hext₁ : EnvExt pre c₁.env)
    (hext₂ : EnvExt c₁.env ⟨added ++ c₁.env.consts⟩)
    (hnd : (added.map (·.name)).Nodup)
    (hfresh₁ : ∀ ci ∈ added, c₁.env.find? ci.name = none)
    (honlyCtor : ∀ ci ∈ added, ∃ cv nP nF f,
      ci = .ctorInfo cv nP nF ∧ cv.name = Core.keyOf c₁.t f ∧ f.hash.size = 32)
    (heta₁ : Decl.EtaStable c₁.env)
    (hrecInPre : ∀ k cvR mI rP rl,
      (⟨added ++ c₁.env.consts⟩ : Env .anon).find? k = some (.recInfo cvR mI rP [rl]) →
      rl.eta = true → ∃ cvC nP nF, pre.find? rl.ctor = some (.ctorInfo cvC nP nF))
    (hctors : BlockCtorLoads c₁ pre added) :
    ScopedLoadFactsPerm (Core.Ctx.stagedOver ⟨c₁.E, ⟨added ++ c₁.env.consts⟩, c₁.t, c₁.lim⟩ pre) := by
  let cS₁ : ScopedCtx := c₁.stagedOver pre
  let c₂ : Core.Ctx := ⟨c₁.E, ⟨added ++ c₁.env.consts⟩, c₁.t, c₁.lim⟩
  let cS₂ : ScopedCtx := c₂.stagedOver pre
  have keep : ∀ x, cS₁.κ x ≠ Core.unresolvedKey → cS₂.κ x = cS₁.κ x := fun x hx =>
    Decl.stagedOver_keep (c₁ := c₁) (c₂ := c₂) (pre₁ := pre) (pre₂ := pre)
      rfl (fun hf => ⟨_, hext₂.find hf⟩) (fun hf => ⟨_, hf⟩) x hx
  have storedNe₁ : ∀ {x : _root_.Address} {ci : ConstantInfo .anon},
      c₁.env.find? (cS₁.κ x) = some ci → ci.name ≠ Core.unresolvedKey := fun hf => by
    rw [Core.WhnfAux.name_of_find hf]; exact hlf₁.findRes _ _ hf
  have haddedNeUnres : ∀ ci ∈ added, ci.name ≠ Core.unresolvedKey := by
    intro ci hci
    obtain ⟨cv, nP, nF, f, rfl, hfn, _⟩ := honlyCtor ci hci
    change cv.name ≠ Core.unresolvedKey
    rw [hfn]; exact Core.Resolved.ne
  have haddedNotMarker : ∀ ci ∈ added, ∀ g : _root_.Address,
      ci.name ≠ Core.keyOf c₁.t (Core.projMarker g) := by
    intro ci hci g
    obtain ⟨cv, nP, nF, f, rfl, hfn, hsz⟩ := honlyCtor ci hci
    change cv.name ≠ Core.keyOf c₁.t (Core.projMarker g)
    rw [hfn]; exact keyOf_ne_projMarker_of_size htwf hsz
  have splitKey : ∀ x, ¬ Core.IsProjMarker x → cS₂.κ x ≠ Core.unresolvedKey →
      (∃ ci ∈ added, Core.keyOf c₁.t x = ci.name) ∨ cS₁.κ x ≠ Core.unresolvedKey := by
    intro x hm h
    obtain ⟨ci, hci⟩ := Core.Ctx.stagedOver_key_ne (c := c₂) (pre := pre) h hm
    rcases find?_append_split hci with ⟨hmem, hnm⟩ | ⟨_, hold⟩
    · exact Or.inl ⟨ci, hmem, hnm.symm⟩
    · exact Or.inr (by rw [Core.Ctx.stagedOver_key_of_find (c := c₁) (pre := pre) hold]; exact Core.Resolved.ne)
  have old : ∀ {x : _root_.Address} {y : ConstantInfo .anon},
      cS₂.env.find? (cS₂.κ x) = some y → y ∉ added →
      c₁.env.find? (cS₁.κ x) = some y ∧ cS₂.κ x = cS₁.κ x := by
    intro x y hf hnotMem
    rcases find?_append_split hf with ⟨hmem, _⟩ | ⟨_, hfo⟩
    · exact (hnotMem hmem).elim
    · by_cases hr₂ : cS₂.κ x = Core.unresolvedKey
      · exfalso
        have hr₁ : cS₁.κ x = Core.unresolvedKey := by
          by_contra hr
          exact hr ((keep x hr).symm.trans hr₂)
        rw [hr₂, ← hr₁] at hfo
        exact hlf₁.findRes x y hfo hr₁
      · have e₂ : cS₂.κ x = Core.keyOf c₁.t x := cS₂.key_eq hr₂
        rw [e₂] at hfo
        have e₁ : cS₁.κ x = Core.keyOf c₁.t x := Core.Ctx.stagedOver_key_of_find (c := c₁) (pre := pre) hfo
        exact ⟨by rw [e₁]; exact hfo, e₂.trans e₁.symm⟩
  have indOld : ∀ {x : _root_.Address} {cv : ConstantVal .anon} {caps : IndCaps .anon},
      cS₂.env.find? (cS₂.κ x) = some (.indInfo cv caps) →
      c₁.env.find? (cS₁.κ x) = some (.indInfo cv caps) ∧ cS₂.κ x = cS₁.κ x := by
    intro x cv caps hf
    refine old hf fun hmem => ?_
    obtain ⟨_, _, _, _, hEq, _, _⟩ := honlyCtor _ hmem
    cases hEq
  have projOld : ∀ {k : KKey} {tbl : ProjTable .anon},
      cS₂.env.find? k = some (.projInfo tbl) → c₁.env.find? k = some (.projInfo tbl) := by
    intro k tbl hf
    rcases find?_append_split hf with ⟨hmem, _⟩ | ⟨_, hold⟩
    · obtain ⟨_, _, _, _, hEq, _, _⟩ := honlyCtor _ hmem; cases hEq
    · exact hold
  have addedKey : ∀ {x : _root_.Address} {ci : ConstantInfo .anon},
      ci ∈ added → cS₂.env.find? (cS₂.κ x) = some ci → Core.keyOf c₁.t x = ci.name := by
    intro x ci hci hf
    have hn : ci.name = cS₂.κ x := Core.WhnfAux.name_of_find hf
    have hr : cS₂.κ x ≠ Core.unresolvedKey := by rw [← hn]; exact haddedNeUnres ci hci
    exact (cS₂.key_eq hr).symm.trans hn.symm
  have permDown : ∀ {x : _root_.Address}, Core.ProjPermitted cS₂.κ x → Core.ProjPermitted cS₁.κ x := by
    intro x hperm
    have hne : cS₂.κ (Core.projMarker x) ≠ Core.unresolvedKey := hperm.ne
    -- `cS₂.κ (projMarker x) ≠ unresolvedKey` iff `c₂.resolvesOver pre (projMarker x) = true`
    by_contra hnot
    have hne1 : cS₁.κ (Core.projMarker x) = Core.unresolvedKey := by
      by_contra h1; exact hnot ⟨h1⟩
    -- Neither `pre.find? (keyOf t x)` nor `c₁.env.find? (keyOf t (projMarker x))` can be `some`.
    have hpreNone : pre.find? (Core.keyOf c₁.t x) = none := by
      cases hp : pre.find? (Core.keyOf c₁.t x) with
      | none => rfl
      | some ci =>
        exfalso
        exact hnot (Core.Ctx.stagedOver_projPermitted_of_find (c := c₁) (pre := pre) hp)
    have hmk1None : c₁.env.find? (Core.keyOf c₁.t (Core.projMarker x)) = none := by
      cases hm : c₁.env.find? (Core.keyOf c₁.t (Core.projMarker x)) with
      | none => rfl
      | some ci =>
        exfalso
        have h1 : cS₁.κ (Core.projMarker x) = Core.keyOf c₁.t (Core.projMarker x) :=
          Core.Ctx.stagedOver_key_of_find (c := c₁) (pre := pre) hm
        rw [h1] at hne1
        exact Core.Resolved.ne hne1
    have hmk2None : c₂.env.find? (Core.keyOf c₁.t (Core.projMarker x)) = none :=
      find?_projMarker_none_of_append hmk1None (fun ci hci => haddedNotMarker ci hci x)
    exact Core.Ctx.stagedOver_not_projPermitted (c := c₂) (pre := pre) hpreNone hmk2None hperm
  have famDown : ∀ {b : _root_.Address} {i : Nat}, Core.HashedBlockAt c₁.E b →
      cS₂.FamAt b i → cS₁.FamAt b i := by
    intro b i hbh hfam
    rcases hfam with ⟨cv, caps, hf⟩ | ⟨j, cv, nP, nF, hf⟩
    · exact Or.inl ⟨cv, caps, (indOld hf).1⟩
    · by_cases hmem : ConstantInfo.ctorInfo cv nP nF ∈ added
      · obtain ⟨⟨cvT, caps, hfindI⟩, _, _⟩ := hctors.indStored b i j cv nP nF hmem hbh (addedKey hmem hf)
        have ek : cS₁.κ (Core.iprjAddr b i) = Core.keyOf c₁.t (Core.iprjAddr b i) :=
          Core.Ctx.stagedOver_key_of_find (c := c₁) (pre := pre) hfindI
        exact Or.inl ⟨cvT, caps, ek ▸ hfindI⟩
      · exact Or.inr ⟨j, cv, nP, nF, (old hf hmem).1⟩
  have addedNoIndProj : ∀ {b : _root_.Address} {i j : Nat} {cv : ConstantVal .anon} {nP nF : Nat},
      ConstantInfo.ctorInfo cv nP nF ∈ added → Core.HashedBlockAt c₁.E b →
      Core.keyOf c₁.t (Core.cprjAddr b i j) = cv.name →
      ¬ Core.ProjPermitted cS₂.κ (Core.iprjAddr b i) := by
    intro b i j cv nP nF hmem hbh hnm
    obtain ⟨_, hpreNone, hmk1None⟩ := hctors.indStored b i j cv nP nF hmem hbh hnm
    have hmk2None : c₂.env.find? (Core.keyOf c₁.t (Core.projMarker (Core.iprjAddr b i))) = none :=
      find?_projMarker_none_of_append hmk1None (fun ci hci => haddedNotMarker ci hci _)
    exact Core.Ctx.stagedOver_not_projPermitted (c := c₂) (pre := pre) hpreNone hmk2None
  have good₁ : ∀ {cs : List (Call F)}, Core.CoreGood cS₂ cs → Core.CoreGood cS₁ cs :=
    fun g => ⟨g.noCollision, g.bounded, fun _ _ => trivial⟩
  exact
    { getCI := by
        intro addr ptr h h' cs a ev _ res good ha
        rcases splitKey (ixAddr a) (Core.ixAddr_not_marker a) res with ⟨ci, hci, hnew⟩ | hold
        · have hf0 : cS₂.env.find? (Core.keyOf c₁.t (ixAddr a)) = some ci := by
            rw [hnew]; exact find?_append_of_mem_nodup hnd hci
          refine ⟨ci, ?_, hctors.getCI addr ptr h h' cs a ci hci ev good.raw ha hnew⟩
          rw [cS₂.key_eq res]; exact hf0
        · obtain ⟨ci, hf, hrep⟩ := hlf₁.getCI addr ptr h h' cs a ev trivial hold (good₁ good) ha
          refine ⟨ci, ?_, hrep.rekey_mono keep (storedNe₁ hf)⟩
          rw [keep _ hold]; exact hext₂.find hf
      getCprj := by
        intro bp ptr i j h h' cs b ev _ hfam good hb
        have hbh : Core.HashedBlockAt c₁.E (ixAddr b) :=
          Ingress.hashedBlockAt_of_get_ci_cprj good.raw hb ev
        obtain ⟨⟨ci₀, hrep₀⟩, hall⟩ :=
          hlf₁.getCprj bp ptr i j h h' cs b ev trivial (famDown hbh hfam) (good₁ good) hb
        refine ⟨hrep₀.rekey_exists keep, fun cv nP nF hf => ?_⟩
        by_cases hmem : ConstantInfo.ctorInfo cv nP nF ∈ added
        · exact hctors.getCprj bp ptr i j h h' cs b cv nP nF hmem ev good.raw hb (addedKey hmem hf)
        · obtain ⟨hf₁, -⟩ := old hf hmem
          exact (hall cv nP nF hf₁).rekey_mono keep (storedNe₁ hf₁)
      getIprj := by
        intro bp ptr i h h' cs b ev _ hfam good hb
        have hbh : Core.HashedBlockAt c₁.E (ixAddr b) :=
          Ingress.hashedBlockAt_of_get_ci_iprj good.raw hb ev
        obtain ⟨ci, hf, hrep⟩ :=
          hlf₁.getIprj bp ptr i h h' cs b ev trivial (famDown hbh hfam) (good₁ good) hb
        refine ⟨ci, ?_, hrep.rekey_mono keep (storedNe₁ hf)⟩
        rw [keep _ (hlf₁.findRes _ _ hf)]; exact hext₂.find hf
      indRecord := hlf₁.indRecord
      inductRecord := by
        intro addr ptr h h' cs a nl ty np ni nc u blk idx ev _ res good ha hld
        rcases splitKey (ixAddr a) (Core.ixAddr_not_marker a) res with ⟨ci, hci, hnew⟩ | hold
        · exfalso
          obtain ⟨cv, nP, nF, _, rfl, _, _⟩ := honlyCtor ci hci
          obtain ⟨v, hv, hrep⟩ := hctors.getCI addr ptr h h' cs a _ hci ev good ha hnew
          cases hrep with
          | quot _ _ => exact loadValue_ctor_ne hv hld (by decide)
          | ctor _ _ _ _ _ => exact loadValue_ctor_ne hv hld (by decide)
        · exact hlf₁.inductRecord addr ptr h h' cs a nl ty np ni nc u blk idx ev trivial hold good ha hld
      projTables := by
        intro bp ip ptr h h' cs b i ev _ good hb hip hfam hperm
        have hbh : Core.HashedBlockAt c₁.E (ixAddr b) :=
          Ingress.hashedBlockAt_of_proj_ctor good ev hb hip
        obtain ⟨⟨ci, hf, hrep⟩, htab⟩ :=
          hlf₁.projTables bp ip ptr h h' cs b i ev trivial good hb hip (famDown hbh hfam) (permDown hperm)
        refine ⟨⟨ci, ?_, hrep.rekey_mono keep (storedNe₁ hf)⟩, ?_⟩
        · rw [keep _ (hlf₁.findRes _ _ hf)]; exact hext₂.find hf
        · intro sap sptr nl ty np u blk h1 h2 cs1 s evS gS hsS hldS hbS j cvC nP nF hctor' hbind
          have hnotMem : ConstantInfo.ctorInfo cvC nP nF ∉ added := fun hmem =>
            addedNoIndProj hmem hbh (addedKey hmem hctor') hperm
          obtain ⟨hc₁, ek⟩ := old hctor' hnotMem
          obtain ⟨tbl, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11⟩ :=
            htab sap sptr nl ty np u blk h1 h2 cs1 s evS gS hsS hldS hbS j cvC nP nF hc₁ hbind
          have ei := keep _ (hlf₁.ctorIndRes _ _ _ _ _ _ hbh hc₁)
          refine ⟨tbl, ?_, ?_, ?_, ht4, ht5, ht6, ht7, ?_, ht9, ht10, ht11⟩
          · rw [ei]; exact hext₂.find ht1
          · rw [ei]; exact ht2
          · rw [ek]; exact ht3
          · intro f' hf'
            obtain ⟨hp, hth⟩ := ht8 f' hf'
            exact ⟨hext₂.findProj? hp, hth.mono (fun _ _ _ hfind => hext₂.find hfind)⟩
      projTablesAt_of_perm := by
        intro bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i evM hall hgM hb hperm evG hgG
          hs hld hblk j cvC nP nF hctor' hnF
        have hbh : Core.HashedBlockAt c₁.E (ixAddr b) :=
          Ingress.hashedBlockAt_of_get_ci_induct hgG evG hs hld hblk
        have hnotMem : ConstantInfo.ctorInfo cvC nP nF ∉ added := fun hmem =>
          addedNoIndProj hmem hbh (addedKey hmem hctor') hperm
        obtain ⟨hc₁, ek⟩ := old hctor' hnotMem
        obtain ⟨tbl, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11⟩ :=
          hlf₁.projTablesAt bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i evM hall hgM hb
            (permDown hperm) evG hgG hs hld hblk j cvC nP nF hc₁ hnF
        have ei := keep _ (hlf₁.ctorIndRes _ _ _ _ _ _ hbh hc₁)
        refine ⟨tbl, ?_, ?_, ?_, ht4, ht5, ht6, ht7, ?_, ht9, ht10, ht11⟩
        · rw [ei]; exact hext₂.find ht1
        · rw [ei]; exact ht2
        · rw [ek]; exact ht3
        · intro f' hf'
          obtain ⟨hp, hth⟩ := ht8 f' hf'
          exact ⟨hext₂.findProj? hp, hth.mono (fun _ _ _ hfind => hext₂.find hfind)⟩
      unitLike := by
        intro ap ptr h h' cs a nl ty u blk p i b cvT caps' cvC nPc ev good ha hld hb hfT hfew hfC
        obtain ⟨hT₁, eT⟩ := indOld hfT
        by_cases hmem : ConstantInfo.ctorInfo cvC nPc 0 ∈ added
        · exfalso
          have hTkey : cS₁.κ (ixAddr a) = Core.keyOf c₁.t (ixAddr a) :=
            cS₁.key_eq (hlf₁.findRes _ _ hT₁)
          rw [hTkey] at hT₁
          exact hctors.unitLike ap ptr h h' cs a nl ty u blk p i b cvT caps' cvC nPc hmem
            ev good ha hld hb hT₁ hfew (addedKey hmem hfC)
        · obtain ⟨hC₁, -⟩ := old hfC hmem
          obtain ⟨hu1, hu2, hu3⟩ := hlf₁.unitLike ap ptr h h' cs a nl ty u blk p i b cvT caps' cvC
            nPc ev good ha hld hb hT₁ hfew hC₁
          refine ⟨hu1, hu2, ?_⟩
          rw [eT]
          exact hu3.imp id (fun hr => ⟨hr.1, fun us => hext₂.isUnitLikeTy_mono (hr.2 us)⟩)
      unitLikeRaw := by
        intro ap ptr h h' cs a nl ty u blk p i b cvT caps' ev _ _ good ha hld hb hfT hfew hz hn
        obtain ⟨hT₁, eT⟩ := indOld hfT
        obtain ⟨hu1, hu2, hu3⟩ := hlf₁.unitLikeRaw ap ptr h h' cs a nl ty u blk p i b cvT caps'
          ev trivial (hlf₁.findRes _ _ hT₁) good ha hld hb hT₁ hfew
          ⟨hz.bp, hz.ptr, hz.before, hz.after, hz.calls, hz.observed, trivial, hz.good,
            hz.blockRep, hz.zeroFields⟩
          ⟨hn.ap, hn.before, hn.after, hn.calls, hn.observed, trivial, hn.good, hn.parentRep⟩
        refine ⟨hu1, hu2, ?_⟩
        rw [eT]
        exact hu3.imp id (fun hr => ⟨hr.1, fun us => hext₂.isUnitLikeTy_mono (hr.2 us)⟩)
      eta := by
        intro ac b sa i j cvc cvT caps' cnP cnF us l bp ptr nl ty np u blk idx h1 h2 cs1
          hfC hnm hpos ev good hb hld hfT hmod hsort hnz hrec hsa
        obtain ⟨hT₁, eT⟩ := indOld hfT
        by_cases hmem : ConstantInfo.ctorInfo cvc cnP cnF ∈ added
        · exfalso
          have hnC : cvc.name = cS₂.κ (ixAddr ac) := Core.WhnfAux.name_of_find hfC
          have hfC' : cS₂.env.find? (cS₂.κ (Core.cprjAddr (ixAddr b) (ZMod.val i) j)) =
              some (.ctorInfo cvc cnP cnF) := by rw [← hnm, hnC]; exact hfC
          exact hctors.eta ac b sa i j cvc cvT caps' cnP cnF bp ptr h1 h2 cs1 hmem
            (addedKey hmem hfC') ev good hb hmod
        · obtain ⟨hC₁, eC⟩ := old hfC hmem
          have hnC : cvc.name = cS₂.κ (ixAddr ac) := Core.WhnfAux.name_of_find hfC
          have hfC' : cS₂.env.find? (cS₂.κ (Core.cprjAddr (ixAddr b) (ZMod.val i) j)) =
              some (.ctorInfo cvc cnP cnF) := by rw [← hnm, hnC]; exact hfC
          obtain ⟨_, eN⟩ := old hfC' hmem
          obtain ⟨⟨he1, he2, he3, he4, he5⟩, huse⟩ := hlf₁.eta ac b sa i j cvc cvT caps' cnP cnF us
            l bp ptr nl ty np u blk idx h1 h2 cs1 hC₁ (hnm.trans eN) hpos ev good hb hld hT₁ hmod
            hsort hnz hrec hsa
          refine ⟨⟨he1, by rw [eC]; exact he2, he3, he4, he5⟩, ?_⟩
          rw [eT, eC]
          exact ⟨(hext₂.towerSlotsAll_eq hT₁ _).trans huse.towers, huse.sort,
            heta₁ _ _ cvT cvc caps' cnP cnF hT₁ he1 he2 hC₁ _ hext₂, huse.ctorHead_mono hext₂ hC₁⟩
      etaIota := by
        intro pp ptr nl ty u blk h1 h2 cs1 pa b i m cvT cvc caps' cnP cnF us l ev good hpa hld hb
          hfT hfC hmul hrec hsort hnz
        obtain ⟨hT₁, eT⟩ := indOld hfT
        by_cases hmem : ConstantInfo.ctorInfo cvc cnP cnF ∈ added
        · exact (hctors.etaIota pp ptr nl ty u blk h1 h2 cs1 pa b i m cvT cvc caps' cnP cnF hmem
            ev good hpa hld hb hT₁ (addedKey hmem hfC) hmul hrec).elim
        · obtain ⟨hC₁, eC⟩ := old hfC hmem
          obtain ⟨⟨he1, he2, he3, he4, he5, he6⟩, huse⟩ := hlf₁.etaIota pp ptr nl ty u blk h1 h2 cs1
            pa b i m cvT cvc caps' cnP cnF us l ev good hpa hld hb hT₁ hC₁ hmul hrec hsort hnz
          refine ⟨⟨he1, by rw [eC]; exact he2, he3, he4, he5, he6⟩, ?_⟩
          rw [eT, eC]
          exact ⟨(hext₂.towerSlotsAll_eq hT₁ _).trans huse.towers, huse.sort,
            heta₁ _ _ cvT cvc caps' cnP cnF hT₁ he1 he2 hC₁ _ hext₂, huse.ctorHead_mono hext₂ hC₁⟩
      recordShape := hlf₁.recordShape
      inductBlock := by
        intro addr ptr h h' cs a b nl ty np ni nc u blk i ev _ res good ha hld hblk
        rcases splitKey (ixAddr a) (Core.ixAddr_not_marker a) res with ⟨ci, hci, hnew⟩ | hold
        · exfalso
          obtain ⟨cv, nP, nF, _, rfl, _, _⟩ := honlyCtor ci hci
          obtain ⟨v, hv, hrep⟩ := hctors.getCI addr ptr h h' cs a _ hci ev good ha hnew
          cases hrep with
          | quot _ _ => exact loadValue_ctor_ne hv hld (by decide)
          | ctor _ _ _ _ _ => exact loadValue_ctor_ne hv hld (by decide)
        · exact hlf₁.inductBlock addr ptr h h' cs a b nl ty np ni nc u blk i ev trivial hold good ha hld hblk
      projCtorTele := by
        intro bp ip ptr h h' cs b i ev good hb hip j cvC nP nF tbl hctor' htbl
        by_cases hmem : ConstantInfo.ctorInfo cvC nP nF ∈ added
        · exact hctors.projCtorTele cvC nP nF hmem
        · obtain ⟨hc₁, -⟩ := old hctor' hmem
          have ei := keep _
            (hlf₁.ctorIndRes _ _ _ _ _ _ (Ingress.hashedBlockAt_of_proj_ctor good ev hb hip) hc₁)
          rw [ei] at htbl
          exact hlf₁.projCtorTele bp ip ptr h h' cs b i ev good hb hip j cvC nP nF tbl hc₁ (projOld htbl)
      projFire := hlf₁.projFire.keep (fun _ _ hf => hext₂.find hf) (fun _ _ htbl => projOld htbl)
      canonical := hlf₁.canonical
      storedRes := by
        intro a ci hf
        have e : cS₂.κ a = Core.keyOf c₁.t a := Core.Ctx.stagedOver_key_of_find (c := c₂) (pre := pre) hf
        rw [e]; exact Core.Resolved.ne
      findRes := by
        intro a ci hf
        by_cases hmem : ci ∈ added
        · rw [← Core.WhnfAux.name_of_find hf]; exact haddedNeUnres ci hmem
        · rw [(old hf hmem).2]; exact hlf₁.findRes a ci (old hf hmem).1
      ctorIndRes := by
        intro b i j cv nP nF hbh hf
        by_cases hmem : ConstantInfo.ctorInfo cv nP nF ∈ added
        · obtain ⟨⟨cvT, caps, hfindI⟩, _, _⟩ := hctors.indStored b i j cv nP nF hmem hbh (addedKey hmem hf)
          have hfindI2 := hext₂.find hfindI
          rw [Core.Ctx.stagedOver_key_of_find (c := c₂) (pre := pre) hfindI2]
          exact Core.Resolved.ne
        · obtain ⟨hf₁, -⟩ := old hf hmem
          have hr := hlf₁.ctorIndRes b i j cv nP nF hbh hf₁
          rw [keep _ hr]; exact hr
      ctorIndPerm_of_recEta := by
        intro a b i j cvT caps' cv nP nF hbh hfI hnI hfC hrec
        obtain ⟨k, cvR, mI, rP, rl, hfindR, hrleta, hrlctor⟩ := hrec
        have hfindR₁ : cS₁.env.find? k = some (.recInfo cvR mI rP [rl]) := by
          rcases find?_append_split hfindR with ⟨hmem, _⟩ | ⟨_, hold⟩
          · obtain ⟨_, _, _, _, hEq, _, _⟩ := honlyCtor _ hmem; cases hEq
          · exact hold
        obtain ⟨cvC', nP', nF', hpreC⟩ := hrecInPre k cvR mI rP rl hfindR hrleta
        rw [hrlctor] at hpreC
        have hc1C := hext₁.find hpreC
        have hnotMem : ConstantInfo.ctorInfo cv nP nF ∉ added := fun hmem => by
          have hnone := hfresh₁ (.ctorInfo cv nP nF) hmem
          change c₁.env.find? cv.name = none at hnone
          rw [hnone] at hc1C; cases hc1C
        obtain ⟨hC₁, -⟩ := old hfC hnotMem
        obtain ⟨hT₁, -⟩ := indOld hfI
        have hrI := hlf₁.ctorIndRes b i j cv nP nF hbh hC₁
        exact Core.ProjPermitted.of_keep keep
          (hlf₁.ctorIndPerm a b i j cvT caps' cv nP nF hbh hT₁ (hnI.trans (keep _ hrI)) hC₁
            (Or.inl ⟨k, cvR, mI, rP, rl, hfindR₁, hrleta, hrlctor⟩))
      roleRes := by
        intro r a hf hi hb
        have hr := hlf₁.roleRes r a hf hi hb
        rw [keep _ hr]; exact hr }

/-- **Stage 2→3 abstract `Core.ScopedLoadFacts` lift across `consBlockCtors`**: lifts
`Core.ScopedLoadFacts (c₁.stagedOver pre)` directly to `Core.ScopedLoadFacts (c₂.stagedOver pre)`
when every newly added constructor belongs to a block refuting `Core.FewInductives` (e.g., a
mutual block of two or more inductives). -/
theorem stagedLoads_consBlockCtors_of_notFew {c₁ : Core.Ctx} {pre : Env .anon}
    {added : List (ConstantInfo .anon)}
    (hlf₁ : Core.ScopedLoadFacts (c₁.stagedOver pre))
    (htwf : c₁.t.wf = true)
    (hext₁ : EnvExt pre c₁.env)
    (hext₂ : EnvExt c₁.env ⟨added ++ c₁.env.consts⟩)
    (hnd : (added.map (·.name)).Nodup)
    (hfresh₁ : ∀ ci ∈ added, c₁.env.find? ci.name = none)
    (honlyCtor : ∀ ci ∈ added, ∃ cv nP nF f,
      ci = .ctorInfo cv nP nF ∧ cv.name = Core.keyOf c₁.t f ∧ f.hash.size = 32)
    (heta₁ : Decl.EtaStable c₁.env)
    (hrecInPre : ∀ k cvR mI rP rl,
      (⟨added ++ c₁.env.consts⟩ : Env .anon).find? k = some (.recInfo cvR mI rP [rl]) →
      rl.eta = true → ∃ cvC nP nF, pre.find? rl.ctor = some (.ctorInfo cvC nP nF))
    (hctors : BlockCtorLoads c₁ pre added)
    (hnotFew : ∀ (b : _root_.Address) (i j : Nat) (cv : ConstantVal .anon) (nP nF : Nat),
      ConstantInfo.ctorInfo cv nP nF ∈ added → Core.HashedBlockAt c₁.E b →
      Core.keyOf c₁.t (Core.cprjAddr b i j) = cv.name → ¬ Core.FewInductives c₁ b) :
    Core.ScopedLoadFacts (Core.Ctx.stagedOver ⟨c₁.E, ⟨added ++ c₁.env.consts⟩, c₁.t, c₁.lim⟩ pre) := by
  let cS₁ : ScopedCtx := c₁.stagedOver pre
  let c₂ : Core.Ctx := ⟨c₁.E, ⟨added ++ c₁.env.consts⟩, c₁.t, c₁.lim⟩
  let cS₂ : ScopedCtx := c₂.stagedOver pre
  have hperm := stagedLoadsPerm_consBlockCtors hlf₁ htwf hext₁ hext₂ hnd hfresh₁ honlyCtor heta₁
    hrecInPre hctors
  have keep : ∀ x, cS₁.κ x ≠ Core.unresolvedKey → cS₂.κ x = cS₁.κ x := fun x hx =>
    Decl.stagedOver_keep (c₁ := c₁) (c₂ := c₂) (pre₁ := pre) (pre₂ := pre)
      rfl (fun hf => ⟨_, hext₂.find hf⟩) (fun hf => ⟨_, hf⟩) x hx
  have haddedNeUnres : ∀ ci ∈ added, ci.name ≠ Core.unresolvedKey := by
    intro ci hci
    obtain ⟨cv, nP, nF, f, rfl, hfn, _⟩ := honlyCtor ci hci
    change cv.name ≠ Core.unresolvedKey
    rw [hfn]; exact Core.Resolved.ne
  have old : ∀ {x : _root_.Address} {y : ConstantInfo .anon},
      cS₂.env.find? (cS₂.κ x) = some y → y ∉ added →
      c₁.env.find? (cS₁.κ x) = some y ∧ cS₂.κ x = cS₁.κ x := by
    intro x y hf hnotMem
    rcases find?_append_split hf with ⟨hmem, _⟩ | ⟨_, hfo⟩
    · exact (hnotMem hmem).elim
    · by_cases hr₂ : cS₂.κ x = Core.unresolvedKey
      · exfalso
        have hr₁ : cS₁.κ x = Core.unresolvedKey := by
          by_contra hr
          exact hr ((keep x hr).symm.trans hr₂)
        rw [hr₂, ← hr₁] at hfo
        exact hlf₁.findRes x y hfo hr₁
      · have e₂ : cS₂.κ x = Core.keyOf c₁.t x := cS₂.key_eq hr₂
        rw [e₂] at hfo
        have e₁ : cS₁.κ x = Core.keyOf c₁.t x := Core.Ctx.stagedOver_key_of_find (c := c₁) (pre := pre) hfo
        exact ⟨by rw [e₁]; exact hfo, e₂.trans e₁.symm⟩
  have indOld : ∀ {x : _root_.Address} {cv : ConstantVal .anon} {caps : IndCaps .anon},
      cS₂.env.find? (cS₂.κ x) = some (.indInfo cv caps) →
      c₁.env.find? (cS₁.κ x) = some (.indInfo cv caps) ∧ cS₂.κ x = cS₁.κ x := by
    intro x cv caps hf
    refine old hf fun hmem => ?_
    obtain ⟨_, _, _, _, hEq, _, _⟩ := honlyCtor _ hmem
    cases hEq
  have addedKey : ∀ {x : _root_.Address} {ci : ConstantInfo .anon},
      ci ∈ added → cS₂.env.find? (cS₂.κ x) = some ci → Core.keyOf c₁.t x = ci.name := by
    intro x ci hci hf
    have hn : ci.name = cS₂.κ x := Core.WhnfAux.name_of_find hf
    have hr : cS₂.κ x ≠ Core.unresolvedKey := by rw [← hn]; exact haddedNeUnres ci hci
    exact (cS₂.key_eq hr).symm.trans hn.symm
  refine hperm.toScopedLoadFacts fun a b i j cvT caps' cv nP nF hbh hfI hnI hfC hfew => ?_
  have hnotMem : ConstantInfo.ctorInfo cv nP nF ∉ added := fun hmem =>
    hnotFew b i j cv nP nF hmem hbh (addedKey hmem hfC) hfew
  obtain ⟨hC₁, -⟩ := old hfC hnotMem
  obtain ⟨hT₁, -⟩ := indOld hfI
  have hrI := hlf₁.ctorIndRes b i j cv nP nF hbh hC₁
  exact Core.ProjPermitted.of_keep keep
    (hlf₁.ctorIndPerm a b i j cvT caps' cv nP nF hbh hT₁ (hnI.trans (keep _ hrI)) hC₁ (Or.inr hfew))

private theorem consSumCtors_append (nP : Nat) :
    ∀ (cs : List (ConstantVal .anon × Nat)),
      ∃ added : List (ConstantInfo .anon),
        (∀ env : Env .anon, consSumCtors nP cs env = ⟨added ++ env.consts⟩) ∧
        added.map (·.name) = (cs.map (·.1.name)).reverse ∧
        (∀ ci ∈ added, ∃ j, ∃ hj : j < cs.length, ci = .ctorInfo (cs[j]'hj).1 nP (cs[j]'hj).2)
  | [] => ⟨[], fun _ => rfl, rfl, (fun _ h => nomatch h)⟩
  | x :: rest => by
    obtain ⟨ad, hEq, hNames, hAll⟩ := consSumCtors_append nP rest
    refine ⟨ad ++ [.ctorInfo x.1 nP x.2], fun env => ?_, ?_, ?_⟩
    · simp only [consSumCtors, hEq, List.append_assoc]; rfl
    · simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_cons, hNames]; rfl
    · intro ci hci
      rcases List.mem_append.mp hci with h1 | h2
      · obtain ⟨j, hj, rfl⟩ := hAll ci h1
        exact ⟨j + 1, Nat.succ_lt_succ hj, rfl⟩
      · simp only [List.mem_singleton] at h2
        exact ⟨0, Nat.zero_lt_succ _, h2⟩

/-- Decomposition of `consBlockCtors` into an appended prefix `added` whose elements are exactly
the `.ctorInfo (ctorsAs[i][j]).1 nP (ctorsAs[i][j]).2` in reverse flattened order. -/
theorem consBlockCtors_append (nP : Nat) :
    ∀ (css : List (List (ConstantVal .anon × Nat))),
      ∃ added : List (ConstantInfo .anon),
        (∀ env : Env .anon, consBlockCtors nP css env = ⟨added ++ env.consts⟩) ∧
        added.map (·.name) = ((css.map (·.map (·.1.name))).flatten).reverse ∧
        (∀ ci ∈ added, ∃ i, ∃ hi : i < css.length, ∃ j, ∃ hj : j < (css[i]'hi).length,
          ci = .ctorInfo ((css[i]'hi)[j]'hj).1 nP ((css[i]'hi)[j]'hj).2)
  | [] => ⟨[], fun _ => rfl, rfl, (fun _ h => nomatch h)⟩
  | cs :: rest => by
    obtain ⟨a1, hEq1, hN1, hA1⟩ := consSumCtors_append nP cs
    obtain ⟨a2, hEq2, hN2, hA2⟩ := consBlockCtors_append nP rest
    refine ⟨a2 ++ a1, fun env => ?_, ?_, ?_⟩
    · simp only [consBlockCtors, hEq1, hEq2, List.append_assoc]
    · simp only [List.map_append, hN1, hN2, List.map_cons, List.flatten_cons, List.reverse_append]
    · intro ci hci
      rcases List.mem_append.mp hci with h2 | h1
      · obtain ⟨i, hi, j, hj, rfl⟩ := hA2 ci h2
        exact ⟨i + 1, Nat.succ_lt_succ hi, j, hj, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := hA1 ci h1
        exact ⟨0, Nat.zero_lt_succ _, j, hj, rfl⟩

private theorem scopedLoadFacts_stagedOver_consBlockCtors_core
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat} {env : Env .anon} {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    (hstore₀ : Ix.Kernel.Open.StoreInv env)
    (heta₀ : Decl.EtaStable env)
    (hlf₁ : Core.ScopedLoadFacts
      (Core.Ctx.stagedOver ⟨E₀, consBlockInds p₁ (blockRawRec p₀) cvTas 0 env, t, lim⟩ env))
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
    (hparts : blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀)
    (hpMembers : p₀.members = (m0 :: dataRest).map Member.shape)
    (hInd : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀) env₁ cvTas p₁)
    (hCtors : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    (hctorAligned : CtorCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) ctorsAs)
    (hused : Decl.UsedRefsStored t env c)
    (hmarkFresh : ∀ j < (m0 :: dataRest).length,
      env.find? (Core.keyOf t (Core.projMarker (Core.iprjAddr (ixAddr b₀) j))) = none) :
    let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
    let p := p₀.complete p₁
    ScopedLoadFactsPerm
      (Core.Ctx.stagedOver ⟨E₀, consBlockCtors p.nP ctorsAs env₁, t, lim⟩ env) ∧
    (dataRest ≠ [] →
      Core.ScopedLoadFacts
        (Core.Ctx.stagedOver ⟨E₀, consBlockCtors p.nP ctorsAs env₁, t, lim⟩ env)) := by
  let isRec := blockRawRec p₀
  let env₁ := consBlockInds p₁ isRec cvTas 0 env
  let p := p₀.complete p₁
  let env₂ := consBlockCtors p.nP ctorsAs env₁
  have hroute : Route.blockRoute E₀ A = some true :=
    blockRoute_true_of_famCallsModeled_gate htrace.callMem htrace.ownerRef htrace.ownerEq
      hnoCol hbound hcov hobs hfamMod
  have hrecA' : recordOf E₀ (ixAddr b₀) = some c := hb₀.symm ▸ hrecA
  have hFamRec' : OrdinaryFamRecRecord E₀ (ixAddr bRec) crb rs := hbRec.symm ▸ hFamRec
  have hmembersA' : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr (ixAddr b₀) i m) = some (memberProjection (ixAddr b₀) i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr (ixAddr b₀) i j) = some (constructorProjection (ixAddr b₀) i j) := by
    simpa only [hb₀] using hmembersA
  have hreadCopy := hread
  obtain ⟨_, _, hmemLt, hctorLt, hrecLt, _⟩ :=
    readsBlock_syntactic_facts htrace hrecA hFamRec hS hbound ht hb₀ hbRec hread
  have hblockNd := declaredBlock_names_nodup htwf hread hrecA' hFamRec' hmemLt hctorLt hrecLt hmembersA'
  have hshapeOk := blockShape?_inv (blockParts?_inv hparts)
  obtain ⟨hpNP, _, _, hresM0, _, hresC0, _⟩ := hshapeOk
  have hresC_mem : ∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors, reservedBasisNames.contains ct.key = false := by
    intro m hm ct hct
    have hms : m.shape ∈ p₀.members := by rw [hpMembers]; exact List.mem_map_of_mem hm
    have hcAll : (ct.cv, ct.raw.fields) ∈ p₀.allCtors := by
      unfold BlockShape.allCtors
      exact List.mem_flatten.mpr ⟨m.shape.ctors, List.mem_map_of_mem hms,
        List.mem_map.mpr ⟨ct, hct, rfl⟩⟩
    exact (hresC0 _ hcAll).2
  obtain ⟨_, _, hmemBds⟩ :=
    stage2_member_bounds_and_traces htrace hrecA hS hbound hresC_mem hb₀ hread
  obtain ⟨_, ⟨s0, ss0, hp1Eq⟩, hcvNames, hfreshAndShape⟩ := blockIndsRunJ_freshAt hInd
  have hp1Members : p₁.members = (m0 :: dataRest).map Member.shape := by
    rw [hp1Eq, BlockShape.withSorts_members]; exact hpMembers
  have hpMembersEq : p.members = (m0 :: dataRest).map Member.shape := hp1Members
  have hpNPEq : p.nP = m0.raw.params := by
    change p₁.nP = _
    rw [hp1Eq, BlockShape.withSorts_nP]; exact hpNP
  have hcvLenData : cvTas.length = (m0 :: dataRest).length := by
    have h1 := congrArg List.length hcvNames
    simp only [List.length_map] at h1
    rw [hpMembers, List.length_map] at h1
    exact h1
  have hcvNamesData : cvTas.map (·.name) = (m0 :: dataRest).map Member.key := by
    rw [hcvNames]; change p₀.members.map (·.cvT.name) = _; rw [hpMembers, List.map_map]; rfl
  have hmemAddr : ∀ j (hj : j < cvTas.length),
      (cvTas[j]'hj).name = Core.keyOf t (Core.iprjAddr (ixAddr b₀) j) := by
    intro j hj
    have hjD : j < (m0 :: dataRest).length := hcvLenData ▸ hj
    have h0 := congrArg (fun l => l[j]?) hcvNamesData
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjD,
      Option.map_some, Option.some.injEq] at h0
    have hkeyEq : keyOf t (Core.iprjAddr (ixAddr b₀) j) = ((m0 :: dataRest)[j]'hjD).key :=
      (hmemBds j hjD).2.1
    rw [h0, ← hkeyEq]
    exact (LoadedReads.keyOf_eq t _).symm
  have hndCv : (cvTas.map (·.name)).Nodup := by
    rw [hcvNamesData]
    unfold Declared.block at hblockNd
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
    simpa [List.map_map, Function.comp_def, ConstantInfo.name, ConstantInfo.toConstantVal, Member.cv]
      using hblockNd.1.1
  have hfreshCv : ∀ cv ∈ cvTas, env.find? cv.name = none :=
    fun cv hcv => (hfreshAndShape cv hcv).1
  have hntCv : ∀ cv ∈ cvTas, ∀ T : KKey, cv.name ≠ projTableName T := by
    intro cv hcv T heq
    have hshapeFalse : cv.name.isProjFnShape = false := (hfreshAndShape cv hcv).2
    rw [heq] at hshapeFalse
    unfold projTableName auxKey at hshapeFalse
    cases hshapeFalse
  have hext₁ : EnvExt env env₁ := envExt_consBlockInds_of_fresh hfreshCv hntCv
  obtain ⟨source, members, _, inds, _, _, _, _, _, _, _,
    hsrcR, hmutsR, _, horderR, _, _, _, _, _, _, _, _, _, _, hdeclR, _, _, _, _, _⟩ := hread
  have hsrcEq : source = c := Option.some.inj (hsrcR.symm.trans hrecA')
  subst source
  have hmsSize : members.size = (m0 :: dataRest).length := by
    have h1 : inds.length = (m0 :: dataRest).length := declaredMembers_length_eq hdeclR
    have h2 : members.size = inds.length := by
      have := congrArg List.length horderR; simpa using this
    exact h2.trans h1
  have hindcs : ∀ m ∈ members.toList, ∃ ind, m = .indc ind := by
    intro m hm; rw [horderR] at hm
    obtain ⟨ind, _, rfl⟩ := List.mem_map.mp hm; exact ⟨ind, rfl⟩
  have hblockStored₁ : ∀ x ∈ Ingress.blockRecurAddrs (ixAddr b₀) members.toList,
      ∃ ci, env₁.find? (Core.keyOf t x) = some ci :=
    blockRecurAddrs_stored_of_consBlockInds (hcvLenData.trans hmsSize.symm) hindcs hmemAddr
  obtain ⟨addedInd, hEnv₁Eq, hAddedIndNames, hAddedIndAll, hAddedIndMem⟩ :=
    consBlockInds_append p₁ isRec cvTas 0 env
  have hndAddedInd : (addedInd.map (·.name)).Nodup := by
    rw [hAddedIndNames]; exact List.nodup_reverse.mpr hndCv
  -- Constructor facts from `BlockCtorsRunJ`
  have hzipLen : (p.members.zip cvTas).length = (m0 :: dataRest).length := by
    simp [hpMembersEq, hcvLenData]
  have hctorsLen : ctorsAs.length = (m0 :: dataRest).length := by
    rw [hCtors.1, hzipLen]
  have hctorLenAt : ∀ i (hi : i < ctorsAs.length),
      (ctorsAs[i]'hi).length = ((m0 :: dataRest)[i]'(hctorsLen ▸ hi)).ctors.length := by
    intro i hi
    have hiD : i < (m0 :: dataRest).length := hctorsLen ▸ hi
    have hiZ : i < (p.members.zip cvTas).length := by rw [hzipLen]; exact hiD
    have hpairAt : (p.members.zip cvTas)[i]? =
        some (((m0 :: dataRest)[i]'hiD).shape, cvTas[i]'(hcvLenData.symm ▸ hiD)) := by
      rw [List.getElem?_eq_getElem hiZ, List.getElem_zip]
      have h1 : p.members[i]'(by rw [hpMembersEq, List.length_map]; exact hiD) =
          ((m0 :: dataRest)[i]'hiD).shape := by
        have h2 : p.members[i]? = some ((m0 :: dataRest)[i]'hiD).shape := by
          rw [hpMembersEq, List.getElem?_map, List.getElem?_eq_getElem hiD]; rfl
        rw [List.getElem?_eq_getElem (by rw [hpMembersEq, List.length_map]; exact hiD)] at h2
        exact Option.some.inj h2
      simp only [h1]
    obtain ⟨csA, sortss, hcsA, _, hdeclC⟩ := hCtors.2.2 i _ hpairAt
    have hcsAEq : ctorsAs[i]'hi = csA := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hcsA)
    rw [hcsAEq, hdeclC.1]; simp [Member.shape]
  have hctorAtFacts : ∀ i (hi : i < ctorsAs.length) j (hj : j < (ctorsAs[i]'hi).length),
      let fr := ((m0 :: dataRest)[i]'(hctorsLen ▸ hi)).ctors[j]'(hctorLenAt i hi ▸ hj)
      ((ctorsAs[i]'hi)[j]'hj).1.name = fr.cv.name ∧
      ((ctorsAs[i]'hi)[j]'hj).1.levelParams = fr.cv.levelParams ∧
      ((ctorsAs[i]'hi)[j]'hj).2 = fr.raw.fields ∧
      env₁.find? ((ctorsAs[i]'hi)[j]'hj).1.name = none ∧
      ((ctorsAs[i]'hi)[j]'hj).1.name.isProjFnShape = false := by
    intro i hi j hj
    have hiD : i < (m0 :: dataRest).length := hctorsLen ▸ hi
    have hiZ : i < (p.members.zip cvTas).length := by rw [hzipLen]; exact hiD
    have hpairAt : (p.members.zip cvTas)[i]? =
        some (((m0 :: dataRest)[i]'hiD).shape, cvTas[i]'(hcvLenData.symm ▸ hiD)) := by
      rw [List.getElem?_eq_getElem hiZ, List.getElem_zip]
      have h1 : p.members[i]'(by rw [hpMembersEq, List.length_map]; exact hiD) =
          ((m0 :: dataRest)[i]'hiD).shape := by
        have h2 : p.members[i]? = some ((m0 :: dataRest)[i]'hiD).shape := by
          rw [hpMembersEq, List.getElem?_map, List.getElem?_eq_getElem hiD]; rfl
        rw [List.getElem?_eq_getElem (by rw [hpMembersEq, List.length_map]; exact hiD)] at h2
        exact Option.some.inj h2
      simp only [h1]
    obtain ⟨csA, sortss, hcsA, _, hdeclC⟩ := hCtors.2.2 i _ hpairAt
    have hcsAEq : ctorsAs[i]'hi = csA := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hcsA)
    have hjFr : j < ((m0 :: dataRest)[i]'hiD).ctors.length := hctorLenAt i hi ▸ hj
    let fr := ((m0 :: dataRest)[i]'hiD).ctors[j]'hjFr
    have hctShape : (((m0 :: dataRest)[i]'hiD).shape.ctors)[j]? = some (fr.cv, fr.raw.fields) := by
      simp [Member.shape, List.getElem?_eq_getElem hjFr, fr]
    have hcsAt : csA[j]? = some ((ctorsAs[i]'hi)[j]'hj) := by
      rw [← hcsAEq]; exact List.getElem?_eq_getElem hj
    obtain ⟨hnf, _, _, hspec⟩ := hdeclC.2.2 j (fr.cv, fr.raw.fields)
      ((ctorsAs[i]'hi)[j]'hj) hctShape hcsAt
    obtain ⟨⟨_, _, hcvC⟩, _⟩ := hspec
    have hnm : ((ctorsAs[i]'hi)[j]'hj).1.name = fr.cv.name := by rw [hcvC]
    have hlps : ((ctorsAs[i]'hi)[j]'hj).1.levelParams = fr.cv.levelParams := by rw [hcvC]
    have hfreshC : env₁.find? ((ctorsAs[i]'hi)[j]'hj).1.name = none :=
      ctorsFresh_of_blockCtorsRunJ hCtors (ctorsAs[i]'hi) (List.getElem_mem hi)
        ((ctorsAs[i]'hi)[j]'hj) (List.getElem_mem hj)
    have hnotProjC : ((ctorsAs[i]'hi)[j]'hj).1.name.isProjFnShape = false := by
      rw [hnm]
      exact (hmemBds i hiD).2.2.2.2.2.1 (fr.cv, fr.raw.fields) (List.mem_of_getElem? hctShape)
    exact ⟨hnm, hlps, hnf, hfreshC, hnotProjC⟩
  have hfreshC_p1 : ∀ ms ∈ p₁.members, ∀ ct ∈ ms.ctors, env₁.find? ct.1.name = none := by
    intro ms hms ct hct
    rw [hp1Members] at hms
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hms
    obtain ⟨i, hiD, rfl⟩ := List.mem_iff_getElem.mp hm
    simp only [Member.shape, List.mem_map] at hct
    obtain ⟨fr, hfr, rfl⟩ := hct
    obtain ⟨j, hjFr, rfl⟩ := List.mem_iff_getElem.mp hfr
    have hiC : i < ctorsAs.length := hctorsLen.symm ▸ hiD
    have hjC : j < (ctorsAs[i]'hiC).length := (hctorLenAt i hiC).symm ▸ hjFr
    obtain ⟨hnm, _, _, hfr1, _⟩ := hctorAtFacts i hiC j hjC
    rw [← hnm]; exact hfr1
  have heta₁ : Decl.EtaStable env₁ := etaStable_consBlockInds heta₀ hext₁ hfreshC_p1
  have hrecA_tr : recordOf E₀ (ixAddr htrace.b₀) = some c := by
    rw [htrace.ownerEq]; exact hrecA
  have hb₀ByteEq : htrace.b₀ = b₀ := Decl.ixAddr_inj (htrace.ownerEq.trans hb₀.symm)
  have hb₀TrEq : ixAddr htrace.b₀ = ixAddr b₀ := htrace.ownerEq.trans hb₀.symm
  have unique : ¬ HashConflict calls := not_hashConflict_of_runStore_so hS
  have horigRows := originalRows hbound htrace.subFam
    (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.obsFam
  have hchkOrig := OriginalRows.checked hbound horigRows unique
  obtain ⟨bytesA, cA, msA, cleanA, _, _, hashA, keyA, deA, mutsA, _, smallA, _, everyA⟩ := hchkOrig
  have hcAEq : cA = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hashA keyA deA
  subst cA
  have hmsAEq : msA = members := Ixon.ConstantInfo.muts.inj (mutsA.symm.trans hmutsR)
  subst msA
  have hmapM_len : ∀ {α β : Type _} {f : α → Option β} {l : List α} {ys : List β},
      l.mapM f = some ys → ys.length = l.length := by
    intro α β f l
    induction l with
    | nil => intro ys h; simp at h; subst h; rfl
    | cons a as ih =>
      intro ys h
      simp only [List.mapM_cons, bind, Option.bind] at h
      cases ha : f a with
      | none => rw [ha] at h; cases h
      | some b =>
        rw [ha] at h
        cases has : as.mapM f with
        | none => rw [has] at h; cases h
        | some bs =>
          rw [has] at h; simp only [pure, Option.some.injEq] at h
          subst h; simp [ih has]
  have hmapM_at : ∀ {α β : Type _} {f : α → Option β} {l : List α} {ys : List β},
      l.mapM f = some ys → ∀ k (hk1 : k < l.length) (hk2 : k < ys.length),
      f (l[k]'hk1) = some (ys[k]'hk2) := by
    intro α β f l
    induction l with
    | nil => intro _ _ _ hk1; cases hk1
    | cons a as ih =>
      intro ys h k hk1 hk2
      simp only [List.mapM_cons, bind, Option.bind] at h
      cases ha : f a with
      | none => rw [ha] at h; cases h
      | some b =>
        rw [ha] at h
        cases has : as.mapM f with
        | none => rw [has] at h; cases h
        | some bs =>
          rw [has] at h; simp only [pure, Option.some.injEq] at h
          subst h
          cases k with
          | zero => exact ha
          | succ k' => exact ih has k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)
  have hctorCanonFacts : ∀ i (hi : i < ctorsAs.length) j (hj : j < (ctorsAs[i]'hi).length),
      ∃ (ind : Ixon.Inductive) (ct : Ixon.Constructor) (rawTy : Expr .anon),
        members[i]? = some (.indc ind) ∧
        ind.ctors[j]? = some ct ∧
        ct.cidx.toNat = j ∧
        ct.params.toNat = p.nP ∧
        ct.fields.toNat = ((ctorsAs[i]'hi)[j]'hj).2 ∧
        ((ctorsAs[i]'hi)[j]'hj).1.name = Core.keyOf t (Core.cprjAddr (ixAddr b₀) i j) ∧
        (exprReader t (fun x => E₀.blobs.get? x) c id
          (blockSelf t (ixAddr b₀) members)).read ct.typ = .ok rawTy ∧
        rawTy.looseBVarsBounded 0 = true ∧
        rawTy.allLevelParamsDefined (List.range ct.lvls.toNat) = true ∧
        ((ctorsAs[i]'hi)[j]'hj).1.levelParams = List.range ct.lvls.toNat ∧
        LoadedReads.canonAnn c (List.range ct.lvls.toNat)
          (((Ingress.mutsRootOffset members.toList i : Nat) : F) + 1 + (j : F)) ct.typ rawTy =
          some ((ctorsAs[i]'hi)[j]'hj).1.type := by
    intro i hi j hj
    have hiD : i < (m0 :: dataRest).length := hctorsLen ▸ hi
    have hiI : i < inds.length := by rw [declaredMembers_length_eq hdeclR]; exact hiD
    have hindsI : inds[i]? = some (inds[i]'hiI) := List.getElem?_eq_getElem hiI
    obtain ⟨_, xsI, hmAt, _, hmapM⟩ := hdeclR.atMember hindsI
    rw [Nat.zero_add] at hmAt
    let ind := inds[i]'hiI
    have hmsI : members[i]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindsI]; rfl
    have hjFr : j < ((m0 :: dataRest)[i]'hiD).ctors.length := hctorLenAt i hi ▸ hj
    obtain ⟨hnmC, hlpsC, hnfC, _, _⟩ := hctorAtFacts i hi j hj
    have hmEq : (m0 :: dataRest)[i]'hiD = Declared.fromRecord t (ixAddr b₀) i ind _ xsI :=
      Option.some.inj ((List.getElem?_eq_getElem hiD).symm.trans hmAt)
    have hxsLen : xsI.length = ind.ctors.size := by
      simpa [Array.length_toList] using hmapM_len hmapM
    have hctLenEq : ((m0 :: dataRest)[i]'hiD).ctors.length = xsI.length := by
      rw [hmEq]; simp [Declared.fromRecord, Declared.fieldRows]
    have hjLtC : j < ind.ctors.size := by omega
    have hjXs : j < xsI.length := by omega
    have hctJ : ind.ctors[j]? = some (ind.ctors[j]'hjLtC) := Array.getElem?_eq_getElem hjLtC
    let ct := ind.ctors[j]'hjLtC
    have hchk := everyA i ind hmsI
    obtain ⟨_, rfl, rfl, hnl, hp, _, hc, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, base, child, constructors⟩ := hchk
    have hiLtM : i < members.size := (Array.getElem?_eq_some_iff.mp hmsI).1
    have hi56 : i < 72057594037927936 := Nat.lt_trans (Nat.lt_trans hiLtM smallA) (by decide)
    have htr : Traversal calls ind cleanA (.field (ind.indices.toNat : F)) htrace.ptrBlk i 0 _ :=
      ⟨_, _, _, child, by simpa using constructors⟩
    obtain ⟨h_j, ptrJ, tyJ, blkJ, iJ, nfJ, mJ, cs_j, _, _, _, _, _, _, _, _,
      hbp_j, hsub_j, hload_j, hld_j, _, _, hmpre, hmem_j, hval_j⟩ :=
      traversal_at_so hc ind.ctors.size 0 (Nat.zero_add _) base htr j (Nat.zero_le _) hjLtC
    obtain ⟨_, _, _, bytesJ, srcJ, msJ, indJ, ctJ, blobsJ, valJ, hhBJ, haBJ, hdeBJ, -, hmsJ,
      hindJ, hctJ', hhpJ, hldJ', hrawJ, _, _, _, _, _⟩ :=
      Ingress.get_ci_cprj_origin_spec (RomBound.bounded_mono hbound hsub_j) hbp_j hload_j
    have hsrcJEq : srcJ = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr)
      (Core.hashed_mono hsub_j hhBJ) haBJ hdeBJ
    subst srcJ
    have hmsJEq : msJ = members := Ixon.ConstantInfo.muts.inj (hmsJ.symm.trans hmutsR)
    subst msJ
    have hvalIdx56 : ZMod.val (i : F) = i := Ingress.val_cast_u56_ing hi56
    have hvalJ56 : ZMod.val (j : F) = j := Ingress.val_cast_u56_ing (Nat.lt_trans hjLtC hc)
    rw [hvalIdx56, Array.getElem?_toList] at hindJ
    have hindJEq : indJ = ind := Ixon.MutConst.indc.inj (Option.some.inj (hindJ.symm.trans hmsI))
    subst indJ
    rw [hvalJ56, Array.getElem?_toList] at hctJ'
    have hctJEq : ctJ = ct := Option.some.inj (hctJ'.symm.trans hctJ)
    subst ctJ
    obtain ⟨hcnlB, hcidx56, hcp56, _, _, tyPtrJ, _, _, _, _, hvJEq, hrawTyJ⟩ := hrawJ
    rw [hvJEq] at hldJ'
    rw [hldJ'] at hld_j
    injection hld_j with hvalEqJ; injection hvalEqJ with _ _ hargsJ
    simp only [List.cons.injEq, and_true] at hargsJ
    obtain ⟨hnlJEq, htyJEq, _, _, hcidxJEq, hcpJEq, _⟩ := hargsJ
    subst htyJEq
    have hctLvlsEq : ct.lvls.toNat = ind.lvls.toNat := by
      have h1 := congrArg ZMod.val (Aiur.Value.field.inj hnlJEq)
      rw [ZMod.val_natCast_of_lt (Nat.lt_trans hcnlB (by decide)),
        ZMod.val_natCast_of_lt (Nat.lt_trans hnl (by decide))] at h1
      exact h1
    have hcidxEq : ct.cidx.toNat = j := by
      have h1 := congrArg ZMod.val (Aiur.Value.field.inj hcidxJEq)
      rw [ZMod.val_natCast_of_lt (Nat.lt_trans hcidx56 (by decide)),
        ZMod.val_natCast_of_lt (Nat.lt_trans (Nat.lt_trans hjLtC hc) (by decide))] at h1
      exact h1
    have hcpEq : ct.params.toNat = ind.params.toNat := by
      have h1 := congrArg ZMod.val (Aiur.Value.field.inj hcpJEq)
      rw [ZMod.val_natCast_of_lt (Nat.lt_trans hcp56 (by decide)),
        ZMod.val_natCast_of_lt (Nat.lt_trans hp (by decide))] at h1
      exact h1
    obtain ⟨_, _, hmemFields, _⟩ := readsBlock_member_ctor_fields hreadCopy
    have hparInd : ind.params.toNat = p.nP := by
      have h1 := (hmemFields _ (List.getElem_mem hiD)).2
      have h0 := (hmemFields m0 (List.mem_cons_self ..)).2
      rw [hmEq] at h1
      simp only [Declared.fromRecord, Ix.Kernel.Reader.indRecordOf] at h1
      exact h1.trans (h0.symm.trans hpNPEq.symm)
    have hwireJ := hmapM_at hmapM j (by simpa using hjLtC) hjXs
    unfold ctorWireAt at hwireJ
    have hctAt : ind.ctors.toList[j]'(by simpa using hjLtC) = ct := rfl
    rw [hctAt] at hwireJ
    cases hreadJ : (exprReader t (fun x => E₀.blobs.get? x) c id
        (blockSelf t (ixAddr b₀) members)).read ct.typ with
    | error _ => rw [hreadJ] at hwireJ; simp [Except.toOption] at hwireJ
    | ok tyRaw =>
      rw [hreadJ] at hwireJ
      simp only [Except.toOption, Option.map_some, Option.some.injEq] at hwireJ
      have hfrEq : ((m0 :: dataRest)[i]'hiD).ctors[j]'hjFr =
          ⟨keyOf t (ctorAddr (ixAddr b₀) i (xsI[j]'hjXs).cidx), xsI[j]'hjXs⟩ := by
        have h1 : ((m0 :: dataRest)[i]'hiD).ctors[j]? =
            some ⟨keyOf t (ctorAddr (ixAddr b₀) i (xsI[j]'hjXs).cidx), xsI[j]'hjXs⟩ := by
          rw [hmEq]; simp [Declared.fromRecord, Declared.fieldRows, List.getElem?_eq_getElem hjXs]
        exact Option.some.inj ((List.getElem?_eq_getElem hjFr).symm.trans h1)
      have hfrType : (((m0 :: dataRest)[i]'hiD).ctors[j]'hjFr).raw.type = tyRaw := by
        rw [hfrEq, ← hwireJ]; rfl
      have hfrFields : (((m0 :: dataRest)[i]'hiD).ctors[j]'hjFr).raw.fields = ct.fields.toNat := by
        rw [hfrEq, ← hwireJ]; rfl
      have hfrLvls : (((m0 :: dataRest)[i]'hiD).ctors[j]'hjFr).cv.levelParams = List.range ct.lvls.toNat := by
        rw [hfrEq, FieldRow.cv, ← hwireJ]; rfl
      have hfrName : (((m0 :: dataRest)[i]'hiD).ctors[j]'hjFr).cv.name =
          Core.keyOf t (Core.cprjAddr (ixAddr b₀) i j) := by
        rw [hfrEq, FieldRow.cv, ← hwireJ]
        change keyOf t (ctorAddr (ixAddr b₀) i ct.cidx.toNat) = _
        rw [hcidxEq, LoadedReads.ctorAddr_eq_cprjAddr]
        exact (LoadedReads.keyOf_eq t _).symm
      have hreadFr_tr : (exprReader t (fun x => E₀.blobs.get? x) c id
          (blockSelf t (ixAddr htrace.b₀) members)).read ct.typ = .ok tyRaw := by
        rwa [hb₀TrEq]
      rw [← hctLvlsEq] at hval_j hmem_j
      obtain ⟨_, hbdC, hdefC⟩ :=
        Assembly.validate_expr_well_scoped_spec hbound hcnlB hrawTyJ hmpre hreadFr_tr hval_j hmem_j
      have hrecAt : Ix.Cert.recordAt E₀ (ixAddr b₀) = some c :=
        (hS.recordOf_eq_recordAt _).symm.trans hrecA'
      have hcanonB := hctorAligned c members hrecAt hmutsR i hiD hi ind hmsI j
        (by simpa [Member.shape] using hjFr) hj ct hctJ
      simp only [Member.shape, List.getElem_map, FieldRow.cv] at hcanonB
      rw [hfrType] at hcanonB
      exact ⟨ind, ct, tyRaw, hmsI, hctJ, hcidxEq, hcpEq.trans hparInd,
        hfrFields.symm.trans hnfC.symm, hnmC.trans hfrName, hreadJ, hbdC, hdefC,
        hlpsC.trans hfrLvls, canonAnn_of_canonBinderAnn hcanonB⟩
  have hctorAddr : ∀ i (hi : i < ctorsAs.length) j (hj : j < (ctorsAs[i]'hi).length),
      ((ctorsAs[i]'hi)[j]'hj).1.name = Core.keyOf t (Core.cprjAddr (ixAddr b₀) i j) := by
    intro i hi j hj
    obtain ⟨_, _, _, _, _, _, _, _, hnm, _⟩ := hctorCanonFacts i hi j hj
    exact hnm
  have hctorsFlatNames : (ctorsAs.map (·.map (·.1.name))).flatten =
      ((m0 :: dataRest).flatMap (·.ctors)).map (fun fr => fr.cv.name) := by
    have hlist : ctorsAs.map (·.map (·.1.name)) =
        (m0 :: dataRest).map (fun m => m.ctors.map (fun fr => fr.cv.name)) := by
      apply List.ext_getElem (by simp [hctorsLen])
      intro i hi1 hi2
      simp only [List.getElem_map]
      have hiC : i < ctorsAs.length := by simpa using hi1
      apply List.ext_getElem (by simp [hctorLenAt i hiC])
      intro j hj1 hj2
      simp only [List.getElem_map]
      exact (hctorAtFacts i hiC j (by simpa using hj1)).1
    rw [hlist, List.map_flatMap]
    rfl
  have hndCtorsFlat : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup := by
    rw [hctorsFlatNames]
    unfold Declared.block Declared.ctors at hblockNd
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
    simpa [List.map_map, Function.comp_def, ConstantInfo.name, ConstantInfo.toConstantVal, FieldRow.split]
      using hblockNd.1.2.1
  obtain ⟨added, hEnv₂Eq, hAddedNames, hAddedAll⟩ := consBlockCtors_append p.nP ctorsAs
  have hEnv₂Eq₁ : env₂ = ⟨added ++ env₁.consts⟩ := hEnv₂Eq env₁
  have hndAdded : (added.map (·.name)).Nodup := by
    rw [hAddedNames]; exact List.nodup_reverse.mpr hndCtorsFlat
  have hfreshAdded₁ : ∀ ci ∈ added, env₁.find? ci.name = none := by
    intro ci hci
    obtain ⟨i, hi, j, hj, rfl⟩ := hAddedAll ci hci
    exact (hctorAtFacts i hi j hj).2.2.2.1
  have hntAdded : ∀ ci ∈ added, ∀ T : KKey, ci.name ≠ projTableName T := by
    intro ci hci T heq
    obtain ⟨i, hi, j, hj, rfl⟩ := hAddedAll ci hci
    have hsf := (hctorAtFacts i hi j hj).2.2.2.2
    change ((ctorsAs[i]'hi)[j]'hj).1.name = projTableName T at heq
    rw [heq] at hsf
    unfold projTableName auxKey at hsf
    cases hsf
  have hext₂ : EnvExt env₁ env₂ := by
    rw [hEnv₂Eq₁]
    exact envExt_append_of_fresh hfreshAdded₁ hntAdded
  have honlyCtor : ∀ ci ∈ added, ∃ cv nP nF f,
      ci = .ctorInfo cv nP nF ∧ cv.name = Core.keyOf t f ∧ f.hash.size = 32 := by
    intro ci hci
    obtain ⟨i, hi, j, hj, rfl⟩ := hAddedAll ci hci
    exact ⟨((ctorsAs[i]'hi)[j]'hj).1, p.nP, ((ctorsAs[i]'hi)[j]'hj).2,
      Core.cprjAddr (ixAddr b₀) i j, rfl, hctorAddr i hi j hj, Core.projAddr_size _⟩
  have hrecInPre : ∀ k cvR mI rP rl,
      (⟨added ++ env₁.consts⟩ : Env .anon).find? k = some (.recInfo cvR mI rP [rl]) →
      rl.eta = true → ∃ cvC nP nF, env.find? rl.ctor = some (.ctorInfo cvC nP nF) := by
    intro k cvR mI rP rl hfindR hrleta
    have hfindR1 : env₁.find? k = some (.recInfo cvR mI rP [rl]) := by
      rcases find?_append_split hfindR with ⟨hmem, _⟩ | ⟨_, hold⟩
      · obtain ⟨_, _, _, _, hEq, _, _⟩ := honlyCtor _ hmem; cases hEq
      · exact hold
    have hfindR0 : env.find? k = some (.recInfo cvR mI rP [rl]) := by
      dsimp only [env₁] at hfindR1
      rw [hEnv₁Eq] at hfindR1
      rcases find?_append_split hfindR1 with ⟨hmem, _⟩ | ⟨_, hold⟩
      · obtain ⟨_, _, hEq⟩ := hAddedIndAll _ hmem; cases hEq
      · exact hold
    obtain ⟨cvC, cnP, cnF, _, _, _, _, hcj, _, _, _, _, _, _⟩ :=
      hstore₀.recEta hfindR0 List.mem_cons_self hrleta
    exact ⟨cvC, cnP, cnF, hcj⟩
  have hblockStored₂ : ∀ x ∈ Ingress.blockRecurAddrs (ixAddr b₀) members.toList,
      ∃ ci, (⟨added ++ env₁.consts⟩ : Env .anon).find? (Core.keyOf t x) = some ci := by
    intro x hx
    obtain ⟨ci, hci⟩ := hblockStored₁ x hx
    exact ⟨ci, (hEnv₂Eq₁ ▸ hext₂).find hci⟩
  -- Pinning helper: if `cprjAddr b i j` matches an added constructor at `(idx, k)`, then
  -- `b = ixAddr b₀`, `i.toUInt64 = idx.toUInt64`, `j.toUInt64 = k.toUInt64`, and `iprjAddr b i = iprjAddr b₀ idx`.
  have hpinCtor : ∀ (b : _root_.Address) (i j idx : Nat) (hidx : idx < ctorsAs.length)
      (k : Nat) (hk : k < (ctorsAs[idx]'hidx).length),
      Core.HashedBlockAt E₀ b →
      Core.keyOf t (Core.cprjAddr b i j) = ((ctorsAs[idx]'hidx)[k]'hk).1.name →
      b = ixAddr b₀ ∧ i.toUInt64 = idx.toUInt64 ∧ j.toUInt64 = k.toUInt64 ∧
        Core.iprjAddr b i = Core.iprjAddr (ixAddr b₀) idx := by
    intro b i j idx hidx k hk hbh hnm
    have hheldC := hheldC_of_runStore hS
    have hpairEq : Core.cprjAddr b i j = Core.cprjAddr (ixAddr b₀) idx k :=
      Core.keyOf_inj htwf (hnm.trans (hctorAddr idx hidx k hk))
    obtain ⟨ind, ct, _, hmsIdx, hctK, _, _, _, _, _, _, _, _, _⟩ := hctorCanonFacts idx hidx k hk
    have hkLt : k < ind.ctors.size := (Array.getElem?_eq_some_iff.mp hctK).1
    have hrecC : recordOf E₀ (Core.cprjAddr (ixAddr b₀) idx k) =
        some (constructorProjection (ixAddr b₀) idx k) :=
      (hmembersA' members hmutsR idx (.indc ind) hmsIdx).2 ind k rfl hkLt
    have hcmAt : Ix.Cert.recordAt E₀ (Core.cprjAddr b i j) =
        some (constructorProjection (ixAddr b₀) idx k) := by
      rw [hpairEq]; exact (hS.recordOf_eq_recordAt _).symm.trans hrecC
    have hcmInfo := hheldC b hbh i j _ hcmAt
    have hcpEq := Ixon.ConstantInfo.cPrj.inj hcmInfo
    have hbEq : b = ixAddr b₀ := (Ixon.ConstructorProj.mk.inj hcpEq).2.2.symm
    have hiEq' : i.toUInt64 = idx.toUInt64 := (Ixon.ConstructorProj.mk.inj hcpEq).1.symm
    have hjEq' : j.toUInt64 = k.toUInt64 := (Ixon.ConstructorProj.mk.inj hcpEq).2.1.symm
    refine ⟨hbEq, hiEq', hjEq', ?_⟩
    unfold Core.iprjAddr Core.projAddr
    rw [hbEq, hiEq']
  have hctorsLoads : BlockCtorLoads ⟨E₀, env₁, t, lim⟩ env added :=
    { getCI := by
        intro addr ptr h h' cs a ci hci ev good ha hnm
        obtain ⟨i, hi, j, hj, rfl⟩ := hAddedAll ci hci
        obtain ⟨ind, ct, rawTy, hmsI, hctJ, hcidxEq, hcpEq, hnfEq, _, hreadC, hbdC, hdefC, hlpsC, hcanonC⟩ :=
          hctorCanonFacts i hi j hj
        have haEq : ixAddr a = Core.cprjAddr (ixAddr b₀) i j :=
          Core.keyOf_inj htwf (hnm.trans (hctorAddr i hi j hj))
        have hiLtU64 : i < UInt64.size := Nat.lt_trans (hctorsLen ▸ hi) hmemLt
        have hi64 : i.toUInt64.toNat = i := by
          rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hiLtU64
        have hjLtU64 : j < UInt64.size := by
          have hiD : i < (m0 :: dataRest).length := hctorsLen ▸ hi
          exact Nat.lt_trans (hctorLenAt i hi ▸ hj) (hctorLt _ (List.getElem_mem hiD))
        have hj64 : j.toUInt64.toNat = j := by
          rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hjLtU64
        have hjLtC : j < ind.ctors.size := (Array.getElem?_eq_some_iff.mp hctJ).1
        have hrecC : recordOf E₀ (ixAddr a) = some (constructorProjection (ixAddr b₀) i j) := by
          rw [haEq]; exact (hmembersA' members hmutsR i (.indc ind) hmsI).2 ind j rfl hjLtC
        have hctorStored : ∃ ci', (⟨added ++ env₁.consts⟩ : Env .anon).find? (Core.keyOf t (ixAddr a)) = some ci' := by
          refine ⟨.ctorInfo ((ctorsAs[i]'hi)[j]'hj).1 p.nP ((ctorsAs[i]'hi)[j]'hj).2, ?_⟩
          rw [hnm]; exact find?_append_of_mem_nodup hndAdded hci
        obtain ⟨_, ty', hcan', _, hrep⟩ :=
          get_ci_cprj_canon_stagedOver ht htwf (env' := ⟨added ++ env₁.consts⟩) (lim := lim)
            (hext₁.trans (hEnv₂Eq₁ ▸ hext₂)) good.1 good.2 ha ev hrecC rfl hrecA' hmutsR
            (by rw [hi64]; exact hmsI) (by rw [hj64]; exact hctJ) (by rw [hj64]; exact hcidxEq)
            hused hblockStored₂ hctorStored hreadC hbdC hdefC
        rw [hi64, hj64] at hcan'
        have htyEq : ty' = ((ctorsAs[i]'hi)[j]'hj).1.type := Option.some.inj (hcan'.symm.trans hcanonC)
        have hcvEq : (⟨Core.keyOf t (ixAddr a), List.range ct.lvls.toNat, ty'⟩ : ConstantVal .anon) =
            ((ctorsAs[i]'hi)[j]'hj).1 := by
          cases hcv : ((ctorsAs[i]'hi)[j]'hj).1 with
          | mk nm lps ty =>
            rw [hcv] at hnm hlpsC htyEq
            dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hnm hlpsC htyEq
            rw [hnm, ← hlpsC, htyEq]
        simpa only [hcvEq, hcpEq, hnfEq] using hrep
      getCprj := by
        intro bp ptr i j h h' cs b cv nP nF hci ev good hb hnm
        obtain ⟨idx, hidx, k, hk, hEq⟩ := hAddedAll _ hci
        obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj hEq
        have hbh : Core.HashedBlockAt E₀ (ixAddr b) :=
          Ingress.hashedBlockAt_of_get_ci_cprj good hb ev
        obtain ⟨hbEq, hiU64, hjU64, _⟩ := hpinCtor (ixAddr b) (ZMod.val i) (ZMod.val j) idx hidx k hk hbh hnm
        have hidxLtU64 : idx < UInt64.size := Nat.lt_trans (hctorsLen ▸ hidx) hmemLt
        have hidx64 : idx.toUInt64.toNat = idx := by
          rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hidxLtU64
        have hkLtU64 : k < UInt64.size := by
          have hiD : idx < (m0 :: dataRest).length := hctorsLen ▸ hidx
          exact Nat.lt_trans (hctorLenAt idx hidx ▸ hk) (hctorLt _ (List.getElem_mem hiD))
        have hk64 : k.toUInt64.toNat = k := by
          rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hkLtU64
        have hiNat : ZMod.val i = idx := by
          have h1 := congrArg UInt64.toNat hiU64
          rw [hidx64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt i) (by decide))] at h1
          exact h1
        have hjNat : ZMod.val j = k := by
          have h1 := congrArg UInt64.toNat hjU64
          rw [hk64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt j) (by decide))] at h1
          exact h1
        obtain ⟨ind, ct, rawTy, hmsI, hctK, hcidxEq, hcpEq, hnfEq, _, hreadC, hbdC, hdefC, hlpsC, hcanonC⟩ :=
          hctorCanonFacts idx hidx k hk
        have hctorStored : ∃ ci', (⟨added ++ env₁.consts⟩ : Env .anon).find?
            (Core.keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) (ZMod.val j))) = some ci' := by
          refine ⟨.ctorInfo ((ctorsAs[idx]'hidx)[k]'hk).1 p.nP ((ctorsAs[idx]'hidx)[k]'hk).2, ?_⟩
          rw [hnm]; exact find?_append_of_mem_nodup hndAdded hci
        obtain ⟨ty', hcan', _, hrep⟩ :=
          get_ci_cprj_load_canon_stagedOver ht htwf (env' := ⟨added ++ env₁.consts⟩) (lim := lim)
            (hext₁.trans (hEnv₂Eq₁ ▸ hext₂)) good.1 good.2 hb ev (hbEq ▸ hrecA') hmutsR
            (hiNat ▸ hmsI) (hjNat ▸ hctK) (hjNat ▸ hcidxEq) hused (hbEq ▸ hblockStored₂) hctorStored
            (hbEq ▸ hreadC) hbdC hdefC
        rw [hiNat, hjNat] at hcan'
        have htyEq : ty' = ((ctorsAs[idx]'hidx)[k]'hk).1.type := Option.some.inj (hcan'.symm.trans hcanonC)
        have hcvEq : (⟨Core.keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) (ZMod.val j)),
            List.range ct.lvls.toNat, ty'⟩ : ConstantVal .anon) = ((ctorsAs[idx]'hidx)[k]'hk).1 := by
          cases hcv : ((ctorsAs[idx]'hidx)[k]'hk).1 with
          | mk nm lps ty =>
            rw [hcv] at hnm hlpsC htyEq
            dsimp only at hnm hlpsC htyEq
            rw [hnm, ← hlpsC, htyEq]
        simpa only [hcvEq, hcpEq, hnfEq] using hrep
      indStored := by
        intro b i j cv nP nF hci hbh hnm
        obtain ⟨idx, hidx, k, hk, hEq⟩ := hAddedAll _ hci
        obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj hEq
        obtain ⟨_, _, _, hiprjEq⟩ := hpinCtor b i j idx hidx k hk hbh hnm
        have hidxCv : idx < cvTas.length := by rw [hcvLenData, ← hctorsLen]; exact hidx
        have hidxD : idx < (m0 :: dataRest).length := hctorsLen ▸ hidx
        rw [hiprjEq]
        refine ⟨⟨cvTas[idx]'hidxCv, blockCapsAt p₁ (0 + idx) isRec, ?_⟩, ?_, ?_⟩
        · dsimp only [env₁]
          rw [hEnv₁Eq, ← hmemAddr idx hidxCv]
          exact find?_append_of_mem_nodup hndAddedInd (hAddedIndMem idx hidxCv)
        · rw [← hmemAddr idx hidxCv]
          exact hfreshCv (cvTas[idx]'hidxCv) (List.getElem_mem hidxCv)
        · dsimp only [env₁]
          rw [hEnv₁Eq]
          refine find?_projMarker_none_of_append (hmarkFresh idx hidxD) ?_
          intro ci' hci'
          obtain ⟨m', hm', rfl⟩ := hAddedIndAll ci' hci'
          change (cvTas[m']'hm').name ≠ _
          rw [hmemAddr m' hm']
          exact keyOf_ne_projMarker_of_size htwf (Core.projAddr_size _)
      unitLike := by
        intro ap ptr h h' cs a nl ty u blk npF i b cvT caps cvC nPc hci ev good ha hld hb _ hfew hnm
        obtain ⟨idx, hidx, k, hk, hEq⟩ := hAddedAll _ hci
        obtain ⟨rfl, rfl, hnf0⟩ := ConstantInfo.ctorInfo.inj hEq
        have hbh : Core.HashedBlockAt E₀ (ixAddr b) :=
          Ingress.hashedBlockAt_of_get_ci_induct good ev ha hld hb
        obtain ⟨hbEq, hiU64, hjU64, _⟩ := hpinCtor (ixAddr b) (ZMod.val i) 0 idx hidx k hk hbh hnm
        have hbA : ixAddr b = A := hbEq.trans hb₀
        have hfewA : Core.FewInductives ⟨E₀, env₁, t, lim⟩ A := hbA ▸ hfew
        obtain ⟨ind, hmuts1, hdataNil⟩ :=
          readsBlock_single_member_of_few hrecA hb₀ hS hreadCopy hfewA
        subst hdataNil
        have hmsEq1 : members = #[.indc ind] := Ixon.ConstantInfo.muts.inj (hmutsR.symm.trans hmuts1)
        subst hmsEq1
        have hidx0 : idx = 0 := by
          have h1 : idx < ([m0] : List Member).length := by rw [← hctorsLen]; exact hidx
          simp only [List.length_singleton] at h1; omega
        subst hidx0
        have hkLtU64 : k < UInt64.size := by
          have hiD : 0 < ([m0] : List Member).length := by simp
          exact Nat.lt_trans (hctorLenAt 0 hidx ▸ hk) (hctorLt _ (List.getElem_mem hiD))
        have hk0 : k = 0 := by
          have h1 := congrArg UInt64.toNat hjU64
          simp only [UInt64.toNat_ofNat', Nat.zero_mod, Nat.mod_eq_of_lt hkLtU64] at h1
          exact h1.symm
        subst hk0
        obtain ⟨hidxZ, hsz1⟩ :=
          induct_zeroIdx_oneCtor_of_ci hrecA hmuts1 good.1 good.2 ha ev hld hb hbA
        have hownerMid := Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef
        have hshape :=
          oneMember_ctor_return_tree_of_checkFamily htrace.obsFam htrace.subFam hownerMid
            htrace.ownerEq hrecA hS hbound hmuts1 hsz1
        refine zeroField_oneMember_false hrecA hmuts1 hroute hidxZ hsz1 hshape ?_
        intro ct_raw hct0
        obtain ⟨ind', ct', _, hms0, hct0', _, _, hnfEq, _, _, _, _, _, _⟩ := hctorCanonFacts 0 hidx 0 hk
        have hind'Eq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj hms0.symm)
        subst ind'
        have hct'Eq : ct' = ct_raw := Option.some.inj (hct0'.symm.trans hct0)
        subst ct'
        exact hnfEq.trans hnf0.symm
      eta := by
        intro ac b sa i j cvc cvT caps cnP cnF bp ptr h1 h2 cs1 hci hnm ev good hb hmod
        obtain ⟨idx, hidx, k, hk, hEq⟩ := hAddedAll _ hci
        obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj hEq
        have hbh : Core.HashedBlockAt E₀ (ixAddr b) :=
          Ingress.hashedBlockAt_of_get_ci_iprj good hb ev
        obtain ⟨hbEq, _, _, _⟩ := hpinCtor (ixAddr b) (ZMod.val i) j idx hidx k hk hbh hnm
        obtain ⟨bq, h3, h4, cs3, evM, good3, hb3⟩ := hmod
        exact hmodeled_of_blockRoute_true (hb₀.symm ▸ hroute) bq h3 h4 cs3 b evM good3.1 good3.2 hb3 hbEq
      etaIota := by
        intro pp ptr nl ty u blk h1 h2 cs1 pa b i m cvT cvc caps cnP cnF hci ev1 good1 hpa hld1
          hb1 hfT hnm hmul hrec
        obtain ⟨idx, hidx, k, hk, hEq⟩ := hAddedAll _ hci
        obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj hEq
        have hbh : Core.HashedBlockAt E₀ (ixAddr b) :=
          Ingress.hashedBlockAt_of_get_ci_induct good1 ev1 hpa hld1 hb1
        obtain ⟨hbEq, hiU64, _, _⟩ := hpinCtor (ixAddr b) (ZMod.val i) 0 idx hidx k hk hbh hnm
        have hbA : ixAddr b = A := hbEq.trans hb₀
        obtain ⟨bq, h3, h4, cs3, evM, good3, hb3⟩ := hmul
        have hfew := fewInductives_of_block_is_multi_zero hS.decoded evM good3 hb3
        rw [hbA] at hfew
        obtain ⟨ind, hmuts1, hdataNil⟩ :=
          readsBlock_single_member_of_few hrecA hb₀ hS hreadCopy hfew
        subst hdataNil
        have hmsEq1 : members = #[.indc ind] := Ixon.ConstantInfo.muts.inj (hmutsR.symm.trans hmuts1)
        subst hmsEq1
        have hidx0 : idx = 0 := by
          have h1 : idx < ([m0] : List Member).length := by rw [← hctorsLen]; exact hidx
          simp only [List.length_singleton] at h1; omega
        subst hidx0
        have hiVal0 : ZMod.val i = 0 := by
          have h1 := congrArg UInt64.toNat hiU64
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt i) (by decide))] at h1
          exact h1
        obtain ⟨hidxZ, hsz1⟩ :=
          induct_zeroIdx_oneCtor_of_ci hrecA hmuts1 good1.1 good1.2 hpa ev1 hld1 hb1 hbA
        have hresPa : (Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env).κ (ixAddr pa) ≠ Core.unresolvedKey :=
          hlf₁.findRes (ixAddr pa) (.indInfo cvT caps) hfT
        obtain ⟨cm, b'', i'', hcmAt, hbRep'', hiEq'', hcmInfo⟩ :=
          hlf₁.inductRecord pp ptr h1 h2 cs1 pa nl ty (.field m) (.field 0) (.field 1) u blk (.field i)
            ev1 trivial hresPa good1 hpa hld1
        have hb''Eq : b'' = b := Bytes.repAddressRef_inj U32.Goldilocks.compatible hbRep'' hb1
        have hi''Eq : i'' = i := Aiur.Value.field.inj hiEq''.symm
        subst hb''Eq hi''Eq
        have hcmRec : recordOf E₀ (ixAddr pa) = some cm := (hS.recordOf_eq_recordAt (ixAddr pa)).trans hcmAt
        have hcmInfo0 : cm.info = .iPrj ⟨(0 : Nat).toUInt64, A⟩ := by
          rw [hcmInfo, hiVal0, hbA]
        obtain ⟨sp, v, h5, h6, cs5, evS, hvNe1, good5, hpa5⟩ := hrec
        have hownerMid := Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef
        have hshape :=
          oneMember_ctor_return_tree_of_checkFamily htrace.obsFam htrace.subFam hownerMid
            htrace.ownerEq hrecA hS hbound hmuts1 hsz1
        have hproj0 : recordOf E₀ (Core.iprjAddr A 0) = some (memberProjection A 0 (.indc ind)) :=
          (hmembersA #[.indc ind] hmuts1 0 (.indc ind) rfl).1
        exact struct_is_rec_one_of_good hS.decoded hrecA hmuts1 hproj0 hroute hidxZ hsz1 hshape
          evS hvNe1 good5.1 good5.2 hpa5 hcmRec hcmInfo0
      projCtorTele := by
        intro cvC nP nF hci
        obtain ⟨i, hi, j, hj, hEq⟩ := hAddedAll _ hci
        obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj hEq
        exact ctorsTeleOk_of_blockCtorsRunJ hCtors (ctorsAs[i]'hi) (List.getElem_mem hi)
          ((ctorsAs[i]'hi)[j]'hj) (List.getElem_mem hj) }
  refine ⟨?_, fun hmut => ?_⟩
  · simpa only [env₂, env₁, isRec, p, hEnv₂Eq₁] using
      stagedLoadsPerm_consBlockCtors (c₁ := ⟨E₀, env₁, t, lim⟩) (pre := env) hlf₁ htwf hext₁
        (hEnv₂Eq₁ ▸ hext₂) hndAdded hfreshAdded₁ honlyCtor heta₁ hrecInPre hctorsLoads
  · have hnotFew : ∀ (b : _root_.Address) (i j : Nat) (cv : ConstantVal .anon) (nP nF : Nat),
        ConstantInfo.ctorInfo cv nP nF ∈ added → Core.HashedBlockAt E₀ b →
        Core.keyOf t (Core.cprjAddr b i j) = cv.name → ¬ Core.FewInductives ⟨E₀, env₁, t, lim⟩ b := by
      intro b i j cv nP nF hci hbh hnm hfew
      obtain ⟨idx, hidx, k, hk, hEq⟩ := hAddedAll _ hci
      obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj hEq
      obtain ⟨hbEq, _, _, _⟩ := hpinCtor b i j idx hidx k hk hbh hnm
      have hfewA : Core.FewInductives ⟨E₀, env₁, t, lim⟩ A := (hbEq.trans hb₀) ▸ hfew
      obtain ⟨_, _, hnil⟩ := readsBlock_single_member_of_few hrecA hb₀ hS hreadCopy hfewA
      exact hmut hnil
    simpa only [env₂, env₁, isRec, p, hEnv₂Eq₁] using
      stagedLoads_consBlockCtors_of_notFew (c₁ := ⟨E₀, env₁, t, lim⟩) (pre := env) hlf₁ htwf hext₁
        (hEnv₂Eq₁ ▸ hext₂) hndAdded hfreshAdded₁ honlyCtor heta₁ hrecInPre hctorsLoads hnotFew

/-- **Concrete Stage 2→3 `ScopedLoadFactsPerm` lift across `consBlockCtors` (`env₁ → env_ctors`)**:
produces `ScopedLoadFactsPerm (Core.Ctx.stagedOver ⟨E₀, env_ctors, t, lim⟩ env)` for all ordinary
modeled blocks (both mutual and 1-member nested), without `TableKeyed`. -/
theorem scopedLoadFactsPerm_stagedOver_consBlockCtors
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat} {env : Env .anon} {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    (hstore₀ : Ix.Kernel.Open.StoreInv env)
    (heta₀ : Decl.EtaStable env)
    (hlf₁ : Core.ScopedLoadFacts
      (Core.Ctx.stagedOver ⟨E₀, consBlockInds p₁ (blockRawRec p₀) cvTas 0 env, t, lim⟩ env))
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
    (hparts : blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀)
    (hpMembers : p₀.members = (m0 :: dataRest).map Member.shape)
    (hInd : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀) env₁ cvTas p₁)
    (hCtors : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    (hctorAligned : CtorCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) ctorsAs)
    (hused : Decl.UsedRefsStored t env c)
    (hmarkFresh : ∀ j < (m0 :: dataRest).length,
      env.find? (Core.keyOf t (Core.projMarker (Core.iprjAddr (ixAddr b₀) j))) = none) :
    let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
    let p := p₀.complete p₁
    ScopedLoadFactsPerm
      (Core.Ctx.stagedOver ⟨E₀, consBlockCtors p.nP ctorsAs env₁, t, lim⟩ env) :=
  (scopedLoadFacts_stagedOver_consBlockCtors_core hstore₀ heta₀ hlf₁ htrace hrecA hFamRec hS hcov
    hbound hnoCol hobs hfamMod ht htwf hmembersA hb₀ hbRec hread hparts hpMembers hInd hCtors
    hctorAligned hused hmarkFresh).1

/-- **Concrete Stage 2→3 `Core.ScopedLoadFacts` lift across `consBlockCtors` for mutual blocks
(`dataRest ≠ []`)**: produces direct
`Core.ScopedLoadFacts (Core.Ctx.stagedOver ⟨E₀, env_ctors, t, lim⟩ env)` without `TableKeyed`. -/
theorem scopedLoadFacts_stagedOver_consBlockCtors_mutual
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat} {env : Env .anon} {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    (hstore₀ : Ix.Kernel.Open.StoreInv env)
    (heta₀ : Decl.EtaStable env)
    (hlf₁ : Core.ScopedLoadFacts
      (Core.Ctx.stagedOver ⟨E₀, consBlockInds p₁ (blockRawRec p₀) cvTas 0 env, t, lim⟩ env))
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
    (hparts : blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀)
    (hpMembers : p₀.members = (m0 :: dataRest).map Member.shape)
    (hInd : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀) env₁ cvTas p₁)
    (hCtors : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    (hctorAligned : CtorCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) ctorsAs)
    (hused : Decl.UsedRefsStored t env c)
    (hmarkFresh : ∀ j < (m0 :: dataRest).length,
      env.find? (Core.keyOf t (Core.projMarker (Core.iprjAddr (ixAddr b₀) j))) = none)
    (hmut : dataRest ≠ []) :
    let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
    let p := p₀.complete p₁
    Core.ScopedLoadFacts
      (Core.Ctx.stagedOver ⟨E₀, consBlockCtors p.nP ctorsAs env₁, t, lim⟩ env) :=
  (scopedLoadFacts_stagedOver_consBlockCtors_core hstore₀ heta₀ hlf₁ htrace hrecA hFamRec hS hcov
    hbound hnoCol hobs hfamMod ht htwf hmembersA hb₀ hbRec hread hparts hpMembers hInd hCtors
    hctorAligned hused hmarkFresh).2 hmut

/-! ## Section 4: Unconditional Stage 1 under `Core.Ctx.stored` (no `[TableKeyed]`) -/

private theorem heap_extends_snoc_so {h h' : Heap F} {v : SV} (eq : h' = h ++ [v]) :
    Heap.Extends h h' := by
  subst eq; exact ⟨[v], rfl⟩

private theorem forall₂_getElem_so {α β : Type _} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), R (xs[i]'hx) (ys[i]'hy)
  | [], [], .nil, _, hx, _ => absurd hx (Nat.not_lt_zero _)
  | _ :: _, _ :: _, .cons h _, 0, _, _ => h
  | _ :: _, _ :: _, .cons _ htail, i + 1, hx, hy =>
    forall₂_getElem_so htail i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private theorem forall₂_of_getElem_so {α β : Type _} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      (∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), R (xs[i]'hx) (ys[i]'hy)) →
      List.Forall₂ R xs ys
  | [], [], _, _ => .nil
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, hlen, h =>
    .cons (h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
      (forall₂_of_getElem_so (by simpa using hlen) fun i hx hy =>
        h (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy))

private theorem same_bytes_so {calls : List (Call F)} (unique : ¬ HashConflict calls)
    {b₁ b₂ : ByteArray} (h₁ : Hashed calls b₁) (h₂ : Hashed calls b₂)
    (eq : _root_.Address.blake3Pure b₁ = _root_.Address.blake3Pure b₂) : b₁ = b₂ := by
  by_contra hne
  exact unique ⟨b₁, b₂, h₁, h₂, hne, eq⟩

private theorem memberProjConst_wf_so (b : ByteAddr) (i : Nat) : (memberProjConst b i).wireWF :=
  ⟨b.size_toArray, by change 0 < UInt64.size; decide, by simp [memberProjConst],
   by change 0 < UInt64.size; decide, by simp [memberProjConst],
   by change 0 < UInt64.size; decide, by simp [memberProjConst], Ixon.bindersWireWF_empty⟩

private theorem get_ci_iprj_origin_of_get_ci_so
    {calls sub : List (Call F)} {h m : Heap F} {b a : ByteAddr}
    {ptr x v : SV} {bytes : ByteArray} {src : Ixon.Constant}
    {ms : Array Ixon.MutConst} {i : Nat} {ind : Ixon.Inductive}
    (hbd : Bounded calls)
    (unique : ¬ HashConflict calls)
    (inside : ∀ cl ∈ sub, cl ∈ calls)
    (ha : AddressRef h a ptr)
    (ev : ObsFn Obs.W "Ingress::get_ci" [ptr] h x m sub)
    (expected : Hashed calls (Ixon.serConstant (memberProjConst b i)))
    (address : ixAddr a = _root_.Address.blake3Pure (Ixon.serConstant (memberProjConst b i)))
    (hash : Hashed calls bytes)
    (owner : _root_.Address.blake3Pure bytes = ixAddr b)
    (decoded : Ixon.deConstantExact bytes = .ok src)
    (shape : src.info = .muts ms)
    (small : ms.size < 2 ^ 39)
    (atI : ms[i]? = some (.indc ind))
    (loaded : loadValue m x = .ok v) :
    ∃ (tree : Ingress.BinderTreeData) (plan : List Core.KLevel),
      Ingress.BinderTreeBuilt (Ingress.binderLeavesData src.binders.toList) tree ∧
      Ingress.binderRootPlan tree src.sharing.toList ((Ingress.mutsRootOffset ms.toList i : Nat) : F)
        ind.typ = some plan ∧
      Ingress.CITypeBinderLevels "Induct" m v plan := by
  have lt := (Array.getElem?_eq_some_iff.mp atI).1
  have ix : i.toUInt64.toNat = i := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rcases Obs.«Ingress::get_ci».obs ev with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ev14, _, _, _, _, _, _, _, hc⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ev14, _, _, _, _, _, _, _, _, _, hc⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ev14, _, _, _, _, _, hc⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ev14, _, _, _, _, _, hc⟩ |
    ⟨_, _, _, _, _, _, _, _, _, ev14, _, hc⟩ |
    ⟨m2, _, _, _, _, _, x_idx, x_block_addr, cs718, v722, m731, _, ev14, ev741, ev720, hc750⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ev14, _, _, _, hc⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, ev14, _, _, hc⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ev14, _, _, _, _, _, _, hc⟩
  · obtain ⟨_, _, c, hhash, haddr, hexact, _, _, _, _, _, _, _, _, _, _, _, hc_eq, hinfo, _⟩ :=
      Ingress.load_verified_constant_decode ha ev14
    simp only [Aiur.Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _⟩; subst hinfo_eq
    obtain ⟨_, hc_info, _⟩ := Ingress.repConstantInfo_defn_inv hinfo
    have hsame := same_bytes_so unique (Core.hashed_mono inside (Ingress.hashed_sub hhash (by rw [hc]; intro u hu; simp [hu])))
      expected (haddr.trans address)
    rw [hsame] at hexact
    have hceq := Except.ok.inj (hexact.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf_so b i)))
    rw [hceq] at hc_info; simp [memberProjConst] at hc_info
  · obtain ⟨_, _, c, hhash, haddr, hexact, _, _, _, _, _, _, _, _, _, _, _, hc_eq, hinfo, _⟩ :=
      Ingress.load_verified_constant_decode ha ev14
    simp only [Aiur.Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _⟩; subst hinfo_eq
    obtain ⟨_, hc_info, _⟩ := Ingress.repConstantInfo_defn_inv hinfo
    have hsame := same_bytes_so unique (Core.hashed_mono inside (Ingress.hashed_sub hhash (by rw [hc]; intro u hu; simp [hu])))
      expected (haddr.trans address)
    rw [hsame] at hexact
    have hceq := Except.ok.inj (hexact.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf_so b i)))
    rw [hceq] at hc_info; simp [memberProjConst] at hc_info
  · obtain ⟨_, _, c, hhash, haddr, hexact, _, _, _, _, _, _, _, _, _, _, _, hc_eq, hinfo, _⟩ :=
      Ingress.load_verified_constant_decode ha ev14
    simp only [Aiur.Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _⟩; subst hinfo_eq
    obtain ⟨_, hc_info, _⟩ := Ingress.repConstantInfo_axio_inv hinfo
    have hsame := same_bytes_so unique (Core.hashed_mono inside (Ingress.hashed_sub hhash (by rw [hc]; intro u hu; simp [hu])))
      expected (haddr.trans address)
    rw [hsame] at hexact
    have hceq := Except.ok.inj (hexact.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf_so b i)))
    rw [hceq] at hc_info; simp [memberProjConst] at hc_info
  · obtain ⟨_, _, c, hhash, haddr, hexact, _, _, _, _, _, _, _, _, _, _, _, hc_eq, hinfo, _⟩ :=
      Ingress.load_verified_constant_decode ha ev14
    simp only [Aiur.Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _⟩; subst hinfo_eq
    obtain ⟨_, hc_info, _⟩ := Ingress.repConstantInfo_quot_inv hinfo
    have hsame := same_bytes_so unique (Core.hashed_mono inside (Ingress.hashed_sub hhash (by rw [hc]; intro u hu; simp [hu])))
      expected (haddr.trans address)
    rw [hsame] at hexact
    have hceq := Except.ok.inj (hexact.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf_so b i)))
    rw [hceq] at hc_info; simp [memberProjConst] at hc_info
  · obtain ⟨_, _, c, hhash, haddr, hexact, _, _, _, _, _, _, _, _, _, _, _, hc_eq, hinfo, _⟩ :=
      Ingress.load_verified_constant_decode ha ev14
    simp only [Aiur.Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _⟩; subst hinfo_eq
    obtain ⟨_, hc_info, _⟩ := Ingress.repConstantInfo_dPrj_inv hinfo
    have hsame := same_bytes_so unique (Core.hashed_mono inside (Ingress.hashed_sub hhash (by rw [hc]; intro u hu; simp [hu])))
      expected (haddr.trans address)
    rw [hsame] at hexact
    have hceq := Except.ok.inj (hexact.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf_so b i)))
    rw [hceq] at hc_info; simp [memberProjConst] at hc_info
  · obtain ⟨_, _, c, hhash, haddr, hexact, _, _, _, _, _, _, cRep⟩ :=
      Ingress.load_verified_constant_decode ha ev14
    obtain ⟨infoVal, _, _, _, _, hc_eq, hinfo, _, _, _, _⟩ := cRep
    simp only [Aiur.Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _, _, _, _⟩
    subst infoVal
    obtain ⟨p, hc_info, hx_idx, hblk_ix⟩ := Ingress.repConstantInfo_iPrj_inv hinfo
    subst x_idx
    have hsame := same_bytes_so unique (Core.hashed_mono inside (Ingress.hashed_sub hhash (by rw [hc750]; intro u hu; simp [hu])))
      expected (haddr.trans address)
    rw [hsame] at hexact
    have hceq := Except.ok.inj (hexact.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf_so b i)))
    subst c
    simp only [memberProjConst, Ixon.ConstantInfo.iPrj.injEq] at hc_info
    subst p
    obtain ⟨hidx56, hv722, hm731⟩ :=
      Lib.u64_to_field_spec (Deserialize.repU64_u64Value m2 i.toUInt64) ev741
    subst v722 m731
    obtain ⟨bBlk, hb_eq, hb_rep⟩ := Ingress.repIxonAddressRef_to_core_ing hblk_ix
    have hsub718 : ∀ cl ∈ cs718, cl ∈ calls :=
      fun cl hcl => inside cl (by rw [hc750]; simp [hcl])
    obtain ⟨_, _, blkBytes, cb, ms', ind', _, v',
        hhash_blk, haddr_blk, hexact_blk, _, hcb_info, hmc_get, _, hld, _,
        tree, plan, built, planned, levels⟩ :=
      Ingress.get_ci_iprj_origin_spec (RomBound.bounded_mono hbd hsub718) hb_rep ev720
    have hsameBlk := same_bytes_so unique (Core.hashed_mono hsub718 hhash_blk) hash
      (haddr_blk.trans (hb_eq.trans owner.symm))
    subst blkBytes
    have hcbEq := Except.ok.inj (hexact_blk.symm.trans decoded)
    subst cb
    have hmsEq := Ixon.ConstantInfo.muts.inj (hcb_info.symm.trans shape)
    subst ms'
    rw [Ingress.val_cast_u56_ing hidx56, ix] at hmc_get planned
    rw [Array.getElem?_toList, atI] at hmc_get
    have hindEq := Ixon.MutConst.indc.inj (Option.some.inj hmc_get)
    subst ind'
    have hvEq := Except.ok.inj (hld.symm.trans loaded)
    subst v'
    exact ⟨tree, plan, built, planned, levels⟩
  · obtain ⟨_, _, c, hhash, haddr, hexact, _, _, _, _, _, _, _, _, _, _, _, hc_eq, hinfo, _⟩ :=
      Ingress.load_verified_constant_decode ha ev14
    simp only [Aiur.Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _⟩; subst hinfo_eq
    obtain ⟨_, hc_info, _⟩ := Ingress.repConstantInfo_cPrj_inv hinfo
    have hsame := same_bytes_so unique (Core.hashed_mono inside (Ingress.hashed_sub hhash (by rw [hc]; intro u hu; simp [hu])))
      expected (haddr.trans address)
    rw [hsame] at hexact
    have hceq := Except.ok.inj (hexact.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf_so b i)))
    rw [hceq] at hc_info; simp [memberProjConst] at hc_info
  · obtain ⟨_, _, c, hhash, haddr, hexact, _, _, _, _, _, _, _, _, _, _, _, hc_eq, hinfo, _⟩ :=
      Ingress.load_verified_constant_decode ha ev14
    simp only [Aiur.Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _⟩; subst hinfo_eq
    obtain ⟨_, hc_info, _⟩ := Ingress.repConstantInfo_rPrj_inv hinfo
    have hsame := same_bytes_so unique (Core.hashed_mono inside (Ingress.hashed_sub hhash (by rw [hc]; intro u hu; simp [hu])))
      expected (haddr.trans address)
    rw [hsame] at hexact
    have hceq := Except.ok.inj (hexact.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf_so b i)))
    rw [hceq] at hc_info; simp [memberProjConst] at hc_info
  · obtain ⟨_, _, c, hhash, haddr, hexact, _, _, _, _, _, _, _, _, _, _, _, hc_eq, hinfo, _⟩ :=
      Ingress.load_verified_constant_decode ha ev14
    simp only [Aiur.Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _⟩; subst hinfo_eq
    obtain ⟨_, hc_info, _⟩ := Ingress.repConstantInfo_recr_inv hinfo
    have hsame := same_bytes_so unique (Core.hashed_mono inside (Ingress.hashed_sub hhash (by rw [hc]; intro u hu; simp [hu])))
      expected (haddr.trans address)
    rw [hsame] at hexact
    have hceq := Except.ok.inj (hexact.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf_so b i)))
    rw [hceq] at hc_info; simp [memberProjConst] at hc_info

/-- `KernelCheck::get_result_sort_level` soundness at any `ScopedCtx` (no `[c.TableKeyed]`). -/
theorem get_result_sort_level_scoped_bounded_spec_unkeyed {c : ScopedCtx} :
    ∀ (n : Nat) {d : Nat} {Γ : Nat → KExpr} {E : KExpr}
      {rc pe types r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      n < 18446744069414584321 →
      Core.RCRep c.t c.lim h rc →
      Core.TypesRep c.κ Γ h d types →
      Core.GhostScoped Γ d →
      Core.CoreEnvFacts c.toCtx →
      Core.ScopedLoadBase c →
      Core.CoreGood c cs →
      Core.Tm c.κ d Γ h 0 E pe →
      ObsFn W "KernelCheck::get_result_sort_level" [rc, pe, .field (n : F), types] h r h' cs →
      ∃ ℓ : KLevel, RepKLevel h' ℓ r ∧
        ∀ bs s, E.stripPis n = some (bs, .sort s) → Core.LvEq s ℓ
  | 0, _, _, E, _, _, _, _, _, _, _, _, _, _, _, hef, hlf, hgood, hE, ev => by
    match Obs.«KernelCheck::get_result_sort_level».obs ev with
    | .n0 (cs12 := cs12) (ev14 := ev_w) (ld55 := ld) (he69 := hr) (he70 := hh) (hc71 := hc) .. =>
      subst hc hr hh
      have hg1 : Core.CoreGood c cs12 := hgood.sub (fun x hx => by simp [hx])
      obtain ⟨E', hE', hrigid⟩ := Core.GuardData.head_rep_base ⟨hef, hlf⟩ hg1 hE ev_w
      obtain ⟨u, rfl, ℓ, hℓ, huℓ⟩ := hE'.sort_of_load ld
      refine ⟨ℓ, hℓ, fun bs s hst => ?_⟩
      simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      have hsort := hrigid rfl
      injection hsort with hsu
      subst hsu
      exact huℓ
    | .other (hne73 := hne) .. => exact absurd rfl hne
  | m + 1, d, Γ, E, rc, pe, types, r, h, h', cs, hlt, hrc, hty, hsc, hef, hlf, hgood, hE, ev => by
    match Obs.«KernelCheck::get_result_sort_level».obs ev with
    | .n0 (hv43 := hv) .. => exact absurd hv (Decl.succ_field_ne_zero_bounded hlt)
    | .other (cs12 := cs12) (x_body := xbody) (cs115 := cs2) (m152 := m3) (ev14 := ev_w)
        (ld88 := ld) (op149 := op) (hm160 := hm3) (ev117 := ev_rec) (hc180 := hc) .. =>
      subst hc
      have hg1 : Core.CoreGood c cs12 := hgood.sub (fun x hx => by simp [hx])
      have hg2 : Core.CoreGood c cs2 := hgood.sub (fun x hx => by simp [hx])
      obtain ⟨E', hE', hrigid⟩ := Core.GuardData.head_rep_base ⟨hef, hlf⟩ hg1 hE ev_w
      obtain ⟨T, B, _, rfl, hT, hB, _⟩ := hE'.forallE_of_load ld
      have ext_w := ev_w.heap_extends
      obtain ⟨ext_push, hty', hsc'⟩ := Decl.push_binder_types hT (hty.mono ext_w) hsc
      rw [← hm3] at ext_push hty'
      have hB_open : Core.Tm c.κ (d + 1) (Core.Ghost.extend Γ d T) m3 0 (B.instantiate1 (.fvar d T)) xbody :=
        (hB.open_body (Core.Ghost.extend_at Γ d T) (Core.Ghost.extend_below Γ d T)).mono ext_push
      rw [Decl.evalBinOp_sub_succ m op] at ev_rec
      obtain ⟨ℓ, hℓ, htele⟩ := get_result_sort_level_scoped_bounded_spec_unkeyed m (by omega)
        (hrc.mono (ext_w.trans ext_push)) hty' hsc' hef hlf hg2 hB_open ev_rec
      refine ⟨ℓ, hℓ, fun bs s hst => ?_⟩
      cases E with
      | forallE dom₀ bo₀ m₀ =>
        obtain ⟨rfl, rfl, rfl⟩ := Expr.forallE.inj (hrigid rfl)
        simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
        obtain ⟨⟨bs₁, body₁⟩, hst₁, hst⟩ := hst
        simp only [Prod.mk.injEq] at hst
        obtain ⟨rfl, rfl⟩ := hst
        obtain ⟨bs₂, hst₂⟩ := Decl.stripPis_instantiate1_sort m (v := .fvar d T) (k := 0) hst₁
        exact htele bs₂ s hst₂
      | _ => simp [Expr.stripPis] at hst

private theorem check_param_agreement_go_scoped_spec_unkeyed {c : ScopedCtx} :
    ∀ (m : Nat) {d : Nat} {Γ : Nat → KExpr} {tfvs_pre : List KExpr}
      {ta_open tb_raw : KExpr} {rc pta ptb types r : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      d + m < 144115188075855872 →
      tfvs_pre.length = d →
      (∀ v ∈ tfvs_pre, ∃ q ty, v = .fvar q ty) →
      Core.RCRep c.t c.lim h rc →
      Core.TypesRep c.κ Γ h d types →
      Core.GhostScoped Γ d →
      Core.CoreEnvFacts c.toCtx →
      Core.ScopedLoadBase c →
      Core.ProjGuardFires c →
      Core.CoreGood c cs →
      Core.Tm c.κ d Γ h 0 ta_open pta →
      Core.Tm c.κ d Γ h 0 (Decl.instOpen tfvs_pre 0 tb_raw) ptb →
      ObsFn W "KernelCheck::check_param_agreement_go"
        [rc, pta, ptb, .field (m : F), types] h r h' cs →
      ∃ (tfvs_suf : List KExpr) (trest : KExpr)
        (cbs_suf : List (KExpr × Ix.Kernel.BinderMeta)) (cbody : KExpr),
        Ix.Kernel.openPisAtFvars m ta_open d = some (tfvs_suf, trest) ∧
        tb_raw.stripPis m = some (cbs_suf, cbody) ∧
        ∀ k < m, ∃ fv,
          tfvs_suf[k]? = some fv ∧
          DefEq c.env (d + k) fv.fvarTypeD
            (Decl.instOpen ((tfvs_pre ++ tfvs_suf).take (d + k)) 0 (cbs_suf.getD k default).1)
  | 0, _, _, _, ta_open, tb_raw, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ev => by
    match Obs.«KernelCheck::check_param_agreement_go».obs ev with
    | .n0 .. =>
      exact ⟨[], ta_open, [], tb_raw, rfl, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    | .other (hne20 := hne) .. =>
      exact absurd rfl hne
  | m + 1, d, Γ, tfvs_pre, ta_open, tb_raw, rc, pta, ptb, types, r, h, h', cs,
      hdm, hlen, hvs_pre, hrc, hty, hsc, hef, hlf, hfire, hgood, hta, htb, ev => by
    match Obs.«KernelCheck::check_param_agreement_go».obs ev with
    | .n0 (hv14 := hv0) .. =>
      exact absurd hv0 (Decl.succ_field_ne_zero_bounded (by omega))
    | .other (x_da := xda) (x_ba := xba) (w43 := w43) (x_db := xdb) (x_bb := xbb)
        (w78 := w78) (v94 := v94) (m95 := m95) (cs105 := cs_de) (m168 := m168)
        (cs201 := cs_go) (v207 := v207) (ld35 := ld_a) (ld70 := ld_b)
        (ev107 := ev_de) (heq166 := hv94) (hm178 := hm168) (op243 := op_sub)
        (ev203 := ev_go) (hc252 := hc) .. =>
      subst hc hv94
      obtain ⟨Da, Ba, ℓa, rfl, hDa, hBa, _⟩ := hta.forallE_of_load ld_a
      obtain ⟨Db, Bb, ℓb, heq_tb, hDb, hBb, _⟩ := htb.forallE_of_load ld_b
      obtain ⟨db_raw, bb_raw, rfl, hDb_eq, hBb_eq⟩ := Decl.instOpen_forallE_inv hvs_pre heq_tb
      have hg_de : Core.CoreGood c cs_de := hgood.sub (fun x hx => by simp [hx])
      have hg_go : Core.CoreGood c cs_go := hgood.sub (fun x hx => by simp [hx])
      have hde : DefEq c.env d Da Db :=
        Decl.scoped_core_defeq_of_fires hrc hty hsc hef hlf hfire hg_de ev_de hDa hDb
      have ext_de := ev_de.heap_extends
      obtain ⟨ext_cons, hty', hsc'⟩ :=
        Decl.push_binder_types (hDa.mono ext_de) (hty.mono ext_de) hsc
      rw [← hm168] at ext_cons hty'
      have ext_all := ext_de.trans ext_cons
      let fv := Expr.fvar (md := .anon) d Da
      let Γ' := Core.Ghost.extend Γ d Da
      have hBa_open : Core.Tm c.κ (d + 1) Γ' m168 0 (Ba.instantiate1 fv) xba :=
        Core.Tm.open_body (Core.Ghost.extend_at Γ d Da) (Core.Ghost.extend_below Γ d Da) (hBa.mono ext_all)
      have hBb_open₀ : Core.Tm c.κ (d + 1) Γ' m168 0 (Bb.instantiate1 fv) xbb :=
        Core.Tm.open_body (Core.Ghost.extend_at Γ d Da) (Core.Ghost.extend_below Γ d Da) (hBb.mono ext_all)
      have hBb_eq' : Bb.instantiate1 fv = Decl.instOpen (tfvs_pre ++ [fv]) 0 bb_raw := by
        rw [hBb_eq, Decl.instOpen_append]
        rfl
      rw [hBb_eq'] at hBb_open₀
      rw [Decl.evalBinOp_sub_succ m op_sub] at ev_go
      have hlen' : (tfvs_pre ++ [fv]).length = d + 1 := by simp [hlen]
      have hvs' : ∀ v ∈ tfvs_pre ++ [fv], ∃ q ty, v = .fvar q ty := by
        intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · exact hvs_pre v hv
        · simp only [List.mem_singleton] at hv
          exact ⟨d, Da, hv⟩
      obtain ⟨tfvs_suf, trest, cbs_suf, cbody, hop_suf, hst_suf, hdoms_suf⟩ :=
        check_param_agreement_go_scoped_spec_unkeyed m (by omega) hlen' hvs'
          (hrc.mono ext_all) hty' hsc' hef hlf hfire hg_go hBa_open hBb_open₀ ev_go
      refine ⟨fv :: tfvs_suf, trest, (db_raw, Core.bmeta ℓb) :: cbs_suf, cbody, ?_, ?_, ?_⟩
      · simp [Ix.Kernel.openPisAtFvars, fv, hop_suf]
      · simp [Expr.stripPis, hst_suf]
      · intro k hk
        cases k with
        | zero =>
          refine ⟨fv, rfl, ?_⟩
          have htake : (tfvs_pre ++ fv :: tfvs_suf).take d = tfvs_pre :=
            List.take_left' hlen
          rw [Nat.add_zero, htake]
          simpa [fv, Expr.fvarTypeD, hDb_eq] using hde
        | succ k' =>
          obtain ⟨fv', hfv', hde'⟩ := hdoms_suf k' (by omega)
          refine ⟨fv', hfv', ?_⟩
          have happ : (tfvs_pre ++ [fv]) ++ tfvs_suf = tfvs_pre ++ fv :: tfvs_suf := by simp
          rw [happ, show d + 1 + k' = d + (k' + 1) by omega] at hde'
          exact hde'

/-- `KernelCheck::check_param_agreement` soundness at any `ScopedCtx` (no `[c.TableKeyed]`). -/
theorem check_param_agreement_scoped_spec_unkeyed {c : ScopedCtx}
    {Γ : Nat → KExpr} {ta tb : KExpr} {n : Nat}
    {rc pta ptb r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hn : n < 144115188075855872)
    (hrc : Core.RCRep c.t c.lim h rc)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadBase c)
    (hfire : Core.ProjGuardFires c)
    (hgood : Core.CoreGood c cs)
    (hta : Core.Tm c.κ 0 Γ h 0 ta pta)
    (htb : Core.Tm c.κ 0 Γ h 0 tb ptb)
    (ev : ObsFn W "KernelCheck::check_param_agreement" [rc, pta, ptb, .field (n : F)] h r h' cs) :
    Decl.StructDomsShared c.env ta tb n := by
  match Obs.«KernelCheck::check_param_agreement».obs ev with
  | .run (cs4 := cs_go) (m41 := m41) (hm49 := hm41) (ev6 := ev_go) (hc53 := hc) =>
    subst hc
    have ext : Heap.Extends h m41 := by rw [hm41]; exact Heap.Extends.snoc h _
    have hty : Core.TypesRep c.κ Γ m41 0 (.ptr (.enum Core.kexprListEnum) h.length) := by
      rw [hm41]; exact Decl.typesRep_alloc_nil c.κ Γ h
    have hg_go : Core.CoreGood c cs_go := hgood.sub (fun x hx => by simp [hx])
    obtain ⟨tfvs, trest, cbs, cbody, hop, hst, hdoms⟩ :=
      check_param_agreement_go_scoped_spec_unkeyed n (d := 0) (tfvs_pre := []) (tb_raw := tb)
        (by omega) rfl (fun _ hv => nomatch hv) (hrc.mono ext) hty (Decl.ghostScoped_zero Γ)
        hef hlf hfire hg_go (hta.mono ext) (htb.mono ext) ev_go
    refine ⟨tfvs, trest, hop, fun i hi => ?_⟩
    obtain ⟨fv, hfv, hde⟩ := hdoms i hi
    rw [Nat.zero_add, List.nil_append] at hde
    exact ⟨cbs, cbody, fv, hst, hfv, hde⟩

/-- Rekey `Decl.TmExact (Core.keyOf t)` to `Core.Ctx.stagedOver ⟨E₀, env', t, lim⟩ env` whenever
every heap address reachable from `p` is a `RefUsed` reference of `e` inside `cb` and all used
references of `cb` are stored in `env`. -/
theorem tmExact_rekey_stored_of_refUsed {E₀ : Ixon.Env} {t : RoleTable} {lim : Option Nat}
    {env env' : Env .anon} {cb : Ixon.Constant} {e : Ixon.Expr}
    {d : Nat} {Γ : Nat → KExpr} {h : Heap F} {k : Nat} {E : KExpr} {p : SV}
    (hext : EnvExt env env')
    (hused : Decl.UsedRefsStored t env cb)
    (he : ∀ i, i ∈ IxVM.Consistency.exprRefIdxs e → i ∈ IxVM.Consistency.usedRefIdxs cb)
    (href : ∀ a, Core.AddrIn h p a → Ingress.RefUsed cb.refs.toList cb.sharing.toList e (ixAddr a))
    (htm : Decl.TmExact (Core.keyOf t) d Γ h k E p) :
    Decl.TmExact (Core.Ctx.stagedOver ⟨E₀, env', t, lim⟩ env).κ d Γ h k E p := by
  refine IxVM.Refinement.Typing.TmExact.rekey htm (fun a hin => ?_) (fun a hpin _ => ?_)
  · obtain ⟨ci, hci⟩ := usedRefsStored_of_refUsed hused he (href a hin)
    exact Core.Ctx.stagedOver_key_of_find (c := ⟨E₀, env', t, lim⟩) (pre := env) (hext.find hci)
  · obtain ⟨ci, hci⟩ := usedRefsStored_of_refUsed hused he (href a hpin.addrIn)
    exact Core.Ctx.stagedOver_projPermitted_of_find (c := ⟨E₀, env', t, lim⟩) (pre := env) hci

/-- One visited member in `KernelModeled::check_originals`, carrying the `k_ensure_sort` and
`expr_mentions_block = 0` witnesses needed to rekey the former into `Core.Ctx.stored`. -/
def OriginalTypedAvoidVisit (calls : List (Call F)) (h₀ : Heap F) (b : ByteAddr)
    (rc np nl : SV) (i : Nat) (a : ByteAddr) : Prop :=
  ∃ (ptr : SV) (h m : Heap F) (x : SV) (bytes : ByteArray) (c : Ixon.Constant)
      (blobs : List (_root_.Address × ByteArray)) (sub : List (Call F))
      (ty ni nc owner n : SV) (teleStart teleEnd : Heap F) (teleCalls : List (Call F))
      (wsOut : SV) (wsEnd : Heap F) (wsCalls : List (Call F))
      (nilBase sortStart sortEnd : Heap F) (sortOut : SV) (sortCalls : List (Call F))
      (avoidStart avoidEnd : Heap F) (bas : SV) (avoidCalls : List (Call F)),
    Heap.Extends h₀ h ∧
    AddressRef h a ptr ∧
    ObsFn Obs.W "Ingress::get_ci" [ptr] h x m sub ∧
    (∀ cl ∈ sub, cl ∈ calls) ∧
    Hashed sub bytes ∧ _root_.Address.blake3Pure bytes = ixAddr a ∧
    Ixon.deConstantExact bytes = .ok c ∧
    Ingress.HashedPairs calls blobs ∧
    Ingress.GetCIRawResult sub blobs m (ixAddr a) c x ∧
    loadValue m x = .ok (.construct Core.kciEnum "Induct"
      [nl, ty, np, ni, nc, .field 0, owner, .field (i : F)]) ∧
    evalBinOp .add np ni = .ok n ∧
    Heap.Extends m teleStart ∧
    ObsFn Obs.W "KernelCheck::former_is_tele" [ty, n] teleStart (.field 1) teleEnd teleCalls ∧
    ObsFn Obs.W "KernelCheck::validate_expr_well_scoped" [ty, .field 0, nl] teleEnd wsOut wsEnd wsCalls ∧
    (⟨"KernelCheck::validate_expr_well_scoped", [ty, .field 0, nl], teleEnd⟩ : Call F) ∈ calls ∧
    Heap.Extends wsEnd nilBase ∧
    sortStart = nilBase ++ [.construct Core.kexprListEnum "Nil" []] ∧
    (∀ cl ∈ sortCalls, cl ∈ calls) ∧
    ObsFn Obs.W "KernelInfer::k_ensure_sort"
      [rc, ty, .ptr (.enum Core.kexprListEnum) nilBase.length] sortStart sortOut sortEnd sortCalls ∧
    Heap.Extends sortEnd avoidStart ∧
    RepList addrListEnum (Bytes.RepAddressRef addrTy) avoidStart [b] bas ∧
    (∀ cl ∈ avoidCalls, cl ∈ calls) ∧
    ObsFn Obs.W "KernelCheck::expr_mentions_block" [ty, bas] avoidStart (.field 0) avoidEnd avoidCalls

/-- Every address visited by `KernelModeled::check_originals` yields an `OriginalTypedAvoidVisit`. -/
theorem originalTypedAvoidVisits {calls : List (Call F)} {b : ByteAddr} {rc block np nl : SV}
    (bound : Bounded calls) :
    ∀ (xs : List ByteAddr) (k : Nat) {todo result : SV} {h₀ h h' : Heap F} {cs : List (Call F)},
      Heap.Extends h₀ h →
      AddressRef h b block → RepList addrListEnum AddressRef h xs todo →
      (∀ cl ∈ cs, cl ∈ calls) →
      ObsFn Obs.W "KernelModeled::check_originals"
        [rc, block, todo, np, nl, .field (k : F)] h result h' cs →
      ∀ i a, xs[i]? = some a → OriginalTypedAvoidVisit calls h₀ b rc np nl (k + i) a := by
  intro xs
  induction xs with
  | nil =>
    intro k _ _ _ _ _ _ _ _ _ _ _ i a hi
    cases hi
  | cons a rest ih =>
    intro k todo result h₀ h h' cs ext₀ base represented inside seen
    match Obs.«KernelModeled::check_originals».obs seen with
    | .Nil (ld_bolbylmd := nil) .. => cases Lib.rep_nil_of_load represented nil
    | .Cons (cs_dhuytgng := loads) (m_dbsvohic := pre) (m_apwxjsvh := post)
        (ld_bolbylmd := cons) (ev_fnvkiccg := load) (ld_gyhswifc := held)
        (heq_pdkjesxg := safe) (ev_rvcqomfz := owner) (heq_cqbgafzc := slot)
        (heq_rgvolmzh := levels) (heq_tlokrjpg := params) (op_njpnhfii := add)
        (ev_fbxzdwvt := former) (heq_crulmnjb := good)
        (ev_kzyivdxy := scopeCheck) (ev_jcxcojvb := safety) (hm_qxedgbhr := nil)
        (ev_asbdmulf := typed) (hm_iqzrxzhm := push) (hm_swlyrxuf := empty)
        (ev_qmjzqkug := avoids) (heq_ywmaplpq := hment0)
        (ev_ysquujws := ctors) (sg_vbxpmimf := branch)
        (op_htzqleeg := increment) (ev_faltyxdt := later) (hc_gtnunfxa := children) .. =>
      obtain ⟨_, _, same, addr, tail⟩ := Lib.rep_cons_of_load represented cons
      injection same with he ht
      subst he ht
      have extToAvoid : Heap.Extends h _ :=
        load.heap_extends.trans <| owner.heap_extends.trans <| former.heap_extends.trans <|
        scopeCheck.heap_extends.trans <| safety.heap_extends.trans <| (heap_extends_snoc_so nil).trans <|
        typed.heap_extends.trans <| (heap_extends_snoc_so empty).trans (heap_extends_snoc_so push)
      have ext := extToAvoid.trans avoids.heap_extends
      intro i v atI
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at atI
        subst v
        have sub : ∀ cl ∈ loads, cl ∈ calls :=
          fun cl hm => inside cl (by rw [children]; simp [hm])
        obtain ⟨_, _, _, _, hash, eq, decode, _, _, hashed, raw⟩ :=
          Ingress.get_ci_spec (RomBound.bounded_mono bound sub) addr load
        rw [Nat.add_zero]
        rw [levels, params, safe, slot] at held
        rw [good] at former
        rw [hment0] at avoids
        refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _,
          ext₀, addr, load, sub, hash, eq, decode, Ingress.HashedPairs.sub sub hashed, raw,
          held, add, owner.heap_extends, former, scopeCheck,
          inside _ (by rw [children]; simp), safety.heap_extends, nil,
          fun cl hm => inside cl (by rw [children]; simp [hm]), typed,
          (heap_extends_snoc_so empty).trans (heap_extends_snoc_so push), ?_,
          fun cl hm => inside cl (by rw [children]; simp [hm]), avoids⟩
        have hnilB : RepList addrListEnum (Bytes.RepAddressRef addrTy) _ [] _ :=
          .nil ((heap_extends_snoc_so push).getElem?_eq (by rw [empty]; exact List.getElem?_concat_length))
        exact .cons (by rw [push]; exact List.getElem?_concat_length)
          (Bytes.repAddressRef_heapMono₂ addrTy extToAvoid base) hnilB
      | succ i =>
        have extra : Heap.Extends pre post := by
          match branch with
          | .n0 (ev_ygsjtnpe := eligible) (he_qllqglyh := eq) .. =>
            rw [eq]
            exact eligible.heap_extends
          | .other (ev_ygsjtnpe := eligible) (ev_pqtrfmfj := ctor) (hm_tddqkgta := nil')
              (ev_mvvqyiar := peel) (hm_egumkyxv := store) (ev_liybnola := lvls)
              (ev_iltcicfd := app) (ev_araovobk := lift) (hm_mpxjauon := cons')
              (ev_usrarglk := fields) .. =>
            exact eligible.heap_extends.trans <| ctor.heap_extends.trans <|
              (heap_extends_snoc_so nil').trans <| peel.heap_extends.trans <| lvls.heap_extends.trans <|
              (heap_extends_snoc_so store).trans <| app.heap_extends.trans <| lift.heap_extends.trans <|
              (heap_extends_snoc_so cons').trans fields.heap_extends
        have next := ext.trans (ctors.heap_extends.trans extra)
        simp only [evalBinOp, Except.ok.injEq] at increment
        rw [← increment, ← Nat.cast_one (R := F), ← Nat.cast_add] at later
        rw [show k + (i + 1) = k + 1 + i by omega]
        exact ih (k + 1) (ext₀.trans next) (Bytes.repAddressRef_heapMono₂ addrTy next base)
          (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) next tail)
          (fun cl hm => inside cl (by rw [children]; simp [hm])) later i v (by simpa using atI)

/-- Extract `FormerCore` for a single declared member under `Core.Ctx.stored ⟨E₀, env, t, lim⟩`
(without `[TableKeyed]`), rekeying the former via `expr_mentions_block = 0` and `UsedRefsStored`. -/
theorem formerCore_of_originalTypedAvoidVisit_stored
    {E₀ : Ixon.Env} {env : Env .anon} {t : RoleTable} {lim : Option Nat}
    {calls : List (Call F)} {h₀ : Heap F} {b a : ByteAddr}
    {rc np nl : SV} {bytes : ByteArray} {src : Ixon.Constant}
    {ms : Array Ixon.MutConst} {i nP : Nat} {ind : Ixon.Inductive}
    {blob : _root_.Address → Option ByteArray} {m : Declared.Member}
    (ht : t.check = .ok ())
    (hdec : Ingress.EnvDecoded E₀)
    (hrecB : recordOf E₀ (ixAddr b) = some src)
    (hprojB : ∀ j ind', ms[j]? = some (.indc ind') →
      recordOf E₀ (Core.iprjAddr (ixAddr b) j) = some (memberProjection (ixAddr b) j (.indc ind')))
    (hindcs : ∀ m' ∈ ms.toList, ∃ ind', m' = .indc ind')
    (hused : Decl.UsedRefsStored t env src)
    (hstore : Ix.Kernel.Open.StoreInv env)
    (hef : Core.CoreEnvFacts ⟨E₀, env, t, lim⟩)
    (hlf : Core.ScopedLoadFacts (Core.Ctx.stored ⟨E₀, env, t, lim⟩))
    (hgood : Core.CoreGood (Core.Ctx.stored ⟨E₀, env, t, lim⟩) calls)
    (hrc : Core.RCRep t lim h₀ rc)
    (hbd : Bounded calls)
    (unique : ¬ HashConflict calls)
    (cover : BlobCoverage calls blob)
    (hash : Hashed calls bytes)
    (owner : _root_.Address.blake3Pure bytes = ixAddr b)
    (decoded : Ixon.deConstantExact bytes = .ok src)
    (shape : src.info = .muts ms)
    (small : ms.size < 2 ^ 39)
    (atI : ms[i]? = some (.indc ind))
    (expected : Hashed calls (Ixon.serConstant (memberProjConst b i)))
    (address : ixAddr a = _root_.Address.blake3Pure (Ixon.serConstant (memberProjConst b i)))
    (hnp : nP = ind.params.toNat)
    (hm_key : m.key = Core.keyOf t (memberAddr (ixAddr b) i (.indc ind)))
    (hm_raw : m.raw = Ix.Kernel.Reader.indRecordOf ind)
    (hm_type : (exprReader t blob src id (blockSelf t (ixAddr b) ms)).read ind.typ = .ok m.type)
    (hfresh : env.find? m.key = none)
    (hres : reservedBasisNames.contains m.key = false)
    (visit : OriginalTypedAvoidVisit calls h₀ b rc np nl i a) :
    ∃ tyA s, FormerCore env nP m.shape tyA s ∧ Annotates tyA m.type ∧
      canonBinderAnn src ind.lvls.toNat
        ((Ingress.mutsRootOffset ms.toList i : Nat) : F) ind.typ m.type = some tyA ∧
      ∀ {blobs₂ : List (_root_.Address × ByteArray)} {h₂ : Heap F} {p₂ : SV} {a' : Bytes.Address},
        Ingress.RawConvExpr src.refs.toList (Ingress.blockRecurAddrs (ixAddr b) ms.toList)
          src.univs.toList src.sharing.toList blobs₂ h₂ 4294967295 ind.typ p₂ →
        Core.AddrIn h₂ p₂ a' →
        Ingress.RefUsed src.refs.toList src.sharing.toList ind.typ (ixAddr a') := by
  let cSt : ScopedCtx := Core.Ctx.stored ⟨E₀, env, t, lim⟩
  obtain ⟨ptr, h, mHeap, x, data, recAddr, blobs, sub, ty, ni, nc, ownerPtr, n,
    teleStart, teleEnd, teleCalls, wsOut, wsEnd, wsCalls, nilBase, sortStart, sortEnd,
    sortOut, sortCalls, avoidStart, avoidEnd, bas, avoidCalls,
    ext₀, haddrA, hgetCi, inside, hashed, loc, parse, blobsHashed, raw, loaded,
    add, extTele, tele, validate, wsInCalls, extNil, hsortNil, sortSub, evSort,
    extAvoid, hbas, avoidSub, evAvoid⟩ := visit
  have same := same_bytes_so unique (Core.hashed_mono inside hashed) expected (loc.trans address)
  subst data
  have recEq := Except.ok.inj (parse.symm.trans
    (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf_so b i)))
  subst recAddr
  simp only [Ingress.GetCIRawResult, memberProjConst] at raw
  obtain ⟨-, payload, c', ms', ind', v, inCall, key, decode, _, info, mem, actual, representation⟩ := raw
  have sameBlock := same_bytes_so unique (Core.hashed_mono inside inCall) hash (key.trans owner.symm)
  subst payload
  have ec := Except.ok.inj (decode.symm.trans decoded)
  subst c'
  have em := Ixon.ConstantInfo.muts.inj (info.symm.trans shape)
  subst ms'
  have lt := (Array.getElem?_eq_some_iff.mp atI).1
  have ix : i.toUInt64.toNat = i := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [ix, Array.getElem?_toList, atI] at mem
  have er := Ixon.MutConst.indc.inj (Option.some.inj mem)
  subst ind'
  have ev := Except.ok.inj (actual.symm.trans loaded)
  subst v
  rw [ix] at representation
  obtain ⟨hl, hp, hi, hc, _, tyPtr, _, _, _, _, shapeV, rawExpr⟩ := representation
  have fields := (Aiur.Value.construct.inj shapeV).2.2
  simp only [List.cons.injEq] at fields
  obtain ⟨lv, sameType, params, sameNi, sameNc, _, _⟩ := fields
  subst tyPtr ni nc lv params
  have covered : ∀ y bs, (y, bs) ∈ blobs → blob y = some bs := by
    intro y bs hmem
    obtain ⟨hhash, haddr⟩ := blobsHashed (y, bs) hmem
    have eq := cover bs hhash
    rwa [haddr] at eq
  obtain ⟨_, hbound, hdefRaw⟩ := Assembly.validate_expr_well_scoped_spec hbd hl rawExpr
    (extTele.trans tele.heap_extends) hm_type validate wsInCalls
  have typed : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t blob) src
      (Ix.Kernel.Reader.recParam (List.range ind.lvls.toNat)) (blockSelf t (ixAddr b) ms)).read ind.typ =
      .ok m.type := by
    rw [Assembly.recParam_range]
    exact hm_type
  obtain ⟨hecx, htbl⟩ := Ingress.memberReader_mk'_eq (readCtx t blob) src
    (Ix.Kernel.Reader.recParam (List.range ind.lvls.toNat)) (blockSelf t (ixAddr b) ms)
  unfold Ix.Kernel.Reader.MemberReader.read at typed
  rw [hecx, htbl, ← List.take_length (l := src.sharing.toList)] at typed
  obtain ⟨R', tyA, hann, hrawRep, hannTrace, hrawTrace⟩ :=
    rawExpr.toRawTmExactTrace (κ := Core.keyOf t) (ps := List.range ind.lvls.toNat)
      (by simp) (by simpa using hl) rfl (by simp)
      (LoadedReads.readCtx_keyAt_inv ht blob) (LoadedReads.blockSelf_key t (ixAddr b) ms) covered
      (Nat.le_refl _) (Nat.min_le_right _ _) typed hbound hdefRaw
  obtain ⟨treeT, planT, builtT, plannedT, levelsT⟩ :=
    get_ci_iprj_origin_of_get_ci_so hbd unique inside haddrA hgetCi expected address hash owner
      decoded shape small atI loaded
  obtain ⟨_, tyPtrT, _, shapeT, htyLevels⟩ := levelsT
  injection shapeT with _ _ hargsT
  injection hargsT with _ hrestT
  injection hrestT with htpT _
  subst htpT
  have hcanon : canonBinderAnn src ind.lvls.toNat
      ((Ingress.mutsRootOffset ms.toList i : Nat) : F) ind.typ m.type = some tyA :=
    canonBinderAnn_eq builtT plannedT (by simpa only [List.append_nil] using hannTrace planT htyLevels [])
  have hraw0 : Decl.RawTmExact (Core.keyOf t) 0 ghost0 mHeap 0 R' tyA ty := by
    have h0 := hrawRep 0 ghost0
    rw [posOf_range_eq, posOf_range_eq] at h0
    exact h0
  have extToNil : Heap.Extends mHeap nilBase :=
    extTele.trans (tele.heap_extends.trans (validate.heap_extends.trans extNil))
  have extToSort : Heap.Extends mHeap sortStart :=
    extToNil.trans (heap_extends_snoc_so hsortNil)
  have extToAvoid : Heap.Extends mHeap avoidStart :=
    extToSort.trans (evSort.heap_extends.trans extAvoid)
  have hsmallU64 : ms.size < UInt64.size := Nat.lt_trans small (by decide)
  have hrefUsedAll : ∀ {blobs₂ : List (_root_.Address × ByteArray)} {h₂ : Heap F} {p₂ : SV} {a' : Bytes.Address},
      Ingress.RawConvExpr src.refs.toList (Ingress.blockRecurAddrs (ixAddr b) ms.toList)
        src.univs.toList src.sharing.toList blobs₂ h₂ 4294967295 ind.typ p₂ →
      Core.AddrIn h₂ p₂ a' →
      Ingress.RefUsed src.refs.toList src.sharing.toList ind.typ (ixAddr a') :=
    fun raw₂ hin => rawConvExpr_refUsed_of_mentions_block_zero (c := ⟨E₀, env, t, lim⟩) hdec hrecB
      shape hsmallU64 hindcs hprojB rfl rawExpr extToAvoid hbas evAvoid
      (hgood.sub avoidSub).raw raw₂ hin
  have hindSub := exprRefIdxs_ind_subset shape atI
  have hrep0 : Decl.TmExact cSt.κ 0 ghost0 mHeap 0 tyA ty :=
    tmExact_rekey_stored_of_refUsed (E₀ := E₀) (lim := lim) (EnvExt.refl env)
      hused hindSub (fun a' hin => hrefUsedAll rawExpr hin) hraw0.toTmExact
  rw [Decl.evalBinOp_add_nat _ _ add] at tele
  obtain ⟨u, hendR⟩ := endOfFormer (ind.params.toNat + ind.indices.toNat) (by omega)
    (hraw0.mono extTele) tele
  obtain ⟨plan, hplan⟩ := binderPlan hraw0
  have herase : R'.eraseMeta = m.type.eraseMeta :=
    Ingress.applyRawBinderTrace_eraseMeta m.type (hrawTrace plan hplan [])
  have hendRaw : EndsAt (ind.params.toNat + ind.indices.toNat) m.type u :=
    EndsAt.restore (herase ▸ hendR.erase)
  have hteleRaw : ∃ bs, m.type.stripPis (nP + m.shape.nIdx) = some (bs, .sort u) := by
    have hidx : m.shape.nIdx = ind.indices.toNat := by
      simp [Declared.Member.shape, hm_raw, Ix.Kernel.Reader.indRecordOf]
    rw [hnp, hidx]
    exact Declared.endsAt_stripPis hendRaw
  have hdefAnn : tyA.allLevelParamsDefined (List.range ind.lvls.toNat) = true :=
    Decl.validate_expr_well_scoped_spec (nl := ind.lvls.toNat) (by omega)
      (hrep0.mono (extTele.trans tele.heap_extends)) validate
  have extH0ToSort : Heap.Extends h₀ sortStart :=
    ext₀.trans (hgetCi.heap_extends.trans extToSort)
  have htyNil : Core.TypesRep cSt.κ ghost0 sortStart 0 (.ptr (.enum Core.kexprListEnum) nilBase.length) := by
    rw [hsortNil]
    exact Decl.typesRep_alloc_nil cSt.κ ghost0 nilBase
  obtain ⟨stype, u₀, ℓ, hinf, _, _, _⟩ :=
    Decl.scoped_core_ensure_sort (c := cSt) (hrc.mono extH0ToSort) htyNil (Decl.ghostScoped_zero ghost0)
      hef hlf (hgood.sub sortSub) evSort (hrep0.mono extToSort).toTm
  have hfvRaw : m.type.hasFvar = false := exprReader_hasFvar_false hm_type
  have hfvAnn : tyA.hasFvar = false := Decl.annotates_hasFvar_false hann hfvRaw
  have hcrAnn : tyA.constsResolve env = true := Decl.infer_constsResolve hinf hstore hfvAnn
  have hannot : rulesJ.annot env 0 m.type tyA :=
    Decl.annot_of_annotates hann hfvRaw hbound 0
  refine ⟨tyA, u, ?_, hann, hcanon, hrefUsedAll⟩
  have hcv_name : m.shape.cvT.name = m.key := rfl
  have hcv_lps : m.shape.cvT.levelParams = List.range ind.lvls.toNat := by
    simp [Declared.Member.shape, Declared.Member.cv, hm_raw, Ix.Kernel.Reader.indRecordOf]
  exact {
    fresh := hfresh
    notReserved := hres
    notProjFn := by rw [hcv_name, hm_key]; exact Decl.nat_keyOf_isProjFnShape_false t _
    lpsNodup := by rw [hcv_lps]; exact levelParam_nodup_range ind.lvls.toNat
    bounded := hbound
    noFvar := hfvRaw
    lpsRaw := by rw [hcv_lps]; exact hdefRaw
    lpsAnn := by rw [hcv_lps]; exact hdefAnn
    constsResolve := hcrAnn
    ann := hannot
    tele := hteleRaw
    typed := ⟨stype, hinf⟩
  }

/-- Extract `FormerCore` for every declared member from `KernelModeled::check_originals`
under `Core.Ctx.stored ⟨E₀, env, t, lim⟩` (no `[TableKeyed]`). -/
theorem formerCores_of_check_originals_stored
    {E₀ : Ixon.Env} {env : Env .anon} {t : RoleTable} {lim : Option Nat}
    {calls cs : List (Call F)} {h₀ h' : Heap F} {b : ByteAddr}
    {rc block originals np nl output : SV}
    {bytes : ByteArray} {src : Ixon.Constant} {ms : Array Ixon.MutConst}
    {inds : List Ixon.Inductive} {xs : List ByteAddr}
    {data : List Declared.Member}
    {blob : _root_.Address → Option ByteArray} {nP : Nat}
    (ht : t.check = .ok ())
    (hdec : Ingress.EnvDecoded E₀)
    (hrecB : recordOf E₀ (ixAddr b) = some src)
    (hprojB : ∀ j ind', ms[j]? = some (.indc ind') →
      recordOf E₀ (Core.iprjAddr (ixAddr b) j) = some (memberProjection (ixAddr b) j (.indc ind')))
    (hused : Decl.UsedRefsStored t env src)
    (hstore : Ix.Kernel.Open.StoreInv env)
    (hef : Core.CoreEnvFacts ⟨E₀, env, t, lim⟩)
    (hlf : Core.ScopedLoadFacts (Core.Ctx.stored ⟨E₀, env, t, lim⟩))
    (hgood : Core.CoreGood (Core.Ctx.stored ⟨E₀, env, t, lim⟩) calls)
    (hrc : Core.RCRep t lim h₀ rc)
    (hbd : Bounded calls)
    (unique : ¬ HashConflict calls)
    (cover : BlobCoverage calls blob)
    (hash : Hashed calls bytes)
    (owner : _root_.Address.blake3Pure bytes = ixAddr b)
    (decoded : Ixon.deConstantExact bytes = .ok src)
    (shape : src.info = .muts ms)
    (small : ms.size < 2 ^ 39)
    (order : ms.toList = inds.map .indc)
    (projected : ∀ i m, ms[i]? = some m → Hashed calls (Ixon.serConstant
      ⟨Core.Specs.Callees.memberProjInfo (ixAddr b) i m, #[], #[], #[], #[]⟩))
    (base : AddressRef h₀ b block)
    (repXs : RepList addrListEnum AddressRef h₀ xs originals)
    (xsLen : xs.length = ms.size)
    (xsNames : xs.map ixAddr = (ms.toList.mapIdx fun i m =>
      Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b) i m)))
    (inside : ∀ cl ∈ cs, cl ∈ calls)
    (ev : ObsFn Obs.W "KernelModeled::check_originals"
      [rc, block, originals, np, nl, .field 0] h₀ output h' cs)
    (hdecl : ∀ j (hj : j < data.length),
      ∃ ind, inds[j]? = some ind ∧
        nP = ind.params.toNat ∧
        data[j].key = Core.keyOf t (memberAddr (ixAddr b) j (.indc ind)) ∧
        data[j].raw = Ix.Kernel.Reader.indRecordOf ind ∧
        (exprReader t blob src id (blockSelf t (ixAddr b) ms)).read ind.typ = .ok data[j].type)
    (hfresh : ∀ m ∈ data, env.find? m.key = none)
    (hres : ∀ m ∈ data, reservedBasisNames.contains m.key = false) :
    ∃ anns : List (Expr .anon × Level),
      List.Forall₂ (fun m a => FormerCore env nP m.shape a.1 a.2 ∧ Annotates a.1 m.type) data anns ∧
      (∀ j (hjD : j < data.length) (hjA : j < anns.length) {ind : Ixon.Inductive},
        inds[j]? = some ind →
        canonBinderAnn src ind.lvls.toNat
          ((Ingress.mutsRootOffset ms.toList j : Nat) : F) ind.typ (data[j]'hjD).type =
          some (anns[j]'hjA).1) ∧
      ∀ j (hjD : j < data.length) {ind : Ixon.Inductive},
        inds[j]? = some ind →
        ∀ {blobs₂ : List (_root_.Address × ByteArray)} {h₂ : Heap F} {p₂ : SV} {a' : Bytes.Address},
          Ingress.RawConvExpr src.refs.toList (Ingress.blockRecurAddrs (ixAddr b) ms.toList)
            src.univs.toList src.sharing.toList blobs₂ h₂ 4294967295 ind.typ p₂ →
          Core.AddrIn h₂ p₂ a' →
          Ingress.RefUsed src.refs.toList src.sharing.toList ind.typ (ixAddr a') := by
  classical
  have hindcs : ∀ m' ∈ ms.toList, ∃ ind', m' = .indc ind' := by
    intro m' hm'; rw [order] at hm'
    obtain ⟨ind', _, rfl⟩ := List.mem_map.mp hm'; exact ⟨ind', rfl⟩
  have hvisits := originalTypedAvoidVisits hbd xs 0 (Heap.Extends.refl h₀) base repXs inside ev
  have hper : ∀ j (hj : j < data.length),
      ∃ p : Expr .anon × Level,
        FormerCore env nP (data[j]'hj).shape p.1 p.2 ∧
        Annotates p.1 (data[j]'hj).type ∧
        (∀ ind, inds[j]? = some ind →
          canonBinderAnn src ind.lvls.toNat
            ((Ingress.mutsRootOffset ms.toList j : Nat) : F) ind.typ (data[j]'hj).type = some p.1) ∧
        (∀ ind, inds[j]? = some ind →
          ∀ {blobs₂ : List (_root_.Address × ByteArray)} {h₂ : Heap F} {p₂ : SV} {a' : Bytes.Address},
            Ingress.RawConvExpr src.refs.toList (Ingress.blockRecurAddrs (ixAddr b) ms.toList)
              src.univs.toList src.sharing.toList blobs₂ h₂ 4294967295 ind.typ p₂ →
            Core.AddrIn h₂ p₂ a' →
            Ingress.RefUsed src.refs.toList src.sharing.toList ind.typ (ixAddr a')) := by
    intro j hj
    obtain ⟨ind, hind, hnp, hkey, hraw, htype⟩ := hdecl j hj
    have hms : ms[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, order, List.getElem?_map, hind]; rfl
    have hjLtMs : j < ms.size := (Array.getElem?_eq_some_iff.mp hms).1
    have hjLtXs : j < xs.length := xsLen ▸ hjLtMs
    have hxsJ : xs[j]? = some (xs[j]'hjLtXs) := List.getElem?_eq_getElem hjLtXs
    have hvisit := hvisits j (xs[j]'hjLtXs) hxsJ
    rw [Nat.zero_add] at hvisit
    have haddrJ : ixAddr (xs[j]'hjLtXs) =
        _root_.Address.blake3Pure (Ixon.serConstant (memberProjConst b j)) := by
      have h0 := congrArg (fun l => l[j]?) xsNames
      rw [List.getElem?_map, hxsJ, List.getElem?_mapIdx, Array.getElem?_toList, hms] at h0
      simpa [memberProjConst, Core.Specs.Callees.memberProjInfo, Core.projAddr] using
        Option.some.inj h0
    have hexpJ : Hashed calls (Ixon.serConstant (memberProjConst b j)) := by
      simpa [memberProjConst, Core.Specs.Callees.memberProjInfo] using projected j (.indc ind) hms
    obtain ⟨tyA, s, hcore, hann, hcan, hrefAll⟩ :=
      formerCore_of_originalTypedAvoidVisit_stored ht hdec hrecB hprojB hindcs hused hstore hef hlf
        hgood hrc hbd unique cover hash owner decoded shape small hms hexpJ haddrJ hnp hkey hraw
        htype (hfresh _ (List.getElem_mem hj)) (hres _ (List.getElem_mem hj)) hvisit
    refine ⟨(tyA, s), hcore, hann, fun ind' hind' => ?_, fun ind' hind' => ?_⟩
    · have hEq := Option.some.inj (hind'.symm.trans hind); subst hEq; exact hcan
    · have hEq := Option.some.inj (hind'.symm.trans hind); subst hEq; exact fun {_ _ _ _} => hrefAll
  let anns : List (Expr .anon × Level) :=
    (List.finRange data.length).map fun j => Classical.choose (hper j.1 j.2)
  have hlenA : anns.length = data.length := by simp [anns]
  refine ⟨anns, ?_, ?_, ?_⟩
  · refine forall₂_of_getElem_so hlenA.symm fun j hjD hjA => ?_
    have hget : anns[j]'hjA = Classical.choose (hper j hjD) := by simp [anns]
    rw [hget]
    exact ⟨(Classical.choose_spec (hper j hjD)).1, (Classical.choose_spec (hper j hjD)).2.1⟩
  · intro j hjD hjA ind hind
    have hget : anns[j]'hjA = Classical.choose (hper j hjD) := by simp [anns]
    rw [hget]
    exact (Classical.choose_spec (hper j hjD)).2.2.1 ind hind
  · intro j hjD ind hind
    exact (Classical.choose_spec (hper j hjD)).2.2.2 ind hind

/-- Extract semantic level equivalence `LvEq s ℓ0` and (when `nP > 0 ∧ i > 0`)
`StructDomsShared env tyA0' tyAi' nP` from a single `PeerVisit` under `Core.Ctx.stored`
(no `[TableKeyed]`), rekeying `tyAi'` and `tyA0'` via their `constsResolve env = true`
properties from Stage 1 `check_originals`. -/
theorem peer_agree_of_peerVisit_stored
    {E₀ : Ixon.Env} {env : Env .anon} {t : RoleTable} {lim : Option Nat}
    {calls : List (Call F)} {h₀ : Heap F} {b a : ByteAddr}
    {rc nl0 lvl0 : SV} {ℓ0 : KLevel}
    {bytes : ByteArray} {src : Ixon.Constant} {ms : Array Ixon.MutConst}
    {i nP : Nat} {ind0 ind : Ixon.Inductive}
    {blob : _root_.Address → Option ByteArray} {tyRaw0 tyRaw : Expr .anon}
    {bs : List (Expr .anon × BinderMeta)} {s : Level}
    (ht : t.check = .ok ())
    (hef : Core.CoreEnvFacts ⟨E₀, env, t, lim⟩)
    (hlf : Core.ScopedLoadFacts (Core.Ctx.stored ⟨E₀, env, t, lim⟩))
    (hgood : Core.CoreGood (Core.Ctx.stored ⟨E₀, env, t, lim⟩) calls)
    (hrc : Core.RCRep t lim h₀ rc)
    (hlvl0 : RepKLevel h₀ ℓ0 lvl0)
    (hbd : Bounded calls)
    (unique : ¬ HashConflict calls)
    (cover : BlobCoverage calls blob)
    (hash : Hashed calls bytes)
    (owner : _root_.Address.blake3Pure bytes = ixAddr b)
    (decoded : Ixon.deConstantExact bytes = .ok src)
    (shape : src.info = .muts ms)
    (small : ms.size < 2 ^ 39)
    (at0 : ms[0]? = some (.indc ind0))
    (atI : ms[i]? = some (.indc ind))
    (expected : Hashed calls (Ixon.serConstant (memberProjConst b i)))
    (address : ixAddr a = _root_.Address.blake3Pure (Ixon.serConstant (memberProjConst b i)))
    (hnp : nP = ind.params.toNat)
    (hused : Decl.UsedRefsStored t env src)
    (hread0 : (exprReader t blob src id (blockSelf t (ixAddr b) ms)).read ind0.typ = .ok tyRaw0)
    (hbound0 : tyRaw0.looseBVarsBounded 0 = true)
    (hdef0 : tyRaw0.allLevelParamsDefined (List.range ind0.lvls.toNat) = true)
    (href0 : ∀ {blobs₂ : List (_root_.Address × ByteArray)} {h₂ : Heap F} {p₂ : SV} {a' : Bytes.Address},
      Ingress.RawConvExpr src.refs.toList (Ingress.blockRecurAddrs (ixAddr b) ms.toList)
        src.univs.toList src.sharing.toList blobs₂ h₂ 4294967295 ind0.typ p₂ →
      Core.AddrIn h₂ p₂ a' →
      Ingress.RefUsed src.refs.toList src.sharing.toList ind0.typ (ixAddr a'))
    (hread : (exprReader t blob src id (blockSelf t (ixAddr b) ms)).read ind.typ = .ok tyRaw)
    (hbound : tyRaw.looseBVarsBounded 0 = true)
    (hdef : tyRaw.allLevelParamsDefined (List.range ind.lvls.toNat) = true)
    (hrefI : ∀ {blobs₂ : List (_root_.Address × ByteArray)} {h₂ : Heap F} {p₂ : SV} {a' : Bytes.Address},
      Ingress.RawConvExpr src.refs.toList (Ingress.blockRecurAddrs (ixAddr b) ms.toList)
        src.univs.toList src.sharing.toList blobs₂ h₂ 4294967295 ind.typ p₂ →
      Core.AddrIn h₂ p₂ a' →
      Ingress.RefUsed src.refs.toList src.sharing.toList ind.typ (ixAddr a'))
    (hstrip : tyRaw.stripPis (nP + ind.indices.toNat) = some (bs, .sort s))
    (visit : PeerVisit calls h₀ rc nl0 lvl0 a) :
    Core.LvEq s ℓ0 ∧
      (0 < nP → 0 < i →
        ∃ tyA0' tyAi',
          Annotates tyA0' tyRaw0 ∧
          Annotates tyAi' tyRaw ∧
          canonBinderAnn src ind0.lvls.toNat
            ((Ingress.mutsRootOffset ms.toList 0 : Nat) : F) ind0.typ tyRaw0 = some tyA0' ∧
          canonBinderAnn src ind.lvls.toNat
            ((Ingress.mutsRootOffset ms.toList i : Nat) : F) ind.typ tyRaw = some tyAi' ∧
          Decl.StructDomsShared env tyA0' tyAi' nP) := by
  let cSt : ScopedCtx := Core.Ctx.stored ⟨E₀, env, t, lim⟩
  obtain ⟨ptr, h, mHeap, x, data, recAddr, blobs, sub, ty, np, ni, nctors, isUnsafe,
    mblk, iidx, paEnd, n, sortStart, sortEnd, lvl, sortCalls, eqCalls, eqEnd,
    ext₀, haddrA, hgetCi, inside, hashed, loc, parse, blobsHashed, raw, loaded,
    extPa, hpaCond, opAdd, hsortNil, sortSub, evSort, eqSub, evEq⟩ := visit
  have same := same_bytes_so unique (Core.hashed_mono inside hashed) expected (loc.trans address)
  subst data
  have recEq := Except.ok.inj (parse.symm.trans
    (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf_so b i)))
  subst recAddr
  simp only [Ingress.GetCIRawResult, memberProjConst] at raw
  obtain ⟨-, payload, c', ms', ind', v, inCall, key, decode, _, info, mem, actual, representation⟩ := raw
  have sameBlock := same_bytes_so unique (Core.hashed_mono inside inCall) hash (key.trans owner.symm)
  subst payload
  have ec := Except.ok.inj (decode.symm.trans decoded)
  subst c'
  have em := Ixon.ConstantInfo.muts.inj (info.symm.trans shape)
  subst ms'
  have lt := (Array.getElem?_eq_some_iff.mp atI).1
  have ix : i.toUInt64.toNat = i := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [ix, Array.getElem?_toList, atI] at mem
  have er := Ixon.MutConst.indc.inj (Option.some.inj mem)
  subst ind'
  have ev := Except.ok.inj (actual.symm.trans loaded)
  subst v
  rw [ix] at representation
  obtain ⟨hl, hp, hi, hc, _, tyPtr, blkPtr, bBlk, hbBlk_eq, hbBlk_ref, shapeV, rawExpr⟩ := representation
  have fields := (Aiur.Value.construct.inj shapeV).2.2
  simp only [List.cons.injEq] at fields
  obtain ⟨_, sameType, params, sameNi, _, _, sameBlk, sameIdx⟩ := fields
  obtain ⟨sameIdx, _⟩ := sameIdx
  subst tyPtr np ni mblk iidx
  have covered : ∀ y bs, (y, bs) ∈ blobs → blob y = some bs := by
    intro y bs hmem
    obtain ⟨hhash, haddr⟩ := blobsHashed (y, bs) hmem
    have eq := cover bs hhash
    rwa [haddr] at eq
  have typed : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t blob) src
      (Ix.Kernel.Reader.recParam (List.range ind.lvls.toNat)) (blockSelf t (ixAddr b) ms)).read ind.typ =
      .ok tyRaw := by
    rw [Assembly.recParam_range]
    exact hread
  obtain ⟨hecx, htbl⟩ := Ingress.memberReader_mk'_eq (readCtx t blob) src
    (Ix.Kernel.Reader.recParam (List.range ind.lvls.toNat)) (blockSelf t (ixAddr b) ms)
  unfold Ix.Kernel.Reader.MemberReader.read at typed
  rw [hecx, htbl, ← List.take_length (l := src.sharing.toList)] at typed
  obtain ⟨tyAi', hannI, hrepI, hannTraceI⟩ :=
    rawExpr.toTmExactTrace (κ := Core.keyOf t) (ps := List.range ind.lvls.toNat)
      (by simp) (by simpa using hl) rfl (by simp)
      (LoadedReads.readCtx_keyAt_inv ht blob) (LoadedReads.blockSelf_key t (ixAddr b) ms) covered
      (Nat.le_refl _) (Nat.min_le_right _ _) typed hbound hdef
  obtain ⟨treeTI, planTI, builtTI, plannedTI, levelsTI⟩ :=
    get_ci_iprj_origin_of_get_ci_so hbd unique inside haddrA hgetCi expected address hash owner
      decoded shape small atI loaded
  obtain ⟨_, tyPtrTI, _, shapeTI, htyLevelsI⟩ := levelsTI
  injection shapeTI with _ _ hargsTI
  injection hargsTI with _ hrestTI
  injection hrestTI with htpTI _
  subst htpTI
  have hcanonI : canonBinderAnn src ind.lvls.toNat
      ((Ingress.mutsRootOffset ms.toList i : Nat) : F) ind.typ tyRaw = some tyAi' :=
    canonBinderAnn_eq builtTI plannedTI (by simpa only [List.append_nil] using hannTraceI planTI htyLevelsI [])
  have hrepI0_raw : Decl.TmExact (Core.keyOf t) 0 ghost0 mHeap 0 tyAi' ty := by
    have h0 := hrepI 0 ghost0
    rwa [posOf_range_eq] at h0
  have hrepI0 : Decl.TmExact cSt.κ 0 ghost0 mHeap 0 tyAi' ty :=
    tmExact_rekey_stored_of_refUsed (E₀ := E₀) (lim := lim) (EnvExt.refl env)
      hused (exprRefIdxs_ind_subset shape atI) (fun a' hin => hrefI rawExpr hin) hrepI0_raw
  have extToSort : Heap.Extends mHeap sortStart :=
    extPa.trans (heap_extends_snoc_so hsortNil)
  have extH0ToSort : Heap.Extends h₀ sortStart :=
    ext₀.trans (hgetCi.heap_extends.trans extToSort)
  have htyNil : Core.TypesRep cSt.κ ghost0 sortStart 0 (.ptr (.enum Core.kexprListEnum) paEnd.length) := by
    rw [hsortNil]
    exact Decl.typesRep_alloc_nil cSt.κ ghost0 paEnd
  rw [Decl.evalBinOp_add_nat _ _ opAdd] at evSort
  obtain ⟨ℓi, hℓi, hlvI⟩ :=
    get_result_sort_level_scoped_bounded_spec_unkeyed (c := cSt) (ind.params.toNat + ind.indices.toNat)
      (by omega) (hrc.mono extH0ToSort) htyNil (Decl.ghostScoped_zero ghost0)
      hef hlf.toScopedLoadBase (hgood.sub sortSub) (hrepI0.mono extToSort).toTm evSort
  obtain ⟨bsI, hstripI, _⟩ := Decl.stripPis_sort_of_annotates (ind.params.toNat + ind.indices.toNat)
    hannI (hnp ▸ hstrip)
  have hlv_si : Core.LvEq s ℓi := hlvI bsI s hstripI
  have hℓ0_at : RepKLevel sortEnd ℓ0 lvl0 :=
    IxVM.Refinement.KernelLevels.repKLevel_heapMono₂ (extH0ToSort.trans evSort.heap_extends) hlvl0
  obtain ⟨heqVal, _⟩ := Levels.levelEqual_obs evEq (RomBound.bounded_mono hbd eqSub) hℓi hℓ0_at
  have hlvEqTrue : IxVM.Refinement.KernelLevels.levelEqual ℓi ℓ0 = true := by
    cases hle : IxVM.Refinement.KernelLevels.levelEqual ℓi ℓ0
    · simp [hle] at heqVal
    · rfl
  have hlv_i0 : Core.LvEq ℓi ℓ0 :=
    IxVM.Refinement.KernelLevels.levelEqual_eq_true_sound hlvEqTrue
  have hlv_s0 : Core.LvEq s ℓ0 := fun φ => (hlv_si φ).trans (hlv_i0 φ)
  refine ⟨hlv_s0, fun hnpPos hiPos => ?_⟩
  have hnpNe : (.field (ind.params.toNat : F) : SV) ≠ .field 0 := by
    intro hEq
    have hv := congrArg ZMod.val (Aiur.Value.field.inj hEq)
    rw [ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega), ZMod.val_zero] at hv
    omega
  have hiNe : (.field (i : F) : SV) ≠ .field 0 := by
    intro hEq
    have hv := congrArg ZMod.val (Aiur.Value.field.inj hEq)
    rw [ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega), ZMod.val_zero] at hv
    omega
  obtain ⟨iprjOut, firstTy, iprjEnd, iprjCalls, paCalls, paOut,
    nl1, np1, ni1, nc1, uns1, mblk1, iidx1, evIprj, iprjSub, ldIprj, evPa, paSub⟩ :=
    hpaCond hnpNe hiNe
  obtain ⟨extIprj, _, blkBytes0, cb0, ms0', ind0', blobs0, v0,
    hashed0, addr0, dec0, _, info0, mem0, hashedBlobs0, ld0, rawRep0,
    tree0, plan0, built0, planned0, levels0⟩ :=
    Ingress.get_ci_iprj_origin_spec (RomBound.bounded_mono hbd iprjSub) hbBlk_ref evIprj
  have sameBlk0 := same_bytes_so unique (Core.hashed_mono iprjSub hashed0) hash (addr0.trans (hbBlk_eq.trans owner.symm))
  subst blkBytes0
  have ecb0 := Except.ok.inj (dec0.symm.trans decoded)
  subst cb0
  have ems0 := Ixon.ConstantInfo.muts.inj (info0.symm.trans shape)
  subst ms0'
  rw [ZMod.val_zero, Array.getElem?_toList, at0] at mem0
  have eind0 := Ixon.MutConst.indc.inj (Option.some.inj mem0)
  subst ind0'
  rw [ZMod.val_zero] at planned0
  have ev0 := Except.ok.inj (ld0.symm.trans ldIprj)
  subst v0
  obtain ⟨hl0, _, _, _, _, firstTyPtr, _, _, _, _, shapeV0, rawExpr0⟩ := rawRep0
  have fields0 := (Aiur.Value.construct.inj shapeV0).2.2
  simp only [List.cons.injEq] at fields0
  obtain ⟨_, sameFirstTy, _⟩ := fields0
  subst firstTyPtr
  obtain ⟨_, tyPtr0, _, shape0, htyLevels0⟩ := levels0
  injection shape0 with _ _ hargs0
  injection hargs0 with _ hrest0
  injection hrest0 with htp0 _
  subst htp0
  have covered0 : ∀ y bs, (y, bs) ∈ blobs0 → blob y = some bs := by
    intro y bs hmem
    obtain ⟨hhash, haddr⟩ := Ingress.HashedPairs.sub iprjSub hashedBlobs0 (y, bs) hmem
    have eq := cover bs hhash
    rwa [haddr] at eq
  have typed0 : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t blob) src
      (Ix.Kernel.Reader.recParam (List.range ind0.lvls.toNat)) (blockSelf t (ixAddr b) ms)).read ind0.typ =
      .ok tyRaw0 := by
    rw [Assembly.recParam_range]
    exact hread0
  obtain ⟨hecx0, htbl0⟩ := Ingress.memberReader_mk'_eq (readCtx t blob) src
    (Ix.Kernel.Reader.recParam (List.range ind0.lvls.toNat)) (blockSelf t (ixAddr b) ms)
  unfold Ix.Kernel.Reader.MemberReader.read at typed0
  rw [hecx0, htbl0, ← List.take_length (l := src.sharing.toList)] at typed0
  rw [hbBlk_eq] at rawExpr0
  obtain ⟨tyA0', hann0, hrep0, hannTrace0⟩ :=
    rawExpr0.toTmExactTrace (κ := Core.keyOf t) (ps := List.range ind0.lvls.toNat)
      (by simp) (by simpa using hl0) rfl (by simp)
      (LoadedReads.readCtx_keyAt_inv ht blob) (LoadedReads.blockSelf_key t (ixAddr b) ms) covered0
      (Nat.le_refl _) (Nat.min_le_right _ _) typed0 hbound0 hdef0
  have hcanon0 : canonBinderAnn src ind0.lvls.toNat
      ((Ingress.mutsRootOffset ms.toList 0 : Nat) : F) ind0.typ tyRaw0 = some tyA0' :=
    canonBinderAnn_eq built0 planned0 (by simpa only [List.append_nil] using hannTrace0 plan0 htyLevels0 [])
  have hrep00_raw : Decl.TmExact (Core.keyOf t) 0 ghost0 iprjEnd 0 tyA0' firstTy := by
    have h0 := hrep0 0 ghost0
    rwa [posOf_range_eq] at h0
  have hrep00 : Decl.TmExact cSt.κ 0 ghost0 iprjEnd 0 tyA0' firstTy :=
    tmExact_rekey_stored_of_refUsed (E₀ := E₀) (lim := lim) (EnvExt.refl env)
      hused (exprRefIdxs_ind_subset shape at0) (fun a' hin => href0 rawExpr0 hin) hrep00_raw
  have extH0ToIprj : Heap.Extends h₀ iprjEnd :=
    ext₀.trans (hgetCi.heap_extends.trans extIprj)
  have hshared : Decl.StructDomsShared env tyA0' tyAi' ind.params.toNat :=
    check_param_agreement_scoped_spec_unkeyed (c := cSt) (by omega)
      (hrc.mono extH0ToIprj) hef hlf.toScopedLoadBase
      (Core.ScopedCoreFacts.fires ⟨hef, hlf⟩) (hgood.sub paSub)
      hrep00.toTm (hrepI0.mono extIprj).toTm evPa
  exact ⟨tyA0', tyAi', hann0, hannI, hcanon0, hcanonI, hnp.symm ▸ hshared⟩

/-- Extract pairwise `LvEq s_i s_0` and (when `nP > 0 ∧ i > 0`) `StructDomsShared` for all
members from `KernelModeled::peers_agree` under `Core.Ctx.stored` (no `[TableKeyed]`). -/
theorem peers_agree_spec_stored
    {E₀ : Ixon.Env} {env : Env .anon} {t : RoleTable} {lim : Option Nat}
    {calls cs : List (Call F)} {h₀ h' : Heap F} {b : ByteAddr}
    {rc typeAddrs nl0 lvl0 result : SV} {ℓ0 : KLevel}
    {bytes : ByteArray} {src : Ixon.Constant} {ms : Array Ixon.MutConst}
    {inds : List Ixon.Inductive} {xs : List ByteAddr}
    {data : List Declared.Member}
    {blob : _root_.Address → Option ByteArray} {nP : Nat}
    {m0 : Declared.Member} {ind0 : Ixon.Inductive}
    {bs0 : List (Expr .anon × BinderMeta)} {s0 : Level}
    (ht : t.check = .ok ())
    (hef : Core.CoreEnvFacts ⟨E₀, env, t, lim⟩)
    (hlf : Core.ScopedLoadFacts (Core.Ctx.stored ⟨E₀, env, t, lim⟩))
    (hgood : Core.CoreGood (Core.Ctx.stored ⟨E₀, env, t, lim⟩) calls)
    (hrc : Core.RCRep t lim h₀ rc)
    (hlvl0 : RepKLevel h₀ ℓ0 lvl0)
    (hbd : Bounded calls)
    (unique : ¬ HashConflict calls)
    (cover : BlobCoverage calls blob)
    (hash : Hashed calls bytes)
    (owner : _root_.Address.blake3Pure bytes = ixAddr b)
    (decoded : Ixon.deConstantExact bytes = .ok src)
    (shape : src.info = .muts ms)
    (small : ms.size < 2 ^ 39)
    (order : ms.toList = inds.map .indc)
    (projected : ∀ i m, ms[i]? = some m → Hashed calls (Ixon.serConstant
      ⟨Core.Specs.Callees.memberProjInfo (ixAddr b) i m, #[], #[], #[], #[]⟩))
    (repXs : RepList addrListEnum AddressRef h₀ xs typeAddrs)
    (xsLen : xs.length = ms.size)
    (xsNames : xs.map ixAddr = (ms.toList.mapIdx fun i m =>
      Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b) i m)))
    (inside : ∀ cl ∈ cs, cl ∈ calls)
    (ev : ObsFn Obs.W "KernelModeled::peers_agree" [rc, typeAddrs, nl0, lvl0] h₀ result h' cs)
    (hused : Decl.UsedRefsStored t env src)
    (h0Mem : data[0]? = some m0)
    (h0Ind : inds[0]? = some ind0)
    (h0Strip : m0.type.stripPis (nP + ind0.indices.toNat) = some (bs0, .sort s0))
    (hdecl : ∀ j (hj : j < data.length),
      ∃ ind, inds[j]? = some ind ∧
        nP = ind.params.toNat ∧
        (exprReader t blob src id (blockSelf t (ixAddr b) ms)).read ind.typ = .ok data[j].type ∧
        data[j].type.looseBVarsBounded 0 = true ∧
        data[j].type.allLevelParamsDefined (List.range ind.lvls.toNat) = true ∧
        ∀ {blobs₂ : List (_root_.Address × ByteArray)} {h₂ : Heap F} {p₂ : SV} {a' : Bytes.Address},
          Ingress.RawConvExpr src.refs.toList (Ingress.blockRecurAddrs (ixAddr b) ms.toList)
            src.univs.toList src.sharing.toList blobs₂ h₂ 4294967295 ind.typ p₂ →
          Core.AddrIn h₂ p₂ a' →
          Ingress.RefUsed src.refs.toList src.sharing.toList ind.typ (ixAddr a')) :
    ∀ j (hj : j < data.length) {ind : Ixon.Inductive}
      {bs : List (Expr .anon × BinderMeta)} {s : Level},
      inds[j]? = some ind →
      data[j].type.stripPis (nP + ind.indices.toNat) = some (bs, .sort s) →
      Core.LvEq s s0 ∧
      (0 < nP → 0 < j →
        ∃ tyA0' tyAj',
          Annotates tyA0' m0.type ∧
          Annotates tyAj' data[j].type ∧
          canonBinderAnn src ind0.lvls.toNat
            ((Ingress.mutsRootOffset ms.toList 0 : Nat) : F) ind0.typ m0.type = some tyA0' ∧
          canonBinderAnn src ind.lvls.toNat
            ((Ingress.mutsRootOffset ms.toList j : Nat) : F) ind.typ data[j].type = some tyAj' ∧
          Decl.StructDomsShared env tyA0' tyAj' nP) := by
  have hvisits := peers_agree_visits hbd repXs inside ev
  have hdataPos : 0 < data.length := (List.getElem?_eq_some_iff.mp h0Mem).1
  obtain ⟨ind0', h0Ind', hnp0, hread0, hbound0, hdef0, href0⟩ := hdecl 0 hdataPos
  have h0IndEq : ind0' = ind0 := Option.some.inj (h0Ind'.symm.trans h0Ind)
  subst ind0'
  have hm0Eq : data[0]'hdataPos = m0 := by
    rw [List.getElem?_eq_getElem hdataPos] at h0Mem
    exact Option.some.inj h0Mem
  rw [hm0Eq] at hread0 hbound0 hdef0
  have at0 : ms[0]? = some (.indc ind0) := by
    rw [← Array.getElem?_toList, order, List.getElem?_map, h0Ind]; rfl
  have hpeerAt : ∀ (j : Nat) (hj : j < data.length) (ind : Ixon.Inductive)
      (bs : List (Expr .anon × BinderMeta)) (s : Level),
      inds[j]? = some ind →
      data[j].type.stripPis (nP + ind.indices.toNat) = some (bs, .sort s) →
      Core.LvEq s ℓ0 ∧
      (0 < nP → 0 < j →
        ∃ tyA0' tyAj',
          Annotates tyA0' m0.type ∧
          Annotates tyAj' data[j].type ∧
          canonBinderAnn src ind0.lvls.toNat
            ((Ingress.mutsRootOffset ms.toList 0 : Nat) : F) ind0.typ m0.type = some tyA0' ∧
          canonBinderAnn src ind.lvls.toNat
            ((Ingress.mutsRootOffset ms.toList j : Nat) : F) ind.typ data[j].type = some tyAj' ∧
          Decl.StructDomsShared env tyA0' tyAj' nP) := by
    intro j hj ind bs s hind hstrip
    obtain ⟨ind', hind', hnp, hread, hbound, hdef, hrefI⟩ := hdecl j hj
    have hindEq := Option.some.inj (hind'.symm.trans hind)
    subst ind'
    have hms : ms[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, order, List.getElem?_map, hind]; rfl
    have hjLtMs : j < ms.size := (Array.getElem?_eq_some_iff.mp hms).1
    have hjLtXs : j < xs.length := xsLen ▸ hjLtMs
    have hxsJ : xs[j]? = some (xs[j]'hjLtXs) := List.getElem?_eq_getElem hjLtXs
    have hvisit := hvisits j (xs[j]'hjLtXs) hxsJ
    have haddrJ : ixAddr (xs[j]'hjLtXs) =
        _root_.Address.blake3Pure (Ixon.serConstant (memberProjConst b j)) := by
      have h0 := congrArg (fun l => l[j]?) xsNames
      rw [List.getElem?_map, hxsJ, List.getElem?_mapIdx, Array.getElem?_toList, hms] at h0
      simpa [memberProjConst, Core.Specs.Callees.memberProjInfo, Core.projAddr] using
        Option.some.inj h0
    have hexpJ : Hashed calls (Ixon.serConstant (memberProjConst b j)) := by
      simpa [memberProjConst, Core.Specs.Callees.memberProjInfo] using projected j (.indc ind) hms
    exact peer_agree_of_peerVisit_stored ht hef hlf hgood hrc hlvl0 hbd unique cover hash owner
      decoded shape small at0 hms hexpJ haddrJ hnp hused hread0 hbound0 hdef0 href0 hread hbound hdef
      hrefI hstrip hvisit
  have hlv0 : Core.LvEq s0 ℓ0 :=
    (hpeerAt 0 hdataPos ind0 bs0 s0 h0Ind (by simpa only [hm0Eq] using h0Strip)).1
  intro j hj ind bs s hind hstrip
  obtain ⟨hlvJ, hpaJ⟩ := hpeerAt j hj ind bs s hind hstrip
  exact ⟨fun φ => (hlvJ φ).trans (hlv0 φ).symm, hpaJ⟩

/-- Unconditional Stage 1 + Stage 6 bridge under `Core.Ctx.stored ⟨E₀, env, t, lim⟩` (no `[TableKeyed]`). -/
theorem blockIndsRunJ_and_idxSorts_of_check_originals_and_peers_stored
    {E₀ : Ixon.Env} {env : Env .anon} {t : RoleTable} {lim : Option Nat}
    {calls csOrig csPeers : List (Call F)}
    {h₀ h₀' h₁ h₁' : Heap F} {b : ByteAddr}
    {rc₀ block originals np₀ nl₀ outOrig : SV}
    {rc₁ typeAddrs nl₁ lvl0 outPeers : SV} {ℓ0 : KLevel}
    {bytes : ByteArray} {src : Ixon.Constant} {ms : Array Ixon.MutConst}
    {inds : List Ixon.Inductive} {xs : List ByteAddr}
    {m0 : Declared.Member} {dataRest : List Declared.Member}
    {blob : _root_.Address → Option ByteArray}
    {p₀ : BlockParts .anon} {isRec : Bool}
    (ht : t.check = .ok ())
    (hdec : Ingress.EnvDecoded E₀)
    (hrecB : recordOf E₀ (ixAddr b) = some src)
    (hprojB : ∀ j ind', ms[j]? = some (.indc ind') →
      recordOf E₀ (Core.iprjAddr (ixAddr b) j) = some (memberProjection (ixAddr b) j (.indc ind')))
    (hused : Decl.UsedRefsStored t env src)
    (hstore : Ix.Kernel.Open.StoreInv env)
    (hef : Core.CoreEnvFacts ⟨E₀, env, t, lim⟩)
    (hlf : Core.ScopedLoadFacts (Core.Ctx.stored ⟨E₀, env, t, lim⟩))
    (hgood : Core.CoreGood (Core.Ctx.stored ⟨E₀, env, t, lim⟩) calls)
    (hrc₀ : Core.RCRep t lim h₀ rc₀)
    (hrc₁ : Core.RCRep t lim h₁ rc₁)
    (hlvl0 : RepKLevel h₁ ℓ0 lvl0)
    (hbd : Bounded calls)
    (unique : ¬ HashConflict calls)
    (cover : BlobCoverage calls blob)
    (hash : Hashed calls bytes)
    (owner : _root_.Address.blake3Pure bytes = ixAddr b)
    (decoded : Ixon.deConstantExact bytes = .ok src)
    (shape : src.info = .muts ms)
    (small : ms.size < 2 ^ 39)
    (order : ms.toList = inds.map .indc)
    (projected : ∀ i m, ms[i]? = some m → Hashed calls (Ixon.serConstant
      ⟨Core.Specs.Callees.memberProjInfo (ixAddr b) i m, #[], #[], #[], #[]⟩))
    (base : AddressRef h₀ b block)
    (repXs₀ : RepList addrListEnum AddressRef h₀ xs originals)
    (repXs₁ : RepList addrListEnum AddressRef h₁ xs typeAddrs)
    (xsLen : xs.length = ms.size)
    (xsNames : xs.map ixAddr = (ms.toList.mapIdx fun i m =>
      Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b) i m)))
    (insideOrig : ∀ cl ∈ csOrig, cl ∈ calls)
    (runOrig : ObsFn Obs.W "KernelModeled::check_originals"
      [rc₀, block, originals, np₀, nl₀, .field 0] h₀ outOrig h₀' csOrig)
    (insidePeers : ∀ cl ∈ csPeers, cl ∈ calls)
    (runPeers : ObsFn Obs.W "KernelModeled::peers_agree"
      [rc₁, typeAddrs, nl₁, lvl0] h₁ outPeers h₁' csPeers)
    (hpMembers : p₀.members = (m0 :: dataRest).map Declared.Member.shape)
    (hlps : ∀ m ∈ dataRest, m.raw.lvls = m0.raw.lvls)
    (hdecl : ∀ j (hj : j < (m0 :: dataRest).length),
      ∃ ind, inds[j]? = some ind ∧
        p₀.nP = ind.params.toNat ∧
        (m0 :: dataRest)[j].key = Core.keyOf t (memberAddr (ixAddr b) j (.indc ind)) ∧
        (m0 :: dataRest)[j].raw = Ix.Kernel.Reader.indRecordOf ind ∧
        (exprReader t blob src id (blockSelf t (ixAddr b) ms)).read ind.typ =
          .ok (m0 :: dataRest)[j].type)
    (hfresh : ∀ m ∈ (m0 :: dataRest), env.find? m.key = none)
    (hres : ∀ m ∈ (m0 :: dataRest), reservedBasisNames.contains m.key = false) :
    ∃ (T : OracleTables) (tyA0 : Expr .anon) (s0 : Level)
      (annsRest : List (Expr .anon × Level)),
      OracleSound T ∧
      FormerCore env p₀.nP m0.shape tyA0 s0 ∧
      List.Forall₂ (fun ms a => FormerCore env p₀.nP ms a.1 a.2)
        (dataRest.map Declared.Member.shape) annsRest ∧
      (∀ a ∈ annsRest,
        ParamsAgreeJ env p₀.nP tyA0 a.1 ∧
        (∀ φ : LevelParam → Nat, Level.eval φ a.2 = Level.eval φ s0)) ∧
      let cvTa0 : ConstantVal .anon := { m0.shape.cvT with type := tyA0 }
      let cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2))
        (dataRest.map Declared.Member.shape) annsRest
      let cvTas := cvTa0 :: cvsRest.map (·.1)
      let p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
      let p := p₀.complete p₁
      let env₁ := consBlockInds p₁ isRec cvTas 0 env
      FormerCanonAligned src ms (m0 :: dataRest) cvTas ∧
      BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁ ∧
      EnvExt env env₁ ∧
      ∃ isorts,
        checkBlockIdxSorts (oracleOps T) env₁ p.toBlockShape (p.members.zip cvTas) = .ok isorts ∧
        isorts.length = p.members.length := by
  let data := m0 :: dataRest
  obtain ⟨anns, hanns, hcanons, hrefs⟩ := formerCores_of_check_originals_stored ht hdec hrecB hprojB hused
    hstore hef hlf hgood hrc₀ hbd unique cover hash owner decoded shape small order projected
    base repXs₀ xsLen xsNames insideOrig runOrig hdecl hfresh hres
  cases hanns with
  | cons h0Pair hrestPairs =>
    rename_i a0 annsRest
    obtain ⟨tyA0, s0⟩ := a0
    obtain ⟨h0Core, h0Ann⟩ := h0Pair
    obtain ⟨ind0, h0Ind, _, _, h0Raw, _⟩ := hdecl 0 (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero] at h0Raw
    have h0Idx : m0.shape.nIdx = ind0.indices.toNat := by
      simp [Declared.Member.shape, h0Raw, Ix.Kernel.Reader.indRecordOf]
    obtain ⟨bs0, h0Strip⟩ := h0Core.tele
    obtain ⟨bs0A, h0StripA⟩ := stripPis_sort_of_annot (p₀.nP + m0.shape.nIdx) h0Core.ann h0Strip
    obtain ⟨tbs0, tbody0, _, hst0P, _⟩ := stripPis_split p₀.nP m0.shape.nIdx h0StripA
    rw [h0Idx] at h0Strip
    have hcanon0 : canonBinderAnn src ind0.lvls.toNat
        ((Ingress.mutsRootOffset ms.toList 0 : Nat) : F) ind0.typ m0.type = some tyA0 :=
      hcanons 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) h0Ind
    have hdeclPeers : ∀ j (hj : j < data.length),
        ∃ ind, inds[j]? = some ind ∧
          p₀.nP = ind.params.toNat ∧
          (exprReader t blob src id (blockSelf t (ixAddr b) ms)).read ind.typ =
            .ok data[j].type ∧
          data[j].type.looseBVarsBounded 0 = true ∧
          data[j].type.allLevelParamsDefined (List.range ind.lvls.toNat) = true ∧
          ∀ {blobs₂ : List (_root_.Address × ByteArray)} {h₂ : Heap F} {p₂ : SV} {a' : Bytes.Address},
            Ingress.RawConvExpr src.refs.toList (Ingress.blockRecurAddrs (ixAddr b) ms.toList)
              src.univs.toList src.sharing.toList blobs₂ h₂ 4294967295 ind.typ p₂ →
            Core.AddrIn h₂ p₂ a' →
            Ingress.RefUsed src.refs.toList src.sharing.toList ind.typ (ixAddr a') := by
      intro j hj
      obtain ⟨ind, hInd, hnp, _, hRaw, hRead⟩ := hdecl j hj
      have hjCore : ∃ a : Expr .anon × Level, FormerCore env p₀.nP data[j].shape a.1 a.2 := by
        cases j with
        | zero => exact ⟨(tyA0, s0), h0Core⟩
        | succ k =>
          have hkD : k < dataRest.length := Nat.lt_of_succ_lt_succ hj
          have hkA : k < annsRest.length := hrestPairs.length_eq ▸ hkD
          exact ⟨annsRest[k]'hkA, (forall₂_getElem_so hrestPairs k hkD hkA).1⟩
      obtain ⟨_, hCore⟩ := hjCore
      have hLpsEq : data[j].shape.cvT.levelParams = List.range ind.lvls.toNat := by
        simp [data, Declared.Member.shape, Declared.Member.cv, hRaw, Ix.Kernel.Reader.indRecordOf]
      exact ⟨ind, hInd, hnp, hRead, hCore.bounded, hLpsEq ▸ hCore.lpsRaw, hrefs j hj hInd⟩
    have hpeers := peers_agree_spec_stored ht hef hlf hgood hrc₁ hlvl0 hbd unique cover hash owner
      decoded shape small order projected repXs₁ xsLen xsNames insidePeers runPeers hused
      (m0 := m0) (ind0 := ind0) (bs0 := bs0) (s0 := s0) rfl h0Ind h0Strip hdeclPeers
    have hrestCores : List.Forall₂ (fun ms a => FormerCore env p₀.nP ms a.1 a.2)
        (dataRest.map Declared.Member.shape) annsRest := by
      refine forall₂_of_getElem_so (by simp [hrestPairs.length_eq]) fun k hk1 hk2 => ?_
      have hkD : k < dataRest.length := by simpa using hk1
      simpa using (forall₂_getElem_so hrestPairs k hkD hk2).1
    have hagree : ∀ a ∈ annsRest,
        ParamsAgreeJ env p₀.nP tyA0 a.1 ∧
        (∀ φ : LevelParam → Nat, Level.eval φ a.2 = Level.eval φ s0) := by
      intro a ha
      obtain ⟨k, hkA, rfl⟩ := List.mem_iff_getElem.mp ha
      have hkD : k < dataRest.length := hrestPairs.length_eq.symm ▸ hkA
      have hk1 : k + 1 < data.length := Nat.succ_lt_succ hkD
      obtain ⟨hCoreK, hAnnK⟩ := forall₂_getElem_so hrestPairs k hkD hkA
      obtain ⟨indK, hIndK, _, _, hRawK, _⟩ := hdecl (k + 1) hk1
      simp only [List.getElem_cons_succ] at hRawK
      have hIdxK : dataRest[k].shape.nIdx = indK.indices.toNat := by
        simp [Declared.Member.shape, hRawK, Ix.Kernel.Reader.indRecordOf]
      obtain ⟨bsK, hStripK⟩ := hCoreK.tele
      obtain ⟨bsKA, hStripKA⟩ := stripPis_sort_of_annot (p₀.nP + dataRest[k].shape.nIdx) hCoreK.ann hStripK
      obtain ⟨cbsK, cbodyK, _, hstKP, _⟩ := stripPis_split p₀.nP dataRest[k].shape.nIdx hStripKA
      rw [hIdxK] at hStripK
      obtain ⟨hlvK, hpaK⟩ := hpeers (k + 1) hk1 hIndK hStripK
      refine ⟨?_, hlvK⟩
      by_cases hnp0 : p₀.nP = 0
      · rw [hnp0]
        exact paramsAgreeJ_zero env tyA0 annsRest[k].1
      · have hnpPos : 0 < p₀.nP := Nat.pos_of_ne_zero hnp0
        obtain ⟨tyA0', tyAk', _, _, hcan0', hcanK', hshared⟩ := hpaK hnpPos (Nat.zero_lt_succ k)
        have heq0 : tyA0' = tyA0 := Option.some.inj (hcan0'.symm.trans hcanon0)
        have hcanonK : canonBinderAnn src indK.lvls.toNat
            ((Ingress.mutsRootOffset ms.toList (k + 1) : Nat) : F) indK.typ dataRest[k].type =
            some annsRest[k].1 :=
          hcanons (k + 1) hk1 (Nat.succ_lt_succ hkA) hIndK
        have heqK : tyAk' = annsRest[k].1 := Option.some.inj (hcanK'.symm.trans hcanonK)
        subst heq0 heqK
        exact paramsAgreeJ_of_structDomsShared hshared ⟨tbs0, tbody0, hst0P⟩ ⟨cbsK, cbodyK, hstKP⟩
          (Decl.annotates_hasFvar_false hAnnK hCoreK.noFvar)
    have _ := hlps
    obtain ⟨T, hT, hinds, hext, isorts, hisorts, hisLen⟩ :=
      blockIndsRunJ_and_idxSorts_of_formerCores (isRec := isRec)
        (by simpa [List.map_cons] using hpMembers) h0Core hrestCores hagree
    let cvTa0' : ConstantVal .anon := { m0.shape.cvT with type := tyA0 }
    let cvsRest' := List.zipWith (fun (msh : MemberShape .anon) (a : Expr .anon × Level) =>
        ({ msh.cvT with type := a.1 }, a.2))
      (dataRest.map Declared.Member.shape) annsRest
    let cvTas' : List (ConstantVal .anon) := cvTa0' :: cvsRest'.map (·.1)
    have haligned : FormerCanonAligned src ms (m0 :: dataRest) cvTas' := by
      intro j hj hcv ind_j hmsJ
      have hindJ : inds[j]? = some ind_j := by
        rw [← Array.getElem?_toList, order, List.getElem?_map] at hmsJ
        cases hi : inds[j]? with
        | none => rw [hi] at hmsJ; exact nomatch hmsJ
        | some ind' =>
          rw [hi] at hmsJ
          simp only [Option.map_some, Option.some.injEq, Ixon.MutConst.indc.injEq] at hmsJ
          subst hmsJ; rfl
      cases j with
      | zero =>
        have h0Eq : ind_j = ind0 := Option.some.inj (hindJ.symm.trans h0Ind)
        subst h0Eq
        exact hcanon0
      | succ i =>
        have hiD : i < dataRest.length := Nat.lt_of_succ_lt_succ hj
        have hiA : i < annsRest.length := hrestPairs.length_eq ▸ hiD
        have hcvTy : (cvTas'[i + 1]'hcv).type = (annsRest[i]'hiA).1 := by
          simp [cvTas', cvsRest']
        rw [hcvTy]
        exact hcanons (i + 1) hj (Nat.succ_lt_succ hiA) hindJ
    exact ⟨T, tyA0, s0, annsRest, hT, h0Core, hrestCores, hagree, haligned, hinds, hext, isorts, hisorts, hisLen⟩

/-- **Unconditional Stage 1 + Stage 1→2 load lift directly from `Decl.UniformPrefixInv`** (no `[TableKeyed]`).
Produces `T_formers` (`OracleSound`), `BlockIndsRunJ`, `FormerCanonAlignedAt`, `checkBlockIdxSorts`,
`Core.CoreEnvFacts ⟨E₀, env₁, t, lim⟩`, and full `Core.ScopedLoadFacts (Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env)`. -/
theorem stage1_stagedOver_uncond
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat} {env : Env .anon}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator} {delta : Nat}
    {p₀ : BlockParts .anon}
    (hUp : Decl.UniformPrefixInv.{u} E₀ t lim env)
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
    (ht : t.check = .ok ())
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hb₀ : ixAddr b₀ = A) (hbRec : ixAddr bRec = rb)
    (hfreshA : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (hparts : blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀)
    (hpMembers : p₀.members = (m0 :: dataRest).map Member.shape)
    (hpNP : p₀.nP = m0.raw.params)
    (hpLps : p₀.lps = List.range m0.raw.lvls)
    (hpLarge : p₀.large = (delta == 1))
    (hused : Decl.UsedRefsStored t env c)
    (hmarkFresh : ∀ j < (m0 :: dataRest).length,
      env.find? (Core.keyOf t (Core.projMarker (Core.iprjAddr (ixAddr b₀) j))) = none) :
    ∃ (T : OracleTables) (tyA0 : Expr .anon) (s0 : Level)
      (annsRest : List (Expr .anon × Level)),
      OracleSound T ∧
      FormerCore env p₀.nP m0.shape tyA0 s0 ∧
      List.Forall₂ (fun ms a => FormerCore env p₀.nP ms a.1 a.2)
        (dataRest.map Member.shape) annsRest ∧
      (∀ a ∈ annsRest,
        ParamsAgreeJ env p₀.nP tyA0 a.1 ∧
        (∀ φ : LevelParam → Nat, Level.eval φ a.2 = Level.eval φ s0)) ∧
      let cvTa0 : ConstantVal .anon := { m0.shape.cvT with type := tyA0 }
      let cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2))
        (dataRest.map Member.shape) annsRest
      let cvTas := cvTa0 :: cvsRest.map (·.1)
      let p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
      let p := p₀.complete p₁
      let isRec := blockRawRec p₀
      let env₁ := consBlockInds p₁ isRec cvTas 0 env
      FormerCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) cvTas ∧
      BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁ ∧
      EnvExt env env₁ ∧
      (∃ isorts,
        checkBlockIdxSorts (oracleOps T) env₁ p.toBlockShape (p.members.zip cvTas) = .ok isorts ∧
        isorts.length = p.members.length) ∧
      Core.CoreEnvFacts ⟨E₀, env₁, t, lim⟩ ∧
      Core.ScopedLoadFacts (Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env) := by
  have htwf : t.wf = true := hUp.envInv.tableWf
  have hstore : Ix.Kernel.Open.StoreInv env := hUp.envInv.storeInv.store
  have hef : Core.CoreEnvFacts ⟨E₀, env, t, lim⟩ := hUp.scopedCoreFacts.1
  have hlf : Core.ScopedLoadFacts (Core.Ctx.stored ⟨E₀, env, t, lim⟩) := hUp.loads
  have hgood : Core.CoreGood (Core.Ctx.stored ⟨E₀, env, t, lim⟩) calls :=
    Core.CoreGood.ofRaw ⟨hnoCol, hbound⟩ (fun _ _ => trivial)
  obtain ⟨csOrig, csPeers, h₀, h₀', h₁, h₁', rc₀, block, originals, np₀, nl₀, outOrig,
    rc₁, typeAddrs, nl₁, lvl0, outPeers, ℓ0, bytes, src, ms, inds, xs, blob,
    hrc₀, hrc₁, hlvl0, _, unique, cover, hash, owner, decoded, shape, small, order, projected,
    base, repXs₀, repXs₁, xsLen, xsNames, insideOrig, runOrig, insidePeers, runPeers,
    hdecl, hfresh⟩ :=
    ordinaryStage1_discharge htrace hrecA hS hbound ht hfreshA hb₀ hread p₀
      hparts hpMembers hpNP hpLps hpLarge
  have hrecA' : recordOf E₀ (ixAddr b₀) = some c := hb₀ ▸ hrecA
  have hsrcEq : src = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA') hash owner decoded
  subst src
  have hprojB : ∀ j ind', ms[j]? = some (.indc ind') →
      recordOf E₀ (Core.iprjAddr (ixAddr b₀) j) = some (memberProjection (ixAddr b₀) j (.indc ind')) := by
    intro j ind' hmsJ
    have h1 := (hmembersA ms shape j (.indc ind') hmsJ).1
    simpa [hb₀, LoadedReads.memberAddr_indc] using h1
  obtain ⟨_, _, hmemFields, _⟩ := readsBlock_member_ctor_fields hread
  have hlps : ∀ m ∈ dataRest, m.raw.lvls = m0.raw.lvls := by
    intro m hm
    have h1 := (hmemFields m (List.mem_cons_of_mem m0 hm)).1
    have h0 := (hmemFields m0 (List.mem_cons_self ..)).1
    exact h1.trans h0.symm
  obtain ⟨_, _, _, hresM0, _⟩ := blockShape?_inv (blockParts?_inv hparts)
  have hres : ∀ m ∈ (m0 :: dataRest), reservedBasisNames.contains m.key = false := by
    intro m hm
    have hms : m.shape ∈ p₀.members := by rw [hpMembers]; exact List.mem_map_of_mem hm
    exact (hresM0 m.shape hms).2
  obtain ⟨T, tyA0, s0, annsRest, hT, h0Core, hrestCores, hagree, haligned, hInd, hext₁,
    isorts, hisorts, hisLen⟩ :=
    blockIndsRunJ_and_idxSorts_of_check_originals_and_peers_stored (isRec := blockRawRec p₀)
      ht hS.decoded hrecA' hprojB hused hstore hef hlf hgood hrc₀ hrc₁ hlvl0 hbound unique cover
      hash owner decoded shape small order projected base repXs₀ repXs₁ xsLen xsNames
      insideOrig runOrig insidePeers runPeers hpMembers hlps hdecl hfresh hres
  let cvTa0 : ConstantVal .anon := { m0.shape.cvT with type := tyA0 }
  let cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2))
    (dataRest.map Member.shape) annsRest
  let cvTas := cvTa0 :: cvsRest.map (·.1)
  let p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
  let isRec := blockRawRec p₀
  let env₁ := consBlockInds p₁ isRec cvTas 0 env
  have halignedAt : FormerCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) cvTas := by
    intro src' ms' hrec' hinfo'
    have hrecAt : Ix.Cert.recordAt E₀ (ixAddr b₀) = some c :=
      (hS.recordOf_eq_recordAt _).symm.trans hrecA'
    have hsrcEq' : src' = c := Option.some.inj (hrec'.symm.trans hrecAt)
    subst hsrcEq'
    have hmsEq' : ms' = ms := Ixon.ConstantInfo.muts.inj (hinfo'.symm.trans shape)
    subst hmsEq'
    exact haligned
  have hwf₁ : ∀ cv ∈ cvTas, cv.type.hasFvar = false ∧
      cv.type.allLevelParamsDefined cv.levelParams = true ∧
      cv.type.constsResolve env = true ∧ cv.type.looseBVarsBounded 0 = true ∧
      (cv.type.stripPis p₁.nP).isSome = true := by
    intro cv hcv
    rcases List.mem_cons.mp hcv with rfl | hcv
    · exact formerWf_of_formerCore h0Core
    · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hcv
      have hlenR : (dataRest.map Member.shape).length = annsRest.length := hrestCores.length_eq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpair
      have hiD : i < (dataRest.map Member.shape).length := by simp [cvsRest, hlenR] at hi; omega
      have hiA : i < annsRest.length := by omega
      have hfi := forall₂_getElem_so hrestCores i hiD hiA
      simpa [cvsRest, p₁] using formerWf_of_formerCore hfi
  obtain ⟨_, _, hmemLt, hctorLt, hrecLt, _⟩ :=
    readsBlock_syntactic_facts htrace hrecA hFamRec hS hbound ht hb₀ hbRec hread
  have hmembersA' : ∀ ms', c.info = .muts ms' → ∀ i m, ms'[i]? = some m →
      recordOf E₀ (memberAddr (ixAddr b₀) i m) = some (memberProjection (ixAddr b₀) i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr (ixAddr b₀) i j) = some (constructorProjection (ixAddr b₀) i j) := by
    simpa only [hb₀] using hmembersA
  have hblockNd := declaredBlock_names_nodup htwf hread hrecA' (hbRec ▸ hFamRec)
    hmemLt hctorLt hrecLt hmembersA'
  obtain ⟨_, _, hcvNames, hfreshAndShape⟩ := blockIndsRunJ_freshAt hInd
  have hcvNamesData : cvTas.map (·.name) = (m0 :: dataRest).map Member.key := by
    rw [hcvNames]; change p₀.members.map (·.cvT.name) = _; rw [hpMembers, List.map_map]; rfl
  have hcvNd : (cvTas.map (·.name)).Nodup := by
    rw [hcvNamesData]
    unfold Declared.block at hblockNd
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
    simpa [List.map_map, Function.comp_def, ConstantInfo.name, ConstantInfo.toConstantVal, Member.cv]
      using hblockNd.1.1
  have hcvFresh : ∀ cv ∈ cvTas, env.find? cv.name = none :=
    fun cv hcv => (hfreshAndShape cv hcv).1
  have hcvNt : ∀ cv ∈ cvTas, ∀ T : KKey, cv.name ≠ projTableName T := by
    intro cv hcv T heq
    have hsf := (hfreshAndShape cv hcv).2
    rw [heq] at hsf
    unfold projTableName auxKey at hsf
    cases hsf
  obtain ⟨hef₁, _⟩ := coreEnvFacts_consBlockInds (isRec := isRec) hef hcvNd hcvFresh hcvNt hwf₁
  have hlf₁ : Core.ScopedLoadFacts (Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env) :=
    scopedLoadFacts_stagedOver_consBlockInds hlf hUp.etaStable htrace hrecA hFamRec hS hcov
      hbound hnoCol hobs hfamMod ht htwf hmembersA hb₀ hbRec hread hparts hpMembers hInd
      halignedAt hused hmarkFresh
  exact ⟨T, tyA0, s0, annsRest, hT, h0Core, hrestCores, hagree, halignedAt, hInd, hext₁,
    ⟨isorts, hisorts, hisLen⟩, hef₁, hlf₁⟩

/-! ## Section 5: Unconditional Stage 2 under `Core.Ctx.stagedOver` (no `[TableKeyed]`) -/

private theorem indPins_at_so {f : Ix.Kernel.Inductives.Gate.BlockFacts} :
    ∀ {rs : List Ix.Kernel.Inductives.Gate.IndRecord} {is : List Nat},
      Ix.Kernel.Inductives.Gate.indPins f rs is = .ok →
      ∀ {i : Nat} {r : Ix.Kernel.Inductives.Gate.IndRecord}, rs[i]? = some r →
        r.isUnsafe = false ∧ r.lvls = f.nLvls ∧ r.params = f.nP
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], hok, _, _, _ => by simp [Ix.Kernel.Inductives.Gate.indPins] at hok
  | _ :: _, _ :: _, hok, i, r, hget => by
    unfold Ix.Kernel.Inductives.Gate.indPins at hok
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
    | succ _ =>
      exact indPins_at_so hok hget

private theorem ctorPins_at_so {f : Ix.Kernel.Inductives.Gate.BlockFacts} :
    ∀ {start : Nat} {cs : List (Ix.Kernel.Inductives.Gate.CtorRecord .anon)},
      Ix.Kernel.Inductives.Gate.ctorPins f start cs = .ok →
      ∀ {j : Nat} {c : Ix.Kernel.Inductives.Gate.CtorRecord .anon}, cs[j]? = some c →
        c.isUnsafe = false ∧ c.lvls = f.nLvls ∧ c.cidx = start + j ∧ c.params = f.nP
  | _, [], _, _, _, h => by simp at h
  | start, _ :: _, hok, j, c, hget => by
    unfold Ix.Kernel.Inductives.Gate.ctorPins at hok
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
      refine ⟨Bool.eq_false_iff.mpr hsafe, by simpa [bne_iff_ne] using hlvls,
        by simpa [bne_iff_ne, Nat.add_zero] using hcidx, by simpa [bne_iff_ne] using hparams⟩
    | succ j' =>
      have hrest := ctorPins_at_so hok (j := j') hget
      rw [show start + 1 + j' = start + (j' + 1) by omega] at hrest
      exact hrest

private theorem ctorsPins_at_so {f : Ix.Kernel.Inductives.Gate.BlockFacts} :
    ∀ {css : List (List (Ix.Kernel.Inductives.Gate.CtorRecord .anon))},
      Ix.Kernel.Inductives.Gate.ctorsPins f css = .ok →
      ∀ {i : Nat} {cs : List (Ix.Kernel.Inductives.Gate.CtorRecord .anon)}, css[i]? = some cs →
        Ix.Kernel.Inductives.Gate.ctorPins f 0 cs = .ok
  | [], _, _, _, h => by simp at h
  | cs₀ :: _, hok, i, _, hget => by
    unfold Ix.Kernel.Inductives.Gate.ctorsPins at hok
    cases h0 : Ix.Kernel.Inductives.Gate.ctorPins f 0 cs₀ with
    | ok =>
      rw [h0] at hok
      simp only [Ix.Kernel.Inductives.Gate.Verdict.andThen] at hok
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        exact h0
      | succ _ =>
        exact ctorsPins_at_so hok hget
    | reject _ => rw [h0] at hok; cases hok
    | decline _ => rw [h0] at hok; cases hok

private theorem recordPins_ind_ctors_so {f : Ix.Kernel.Inductives.Gate.BlockFacts}
    {inds : List Ix.Kernel.Inductives.Gate.IndRecord}
    {ctors : List (List (Ix.Kernel.Inductives.Gate.CtorRecord .anon))}
    {recs : List Ix.Kernel.Inductives.Gate.RecRecord}
    (hok : Ix.Kernel.Inductives.Gate.recordPins f inds ctors recs = .ok) :
    Ix.Kernel.Inductives.Gate.indPins f inds f.memberIdx = .ok ∧
    Ix.Kernel.Inductives.Gate.ctorsPins f ctors = .ok := by
  unfold Ix.Kernel.Inductives.Gate.recordPins at hok
  split at hok; · cases hok
  cases hi : Ix.Kernel.Inductives.Gate.indPins f inds f.memberIdx with
  | ok =>
    rw [hi] at hok
    simp only [Ix.Kernel.Inductives.Gate.Verdict.andThen] at hok
    cases hc : Ix.Kernel.Inductives.Gate.ctorsPins f ctors with
    | ok => exact ⟨rfl, rfl⟩
    | reject _ => rw [hc] at hok; cases hok
    | decline _ => rw [hc] at hok; cases hok
  | reject _ => rw [hi] at hok; cases hok
  | decline _ => rw [hi] at hok; cases hok

private theorem list_mapM_option_at_so {α β : Type} {f : α → Option β} :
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
        obtain ⟨hlen, hat⟩ := list_mapM_option_at_so hrest
        refine ⟨by simp [hlen], fun {j} {a} {b} ha hb => ?_⟩
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
          subst ha hb
          exact hfx
        | succ _ =>
          exact hat ha hb

private theorem peers_agree_go_at_so {rc members nl0 lvl0 : SV} :
    ∀ (xs : List ByteAddr) {todo r : SV} {h h' : Heap F} {cs : List (Call F)},
      RepList addrListEnum AddressRef h xs todo →
      ObsFn W "KernelModeled::peers_agree_go" [rc, members, todo, nl0, lvl0] h r h' cs →
      ∀ j (hj : j < xs.length),
        ∃ (addr ptr ty np ni nctors isUnsafe mblk iidx rGuards : SV)
          (h_j h_j1 h_guards h_guards' : Heap F) (csCi csGuards : List (Call F)),
          Heap.Extends h h_j ∧
          Heap.Extends h_j h_j1 ∧
          Heap.Extends h_j1 h_guards ∧
          AddressRef h_j (xs[j]'hj) addr ∧
          ObsFn W "Ingress::get_ci" [addr] h_j ptr h_j1 csCi ∧
          loadValue h_j1 ptr = .ok (.construct Core.kciEnum "Induct"
            [nl0, ty, np, ni, nctors, isUnsafe, mblk, iidx]) ∧
          ObsFn W "KernelModeled::check_modeled_ctor_guards"
            [rc, mblk, iidx, nctors, .field 0, members, nl0, np, ty, lvl0, isUnsafe]
            h_guards rGuards h_guards' csGuards ∧
          (∀ cl ∈ csCi, cl ∈ cs) ∧
          (∀ cl ∈ csGuards, cl ∈ cs)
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
      injection heq with h1 h2
      subst h1 h2
      have ext1_4 :=
        match segParam with
        | .n0 (he_abakbkzs := hh) .. =>
          hh ▸ (heap_extends_snoc_so allocNil).trans (obsLvl.heap_extends.trans obsEq.heap_extends)
        | .other_n0 (he_qparyclv := hh) .. =>
          hh ▸ (heap_extends_snoc_so allocNil).trans (obsLvl.heap_extends.trans obsEq.heap_extends)
        | .other_other (ev_ctkfgwgg := obsIprj) (ev_doyvwzir := obsAgr) .. =>
          obsIprj.heap_extends.trans (obsAgr.heap_extends.trans
            ((heap_extends_snoc_so allocNil).trans (obsLvl.heap_extends.trans obsEq.heap_extends)))
      cases j with
      | zero =>
        exact ⟨_, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _,
          Heap.Extends.refl h, obsCi.heap_extends, ext1_4, haRef, obsCi, ldInd, obsGuards,
          fun cl hcl => by rw [hcs]; simp [hcl],
          fun cl hcl => by rw [hcs]; simp [hcl]⟩
      | succ j' =>
        have extStep : Heap.Extends h _ := obsCi.heap_extends.trans (ext1_4.trans obsGuards.heap_extends)
        have hrest5 : RepList addrListEnum AddressRef _ rest _ :=
          repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) extStep hrestRep
        obtain ⟨addr', ptr', ty', np', ni', nc', isu', mblk', iidx', rG',
          hj0, hj1, hg, hg', csCi', csG', e1, e2, e3, ha', oci', hld', og', sCi', sG'⟩ :=
          peers_agree_go_at_so rest hrest5 obsRest j' (Nat.lt_of_succ_lt_succ hj)
        exact ⟨addr', ptr', ty', np', ni', nc', isu', mblk', iidx', rG',
          hj0, hj1, hg, hg', csCi', csG',
          extStep.trans e1, e2, e3, ha', oci', hld', og',
          fun cl hcl => by rw [hcs]; simp [sCi' cl hcl],
          fun cl hcl => by rw [hcs]; simp [sG' cl hcl]⟩

private theorem peers_agree_at_so {rc typeAddrs nl0 lvl0 r : SV} {h h' : Heap F} {cs : List (Call F)}
    {xs : List ByteAddr}
    (hrep : RepList addrListEnum AddressRef h xs typeAddrs)
    (ev : ObsFn W "KernelModeled::peers_agree" [rc, typeAddrs, nl0, lvl0] h r h' cs)
    (j : Nat) (hj : j < xs.length) :
    ∃ (addr ptr ty np ni nctors isUnsafe mblk iidx rGuards : SV)
      (h_j h_j1 h_guards h_guards' : Heap F) (csCi csGuards : List (Call F)),
      Heap.Extends h h_j ∧
      Heap.Extends h_j h_j1 ∧
      Heap.Extends h_j1 h_guards ∧
      AddressRef h_j (xs[j]'hj) addr ∧
      ObsFn W "Ingress::get_ci" [addr] h_j ptr h_j1 csCi ∧
      loadValue h_j1 ptr = .ok (.construct Core.kciEnum "Induct"
        [nl0, ty, np, ni, nctors, isUnsafe, mblk, iidx]) ∧
      ObsFn W "KernelModeled::check_modeled_ctor_guards"
        [rc, mblk, iidx, nctors, .field 0, typeAddrs, nl0, np, ty, lvl0, isUnsafe]
        h_guards rGuards h_guards' csGuards ∧
      (∀ cl ∈ csCi, cl ∈ cs) ∧
      (∀ cl ∈ csGuards, cl ∈ cs) := by
  match Obs.«KernelModeled::peers_agree».obs ev with
  | .run (ev_cwpfahgn := obsGo) (hc_sgljalbe := hcs) .. =>
    obtain ⟨addr, ptr, ty, np, ni, nc, isu, mblk, iidx, rG, hj0, hj1, hg, hg', csCi, csG,
      e1, e2, e3, ha, oci, hld, og, sCi, sG⟩ := peers_agree_go_at_so xs hrep obsGo j hj
    exact ⟨addr, ptr, ty, np, ni, nc, isu, mblk, iidx, rG, hj0, hj1, hg, hg', csCi, csG,
      e1, e2, e3, ha, oci, hld, og,
      fun cl hcl => by rw [hcs]; simp [sCi cl hcl],
      fun cl hcl => by rw [hcs]; simp [sG cl hcl]⟩

private theorem canonBinderAnn_eq_ctor_so {src : Ixon.Constant} {nl : Nat} {root : F}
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

/-- Extract `ValRepExact` and `RawTmExact` for an `Ingress::get_ci_cprj` call under
`Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env` (no `[TableKeyed]`). -/
theorem get_ci_cprj_to_valRepExact_stagedOver
    {E₀ : Ixon.Env} {t : RoleTable} {lim : Option Nat} {env env₁ : Env .anon}
    {calls cs : List (Call F)} {b₀ : Bytes.Address} {idx j : Nat}
    {source : Ixon.Constant} {members : Array Ixon.MutConst}
    {ind : Ixon.Inductive} {ct : Ixon.Constructor}
    {rawType : KExpr} {bp ptr : SourceValue F} {h h' : Heap F}
    (ht : t.check = .ok ())
    (hext : EnvExt env env₁)
    (hused : Decl.UsedRefsStored t env source)
    (hblockStored : ∀ x ∈ Ingress.blockRecurAddrs (ixAddr b₀) members.toList,
      ∃ ci, env₁.find? (Core.keyOf t x) = some ci)
    (hstore : LoadedReads.RunStore calls E₀)
    (hbd : Bounded calls)
    (hrec : recordOf E₀ (ixAddr b₀) = some source)
    (hshape : source.info = .muts members)
    (hidx_lt : idx < 72057594037927936)
    (hj_lt : j < 72057594037927936)
    (hatInd : members.toList[idx]? = some (.indc ind))
    (hatCt : ind.ctors.toList[j]? = some ct)
    (hreadCt : (exprReader t (fun x => E₀.blobs.get? x) source id
      (blockSelf t (ixAddr b₀) members)).read ct.typ = .ok rawType)
    (hlbd : rawType.looseBVarsBounded 0 = true)
    (hrawLp : rawType.allLevelParamsDefined (List.range ct.lvls.toNat) = true)
    (hunsafe : ct.isUnsafe = false)
    (hcidx : ct.cidx.toNat = j)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hbp : Bytes.RepAddressRef addrTy h b₀ bp)
    (ev : ObsFn W "Ingress::get_ci_cprj" [bp, .field (idx : F), .field (j : F)] h ptr h' cs) :
    let cS₁ := Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env
    ∃ (cvCa : ConstantVal .anon) (cty cblk : SourceValue F) (rawSyn : KExpr),
      loadValue h' ptr = .ok (.construct Core.kciEnum "Ctor"
        [.field (ct.lvls.toNat : F), cty, cblk, .field (idx : F), .field (j : F),
          .field (ct.params.toNat : F), .field (ct.fields.toNat : F), .field 0]) ∧
      ValStored cvCa ⟨Core.keyOf t (Core.cprjAddr (ixAddr b₀) idx j), List.range ct.lvls.toNat, rawType⟩ ∧
      Decl.ValRepExact cS₁.κ h' (.field (ct.lvls.toNat : F)) cty cvCa ∧
      (∀ d Γ, Decl.RawTmExact cS₁.κ d Γ h' 0 rawSyn cvCa.type cty) ∧
      rawSyn.eraseMeta = rawType.eraseMeta ∧
      canonBinderAnn source ct.lvls.toNat
        (((Ingress.mutsRootOffset members.toList idx : Nat) : F) + 1 + (j : F)) ct.typ rawType =
        some cvCa.type ∧
      ct.fields.toNat < 72057594037927936 := by
  intro cS₁
  obtain ⟨_, _, _, bytes, src', ms', ind', ct', blobs, value, hhB, haB, hdeB, -, hms',
    hind', hct', hhp, hld, hraw, tree, plan, built, planned, hlev⟩ :=
    Ingress.get_ci_cprj_origin_spec (RomBound.bounded_mono hbd hsub) hbp ev
  have hrecAt : Ix.Cert.recordAt E₀ (ixAddr b₀) = some source := by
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
  have hblobReads : ∀ a bs, (a, bs) ∈ blobs → E₀.blobs.get? a = some bs := by
    intro a bs hmem
    obtain ⟨hh, ha⟩ := hhp (a, bs) hmem
    have hb := hstore.blobs bs (Core.hashed_mono hsub hh)
    rwa [ha] at hb
  obtain ⟨hcnlBound, _, _, hnfBound, _, cty, cblk, _, _, _, hvalEq, hrawTy⟩ := hraw
  rw [hvalEq] at hld hlev
  obtain ⟨_, tyPtr', _, hcit_eq, hbinderLvls⟩ := hlev
  simp only [Core.kciEnum, Aiur.Value.construct.injEq, List.cons.injEq] at hcit_eq
  have htyPtrEq : tyPtr' = cty := hcit_eq.2.2.2.1.symm
  subst tyPtr'
  have htyped : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t (fun x => E₀.blobs.get? x))
      source (Ix.Kernel.Reader.recParam (List.range ct.lvls.toNat))
      (blockSelf t (ixAddr b₀) members)).read ct.typ = .ok rawType := by
    rw [Assembly.recParam_range]
    exact hreadCt
  obtain ⟨hecx, htbl⟩ := Ingress.memberReader_mk'_eq (readCtx t (fun x => E₀.blobs.get? x))
    source (Ix.Kernel.Reader.recParam (List.range ct.lvls.toNat))
    (blockSelf t (ixAddr b₀) members)
  unfold Ix.Kernel.Reader.MemberReader.read at htyped
  rw [hecx, htbl, ← List.take_length (l := source.sharing.toList)] at htyped
  obtain ⟨rawSyn, E', hAnn, hRawTm, hTrace, hRawTrace⟩ :=
    hrawTy.toRawTmExactTrace (κ := Core.keyOf t) (ps := List.range ct.lvls.toNat)
      (by simp) (by simpa using hcnlBound) rfl (by simp)
      (LoadedReads.readCtx_keyAt_inv ht (fun x => E₀.blobs.get? x))
      (LoadedReads.blockSelf_key t (ixAddr b₀) members)
      hblobReads (Nat.le_refl _) (Nat.min_le_right _ _) htyped hlbd hrawLp
  have hctSub := exprRefIdxs_ctor_subset hshape
    (by rwa [← Array.getElem?_toList]) (by rwa [← Array.getElem?_toList])
  obtain ⟨hagree, hperm⟩ := stagedOver_rawConvExpr_key_perm (E₀ := E₀) (lim := lim)
    hext hused hctSub hblockStored hrawTy
  let cvCa : ConstantVal .anon :=
    ⟨Core.keyOf t (Core.cprjAddr (ixAddr b₀) idx j), List.range ct.lvls.toNat, E'⟩
  have hRawTmStaged : ∀ d Γ, Decl.RawTmExact cS₁.κ d Γ h' 0
      (Core.posOf (List.range ct.lvls.toNat) rawSyn)
      (Core.posOf (List.range ct.lvls.toNat) E') cty :=
    fun d Γ => RawTmExact.rekey (hRawTm d Γ) hagree (fun a hp _ => hperm a hp)
  have hvs : ValStored cvCa ⟨Core.keyOf t (Core.cprjAddr (ixAddr b₀) idx j), List.range ct.lvls.toNat, rawType⟩ :=
    ⟨rfl, rfl, hAnn⟩
  have hvalRep : Decl.ValRepExact cS₁.κ h' (.field (ct.lvls.toNat : F)) cty cvCa := by
    refine ⟨by simp [cvCa], by simpa [cvCa] using hcnlBound, by simp [cvCa], fun d Γ => ?_⟩
    exact (hRawTmStaged d Γ).toTmExact
  have hRawTm' : ∀ d Γ, Decl.RawTmExact cS₁.κ d Γ h' 0 rawSyn cvCa.type cty := by
    intro d Γ
    simpa only [cvCa, posOf_range_eq] using hRawTmStaged d Γ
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
    exact canonBinderAnn_eq_ctor_so built planned hap
  exact ⟨cvCa, cty, cblk, rawSyn, hld, hvs, hvalRep, hRawTm', hErase, hcanon, by omega⟩

/-- Discharge `ModeledMemberCtorLoads` and canonical binder alignment for member `idx` under
`Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env` (no `[TableKeyed]`). -/
theorem modeledMemberCtorLoads_of_readsBlock_stagedOver
    {E₀ : Ixon.Env} {t : RoleTable} {lim : Option Nat} {env env₁ : Env .anon}
    {calls cs : List (Call F)} {b₀ bRec : ByteAddr} {ptrBlk rc blockArg r : SourceValue F}
    {start stop : Heap F}
    {data : List Declared.Member} {es : List Declared.Eliminator}
    {idx nP nl : Nat} {mem : Declared.Member}
    (ht : t.check = .ok ())
    (hext : EnvExt env env₁)
    (hused_rec : ∀ src, recordOf E₀ (ixAddr b₀) = some src → Decl.UsedRefsStored t env src)
    (hblockStored_rec : ∀ src ms, recordOf E₀ (ixAddr b₀) = some src → src.info = .muts ms →
      ∀ x ∈ Ingress.blockRecurAddrs (ixAddr b₀) ms.toList, ∃ ci, env₁.find? (Core.keyOf t x) = some ci)
    (hstore : LoadedReads.RunStore calls E₀)
    (hbd : Bounded calls)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk data es)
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
    let cS₁ := Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env
    ∃ ctorsA : List (ConstantVal .anon × Nat),
      ModeledMemberCtorLoads cS₁.κ b₀ (idx : F) nP calls mem.shape.ctors ctorsA ∧
      (∀ src ms, Ix.Cert.recordAt E₀ (ixAddr b₀) = some src → src.info = .muts ms →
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
            loadValue h' ptr = .ok (.construct Core.kciEnum "Ctor"
              [nl', cty', cblk', mi', sl', cnp', cnf', uns']) →
            Decl.NoTopLetSpine (nP + c.2) h' cty') ∧
      (∀ c ∈ mem.shape.ctors, c.1.levelParams = List.range nl) ∧
      (∀ c ∈ mem.shape.ctors, c.1.type.looseBVarsBounded 0 = true) ∧
      (∀ c ∈ mem.shape.ctors, c.1.type.hasFvar = false) ∧
      (∀ c ∈ mem.shape.ctors, c.1.type.allLevelParamsDefined c.1.levelParams = true) ∧
      (∀ c ∈ mem.shape.ctors, c.2 < 72057594037927936) := by
  classical
  intro cS₁
  obtain ⟨source, members, first, inds, _, _, _, _, _, _, rows,
    hrec, hshape, hfirstAt, horder, _, _, _, _, _, _, _, _, _, _,
    hdecl, _, _, _, hrecordsEq, hpins⟩ := hread
  have hused := hused_rec source hrec
  have hblockStored := hblockStored_rec source members hrec hshape
  rw [hrecordsEq] at hpins
  obtain ⟨hindPins, hctorsPins⟩ := recordPins_ind_ctors_so hpins
  have hdataLen : inds.length = data.length := declaredMembers_length_eq hdecl
  have hidx_data : idx < data.length := (List.getElem?_eq_some_iff.mp hmem).1
  have hidx_inds : idx < inds.length := by omega
  let ind := inds[idx]'hidx_inds
  have hatIndList : inds[idx]? = some ind := List.getElem?_eq_getElem hidx_inds
  obtain ⟨indTy, xs, hmemForm, _, hmapM⟩ := hdecl.atMember hatIndList
  rw [Nat.zero_add] at hmemForm
  have hmemEq : mem = Declared.fromRecord t (ixAddr b₀) idx ind indTy xs :=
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
    simpa [wireFacts] using indPins_at_so hindPins hget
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
  have hctorPinsIdx : Ix.Kernel.Inductives.Gate.ctorPins (wireFacts first inds (classShapesAt _) _) 0 xs = .ok :=
    ctorsPins_at_so hctorsPins hrowsAt
  obtain ⟨hxsLen, hmapMAt⟩ := list_mapM_option_at_so hmapM
  have hctorsLen : (Declared.fromRecord t (ixAddr b₀) idx ind indTy xs).shape.ctors.length =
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
  have hperCtor : ∀ j (hj : j < xs.length),
      ∃ (ct : Ixon.Constructor) (x : Ix.Kernel.Inductives.Gate.CtorRecord .anon) (cvCa : ConstantVal .anon),
        ind.ctors.toList[j]? = some ct ∧
        xs[j]? = some x ∧
        x = Ix.Kernel.Reader.ctorRecordOf ct x.type ∧
        (exprReader t (fun a => E₀.blobs.get? a) source id
          (blockSelf t (ixAddr b₀) members)).read ct.typ = .ok x.type ∧
        ct.isUnsafe = false ∧
        ct.lvls.toNat = nl ∧
        ct.cidx.toNat = j ∧
        ct.params.toNat = nP ∧
        ct.fields.toNat < 72057594037927936 ∧
        x.type.looseBVarsBounded 0 = true ∧
        x.type.hasFvar = false ∧
        x.type.allLevelParamsDefined (List.range nl) = true ∧
        ValStored cvCa ⟨Core.keyOf t (Core.cprjAddr (ixAddr b₀) idx j), List.range nl, x.type⟩ ∧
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
    cases hreadCt : (exprReader t (fun a => E₀.blobs.get? a) source id
        (blockSelf t (ixAddr b₀) members)).read ct.typ with
    | error _ => rw [hreadCt] at hwire; simp [Except.toOption] at hwire
    | ok rawTy =>
      rw [hreadCt] at hwire
      simp only [Except.toOption, Option.map_some, Option.some.injEq] at hwire
      have hx_type : x.type = rawTy := by rw [← hwire]; rfl
      have hreadX : (exprReader t (fun a => E₀.blobs.get? a) source id
          (blockSelf t (ixAddr b₀) members)).read ct.typ = .ok x.type := by
        rw [hx_type]; exact hreadCt
      obtain ⟨hsafe, hlvls, hcidx, hparams⟩ := ctorPins_at_so hctorPinsIdx hatX
      rw [← hwire] at hsafe hlvls hcidx hparams
      simp only [Ix.Kernel.Reader.ctorRecordOf, wireFacts, Nat.zero_add] at hsafe hlvls hcidx hparams
      have hlvls' : ct.lvls.toNat = nl := hlvls.trans hnl_eq.symm
      have hparams' : ct.params.toNat = nP := hparams.trans hnP_eq.symm
      obtain ⟨h_j, ptr, ty, blk, i', nf, m, cs_j, before, after, output, checks, pre, post, result, sub,
        hbp_j, hsub_j, hload_j, hld_j, hmbef, hevret, hmpre, hmem_j, hval_j⟩ :=
        traversal_at_so hnc_ind ind.ctors.size 0 (Nat.zero_add _) hbp htrav j (Nat.zero_le j) (by omega)
      obtain ⟨_, _, _, bytes, src', ms', ind', ct', blobs, value, hhB, haB, hdeB, -, hms',
        hind', hct', hhp, hld', hraw, _, _, _, _, _⟩ :=
        Ingress.get_ci_cprj_origin_spec (RomBound.bounded_mono hbd hsub_j) hbp_j hload_j
      have hrecAt : Ix.Cert.recordAt E₀ (ixAddr b₀) = some source := by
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
        get_ci_cprj_to_valRepExact_stagedOver (lim := lim) ht hext hused hblockStored hstore hbd
          hrec hshape hidx_lt (by omega) hatMembers hatCt hreadX hlbd hrawLp hsafe hcidx
          hsub_j hbp_j hload_j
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
  let ctorsA : List (ConstantVal .anon × Nat) :=
    (List.finRange xs.length).map fun j =>
      let h := hperCtor j.1 j.2
      let cvCa := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      let x := Classical.choose (Classical.choose_spec h)
      (cvCa, x.fields)
  have hctorsAt : ∀ j (hj : j < xs.length),
      (Declared.fromRecord t (ixAddr b₀) idx ind indTy xs).shape.ctors[j]? =
        some (Declared.FieldRow.cv ⟨keyOf t (ctorAddr (ixAddr b₀) idx (xs[j]'hj).cidx), xs[j]'hj⟩,
          (xs[j]'hj).fields) := by
    intro j hj
    simp [Declared.fromRecord, Declared.Member.shape, Declared.fieldRows, List.getElem?_eq_getElem hj]
  have hloads : ModeledMemberCtorLoads cS₁.κ b₀ (idx : F) nP calls
      (Declared.fromRecord t (ixAddr b₀) idx ind indTy xs).shape.ctors ctorsA := by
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
        (exprReader t (fun a => E₀.blobs.get? a) source id
          (blockSelf t (ixAddr b₀) members)).read ct.typ = .ok x.type ∧
        ct.isUnsafe = false ∧
        ct.lvls.toNat = nl ∧
        ct.cidx.toNat = j ∧
        ct.params.toNat = nP ∧
        ct.fields.toNat < 72057594037927936 ∧
        x.type.looseBVarsBounded 0 = true ∧
        x.type.hasFvar = false ∧
        x.type.allLevelParamsDefined (List.range nl) = true ∧
        ValStored cvCa ⟨Core.keyOf t (Core.cprjAddr (ixAddr b₀) idx j), List.range nl, x.type⟩ ∧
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
    have hcvEq : Declared.FieldRow.cv ⟨keyOf t (ctorAddr (ixAddr b₀) idx x.cidx), x⟩ =
        ⟨Core.keyOf t (Core.cprjAddr (ixAddr b₀) idx j), List.range nl, x.type⟩ := by
      have hx_cidx : x.cidx = j := by rw [hxEq]; exact hcidx
      have hx_lvls : x.lvls = nl := by rw [hxEq]; exact hlvls
      rw [Declared.FieldRow.cv, LoadedReads.ctorAddr_eq_cprjAddr, hx_cidx, hx_lvls,
        LoadedReads.keyOf_eq]
    refine ⟨_, cvCa, hcAt, hcaAt, hcvEq ▸ hvs, ?_⟩
    intro bp ptr h h' cs_call hsub_call hbp_call ev_call
    obtain ⟨cvCa', cty, cblk, _, hld', hvs', hvalRep', _, _, hcanon', _⟩ :=
      get_ci_cprj_to_valRepExact_stagedOver (lim := lim) ht hext hused hblockStored hstore hbd
        hrec hshape hidx_lt (by omega) hatMembers hatCt hreadCt hlbd (hlvls ▸ hrawLp) hsafe hcidx
        hsub_call hbp_call ev_call
    have hcanon'' : canonBinderAnn source nl
        (((Ingress.mutsRootOffset members.toList idx : Nat) : F) + 1 + (j : F)) ct.typ x.type =
        some cvCa'.type := hlvls ▸ hcanon'
    have hvs'' : ValStored cvCa' ⟨Core.keyOf t (Core.cprjAddr (ixAddr b₀) idx j), List.range nl, x.type⟩ :=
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
    · show Aiur.Value.field (ct.fields.toNat : F) = Aiur.Value.field (x.fields : F)
      rw [hxEq]; rfl
  refine ⟨ctorsA, hloads, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro src' ms' hrec' hshape' ind' hmsIdx' j hj hjA ct' hct'
    have hrecAt : Ix.Cert.recordAt E₀ (ixAddr b₀) = some source := by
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
        (exprReader t (fun a => E₀.blobs.get? a) source id
          (blockSelf t (ixAddr b₀) members)).read ct.typ = .ok x.type ∧
        ct.isUnsafe = false ∧
        ct.lvls.toNat = nl ∧
        ct.cidx.toNat = j ∧
        ct.params.toNat = nP ∧
        ct.fields.toNat < 72057594037927936 ∧
        x.type.looseBVarsBounded 0 = true ∧
        x.type.hasFvar = false ∧
        x.type.allLevelParamsDefined (List.range nl) = true ∧
        ValStored cvCa ⟨Core.keyOf t (Core.cprjAddr (ixAddr b₀) idx j), List.range nl, x.type⟩ ∧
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
    have hrawTyEq : ((Declared.fromRecord t (ixAddr b₀) idx ind indTy xs).shape.ctors[j]'hj).1.type = x.type := by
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
      get_ci_cprj_to_valRepExact_stagedOver (lim := lim) ht hext hused hblockStored hstore hbd
        hrec hshape hidx_lt (by omega) hatMembers hatCt hreadCt hlbd (hlvls ▸ hrawLp) hsafe hcidx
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
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hj_xs : j < xs.length := by omega
    obtain ⟨ct, x, _, _, hatX, hxEq, _, _, hlvls, _⟩ := hperCtor j hj_xs
    have hxAt : xs[j]'hj_xs = x := Option.some.inj ((List.getElem?_eq_getElem hj_xs).symm.trans hatX)
    have h1 := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans (hctorsAt j hj_xs))
    have hx_lvls : x.lvls = nl := by rw [hxEq]; exact hlvls
    rw [h1, hxAt]; exact congrArg List.range hx_lvls
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hj_xs : j < xs.length := by omega
    obtain ⟨ct, x, _, _, hatX, _, _, _, _, _, _, _, hlbd, _⟩ := hperCtor j hj_xs
    have hxAt : xs[j]'hj_xs = x := Option.some.inj ((List.getElem?_eq_getElem hj_xs).symm.trans hatX)
    have h1 := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans (hctorsAt j hj_xs))
    rw [h1, hxAt]; exact hlbd
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hj_xs : j < xs.length := by omega
    obtain ⟨ct, x, _, _, hatX, _, _, _, _, _, _, _, _, hfv, _⟩ := hperCtor j hj_xs
    have hxAt : xs[j]'hj_xs = x := Option.some.inj ((List.getElem?_eq_getElem hj_xs).symm.trans hatX)
    have h1 := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans (hctorsAt j hj_xs))
    rw [h1, hxAt]; exact hfv
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hj_xs : j < xs.length := by omega
    obtain ⟨ct, x, _, _, hatX, hxEq, _, _, hlvls, _, _, _, _, _, hrawLp, _⟩ := hperCtor j hj_xs
    have hxAt : xs[j]'hj_xs = x := Option.some.inj ((List.getElem?_eq_getElem hj_xs).symm.trans hatX)
    have h1 := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans (hctorsAt j hj_xs))
    have hx_lvls : x.lvls = nl := by rw [hxEq]; exact hlvls
    rw [h1, hxAt]
    change x.type.allLevelParamsDefined (List.range x.lvls) = true
    rw [hx_lvls]; exact hrawLp
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hj_xs : j < xs.length := by omega
    obtain ⟨ct, x, _, _, hatX, hxEq, _, _, _, _, _, hnfLt, _⟩ := hperCtor j hj_xs
    have hxAt : xs[j]'hj_xs = x := Option.some.inj ((List.getElem?_eq_getElem hj_xs).symm.trans hatX)
    have h1 := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans (hctorsAt j hj_xs))
    have hx_f : x.fields = ct.fields.toNat := by rw [hxEq]; rfl
    rw [h1, hxAt]; exact hx_f ▸ hnfLt

/-- Extract `SharedStructDomsJ rulesJ cS.env fvsP tfvs nP` from `KernelCheck::check_param_agreement`
at any `ScopedCtx` (no `[TableKeyed]`). -/
theorem sharedStructDomsJ_of_check_param_agreement_scoped {cS : Core.ScopedCtx}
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
    check_param_agreement_scoped_spec_unkeyed (c := cS) (by omega) hrc hef hlf.toScopedLoadBase
      (Core.ScopedCoreFacts.fires ⟨hef, hlf⟩) hgood hta.toTm htb.toTm ev
  exact hshared.toSharedPins hopT hopC hstT hstC hclosed

/-- Unconditional member-level `DeclCtorsRunJ rulesJ` under `Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env`
(no `[TableKeyed]`). -/
theorem declCtorsRunJ_of_readsBlock_and_guards_stagedOver
    {E₀ : Ixon.Env} {t : RoleTable} {lim : Option Nat} {env env₁ : Env .anon}
    {calls csCtors csGuards : List (Call F)} {b₀ bRec : ByteAddr}
    {ptrBlk rcCtors blockArgCtors rCtors : SourceValue F} {startCtors stopCtors : Heap F}
    {rcGuards blockArgGuards membersArg nlArg indTy lvl0 isUnsafe rGuards : SourceValue F}
    {startGuards stopGuards : Heap F}
    {data : List Declared.Member} {es : List Declared.Eliminator}
    {idx nP nl : Nat} {mem : Declared.Member}
    {resSort ind_lvl : KLevel} {isProp large : Bool} {cvTa : ConstantVal .anon}
    (ht : t.check = .ok ())
    (hext : EnvExt env env₁)
    (hused_rec : ∀ src, recordOf E₀ (ixAddr b₀) = some src → Decl.UsedRefsStored t env src)
    (hblockStored_rec : ∀ src ms, recordOf E₀ (ixAddr b₀) = some src → src.info = .muts ms →
      ∀ x ∈ Ingress.blockRecurAddrs (ixAddr b₀) ms.toList, ∃ ci, env₁.find? (Core.keyOf t x) = some ci)
    (hstore : LoadedReads.RunStore calls E₀)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk data es)
    (helim : DeclaredElimination data es)
    (hmatch : ∀ m u delta, data[0]? = some m →
      EndsAt (m.raw.params + m.raw.indices) m.type u →
      (delta == (1 : Nat)) = u.isNeverZero →
      large = (delta == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ resSort = Level.eval φ u)
    (hidx_lt : idx < 72057594037927936)
    (hmem : data[idx]? = some mem)
    (hkey : (Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env).κ (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name)
    (hnP : ∀ m0, data[0]? = some m0 → nP = m0.raw.params)
    (hnl : ∀ m0, data[0]? = some m0 → nl = m0.raw.lvls)
    (hnl_lt : nl < 4294967296)
    (hnP_lt : nP < 72057594037927936)
    (hnIdx_lt : mem.shape.nIdx < 72057594037927936)
    (hnc_lt : mem.shape.ctors.length < 72057594037927936)
    (hlveq : Core.LvEq resSort ind_lvl)
    (hisProp : isProp = (Level.isEquiv resSort .zero == some true))
    (hfresh_ctors : ∀ c ∈ mem.shape.ctors, env₁.find? c.1.name = none)
    (hbasis_ctors : ∀ c ∈ mem.shape.ctors, reservedBasisNames.contains c.1.name = false)
    (hshape_ctors : ∀ c ∈ mem.shape.ctors, c.1.name.isProjFnShape = false)
    (hrcCtors : Core.RCRep t lim startCtors rcCtors)
    (hbpCtors : Bytes.RepAddressRef addrTy startCtors b₀ blockArgCtors)
    (hsubCtors : ∀ cl ∈ csCtors, cl ∈ calls)
    (evCtors : ObsFn W "KernelCheck::check_modeled_ctors"
      [rcCtors, .field (nP : F), .field (mem.shape.nIdx : F), .field (mem.shape.ctors.length : F),
        .field (nl : F), blockArgCtors, .field (idx : F), .field 0, .field 0]
      startCtors rCtors stopCtors csCtors)
    (hrcGuards : Core.RCRep t lim startGuards rcGuards)
    (hbpGuards : Bytes.RepAddressRef addrTy startGuards b₀ blockArgGuards)
    (hIndTy : Decl.TmExact (Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env).κ 0 (fun _ => default)
      startGuards 0 cvTa.type indTy)
    (hLvl0 : KernelLevels.RepKLevel startGuards ind_lvl lvl0)
    (hTaOpen : ∃ tfvs trest, openPisAtFvars nP cvTa.type 0 = some (tfvs, trest))
    (hsubGuards : ∀ cl ∈ csGuards, cl ∈ calls)
    (evGuards : ObsFn W "KernelModeled::check_modeled_ctor_guards"
      [rcGuards, blockArgGuards, .field (idx : F), .field (mem.shape.ctors.length : F), .field 0,
        membersArg, nlArg, .field (nP : F), indTy, lvl0, isUnsafe]
      startGuards rGuards stopGuards csGuards)
    (hef : Core.CoreEnvFacts ⟨E₀, env₁, t, lim⟩)
    (hlf : Core.ScopedLoadFacts (Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env))
    (hgood : Core.Good ⟨E₀, env₁, t, lim⟩ calls) :
    ∃ (ctorsA : List (ConstantVal .anon × Nat)) (sortss : List (List Level)),
      ctorsA.length = mem.shape.ctors.length ∧
      sortss.length = mem.shape.ctors.length ∧
      (∀ src ms, Ix.Cert.recordAt E₀ (ixAddr b₀) = some src → src.info = .muts ms →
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
        CtorSpecJ env₁ env₁ mem.shape.cvT.name (List.range nl) nP mem.shape.nIdx
          resSort isProp large c.1 c.2 cvTa cvCa sorts) ∧
      DeclCtorsRunJ rulesJ env₁ env₁ mem.shape.cvT.name (List.range nl) nP
        mem.shape.nIdx resSort isProp large cvTa mem.shape.ctors ctorsA sortss := by
  classical
  let cS₁ := Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env
  have hall : ∀ cl, cS₁.allowed cl := fun _ => trivial
  obtain ⟨ctorsA, hloads, hcanonMem, hnoTopLoads, hlpsC, hlbdC, hfvC, hrawLpC, hnFC⟩ :=
    modeledMemberCtorLoads_of_readsBlock_stagedOver (lim := lim) ht hext hused_rec hblockStored_rec
      hstore hgood.2 hread hidx_lt hmem hnP hnl hnc_lt hbpCtors hsubCtors evCtors
  have hkey' : cS₁.κ (Core.iprjAddr (ixAddr b₀) (ZMod.val (idx : F))) = mem.shape.cvT.name := by
    rwa [Ingress.val_cast_u56_ing hidx_lt]
  have hexAll := extract_member_ctors_of_check_modeled_ctors (cS := cS₁) (b₀ := b₀)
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
        CtorSpecJ env₁ env₁ mem.shape.cvT.name (List.range nl) nP mem.shape.nIdx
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
    have htmCtyPa : Decl.TmExact cS₁.κ 0 (fun _ => default) guard.paBefore 0 cvCa.type guard.cty := by
      have h0 := (hv'.2.2.2 0 (fun _ => default)).mono guard.afterToPa
      rwa [hlps_ca, Decl.posOf_range] at h0
    have hgPa : Core.CoreGood cS₁ guard.paCalls :=
      Core.CoreGood.ofRaw (hgood.sub guard.paSubset) (fun cl _ => hall cl)
    have hsharedJ : SharedStructDomsJ rulesJ env₁ fvsP₀ tfvs₀ nP :=
      sharedStructDomsJ_of_check_param_agreement_scoped hnP_lt (hrcGuards.mono extStartPa) hef hlf hgPa
        (hIndTy.mono extStartPa) htmCtyPa guard.paRun hopT₀ hopP₀ hstT₀ hstripP hCaClosed
    have extPaFu : Heap.Extends guard.paBefore guard.paAfter := guard.paRun.heap_extends
    have htmCtyFu : Decl.TmExact cS₁.κ 0 (fun _ => default) guard.paAfter 0 cvCa.type guard.cty :=
      htmCtyPa.mono extPaFu
    have hntFu : Decl.NoTopLetSpine (nP + c.2) guard.paAfter guard.cty :=
      (hnoTopLoads j hj c hc guard.blockArg guard.ptr guard.before guard.after guard.loadCalls
        guard.loadSubset guard.blockRep guard.loaded _ _ _ _ _ _ _ _ guard.tag).mono
        (guard.afterToPa.trans extPaFu)
    have hgFu : Core.CoreGood cS₁ guard.fuCalls :=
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
      CtorSpecJ env₁ env₁ mem.shape.cvT.name (List.range nl) nP mem.shape.nIdx
        resSort isProp large c.1 c.2 cvTa cvCa sorts := by
    intro j hj
    have hp := hperSpec j hj
    let c₀ := Classical.choose hp
    let cvCa₀ := Classical.choose (Classical.choose_spec hp)
    let sorts₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hp))
    obtain ⟨hc₀, hcA₀, hspec₀⟩ :=
      show mem.shape.ctors[j]? = some c₀ ∧
        ctorsA[j]? = some (cvCa₀, c₀.2) ∧
        CtorSpecJ env₁ env₁ mem.shape.cvT.name (List.range nl) nP mem.shape.nIdx
          resSort isProp large c₀.1 c₀.2 cvTa cvCa₀ sorts₀ from
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp))
    have hsAt : sortss[j]? = some sorts₀ := by
      rw [List.getElem?_eq_getElem (by simp [sortss]; exact hj)]
      simp only [sortss, List.getElem_map, List.getElem_finRange]
      rfl
    exact ⟨c₀, cvCa₀, sorts₀, hc₀, hcA₀, hsAt, hspec₀⟩
  exact ⟨ctorsA, sortss, hloads.1, by simp [sortss], hcanonMem, hspecs,
    declCtorsRunJ_rulesJ hloads.1 (by simp [sortss]) hspecs⟩

/-- Unconditional block-level `BlockCtorsRunJ rulesJ` under `Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env`
(no `[TableKeyed]`), returning `CtorCanonAlignedAt` for all constructors. -/
theorem blockCtorsRunJ_of_readsBlock_and_guards_stagedOver
    {E₀ : Ixon.Env} {t : RoleTable} {lim : Option Nat} {env env₁ : Env .anon}
    {calls : List (Call F)} {b₀ bRec : ByteAddr} {ptrBlk : SourceValue F}
    {data : List Declared.Member} {es : List Declared.Eliminator}
    {p : BlockParts .anon} {cvTas : List (ConstantVal .anon)} {nl : Nat}
    {ind_lvl : KLevel}
    (ht : t.check = .ok ())
    (hext : EnvExt env env₁)
    (hused_rec : ∀ src, recordOf E₀ (ixAddr b₀) = some src → Decl.UsedRefsStored t env src)
    (hblockStored_rec : ∀ src ms, recordOf E₀ (ixAddr b₀) = some src → src.info = .muts ms →
      ∀ x ∈ Ingress.blockRecurAddrs (ixAddr b₀) ms.toList, ∃ ci, env₁.find? (Core.keyOf t x) = some ci)
    (hstore : LoadedReads.RunStore calls E₀)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk data es)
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
    (hef : Core.CoreEnvFacts ⟨E₀, env₁, t, lim⟩)
    (hlf : Core.ScopedLoadFacts (Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env))
    (hgood : Core.Good ⟨E₀, env₁, t, lim⟩ calls)
    (hmembers : ∀ idx < p.members.length,
      ∃ (mem : Declared.Member) (cvTa : ConstantVal .anon)
        (rcCtors blockArgCtors rCtors : SourceValue F) (startCtors stopCtors : Heap F)
        (csCtors : List (Call F))
        (rcGuards blockArgGuards membersArg nlArg indTy lvl0 isUnsafe rGuards : SourceValue F)
        (startGuards stopGuards : Heap F) (csGuards : List (Call F)),
        data[idx]? = some mem ∧
        cvTas[idx]? = some cvTa ∧
        idx < 72057594037927936 ∧
        (Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env).κ (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name ∧
        mem.shape.nIdx < 72057594037927936 ∧
        mem.shape.ctors.length < 72057594037927936 ∧
        (∀ c ∈ mem.shape.ctors, env₁.find? c.1.name = none) ∧
        (∀ c ∈ mem.shape.ctors, reservedBasisNames.contains c.1.name = false) ∧
        (∀ c ∈ mem.shape.ctors, c.1.name.isProjFnShape = false) ∧
        Core.RCRep t lim startCtors rcCtors ∧
        Bytes.RepAddressRef addrTy startCtors b₀ blockArgCtors ∧
        (∀ cl ∈ csCtors, cl ∈ calls) ∧
        ObsFn W "KernelCheck::check_modeled_ctors"
          [rcCtors, .field (p.nP : F), .field (mem.shape.nIdx : F), .field (mem.shape.ctors.length : F),
            .field (nl : F), blockArgCtors, .field (idx : F), .field 0, .field 0]
          startCtors rCtors stopCtors csCtors ∧
        Core.RCRep t lim startGuards rcGuards ∧
        Bytes.RepAddressRef addrTy startGuards b₀ blockArgGuards ∧
        Decl.TmExact (Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env).κ 0 (fun _ => default)
          startGuards 0 cvTa.type indTy ∧
        KernelLevels.RepKLevel startGuards ind_lvl lvl0 ∧
        (∃ tfvs trest, openPisAtFvars p.nP cvTa.type 0 = some (tfvs, trest)) ∧
        (∀ cl ∈ csGuards, cl ∈ calls) ∧
        ObsFn W "KernelModeled::check_modeled_ctor_guards"
          [rcGuards, blockArgGuards, .field (idx : F), .field (mem.shape.ctors.length : F), .field 0,
            membersArg, nlArg, .field (p.nP : F), indTy, lvl0, isUnsafe]
          startGuards rGuards stopGuards csGuards) :
    ∃ (ctorsAs : List (List (ConstantVal .anon × Nat))) (sortsss : List (List (List Level))),
      BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas)
        ctorsAs sortsss ∧
      CtorCanonAlignedAt E₀ (ixAddr b₀) data ctorsAs := by
  classical
  have hperMem : ∀ idx (hidx : idx < p.members.length),
      ∃ (ms : MemberShape .anon) (cvTa : ConstantVal .anon)
        (ctorsA : List (ConstantVal .anon × Nat)) (sortss : List (List Level)),
        p.members[idx]? = some ms ∧
        cvTas[idx]? = some cvTa ∧
        ctorsA.length = ms.ctors.length ∧
        sortss.length = ms.ctors.length ∧
        (∀ src ms', Ix.Cert.recordAt E₀ (ixAddr b₀) = some src → src.info = .muts ms' →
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
            CtorSpecJ env₁ env₁ ms.cvT.name p.lps p.nP ms.nIdx
              p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts := by
    intro idx hidx
    obtain ⟨mem, cvTa, rcCtors, blockArgCtors, rCtors, startCtors, stopCtors, csCtors,
      rcGuards, blockArgGuards, membersArg, nlArg, indTy, lvl0, isUnsafe, rGuards,
      startGuards, stopGuards, csGuards,
      hmem, hcvTa, hidxLt, hkey, hnIdx, hncLt, hfresh, hbasis, hshape,
      hrcC, hbpC, hsubC, evC, hrcG, hbpG, hIndTy, hLvl0, hTaOpen, hsubG, evG⟩ :=
      hmembers idx hidx
    obtain ⟨ctorsA, sortss, hlenA, hlenS, hcanonM, hspecs, _⟩ :=
      declCtorsRunJ_of_readsBlock_and_guards_stagedOver ht hext hused_rec hblockStored_rec hstore
        hread helim hmatch hidxLt hmem hkey hnP hnl hnl_lt hnP_lt hnIdx hncLt hlveq hisProp
        hfresh hbasis hshape hrcC hbpC hsubC evC hrcG hbpG hIndTy hLvl0 hTaOpen
        hsubG evG hef hlf hgood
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
        (∀ src ms', Ix.Cert.recordAt E₀ (ixAddr b₀) = some src → src.info = .muts ms' →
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
            CtorSpecJ env₁ env₁ ms.cvT.name p.lps p.nP ms.nIdx
              p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts from
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp)))
    have hcaAt : ctorsAs[idx]? = some ctorsA := by
      rw [List.getElem?_eq_getElem (by simp [ctorsAs]; exact hidx)]
      simp only [ctorsAs, List.getElem_map, List.getElem_finRange]
      rfl
    have hsAt : sortsss[idx]? = some sortss := by
      rw [List.getElem?_eq_getElem (by simp [sortsss]; exact hidx)]
      simp only [sortsss, List.getElem_map, List.getElem_finRange]
      rfl
    exact ⟨ms, cvTa, ctorsA, sortss, hms, hcvTa, hcaAt, hsAt, hlenA, hlenS, hspecs⟩
  · intro src ms' hrec' hshape' i hi hiC ind hmsI j hj hjC ct hct
    have hiP : i < p.members.length := by rw [hpMembers, List.length_map]; exact hi
    have hp := hperMem i hiP
    let ms := Classical.choose hp
    let cvTa := Classical.choose (Classical.choose_spec hp)
    let ctorsA := Classical.choose (Classical.choose_spec (Classical.choose_spec hp))
    let sortss := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp)))
    obtain ⟨hms, _, _, _, hcanonM, _⟩ :=
      show p.members[i]? = some ms ∧
        cvTas[i]? = some cvTa ∧
        ctorsA.length = ms.ctors.length ∧
        sortss.length = ms.ctors.length ∧
        (∀ src ms', Ix.Cert.recordAt E₀ (ixAddr b₀) = some src → src.info = .muts ms' →
          ∀ ind, ms'[i]? = some (.indc ind) →
          ∀ j (hj : j < ms.ctors.length) (hjA : j < ctorsA.length) (ct : Ixon.Constructor),
            ind.ctors[j]? = some ct →
            canonBinderAnn src ct.lvls.toNat
              (((Ingress.mutsRootOffset ms'.toList i : Nat) : F) + 1 + (j : F))
              ct.typ (ms.ctors[j]'hj).1.type =
              some (ctorsA[j]'hjA).1.type) ∧
        ∀ j < ms.ctors.length,
          ∃ c cvCa sorts,
            ms.ctors[j]? = some c ∧
            ctorsA[j]? = some (cvCa, c.2) ∧
            sortss[j]? = some sorts ∧
            CtorSpecJ env₁ env₁ ms.cvT.name p.lps p.nP ms.nIdx
              p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts from
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp)))
    have hmsEq : ms = (data[i]'hi).shape := by
      have h1 : p.members[i]? = some (data[i]'hi).shape := by
        rw [hpMembers, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
      exact Option.some.inj (hms.symm.trans h1)
    have hctorsAtI : ctorsAs[i]'hiC = ctorsA := by
      simp only [ctorsAs, List.getElem_map, List.getElem_finRange]
      rfl
    have hjM : j < ms.ctors.length := hmsEq ▸ hj
    have hjA : j < ctorsA.length := hctorsAtI ▸ hjC
    have hres := hcanonM src ms' hrec' hshape' ind hmsI j hjM hjA ct hct
    simpa only [hmsEq, hctorsAtI] using hres

/-- **Unconditional Stage 2 + Stage 2→3 load lift directly from `Decl.UniformPrefixInv` and
Stage 1 outputs** (no `[TableKeyed]`). Produces `ctorsAs`, `sortsss`, `BlockCtorsRunJ`,
`CtorCanonAlignedAt`, `EnvExt env₁ env_ctors`, `Core.CoreEnvFacts ⟨E₀, env_ctors, t, lim⟩`,
and `ScopedLoadFactsPerm (Core.Ctx.stagedOver ⟨E₀, env_ctors, t, lim⟩ env)`. -/
theorem stage2_stagedOver_uncond
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat} {env : Env .anon}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator} {delta : Nat}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon} {cvTas : List (ConstantVal .anon)}
    (hUp : Decl.UniformPrefixInv.{u} E₀ t lim env)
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
    (ht : t.check = .ok ())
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
    (hparts : blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀)
    (hInd : BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀)
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env) cvTas p₁)
    (hformerAligned : FormerCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) cvTas)
    (hpMembers : p₀.members = (m0 :: dataRest).map Member.shape)
    (hpNP : p₀.nP = m0.raw.params)
    (hpLps : p₀.lps = List.range m0.raw.lvls)
    (hpLarge : p₀.large = (delta == 1))
    (hcvLen : cvTas.length = (p₀.complete p₁).members.length)
    (hef₁ : Core.CoreEnvFacts ⟨E₀, consBlockInds p₁ (blockRawRec p₀) cvTas 0 env, t, lim⟩)
    (hlf₁ : Core.ScopedLoadFacts
      (Core.Ctx.stagedOver ⟨E₀, consBlockInds p₁ (blockRawRec p₀) cvTas 0 env, t, lim⟩ env))
    (hused : Decl.UsedRefsStored t env c)
    (hmarkFresh : ∀ j < (m0 :: dataRest).length,
      env.find? (Core.keyOf t (Core.projMarker (Core.iprjAddr (ixAddr b₀) j))) = none) :
    let isRec := blockRawRec p₀
    let env₁ := consBlockInds p₁ isRec cvTas 0 env
    let p := p₀.complete p₁
    ∃ (ctorsAs : List (List (ConstantVal .anon × Nat))) (sortsss : List (List (List Level))),
      BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss ∧
      CtorCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) ctorsAs ∧
      let env_ctors := consBlockCtors p.nP ctorsAs env₁
      EnvExt env₁ env_ctors ∧
      Core.CoreEnvFacts ⟨E₀, env_ctors, t, lim⟩ ∧
      ScopedLoadFactsPerm (Core.Ctx.stagedOver ⟨E₀, env_ctors, t, lim⟩ env) := by
  let isRec := blockRawRec p₀
  let env₁ := consBlockInds p₁ isRec cvTas 0 env
  let p := p₀.complete p₁
  let cS₁ := Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env
  have htwf : t.wf = true := hUp.envInv.tableWf
  have hrecA' : recordOf E₀ (ixAddr b₀) = some c := hb₀ ▸ hrecA
  have hmembersA' : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr (ixAddr b₀) i m) = some (memberProjection (ixAddr b₀) i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr (ixAddr b₀) i j) = some (constructorProjection (ixAddr b₀) i j) := by
    simpa only [hb₀] using hmembersA
  -- Stage 1 trace outputs (`runPeers`, `repXs₁`, `hlvl0`, `hrc₁`, `hdecl`)
  obtain ⟨_, csPeers, _, _, h₁, h₁', _, _, _, _, _, _,
    rc₁, typeAddrs, nl₁, lvl0, outPeers, ℓ0, bytes, src, ms, inds, xs, blob,
    _, hrc₁, hlvl0, _, unique, cover, hash, owner, decoded, shape, small, order, projected,
    _, _, repXs₁, xsLen, xsNames, _, _, insidePeers, runPeers, hdecl, _⟩ :=
    ordinaryStage1_discharge htrace hrecA hS hbound ht hfreshA hb₀ hread p₀
      hparts hpMembers hpNP hpLps hpLarge
  have hsrcEq : src = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA') hash owner decoded
  subst src
  -- Stage 2 trace outputs (`hmatch`, `hnl_lt`, `hnP_lt`, `hisProp`, and `check_modeled_ctors` per member)
  obtain ⟨_, hmatch, hnl_lt, hnP_lt, _, hisProp, hmembersUnres⟩ :=
    ordinaryStage2_discharge htrace hrecA hFamRec hS hbound ht htwf hmembersA hb₀ hbRec hfreshA
      hread helim hdelta he0 hparts hInd hformerAligned hpMembers hpNP hpLps hpLarge hcvLen
  -- Prefix extension `env → env₁` and `blockRecurAddrs` stored in `env₁`
  obtain ⟨_, ⟨s0, ss0, hp1Eq⟩, hcvNames, hfreshAndShape⟩ := blockIndsRunJ_freshAt hInd
  have hpMembersP : p.members = (m0 :: dataRest).map Member.shape := by
    simp only [p, BlockParts.complete_members, hp1Eq, BlockShape.withSorts_members]; exact hpMembers
  have hpLpsP : p.lps = List.range m0.raw.lvls := by
    simpa [p, BlockParts.complete, hp1Eq, BlockShape.withSorts, BlockShape.lps] using hpLps
  have hpNPP : p.nP = m0.raw.params := by
    simp only [p, BlockParts.complete_nP, hp1Eq, BlockShape.withSorts_nP]; exact hpNP
  have hcvLenData : cvTas.length = (m0 :: dataRest).length := by
    rw [hcvLen, hpMembersP, List.length_map]
  have hcvFresh : ∀ cv ∈ cvTas, env.find? cv.name = none := fun cv hcv => (hfreshAndShape cv hcv).1
  have hcvNt : ∀ cv ∈ cvTas, ∀ T : KKey, cv.name ≠ projTableName T := by
    intro cv hcv T heq
    have hsf := (hfreshAndShape cv hcv).2
    rw [heq] at hsf; unfold projTableName auxKey at hsf; cases hsf
  have hext₁ : EnvExt env env₁ := envExt_consBlockInds_of_fresh hcvFresh hcvNt
  obtain ⟨_, _, _, hresM0, _, hresC0, _⟩ := blockShape?_inv (blockParts?_inv hparts)
  have hresC_mem : ∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors, reservedBasisNames.contains ct.key = false := by
    intro m hm ct hct
    have hms : m.shape ∈ p₀.members := by rw [hpMembers]; exact List.mem_map_of_mem hm
    have hcAll : (ct.cv, ct.raw.fields) ∈ p₀.allCtors := by
      unfold BlockShape.allCtors
      exact List.mem_flatten.mpr ⟨m.shape.ctors, List.mem_map_of_mem hms, List.mem_map.mpr ⟨ct, hct, rfl⟩⟩
    exact (hresC0 _ hcAll).2
  obtain ⟨_, _, hmemBds⟩ :=
    stage2_member_bounds_and_traces htrace hrecA hS hbound hresC_mem hb₀ hread
  have hcvNamesData : cvTas.map (·.name) = (m0 :: dataRest).map Member.key := by
    rw [hcvNames]; change p₀.members.map (·.cvT.name) = _; rw [hpMembers, List.map_map]; rfl
  have hmemAddr : ∀ j (hj : j < cvTas.length),
      (cvTas[j]'hj).name = Core.keyOf t (Core.iprjAddr (ixAddr b₀) j) := by
    intro j hj
    have hjD : j < (m0 :: dataRest).length := hcvLenData ▸ hj
    have h0 := congrArg (fun l => l[j]?) hcvNamesData
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjD,
      Option.map_some, Option.some.injEq] at h0
    have hkeyEq : keyOf t (Core.iprjAddr (ixAddr b₀) j) = ((m0 :: dataRest)[j]'hjD).key :=
      (hmemBds j hjD).2.1
    rw [h0, ← hkeyEq]
    exact (LoadedReads.keyOf_eq t _).symm
  obtain ⟨hends, _, hmemLt, hctorLt, hrecLt, _⟩ :=
    readsBlock_syntactic_facts htrace hrecA hFamRec hS hbound ht hb₀ hbRec hread
  have hblockNd := declaredBlock_names_nodup htwf hread hrecA' (hbRec ▸ hFamRec)
    hmemLt hctorLt hrecLt hmembersA'
  have hndCv : (cvTas.map (·.name)).Nodup := by
    rw [hcvNamesData]
    unfold Declared.block at hblockNd
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
    simpa [List.map_map, Function.comp_def, ConstantInfo.name, ConstantInfo.toConstantVal, Member.cv]
      using hblockNd.1.1
  obtain ⟨addedInd, hEnv₁Eq, hAddedIndNames, _, hAddedIndMem⟩ :=
    consBlockInds_append p₁ isRec cvTas 0 env
  have hndAddedInd : (addedInd.map (·.name)).Nodup := by
    rw [hAddedIndNames]; exact List.nodup_reverse.mpr hndCv
  have hindcs : ∀ m' ∈ ms.toList, ∃ ind', m' = .indc ind' := by
    intro m' hm'; rw [order] at hm'
    obtain ⟨ind', _, rfl⟩ := List.mem_map.mp hm'; exact ⟨ind', rfl⟩
  have hmsSize : ms.size = (m0 :: dataRest).length := by
    obtain ⟨srcR, msR, _, indsR, _, _, _, _, _, _, _, hsrcR, hmutsR, _, horderR,
      _, _, _, _, _, _, _, _, _, _, hdeclR, _, _, _, _, _⟩ := hread
    have h1 : srcR = c := Option.some.inj (hsrcR.symm.trans hrecA')
    subst srcR
    have h2 : msR = ms := Ixon.ConstantInfo.muts.inj (hmutsR.symm.trans shape)
    subst msR
    have h3 : indsR.length = (m0 :: dataRest).length := declaredMembers_length_eq hdeclR
    have h4 : ms.size = indsR.length := by have := congrArg List.length horderR; simpa using this
    exact h4.trans h3
  have hblockStored₁ : ∀ x ∈ Ingress.blockRecurAddrs (ixAddr b₀) ms.toList,
      ∃ ci, env₁.find? (Core.keyOf t x) = some ci :=
    blockRecurAddrs_stored_of_consBlockInds (hcvLenData.trans hmsSize.symm) hindcs hmemAddr
  have hused_rec : ∀ src', recordOf E₀ (ixAddr b₀) = some src' → Decl.UsedRefsStored t env src' := by
    intro src' hrc'
    have hEq := Option.some.inj (hrc'.symm.trans hrecA')
    subst hEq; exact hused
  have hblockStored_rec : ∀ src' ms', recordOf E₀ (ixAddr b₀) = some src' → src'.info = .muts ms' →
      ∀ x ∈ Ingress.blockRecurAddrs (ixAddr b₀) ms'.toList, ∃ ci, env₁.find? (Core.keyOf t x) = some ci := by
    intro src' ms' hrc' hsh'
    have h1 := Option.some.inj (hrc'.symm.trans hrecA'); subst h1
    have h2 := Ixon.ConstantInfo.muts.inj (hsh'.symm.trans shape); subst h2
    exact hblockStored₁
  have hgood₁_raw : Core.Good ⟨E₀, env₁, t, lim⟩ calls := ⟨hnoCol, hbound⟩
  have hgood₁ : Core.CoreGood cS₁ calls := Core.CoreGood.ofRaw hgood₁_raw (fun _ _ => trivial)
  have hrecA_tr : recordOf E₀ (ixAddr htrace.b₀) = some c := by rw [htrace.ownerEq]; exact hrecA
  have hb₀TrEq : ixAddr htrace.b₀ = ixAddr b₀ := htrace.ownerEq.trans hb₀.symm
  have horigRows := originalRows hbound htrace.subFam
    (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.obsFam
  have hchkOrig := OriginalRows.checked hbound horigRows unique
  obtain ⟨_, cA, msA, _, _, _, hashA, keyA, deA, mutsA, _, _, _, everyA⟩ := hchkOrig
  have hcAEq : cA = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hashA keyA deA
  subst cA
  have hmsAEq : msA = ms := Ixon.ConstantInfo.muts.inj (mutsA.symm.trans shape)
  subst msA
  have hreadMemberBounds : ∀ j (hj : j < (m0 :: dataRest).length) (ind : Ixon.Inductive),
      ms[j]? = some (.indc ind) →
      ((m0 :: dataRest)[j]'hj).type.looseBVarsBounded 0 = true ∧
      ((m0 :: dataRest)[j]'hj).type.allLevelParamsDefined (List.range ind.lvls.toNat) = true := by
    intro j hj ind hmsJ
    obtain ⟨srcR, msR, _, indsR, _, _, _, _, _, _, _, hsrcR, hmutsR, _, horderR,
      _, _, _, _, _, _, _, _, _, _, hdeclR, _, _, _, _, _⟩ := hread
    have h1 : srcR = c := Option.some.inj (hsrcR.symm.trans hrecA'); subst srcR
    have h2 : msR = ms := Ixon.ConstantInfo.muts.inj (hmutsR.symm.trans shape); subst msR
    have hindJ : indsR[j]? = some ind := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map] at hmsJ
      cases hi : indsR[j]? with
      | none => rw [hi] at hmsJ; cases hmsJ
      | some ind' =>
        rw [hi] at hmsJ
        simp only [Option.map_some, Option.some.injEq, Ixon.MutConst.indc.injEq] at hmsJ
        subst hmsJ; rfl
    obtain ⟨indTy, xsM, hmAt, hreadM, _⟩ := hdeclR.atMember hindJ
    rw [Nat.zero_add] at hmAt
    have hmEq : (m0 :: dataRest)[j]'hj = Declared.fromRecord t (ixAddr b₀) j ind indTy xsM :=
      Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hmAt)
    have htyEq : ((m0 :: dataRest)[j]'hj).type = indTy := by rw [hmEq]; rfl
    obtain ⟨declaredJ, _, _, _, hreadOrig, hbdOrig, hdefOrig, _⟩ :=
      (everyA j ind hmsJ).former ht hS.blobs hbound
    rw [hb₀TrEq] at hreadOrig
    have hEqRead : declaredJ = indTy := Except.ok.inj (hreadOrig.symm.trans hreadM)
    rw [htyEq, ← hEqRead]
    exact ⟨hbdOrig, hdefOrig⟩
  -- `Core.LvEq p.resSort ℓ0` via `peers_agree_visits` at slot 0 under `cS₁`
  have hlveq0 : Core.LvEq p.resSort ℓ0 := by
    obtain ⟨u0, hend0⟩ := hends m0 (List.mem_cons_self ..)
    obtain ⟨ind0, h0Ind, h0np, _, h0Raw, h0Read⟩ := hdecl 0 (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero] at h0Raw h0Read
    have h0Ms : ms[0]? = some (.indc ind0) := by
      rw [← Array.getElem?_toList, order, List.getElem?_map, h0Ind]; rfl
    have h0LtXs : 0 < xs.length := by rw [xsLen, hmsSize]; exact Nat.zero_lt_succ _
    have hxs0 : xs[0]? = some (xs[0]'h0LtXs) := List.getElem?_eq_getElem h0LtXs
    have hvisit0 := peers_agree_visits hbound repXs₁ insidePeers runPeers 0 (xs[0]'h0LtXs) hxs0
    obtain ⟨ptr0, h0v, mHeap0, x0, data0, recAddr0, blobs0, sub0, ty0, np0, ni0, _, _, _, _,
      paEnd0, n0, sortStart0, sortEnd0, lvl0', sortCalls0, eqCalls0, _,
      ext₀0, haddrA0, hgetCi0, inside0, hashed0, loc0, parse0, blobsHashed0, raw0, loaded0,
      extPa0, _, opAdd0, hsortNil0, sortSub0, evSort0, eqSub0, evEq0⟩ := hvisit0
    have haddr0 : ixAddr (xs[0]'h0LtXs) = _root_.Address.blake3Pure (Ixon.serConstant (memberProjConst b₀ 0)) := by
      have h0 := congrArg (fun l => l[0]?) xsNames
      rw [List.getElem?_map, hxs0, List.getElem?_mapIdx, Array.getElem?_toList, h0Ms] at h0
      simpa [memberProjConst, Core.Specs.Callees.memberProjInfo, Core.projAddr] using Option.some.inj h0
    have hexp0 : Hashed calls (Ixon.serConstant (memberProjConst b₀ 0)) := by
      simpa [memberProjConst, Core.Specs.Callees.memberProjInfo] using projected 0 (.indc ind0) h0Ms
    have hsame0 := same_bytes_so unique (Core.hashed_mono inside0 hashed0) hexp0 (loc0.trans haddr0)
    subst data0
    have hrec0Eq := Except.ok.inj (parse0.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf_so b₀ 0)))
    subst recAddr0
    simp only [Ingress.GetCIRawResult, memberProjConst] at raw0
    obtain ⟨-, pay0, c'0, ms'0, ind'0, v0, inCall0, key0, de0, _, info0, mem0, act0, rep0⟩ := raw0
    have hsb0 := same_bytes_so unique (Core.hashed_mono inside0 inCall0) hash (key0.trans owner.symm)
    subst pay0
    have ec0 := Except.ok.inj (de0.symm.trans decoded); subst c'0
    have em0 := Ixon.ConstantInfo.muts.inj (info0.symm.trans shape); subst ms'0
    have h064 : (0 : Nat).toUInt64.toNat = 0 := by decide
    rw [h064, Array.getElem?_toList, h0Ms] at mem0
    have ei0 := Ixon.MutConst.indc.inj (Option.some.inj mem0); subst ind'0
    have ev0 := Except.ok.inj (act0.symm.trans loaded0); subst v0
    rw [h064] at rep0
    obtain ⟨hl0, hp0, hi0, _, _, tyPtr0, _, _, _, _, shapeV0, rawExpr0⟩ := rep0
    have fields0 := (Aiur.Value.construct.inj shapeV0).2.2
    simp only [List.cons.injEq] at fields0
    obtain ⟨_, sameTy0, sameNp0, sameNi0, _⟩ := fields0
    subst tyPtr0 np0 ni0
    have covered0 : ∀ y bs, (y, bs) ∈ blobs0 → blob y = some bs := by
      intro y bs hmem
      obtain ⟨hhash, haddr⟩ := blobsHashed0 (y, bs) hmem
      have eq := cover bs hhash; rwa [haddr] at eq
    obtain ⟨h0Bound, h0Def⟩ := hreadMemberBounds 0 (Nat.zero_lt_succ _) ind0 h0Ms
    have typed0 : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t blob) c
        (Ix.Kernel.Reader.recParam (List.range ind0.lvls.toNat)) (blockSelf t (ixAddr b₀) ms)).read ind0.typ =
        .ok m0.type := by rw [Assembly.recParam_range]; exact h0Read
    obtain ⟨hecx0, htbl0⟩ := Ingress.memberReader_mk'_eq (readCtx t blob) c
      (Ix.Kernel.Reader.recParam (List.range ind0.lvls.toNat)) (blockSelf t (ixAddr b₀) ms)
    unfold Ix.Kernel.Reader.MemberReader.read at typed0
    rw [hecx0, htbl0, ← List.take_length (l := c.sharing.toList)] at typed0
    obtain ⟨tyA0', hann0, hrep0, _⟩ :=
      rawExpr0.toTmExactTrace (κ := Core.keyOf t) (ps := List.range ind0.lvls.toNat)
        (by simp) (by simpa using hl0) rfl (by simp)
        (LoadedReads.readCtx_keyAt_inv ht blob) (LoadedReads.blockSelf_key t (ixAddr b₀) ms) covered0
        (Nat.le_refl _) (Nat.min_le_right _ _) typed0 h0Bound h0Def
    have hrep0_raw : Decl.TmExact (Core.keyOf t) 0 ghost0 mHeap0 0 tyA0' ty0 := by
      have h0 := hrep0 0 ghost0; rwa [posOf_range_eq] at h0
    obtain ⟨hagree0, hperm0⟩ := stagedOver_rawConvExpr_key_perm (E₀ := E₀) (lim := lim)
      hext₁ hused (exprRefIdxs_ind_subset shape h0Ms) hblockStored₁ rawExpr0
    have hrep0_st : Decl.TmExact cS₁.κ 0 ghost0 mHeap0 0 tyA0' ty0 :=
      IxVM.Refinement.Typing.TmExact.rekey hrep0_raw hagree0 (fun a hp _ => hperm0 a hp)
    have extToSort0 : Heap.Extends mHeap0 sortStart0 := extPa0.trans (heap_extends_snoc_so hsortNil0)
    have extH0ToSort0 : Heap.Extends h₁ sortStart0 := ext₀0.trans (hgetCi0.heap_extends.trans extToSort0)
    have htyNil0 : Core.TypesRep cS₁.κ ghost0 sortStart0 0 (.ptr (.enum Core.kexprListEnum) paEnd0.length) := by
      rw [hsortNil0]; exact Decl.typesRep_alloc_nil cS₁.κ ghost0 paEnd0
    rw [Decl.evalBinOp_add_nat _ _ opAdd0] at evSort0
    obtain ⟨ℓ0', hℓ0', hlv0'⟩ :=
      get_result_sort_level_scoped_bounded_spec_unkeyed (c := cS₁) (ind0.params.toNat + ind0.indices.toNat)
        (by omega) (hrc₁.mono extH0ToSort0) htyNil0 (Decl.ghostScoped_zero ghost0)
        hef₁ hlf₁.toScopedLoadBase (hgood₁.sub sortSub0) (hrep0_st.mono extToSort0).toTm evSort0
    have hend0' : EndsAt (ind0.params.toNat + ind0.indices.toNat) m0.type u0 := by
      have hp0Eq : m0.raw.params = ind0.params.toNat := by simp [h0Raw, Ix.Kernel.Reader.indRecordOf]
      have hi0Eq : m0.raw.indices = ind0.indices.toNat := by simp [h0Raw, Ix.Kernel.Reader.indRecordOf]
      rwa [← hp0Eq, ← hi0Eq]
    obtain ⟨bs0, hstrip0⟩ := Declared.endsAt_stripPis hend0'
    obtain ⟨bs0A, hstrip0A, _⟩ := Decl.stripPis_sort_of_annotates (ind0.params.toNat + ind0.indices.toNat) hann0 hstrip0
    have hlv_u0_0' : Core.LvEq u0 ℓ0' := hlv0' bs0A u0 hstrip0A
    have hℓ0_at : RepKLevel sortEnd0 ℓ0 lvl0 :=
      KernelLevels.repKLevel_heapMono₂ (extH0ToSort0.trans evSort0.heap_extends) hlvl0
    obtain ⟨heqVal0, _⟩ := Levels.levelEqual_obs evEq0 (RomBound.bounded_mono hbound eqSub0) hℓ0' hℓ0_at
    have hlvEqTrue0 : KernelLevels.levelEqual ℓ0' ℓ0 = true := by
      cases hle : KernelLevels.levelEqual ℓ0' ℓ0
      · simp [hle] at heqVal0
      · rfl
    have hlv_0'_0 : Core.LvEq ℓ0' ℓ0 := KernelLevels.levelEqual_eq_true_sound hlvEqTrue0
    have hlv_res_u0 : Core.LvEq p.resSort u0 :=
      (hmatch m0 u0 (if u0.isNeverZero then 1 else 0) rfl hend0 (by cases u0.isNeverZero <;> rfl)).2
    exact fun φ => (hlv_res_u0 φ).trans ((hlv_u0_0' φ).trans (hlv_0'_0 φ))
  -- Build per-member Stage 2 obligations under `cS₁`
  have hmembersStaged : ∀ idx < p.members.length,
      ∃ (mem : Declared.Member) (cvTa : ConstantVal .anon)
        (rcCtors blockArgCtors rCtors : SourceValue F) (startCtors stopCtors : Heap F)
        (csCtors : List (Call F))
        (rcGuards blockArgGuards membersArg nlArg indTy lvl0' isUnsafe rGuards : SourceValue F)
        (startGuards stopGuards : Heap F) (csGuards : List (Call F)),
        (m0 :: dataRest)[idx]? = some mem ∧
        cvTas[idx]? = some cvTa ∧
        idx < 72057594037927936 ∧
        cS₁.κ (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name ∧
        mem.shape.nIdx < 72057594037927936 ∧
        mem.shape.ctors.length < 72057594037927936 ∧
        (∀ c ∈ mem.shape.ctors, env₁.find? c.1.name = none) ∧
        (∀ c ∈ mem.shape.ctors, reservedBasisNames.contains c.1.name = false) ∧
        (∀ c ∈ mem.shape.ctors, c.1.name.isProjFnShape = false) ∧
        Core.RCRep t lim startCtors rcCtors ∧
        Bytes.RepAddressRef addrTy startCtors b₀ blockArgCtors ∧
        (∀ cl ∈ csCtors, cl ∈ calls) ∧
        ObsFn W "KernelCheck::check_modeled_ctors"
          [rcCtors, .field (p.nP : F), .field (mem.shape.nIdx : F), .field (mem.shape.ctors.length : F),
            .field (m0.raw.lvls : F), blockArgCtors, .field (idx : F), .field 0, .field 0]
          startCtors rCtors stopCtors csCtors ∧
        Core.RCRep t lim startGuards rcGuards ∧
        Bytes.RepAddressRef addrTy startGuards b₀ blockArgGuards ∧
        Decl.TmExact cS₁.κ 0 (fun _ => default) startGuards 0 cvTa.type indTy ∧
        KernelLevels.RepKLevel startGuards ℓ0 lvl0' ∧
        (∃ tfvs trest, openPisAtFvars p.nP cvTa.type 0 = some (tfvs, trest)) ∧
        (∀ cl ∈ csGuards, cl ∈ calls) ∧
        ObsFn W "KernelModeled::check_modeled_ctor_guards"
          [rcGuards, blockArgGuards, .field (idx : F), .field (mem.shape.ctors.length : F), .field 0,
            membersArg, nlArg, .field (p.nP : F), indTy, lvl0', isUnsafe]
          startGuards rGuards stopGuards csGuards := by
    intro idx hidx
    obtain ⟨mem, cvTa, rcCtors, blockArgCtors, rCtors, startCtors, stopCtors, csCtors,
      _, _, _, _, _, _, _, _, _, _, _,
      hmemAt, hcvAt, hidx56, _, hnIdx56, hnc56, hfreshC, hresC_idx, hshape_idx,
      hrcC, hbpC, hsubC, evC, _, _, _, _, hTaOpen, _, _⟩ := hmembersUnres idx hidx
    have hidxD : idx < (m0 :: dataRest).length := by rw [hpMembersP, List.length_map] at hidx; exact hidx
    have hidxCv : idx < cvTas.length := hcvLenData.symm ▸ hidxD
    have hidxXs : idx < xs.length := by rw [xsLen, hmsSize]; exact hidxD
    have hmemEq : mem = (m0 :: dataRest)[idx]'hidxD :=
      Option.some.inj (hmemAt.symm.trans (List.getElem?_eq_getElem hidxD))
    have hcvEq : cvTa = cvTas[idx]'hidxCv :=
      Option.some.inj (hcvAt.symm.trans (List.getElem?_eq_getElem hidxCv))
    -- Keying at `iprjAddr b₀ idx`: stored in `env₁`!
    have hkeyIdx : cS₁.κ (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name := by
      have hfind1 : env₁.find? (Core.keyOf t (Core.iprjAddr (ixAddr b₀) idx)) =
          some (.indInfo (cvTas[idx]'hidxCv) (blockCapsAt p₁ (0 + idx) isRec)) := by
        dsimp only [env₁]
        rw [hEnv₁Eq, ← hmemAddr idx hidxCv]
        exact find?_append_of_mem_nodup hndAddedInd (hAddedIndMem idx hidxCv)
      have hκ := Core.Ctx.stagedOver_key_of_find (c := ⟨E₀, env₁, t, lim⟩) (pre := env) hfind1
      have hkeyMem : keyOf t (Core.iprjAddr (ixAddr b₀) idx) = mem.key := by
        rw [hmemEq]; exact (hmemBds idx hidxD).2.1
      rw [hκ, LoadedReads.keyOf_eq, hkeyMem]; rfl
    -- Pin `peers_agree` at `idx` and rekey `tyP` to `cS₁.κ` via `stagedOver_rawConvExpr_key_perm`
    obtain ⟨ind, hIndJ, hnpJ, _, hRawJ, hReadJ⟩ := hdecl idx hidxD
    have hmsJ : ms[idx]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, order, List.getElem?_map, hIndJ]; rfl
    obtain ⟨addrP, ptrP, tyP, npP, niP, ncP, isUP, mblkP, iidxP, rGuards,
      hP_j, hP_j1, hGuards, hGuards', csCiP, csGuards,
      extPeers_j, extP_j1, extP_guards, haRefP, obsCiP, ldIndP, obsGuards, subCiP, subGuards⟩ :=
      peers_agree_at_so repXs₁ runPeers idx hidxXs
    have hsubCiP : ∀ cl ∈ csCiP, cl ∈ calls := fun cl h => insidePeers cl (subCiP cl h)
    have hsubGuards : ∀ cl ∈ csGuards, cl ∈ calls := fun cl h => insidePeers cl (subGuards cl h)
    obtain ⟨_, dataP, cP', blobsP, hhP', hkP', deP', _, _, blobsHashedP, hrawP'⟩ :=
      Ingress.get_ci_spec (RomBound.bounded_mono hbound hsubCiP) haRefP obsCiP
    have hxsIdx : xs[idx]? = some (xs[idx]'hidxXs) := List.getElem?_eq_getElem hidxXs
    have haIdxEq : ixAddr (xs[idx]'hidxXs) =
        _root_.Address.blake3Pure (Ixon.serConstant (memberProjConst b₀ idx)) := by
      have h0 := congrArg (fun l => l[idx]?) xsNames
      rw [List.getElem?_map, hxsIdx, List.getElem?_mapIdx, Array.getElem?_toList, hmsJ] at h0
      simpa [memberProjConst, Core.Specs.Callees.memberProjInfo, Core.projAddr] using Option.some.inj h0
    have hexpIdx : Hashed calls (Ixon.serConstant (memberProjConst b₀ idx)) := by
      simpa [memberProjConst, Core.Specs.Callees.memberProjInfo] using projected idx (.indc ind) hmsJ
    have hsameP := same_bytes_so unique (Core.hashed_mono hsubCiP hhP') hexpIdx (hkP'.trans haIdxEq)
    subst dataP
    have hcP'Eq := Except.ok.inj (deP'.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf_so b₀ idx)))
    subst cP'
    simp only [Ingress.GetCIRawResult, memberProjConst] at hrawP'
    obtain ⟨-, payP, cBP, msBP, indBP, vBP, inCallP, keyBP, deBP, _, infoBP, memBP, actBP, repBP⟩ := hrawP'
    have hsbP := same_bytes_so unique (Core.hashed_mono hsubCiP inCallP) hash (keyBP.trans owner.symm)
    subst payP
    have hcBPEq := Except.ok.inj (deBP.symm.trans decoded); subst cBP
    have hmsBPEq := Ixon.ConstantInfo.muts.inj (infoBP.symm.trans shape); subst msBP
    have hidx64 : idx.toUInt64.toNat = idx := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_trans hidxD hmemLt)
    rw [hidx64, Array.getElem?_toList, hmsJ] at memBP
    have hindBPEq := Ixon.MutConst.indc.inj (Option.some.inj memBP); subst indBP
    have hvBPEq := Except.ok.inj (actBP.symm.trans ldIndP); subst vBP
    rw [hidx64] at repBP
    obtain ⟨hlP, hpP, _, hcP, _, tyPtrP, blkPtrP, bP, hbpAddr, hbpRef, hshapeP, rawExprP⟩ := repBP
    have hfsP := (Aiur.Value.construct.inj hshapeP).2.2
    simp only [List.cons.injEq] at hfsP
    obtain ⟨_, htyPtrEqP, hnpPEq, _, hncPEq, _, hmblkPEq, hiidxPEq⟩ := hfsP
    obtain ⟨hiidxPEq, _⟩ := hiidxPEq
    subst tyPtrP npP ncP mblkP iidxP
    have hbPEq : bP = b₀ := Decl.ixAddr_inj hbpAddr
    subst bP
    have coveredP : ∀ y bs, (y, bs) ∈ blobsP → blob y = some bs := by
      intro y bs hmem
      obtain ⟨hhash, haddr⟩ := Ingress.HashedPairs.sub hsubCiP blobsHashedP (y, bs) hmem
      have eq := cover bs hhash; rwa [haddr] at eq
    obtain ⟨hBoundJ, hDefJ⟩ := hreadMemberBounds idx hidxD ind hmsJ
    have typedP : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t blob) c
        (Ix.Kernel.Reader.recParam (List.range ind.lvls.toNat)) (blockSelf t (ixAddr b₀) ms)).read ind.typ =
        .ok ((m0 :: dataRest)[idx]'hidxD).type := by rw [Assembly.recParam_range]; exact hReadJ
    obtain ⟨hecxP, htblP⟩ := Ingress.memberReader_mk'_eq (readCtx t blob) c
      (Ix.Kernel.Reader.recParam (List.range ind.lvls.toNat)) (blockSelf t (ixAddr b₀) ms)
    unfold Ix.Kernel.Reader.MemberReader.read at typedP
    rw [hecxP, htblP, ← List.take_length (l := c.sharing.toList)] at typedP
    obtain ⟨tyA', hannP, hrepP, hannTraceP⟩ :=
      rawExprP.toTmExactTrace (κ := Core.keyOf t) (ps := List.range ind.lvls.toNat)
        (by simp) (by simpa using hlP) rfl (by simp)
        (LoadedReads.readCtx_keyAt_inv ht blob) (LoadedReads.blockSelf_key t (ixAddr b₀) ms) coveredP
        (Nat.le_refl _) (Nat.min_le_right _ _) typedP hBoundJ hDefJ
    obtain ⟨treeTP, planTP, builtTP, plannedTP, levelsTP⟩ :=
      get_ci_iprj_origin_of_get_ci_so hbound unique hsubCiP haRefP obsCiP hexpIdx haIdxEq hash owner
        decoded shape small hmsJ ldIndP
    obtain ⟨_, tyPtrTP, _, shapeTP, htyLevelsP⟩ := levelsTP
    injection shapeTP with _ _ hargsTP
    injection hargsTP with _ hrestTP
    injection hrestTP with htpTP _
    subst htpTP
    have hcanonP : canonBinderAnn c ind.lvls.toNat
        ((Ingress.mutsRootOffset ms.toList idx : Nat) : F) ind.typ ((m0 :: dataRest)[idx]'hidxD).type =
        some tyA' :=
      canonBinderAnn_eq builtTP plannedTP (by simpa only [List.append_nil] using hannTraceP planTP htyLevelsP [])
    have hrecAt : Ix.Cert.recordAt E₀ (ixAddr b₀) = some c :=
      (hS.recordOf_eq_recordAt _).symm.trans hrecA'
    have hcanCv := hformerAligned c ms hrecAt shape idx hidxD hidxCv ind hmsJ
    have htyEq : tyA' = cvTa.type := by rw [hcvEq]; exact Option.some.inj (hcanonP.symm.trans hcanCv)
    have hrepP_raw : Decl.TmExact (Core.keyOf t) 0 (fun _ => default) hP_j1 0 cvTa.type tyP := by
      have h0 := hrepP 0 (fun _ => default)
      rw [posOf_range_eq, htyEq] at h0; exact h0
    obtain ⟨hagreeP, hpermP⟩ := stagedOver_rawConvExpr_key_perm (E₀ := E₀) (lim := lim)
      hext₁ hused (exprRefIdxs_ind_subset shape hmsJ) hblockStored₁ rawExprP
    have htmExact : Decl.TmExact cS₁.κ 0 (fun _ => default) hGuards 0 cvTa.type tyP :=
      (IxVM.Refinement.Typing.TmExact.rekey hrepP_raw hagreeP (fun a hp _ => hpermP a hp)).mono extP_guards
    have extToGuards : Heap.Extends h₁ hGuards := extPeers_j.trans (extP_j1.trans extP_guards)
    have hparEq : ind.params.toNat = p.nP := by rw [hpNPP, ← hpNP, hnpJ]
    have hncEq : ind.ctors.size = mem.shape.ctors.length := by
      obtain ⟨srcR, msR, _, indsR, _, _, _, _, _, _, _, hsrcR, hmutsR, _, horderR,
        _, _, _, _, _, _, _, _, _, _, hdeclR, _, _, _, _, _⟩ := hread
      have h1 : srcR = c := Option.some.inj (hsrcR.symm.trans hrecA'); subst h1
      have h2 : msR = ms := Ixon.ConstantInfo.muts.inj (hmutsR.symm.trans shape); subst h2
      have hIndsEq : indsR = inds := by
        have h3 := horderR.symm.trans order
        exact List.map_injective_iff.mpr (fun _ _ h => Ixon.MutConst.indc.inj h) h3
      subst hIndsEq
      obtain ⟨_, xsI, hmAtI, _, hmapMI⟩ := hdeclR.atMember hIndJ
      rw [Nat.zero_add] at hmAtI
      have hmemEqI : mem = Declared.fromRecord t (ixAddr b₀) idx ind _ xsI :=
        Option.some.inj (hmemAt.symm.trans hmAtI)
      have hlenXsI : xsI.length = ind.ctors.size := by
        simpa [Array.length_toList] using (list_mapM_option_at_so hmapMI).1
      rw [hmemEqI]; simp [Declared.fromRecord, Member.shape, Declared.fieldRows, hlenXsI]
    exact ⟨mem, cvTa, rcCtors, blockArgCtors, rCtors, startCtors, stopCtors, csCtors,
      rc₁, blkPtrP, typeAddrs, nl₁, tyP, lvl0, isUP, rGuards, hGuards, hGuards', csGuards,
      hmemAt, hcvAt, hidx56, hkeyIdx, hnIdx56, hnc56, hfreshC, hresC_idx, hshape_idx,
      hrcC, hbpC, hsubC, evC,
      hrc₁.mono extToGuards,
      Bytes.repAddressRef_heapMono₂ addrTy extP_guards hbpRef,
      htmExact,
      KernelLevels.repKLevel_heapMono₂ extToGuards hlvl0,
      hTaOpen, hsubGuards,
      by simpa only [hidx64, hparEq, hncEq] using obsGuards⟩
  -- Run unconditional Stage 2 under `cS₁`
  have hpNP_fn : ∀ m0', (m0 :: dataRest)[0]? = some m0' → p.nP = m0'.raw.params := by
    intro m0' h; cases h; exact hpNPP
  have hnl_fn : ∀ m0', (m0 :: dataRest)[0]? = some m0' → m0.raw.lvls = m0'.raw.lvls := by
    intro m0' h; cases h; rfl
  obtain ⟨ctorsAs, sortsss, hCtors, hctorAligned⟩ :=
    blockCtorsRunJ_of_readsBlock_and_guards_stagedOver ht hext₁ hused_rec hblockStored_rec hS
      hread helim hmatch hpMembersP hpLpsP hnl_lt hpNP_fn hnl_fn hnP_lt hcvLen hlveq0 hisProp
      hef₁ hlf₁ hgood₁_raw hmembersStaged
  -- Lift `CoreEnvFacts` and `ScopedLoadFactsPerm` to `env_ctors`
  have hctorsAsFresh : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, env₁.find? x.1.name = none :=
    ctorsFresh_of_blockCtorsRunJ hCtors
  have hctorsAsWf : ∀ cs ∈ ctorsAs, ∀ x ∈ cs,
      x.1.type.hasFvar = false ∧
      x.1.type.allLevelParamsDefined x.1.levelParams = true ∧
      x.1.type.constsResolve env₁ = true ∧ x.1.type.looseBVarsBounded 0 = true :=
    ctorsWf_of_blockCtorsRunJ hCtors
  obtain ⟨hnC, _⟩ := blockCtorsRunJ_freshAt hCtors
  have hctorsAsMapNames : ctorsAs.map (·.map (·.1.name)) =
      (p.members.zip cvTas).map (fun mc => mc.1.ctors.map (·.1.name)) := by
    have h1 := congrArg (List.map (List.map Prod.fst)) hnC
    simpa [List.map_map, Function.comp_def, p] using h1
  have hctorsAsNd : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup := by
    rw [hctorsAsMapNames]
    have hfst : (p.members.zip cvTas).map Prod.fst = (m0 :: dataRest).map Member.shape := by
      rw [List.map_fst_zip hcvLen.symm.le]; exact hpMembersP
    have hzip : ((p.members.zip cvTas).map (fun mc => mc.1.ctors.map (·.1.name))).flatten =
        ((m0 :: dataRest).flatMap (·.ctors)).map (fun fr => fr.cv.name) := by
      calc ((p.members.zip cvTas).map (fun mc => mc.1.ctors.map (·.1.name))).flatten
          = (((p.members.zip cvTas).map Prod.fst).map (fun m => m.ctors.map (·.1.name))).flatten := by
            simp [List.map_map, Function.comp_def]
        _ = (((m0 :: dataRest).map Member.shape).map (fun m => m.ctors.map (·.1.name))).flatten := by
            rw [hfst]
        _ = ((m0 :: dataRest).map (fun m => m.ctors.map (fun fr => fr.cv.name))).flatten := by
            simp [List.map_map, Function.comp_def, Member.shape]
        _ = ((m0 :: dataRest).flatMap (·.ctors)).map (fun fr => fr.cv.name) := by
            rw [List.map_flatMap]; rfl
    rw [hzip]
    unfold Declared.block Declared.ctors at hblockNd
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
    simpa [List.map_map, Function.comp_def, ConstantInfo.name, ConstantInfo.toConstantVal, FieldRow.split]
      using hblockNd.1.2.1
  have hctorsAsNt : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, ∀ T : KKey, x.1.name ≠ projTableName T := by
    intro cs hcs x hx T heq
    have hxn : x.1.name ∈ (ctorsAs.map (·.map (·.1.name))).flatten :=
      List.mem_flatten.mpr ⟨cs.map (·.1.name), List.mem_map_of_mem hcs, List.mem_map_of_mem hx⟩
    rw [hctorsAsMapNames] at hxn
    obtain ⟨ns, hns, hxn'⟩ := List.mem_flatten.mp hxn
    obtain ⟨mc, hmc, rfl⟩ := List.mem_map.mp hns
    obtain ⟨c', hc', hc'n⟩ := List.mem_map.mp hxn'
    have hms : mc.1 ∈ (m0 :: dataRest).map Member.shape := by
      have h1 := (List.of_mem_zip hmc).1; rwa [hpMembersP] at h1
    obtain ⟨m, hm, hmEq⟩ := List.mem_map.mp hms
    obtain ⟨idx, hidxD, rfl⟩ := List.mem_iff_getElem.mp hm
    rw [← hmEq] at hc'
    have hsf := (hmemBds idx hidxD).2.2.2.2.2.1 c' hc'
    rw [hc'n, heq] at hsf
    unfold projTableName auxKey at hsf; cases hsf
  obtain ⟨hef₂, hext₂⟩ :=
    coreEnvFacts_consBlockCtors (nP := p.nP) hef₁ hctorsAsNd hctorsAsFresh hctorsAsNt hctorsAsWf
  have hlf₂ : ScopedLoadFactsPerm
      (Core.Ctx.stagedOver ⟨E₀, consBlockCtors p.nP ctorsAs env₁, t, lim⟩ env) :=
    scopedLoadFactsPerm_stagedOver_consBlockCtors hUp.envInv.storeInv.store hUp.etaStable hlf₁
      htrace hrecA hFamRec hS hcov hbound hnoCol hobs hfamMod ht htwf hmembersA hb₀ hbRec hread
      hparts hpMembers hInd hCtors hctorAligned hused hmarkFresh
  exact ⟨ctorsAs, sortsss, hCtors, hctorAligned, hext₂, hef₂, hlf₂⟩

/-- **Unconditional Stage 2 + Stage 2→3 `Core.ScopedLoadFacts` lift for mutual blocks
(`dataRest ≠ []`)**: produces direct
`Core.ScopedLoadFacts (Core.Ctx.stagedOver ⟨E₀, env_ctors, t, lim⟩ env)` without `TableKeyed`. -/
theorem stage2_stagedOver_uncond_mutual
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat} {env : Env .anon}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator} {delta : Nat}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon} {cvTas : List (ConstantVal .anon)}
    (hUp : Decl.UniformPrefixInv.{u} E₀ t lim env)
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
    (ht : t.check = .ok ())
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
    (hparts : blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀)
    (hInd : BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀)
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env) cvTas p₁)
    (hformerAligned : FormerCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) cvTas)
    (hpMembers : p₀.members = (m0 :: dataRest).map Member.shape)
    (hpNP : p₀.nP = m0.raw.params)
    (hpLps : p₀.lps = List.range m0.raw.lvls)
    (hpLarge : p₀.large = (delta == 1))
    (hcvLen : cvTas.length = (p₀.complete p₁).members.length)
    (hef₁ : Core.CoreEnvFacts ⟨E₀, consBlockInds p₁ (blockRawRec p₀) cvTas 0 env, t, lim⟩)
    (hlf₁ : Core.ScopedLoadFacts
      (Core.Ctx.stagedOver ⟨E₀, consBlockInds p₁ (blockRawRec p₀) cvTas 0 env, t, lim⟩ env))
    (hused : Decl.UsedRefsStored t env c)
    (hmarkFresh : ∀ j < (m0 :: dataRest).length,
      env.find? (Core.keyOf t (Core.projMarker (Core.iprjAddr (ixAddr b₀) j))) = none)
    (hmut : dataRest ≠ []) :
    let isRec := blockRawRec p₀
    let env₁ := consBlockInds p₁ isRec cvTas 0 env
    let p := p₀.complete p₁
    ∃ (ctorsAs : List (List (ConstantVal .anon × Nat))) (sortsss : List (List (List Level))),
      BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss ∧
      CtorCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) ctorsAs ∧
      let env_ctors := consBlockCtors p.nP ctorsAs env₁
      EnvExt env₁ env_ctors ∧
      Core.CoreEnvFacts ⟨E₀, env_ctors, t, lim⟩ ∧
      Core.ScopedLoadFacts (Core.Ctx.stagedOver ⟨E₀, env_ctors, t, lim⟩ env) := by
  obtain ⟨ctorsAs, sortsss, hCtors, hctorAligned, hext₂, hef₂, _⟩ :=
    stage2_stagedOver_uncond hUp htrace hrecA hFamRec hS hcov hbound hnoCol hobs hfamMod ht
      hmembersA hb₀ hbRec hfreshA hread helim hdelta he0 hparts hInd hformerAligned hpMembers hpNP
      hpLps hpLarge hcvLen hef₁ hlf₁ hused hmarkFresh
  exact ⟨ctorsAs, sortsss, hCtors, hctorAligned, hext₂, hef₂,
    scopedLoadFacts_stagedOver_consBlockCtors_mutual hUp.envInv.storeInv.store hUp.etaStable hlf₁
      htrace hrecA hFamRec hS hcov hbound hnoCol hobs hfamMod ht hUp.envInv.tableWf hmembersA hb₀
      hbRec hread hparts hpMembers hInd hCtors hctorAligned hused hmarkFresh hmut⟩

/-! ## Section 6: Post-block `Decl.UniformPrefixInv` preservation -/

/-- **Post-block `Decl.UniformPrefixInv` preservation across `BlockRouteJ rulesJ`**:
combines `uniformEnvInv_of_blockRoute`, `UniformCoreCompanions.of_blockRouteJ`,
`Typing.storedLoads_append`, and non-unresolvedness of `new` to preserve full
`Decl.UniformPrefixInv.{u} E₀ t lim ⟨new ++ env.consts⟩`. -/
theorem uniformPrefixInv_of_ordinaryBlock
    {E₀ : Ixon.Env} {t : RoleTable} {lim : Option Nat} {env : Env .anon}
    {block new : List (ConstantInfo .anon)} {nP : Nat}
    (hUp : Decl.UniformPrefixInv.{u} E₀ t lim env)
    (hnames : ∀ ci ∈ block, Decl.NonAuxKey ci.name)
    (hunpin : basisPinHit block = none)
    (hroute : BlockRouteJ rulesJ env block nP ⟨new ++ env.consts⟩)
    (hndNew : (new.map (·.name)).Nodup)
    (hfreshNew : ∀ ci ∈ new, env.find? ci.name = none)
    (hnonUnresNew : ∀ ci ∈ new, ci.name ≠ Core.unresolvedKey)
    (hnewMajor : ∀ k cv mI rP rls (p : _root_.Address) us,
      (⟨new ++ env.consts⟩ : Env .anon).find? k = some (.recInfo cv mI rP rls) →
      env.find? k = none → rls ≠ [] →
      (Core.piDomAt mI cv.type).map (·.getAppFn) = some (.const (Core.keyOf t p) us) →
      ∃ cm, Ix.Cert.recordAt E₀ p = some cm)
    (hnewRules : ∀ k cv mI rP rls,
      (⟨new ++ env.consts⟩ : Env .anon).find? k = some (.recInfo cv mI rP rls) →
      env.find? k = none →
      (rls.map (·.ctor)).Nodup ∧
      ∀ (p : _root_.Address) (cm : Ixon.Constant) (ip : Ixon.InductiveProj) (us : List KLevel),
        (Core.piDomAt mI cv.type).map (·.getAppFn) = some (.const (Core.keyOf t p) us) →
        Ix.Cert.recordAt E₀ p = some cm → cm.info = .iPrj ip →
        ∀ j rl, rls[j]? = some rl → rl.ctor = Core.keyOf t (Core.cprjAddr ip.block ip.idx.toNat j))
    (hnewLoads : IxVM.Refinement.Typing.NewLoads
      (Core.Ctx.stored ⟨E₀, ⟨new ++ env.consts⟩, t, lim⟩) new) :
    Decl.UniformPrefixInv.{u} E₀ t lim ⟨new ++ env.consts⟩ where
  envInv := uniformEnvInv_of_blockRoute hUp.envInv hnames hunpin hroute hndNew hfreshNew
  unresolved := by
    unfold Env.find?
    rw [List.find?_append]
    have hnone : new.find? (fun ci => ci.name == Core.unresolvedKey) = none := by
      rw [List.find?_eq_none]
      intro ci hci
      simp only [beq_iff_eq]
      exact hnonUnresNew ci hci
    rw [hnone]
    exact hUp.unresolved
  companions := hUp.companions.of_blockRouteJ hroute hnewMajor hnewRules
  loads :=
    IxVM.Refinement.Typing.storedLoads_append (c := ⟨E₀, env, t, lim⟩) (new := new)
      hUp.loads (blockRouteJ_envExt hroute) hnonUnresNew hUp.etaStable hnewLoads

/-! ## Section 7: Kernel axiom audit -/

#guard_kernel_axioms IxVM_A.Ordinary.RawTmExact.rekey [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.rawConvExpr_refUsed_of_mentions_block_zero [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stagedLoads_consBlockInds [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scopedLoadFacts_stagedOver_consBlockInds [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stagedLoadsPerm_consBlockCtors [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stagedLoads_consBlockCtors_of_notFew [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scopedLoadFactsPerm_stagedOver_consBlockCtors [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scopedLoadFacts_stagedOver_consBlockCtors_mutual [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.get_result_sort_level_scoped_bounded_spec_unkeyed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.check_param_agreement_scoped_spec_unkeyed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockIndsRunJ_and_idxSorts_of_check_originals_and_peers_stored [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage1_stagedOver_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.get_ci_cprj_to_valRepExact_stagedOver [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.modeledMemberCtorLoads_of_readsBlock_stagedOver [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.sharedStructDomsJ_of_check_param_agreement_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.declCtorsRunJ_of_readsBlock_and_guards_stagedOver [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockCtorsRunJ_of_readsBlock_and_guards_stagedOver [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage2_stagedOver_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage2_stagedOver_uncond_mutual [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformPrefixInv_of_ordinaryBlock [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
