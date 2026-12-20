import IxVM_A_Refinement.Ordinary.CtorTelescope
import IxVM_A_Refinement.StatementRel.LoadedReads
import IxCK.Kernel.Ixon.Reader

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (W KExpr KLevel KKey addrTy ixAddr kciEnum)
open IxVM.Refinement.Decl (RawTmExact)
open Ix.Kernel (Expr)
open Ix.Kernel.Inductives.Gate (piCount ctorPins BlockFacts CtorRecord)

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 120000

abbrev ghost0 : Nat → KExpr := fun _ => .sort .zero

def BlobCoverage (calls : List (Call F)) (blob : _root_.Address → Option ByteArray) : Prop :=
  ∀ bs, Hashed calls bs → blob (_root_.Address.blake3Pure bs) = some bs

theorem coverage {calls : List (Call F)} (unique : ¬ HashConflict calls) : ∃ blob, BlobCoverage calls blob := by
  classical
  let atKey (a : _root_.Address) (bs : ByteArray) :=
    Hashed calls bs ∧ _root_.Address.blake3Pure bs = a
  refine ⟨fun a => if h : ∃ bs, atKey a bs then some h.choose else none, ?_⟩
  intro bs hash
  have ex : ∃ data, atKey (_root_.Address.blake3Pure bs) data := ⟨bs, hash, rfl⟩
  dsimp
  rw [dite_eq_left ex]
  apply congrArg some
  exact Classical.byContradiction fun ne =>
    unique ⟨_, _, ex.choose_spec.1, hash, ne, ex.choose_spec.2⟩

theorem invPosLevel_range (n : Nat) : ∀ ℓ : KLevel, Ingress.invPosLevel (List.range n) ℓ = ℓ
  | .zero => rfl
  | .succ l => congrArg Ix.Kernel.Level.succ (invPosLevel_range n l)
  | .max a b => congrArg₂ Ix.Kernel.Level.max (invPosLevel_range n a) (invPosLevel_range n b)
  | .imax a b => congrArg₂ Ix.Kernel.Level.imax (invPosLevel_range n a) (invPosLevel_range n b)
  | .param i => by
    simp only [Ingress.invPosLevel, List.length_range]
    split
    · simp [List.getElem_range]
    · rfl

theorem level_subst_posLevels_range (n : Nat) (ℓ : KLevel) :
    Ix.Kernel.Level.subst (List.range n) (Core.posLevels (List.range n)) ℓ = ℓ := by
  have h := Ingress.subst_posLevels_invPosLevel (ps := List.range n) (by simp) ℓ
  rwa [invPosLevel_range] at h

theorem posOf_range_eq (n : Nat) : ∀ E : KExpr, Core.posOf (List.range n) E = E
  | .bvar _ => rfl
  | .fvar _ t => congrArg (Ix.Kernel.Expr.fvar _) (posOf_range_eq n t)
  | .sort l => congrArg Ix.Kernel.Expr.sort (level_subst_posLevels_range n l)
  | .const k ls => by
    show Ix.Kernel.Expr.const k (ls.map (Ix.Kernel.Level.subst (List.range n)
      (Core.posLevels (List.range n)))) = .const k ls
    congr 1
    exact List.map_id'' (level_subst_posLevels_range n) ls
  | .app f a => congrArg₂ Ix.Kernel.Expr.app (posOf_range_eq n f) (posOf_range_eq n a)
  | .lam t b m => by
    show Ix.Kernel.Expr.lam (Core.posOf (List.range n) t) (Core.posOf (List.range n) b)
      { m with pw := Ix.Kernel.Level.substPW (List.range n) (Core.posLevels (List.range n)) m.pw } =
      .lam t b m
    rw [posOf_range_eq n t, posOf_range_eq n b]
    congr 1
    cases m with
    | mk pw =>
      congr 1
      apply Ix.Kernel.PropWhen.eq_of_holds
      intro φ
      rw [Ix.Kernel.Level.holds_substPW]
      have hpos : Core.posLevels (List.range n) = (List.range n).map .param := by
        simp [Core.posLevels]
      have hφ : Ix.Kernel.Level.substFn φ (List.range n) (Core.posLevels (List.range n)) = φ := by
        rw [hpos]; funext p; exact Ix.Kernel.Level.substFn_map_param
      rw [hφ]
  | .forallE t b m => by
    show Ix.Kernel.Expr.forallE (Core.posOf (List.range n) t) (Core.posOf (List.range n) b)
      { m with pw := Ix.Kernel.Level.substPW (List.range n) (Core.posLevels (List.range n)) m.pw } =
      .forallE t b m
    rw [posOf_range_eq n t, posOf_range_eq n b]
    congr 1
    cases m with
    | mk pw =>
      congr 1
      apply Ix.Kernel.PropWhen.eq_of_holds
      intro φ
      rw [Ix.Kernel.Level.holds_substPW]
      have hpos : Core.posLevels (List.range n) = (List.range n).map .param := by
        simp [Core.posLevels]
      have hφ : Ix.Kernel.Level.substFn φ (List.range n) (Core.posLevels (List.range n)) = φ := by
        rw [hpos]; funext p; exact Ix.Kernel.Level.substFn_map_param
      rw [hφ]
  | .letE t v b l => by
    show Ix.Kernel.Expr.letE (Core.posOf (List.range n) t) (Core.posOf (List.range n) v)
      (Core.posOf (List.range n) b) l = .letE t v b l
    rw [posOf_range_eq n t, posOf_range_eq n v, posOf_range_eq n b]
  | .lit _ => rfl
  | .proj k i e => congrArg (Ix.Kernel.Expr.proj k i) (posOf_range_eq n e)

private theorem rawReader {t : Ix.Kernel.RoleTable} (ht : t.check = .ok ())
    {blob : _root_.Address → Option ByteArray} {src : Ixon.Constant}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Key .anon))}
    {recurAddrs : List _root_.Address} {nl : Nat}
    {blobs : List (_root_.Address × ByteArray)} {h : Heap F} {e : Ixon.Expr}
    {kp : SourceValue F} {plan : List KLevel}
    (hnl : nl < 4294967296)
    (hself_ok : ∀ i x, recurAddrs[i]? = some x → ∃ m k, self i = some m ∧ m = .ok k)
    (hself_key : ∀ i x m k, recurAddrs[i]? = some x → self i = some m → m = .ok k →
      k = Core.keyOf t x)
    (hblob : ∀ x bs, (x, bs) ∈ blobs → blob x = some bs)
    (raw : Ingress.RawConvExpr src.refs.toList recurAddrs src.univs.toList src.sharing.toList blobs
      h 4294967295 e kp)
    (levels : Ingress.HeapBinderLevels h kp plan)
    {calls sub : List (Call F)} {pre post : Heap F} {result : SV}
    (hbd : Bounded calls) (ext : Heap.Extends h pre)
    (checked : ObsFn Obs.W "KernelCheck::validate_expr_well_scoped" [kp, .field 0, .field (nl : F)]
      pre result post sub)
    (child : (⟨"KernelCheck::validate_expr_well_scoped", [kp, .field 0, .field (nl : F)], pre⟩ : Call F)
      ∈ calls) :
    ∃ declared r ty,
      (exprReader t blob src id self).read e = .ok declared ∧
      RawTmExact (Core.keyOf t) 0 ghost0 h 0 r ty kp ∧ r.eraseMeta = declared.eraseMeta := by
  obtain ⟨declared, read⟩ := LoadedReads.exprReader_read_ok ht raw hself_ok hblob
  obtain ⟨_, bound, defined⟩ := Assembly.validate_expr_well_scoped_spec hbd hnl raw ext read checked child
  have typed : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t blob) src
      (Ix.Kernel.Reader.recParam (List.range nl)) self).read e = .ok declared := by
    rw [Assembly.recParam_range]
    exact read
  obtain ⟨ctx, tbl⟩ := Ingress.memberReader_mk'_eq (readCtx t blob) src
    (Ix.Kernel.Reader.recParam (List.range nl)) self
  unfold Ix.Kernel.Reader.MemberReader.read at typed
  rw [ctx, tbl, ← List.take_length (l := src.sharing.toList)] at typed
  obtain ⟨r, ty, -, represented, -, trace⟩ :=
    raw.toRawTmExactTrace (κ := Core.keyOf t) (ps := List.range nl)
      (by simp) (by simpa using hnl) rfl (by simp)
      (LoadedReads.readCtx_keyAt_inv ht blob) hself_key hblob
      (Nat.le_refl _) (Nat.min_le_right _ _) typed bound defined
  have same := Ingress.applyRawBinderTrace_eraseMeta declared (trace plan levels [])
  refine ⟨declared, r, ty, read, ?_, ?_⟩
  · simpa only [posOf_range_eq] using represented 0 ghost0
  · exact same

/-- The constructor record keeps the reader's type, including lets, while
its remaining fields come directly from the encoded constructor. -/
def ctorWireAt (t : Ix.Kernel.RoleTable) (blob : _root_.Address → Option ByteArray) (B : _root_.Address)
    (block : Ixon.Constant) (members : Array Ixon.MutConst)
    (ct : Ixon.Constructor) : Option (CtorRecord .anon) :=
  ((exprReader t blob block id
    (blockSelf t B members)).read ct.typ).toOption.map (Ix.Kernel.Reader.ctorRecordOf ct)

private theorem same_bytes {calls : List (Call F)} (ok : ¬ HashConflict calls)
    {x y : ByteArray} (hx : Hashed calls x) (hy : Hashed calls y)
    (same : _root_.Address.blake3Pure x = _root_.Address.blake3Pure y) : x = y :=
  Classical.byContradiction fun ne => ok ⟨x,y,hx,hy,ne,same⟩

def CtorShape (rec : CtorRecord .anon) : Prop := CtorSpine (rec.params + rec.fields) rec.type

theorem constructorPinsFrom {calls : List (Call F)}
    {t : Ix.Kernel.RoleTable} {blob : _root_.Address → Option ByteArray} {ba : Bytes.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {k : Nat} {ind : Ixon.Inductive}
    {xrc xni xblk : SourceValue F} {facts : BlockFacts}
    (ht : t.check = .ok ()) {bytes : ByteArray}
    (hS : BlobCoverage calls blob) (hbd : Bounded calls) (unique : ¬ HashConflict calls)
    (hash : Hashed calls bytes) (owner : _root_.Address.blake3Pure bytes = ixAddr ba)
    (hcb : Ixon.deConstantExact bytes = .ok cb) (hms : cb.info = .muts ms)
    (hk : ms[k]? = some (.indc ind))
    (hk56 : k < 72057594037927936) (hnc56 : ind.ctors.size < 72057594037927936)
    (hnl32 : ind.lvls.toNat < 4294967296) (hnp56 : ind.params.toNat < 72057594037927936)
    (params : facts.nP = ind.params.toNat) (levels : facts.nLvls = ind.lvls.toNat) :
    ∀ (rem c : Nat), c + rem = ind.ctors.size →
      ∀ {h : Heap F}, Bytes.RepAddressRef addrTy h ba xblk →
        Traversal calls ind xrc xni xblk k c h →
        ∃ records, (ind.ctors.toList.drop c).mapM (ctorWireAt t blob (ixAddr ba) cb ms) =
          some records ∧ ctorPins facts c records = .ok ∧ ∀ rec ∈ records, CtorShape rec := by
  intro rem
  induction rem with
  | zero =>
    intro c hc h _ _
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    exact ⟨[], rfl, rfl, by simp⟩
  | succ rem ih =>
    intro c hc h rba ev
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub1, evc, ldc, before, ⟨_, _, _, _, moved, child, validate⟩, evret, tail, rest⟩ :=
      ev.cons (by omega) hnc56
    obtain ⟨ext1, -, -, _, cb', ms', ind', ct, blobs, _, hhB, haB, hdeB, -, hms',
      hind', hct, hhp, hld, hraw, _, _, _, _, hcit⟩ :=
      Ingress.get_ci_cprj_origin_spec (RomBound.bounded_mono hbd sub1) rba evc
    have hcb_eq : cb' = cb := by
      have eq := haB.trans owner.symm
      have same := same_bytes unique (Core.hashed_mono sub1 hhB) hash eq
      rw [same] at hdeB
      exact Except.ok.inj (hdeB.symm.trans hcb)
    subst cb'
    have hms_eq := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
    subst ms'
    rw [Ingress.val_cast_u56_ing hk56, Array.getElem?_toList, hk] at hind'
    injection hind' with hi_mc
    injection hi_mc with hi_eq
    subst ind'
    rw [Ingress.val_cast_u56_ing (by omega : c < 72057594037927936)] at hct
    rw [hld] at ldc
    injection ldc with hv
    obtain ⟨hcnl, hcidx, hcnp, hcnf, -, tyPtr, _, _, -, -, hshape, raw⟩ := hraw
    obtain ⟨_, tyPtr', _, hcit_eq, binder⟩ := hcit
    rw [hshape] at hcit_eq hv
    simp only [kciEnum, Value.construct.injEq, List.cons.injEq] at hcit_eq
    have eqType : tyPtr' = tyPtr := hcit_eq.2.2.2.1.symm
    subst tyPtr'
    injection hv with _ _ args
    injection args with h1 args
    injection args with h2 args
    injection args with _ args
    injection args with _ args
    injection args with h5 args
    injection args with h6 args
    injection args with h7 args
    injection args with h8 _
    subst h2 h7
    have nl : ct.lvls.toNat = ind.lvls.toNat :=
      Ingress.natCast_inj_56 (by omega) (by omega) (Value.field.inj h1)
    have np : ct.params.toNat = ind.params.toNat :=
      Ingress.natCast_inj_56 hcnp hnp56 (Value.field.inj h6)
    have pos : ct.cidx.toNat = c :=
      Ingress.natCast_inj_56 hcidx (by omega) (Value.field.inj h5)
    have safe : ct.isUnsafe = false := by
      cases h : ct.isUnsafe with
      | false => rfl
      | true =>
        rw [h] at h8
        exact absurd (Value.field.inj h8) one_ne_zero
    have hct' : ind.ctors[c]? = some ct := by rwa [← Array.getElem?_toList]
    rw [← nl] at validate child
    have covered : ∀ x bs, (x, bs) ∈ blobs → blob x = some bs := by
      intro x bs mem
      obtain ⟨hashed, address⟩ := hhp (x, bs) mem
      have store := hS bs (Core.hashed_mono sub1 hashed)
      rwa [address] at store
    obtain ⟨declared, rawTy, annotated, reader, rep, same⟩ :=
      rawReader ht hcnl (LoadedReads.blockSelf_ok t (ixAddr ba) ms)
        (LoadedReads.blockSelf_key t (ixAddr ba) ms) covered raw binder hbd moved validate child
    rw [← h6] at evret
    have checked := returned_spine (np := ct.params.toNat) (nf := ct.fields.toNat)
      (by omega) (rep.mono before) evret
    have typed : CtorSpine (ct.params.toNat + ct.fields.toNat) declared :=
      CtorSpine.restore (same ▸ checked.erase)
    have count : ct.fields.toNat + facts.nP = piCount declared := by rw [typed.count]; omega
    have after := ext1.trans <| before.trans <| evret.heap_extends.trans tail
    obtain ⟨records, seen, ok, entries⟩ := ih (c + 1) (by omega)
      (Bytes.repAddressRef_heapMono₂ addrTy after rba) rest
    refine ⟨Ix.Kernel.Reader.ctorRecordOf ct declared :: records, ?_, ?_, ?_⟩
    · rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hct).1]
      have step : ctorWireAt t blob (ixAddr ba) cb ms ct =
          some (Ix.Kernel.Reader.ctorRecordOf ct declared) := by
        unfold ctorWireAt
        rw [reader]
        rfl
      rw [(List.getElem?_eq_some_iff.mp hct).2]
      simp [List.mapM_cons, step, seen]
    · rw [ctorPins]
      simp only [Ix.Kernel.Reader.ctorRecordOf, safe, pos, nl.trans levels.symm, np.trans params.symm,
        count, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok]
    · intro row member
      rcases List.mem_cons.mp member with rfl | hit
      · exact typed
      · exact entries row hit

end IxVM_A.Ordinary
