import IxVM_A_Refinement.Claim.TopProj
import IxVM_A_Refinement.Claim.TopValue
import IxVM_A_Refinement.Binding.FamilyReconCheck
import IxVM_A_Refinement.Decl.NativeFront
import IxVM_A_Refinement.Ingress.RawAnnotationErasure
import IxCK.Kernel.Audit.Axioms

/-! # The constructor branch of the uniform record gate

The field count is tied to the syntax of the recorded telescope. Binder
metadata can change during annotation, while the original expression
retains every let and therefore has the same syntactic pi count.
-/

namespace IxVM.Refinement.Binding.FamilyRecon

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM.Consistency
open IxVM.Refinement.Core (W KExpr KLevel KKey addrTy ixAddr kciEnum)
open IxVM.Refinement.Decl (RawTmExact)
open IxVM.Refinement.Binding.FamilyFlat
open IxVM_A (F)
open Ix.Kernel (Expr)
open Ix.Kernel.Inductives.Gate (piCount ctorPins BlockFacts CtorRecord)

set_option autoImplicit false
set_option maxHeartbeats 2800000

private theorem erase_piCount : ∀ e : KExpr, piCount e.eraseMeta = piCount e := by
  intro e
  induction e <;> simp_all [Expr.eraseMeta, piCount]

private theorem strip_piCount {e body : KExpr} {n : Nat}
    {bs : List (KExpr × Ix.Kernel.BinderMeta)} (strip : e.stripPis n = some (bs, body))
    (ends : ∀ d b m, body ≠ .forallE d b m) : piCount e = n := by
  induction n generalizing e bs with
  | zero =>
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at strip
    rw [strip.2]
    cases body <;> first | rfl | exact (ends _ _ _ rfl).elim
  | succ n ih =>
    cases e <;> simp only [Expr.stripPis] at strip <;> try cases strip
    obtain ⟨⟨rest, tail⟩, stripped, result⟩ := Option.map_eq_some_iff.mp strip
    obtain ⟨_, rfl⟩ := Prod.mk.inj result
    rw [piCount, ih stripped]

private theorem returned_fields {κ : _root_.Address → KKey} {k : Nat} {γ : Nat → KExpr}
    {raw ty : KExpr} {np nf : Nat} {p idx nl b i r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (small : np + nf < 18446744069414584321)
    (represented : RawTmExact κ 0 γ h k raw ty p)
    (check : ObsFn W "KernelCheck::check_ctor_return_type"
      [p, .field (np : F), idx, .field (nf : F), nl, b, i] h r h' cs) :
    piCount raw = np + nf := by
  match Obs.«KernelCheck::check_ctor_return_type».obs check with
  | .run (op37 := add) (ev14 := peel) (ev54 := view) (ld90 := head) .. =>
    rw [Decl.evalBinOp_add_nat np nf add] at peel
    obtain ⟨rfl, _, _, _, _, strip, -, -, -, body⟩ :=
      Decl.peel_n_foralls_raw_bounded_spec (np + nf) small represented peel
    obtain ⟨_, _, _, _, _, _, tup, hd, -, -, rfl, rfl⟩ :=
      Decl.collect_spine_raw_spec body view
    injection tup with xs
    injection xs with same _
    subst same
    obtain ⟨_, _, rfl, rfl, -⟩ := hd.const_of_load head
    exact strip_piCount strip (Decl.mkAppN_const_not_forallE _ _ _)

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
    (hdef : ∀ E_rd, (exprReader t blob src id self).read e = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range nl) = true) :
    ∃ declared r ty k,
      (exprReader t blob src id self).read e = .ok declared ∧
      RawTmExact (Core.keyOf t) 0 ghost0 h k r ty kp ∧ piCount r = piCount declared := by
  obtain ⟨declared, read⟩ := LoadedReads.exprReader_read_ok ht raw hself_ok hblob
  obtain ⟨depth, bound⟩ := exists_looseBVarsBounded declared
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
      (Nat.le_refl _) (Nat.min_le_right _ _) typed bound (hdef declared read)
  have same := Ingress.applyRawBinderTrace_eraseMeta declared (trace plan levels [])
  refine ⟨declared, r, ty, depth, read, ?_, ?_⟩
  · simpa only [posOf_range_eq] using represented 0 ghost0
  · rw [← erase_piCount r, same, erase_piCount]

/-- The constructor record keeps the reader's type, including lets, while
its remaining fields come directly from the encoded constructor. -/
def ctorWireAt (t : Ix.Kernel.RoleTable) (E : Ixon.Env) (B : _root_.Address)
    (block : Ixon.Constant) (members : Array Ixon.MutConst)
    (ct : Ixon.Constructor) : Option (CtorRecord .anon) :=
  ((exprReader t (fun a => E.blobs.get? a) block id
    (blockSelf t B members)).read ct.typ).toOption.map (Ix.Kernel.Reader.ctorRecordOf ct)

private def Traversal (calls : List (Call F)) (ind : Ixon.Inductive)
    (xrc xni xblk : SourceValue F) (k c : Nat) (h : Heap F) : Prop :=
  ∃ r h' cs, (∀ cl ∈ cs, cl ∈ calls) ∧
    (ObsFn W "KernelCheck::check_modeled_ctors"
      [xrc, .field (ind.params.toNat : F), xni, .field (ind.ctors.size : F),
        .field (ind.lvls.toNat : F), xblk, .field (k : F), .field 0, .field (c : F)] h r h' cs ∨
     ∃ xty xlv, ObsFn W "KernelCheck::check_inductive_shape_ctors"
      [xrc, xty, .field (ind.params.toNat : F), xni, .field (ind.ctors.size : F),
        .field (ind.lvls.toNat : F), xblk, .field (k : F), xlv, .field 0, .field (c : F)] h r h' cs)

private theorem Traversal.cons {calls : List (Call F)} {ind : Ixon.Inductive}
    {xrc xni xblk : SourceValue F} {k c : Nat} {h : Heap F}
    (step : Traversal calls ind xrc xni xblk k c h)
    (left : c < ind.ctors.size) (small : ind.ctors.size < 72057594037927936) :
    ∃ ptr ty blk i nf m cs before after output checks next,
      (∀ cl ∈ cs, cl ∈ calls) ∧
      ObsFn W "Ingress::get_ci_cprj" [xblk, .field (k : F), .field (c : F)] h ptr m cs ∧
      loadValue m ptr = .ok (.construct kciEnum "Ctor"
        [.field (ind.lvls.toNat : F), ty, blk, i, .field (c : F), .field (ind.params.toNat : F),
          nf, .field 0]) ∧
      Heap.Extends m before ∧
      ObsFn W "KernelCheck::check_ctor_return_type"
        [ty, .field (ind.params.toNat : F), xni, nf, .field (ind.lvls.toNat : F),
          xblk, .field (k : F)] before output after checks ∧
      Heap.Extends after next ∧ Traversal calls ind xrc xni xblk k (c + 1) next := by
  obtain ⟨r, h', cs, sub, matched | ⟨xty, xlv, matched⟩⟩ := step
  · match Obs.«KernelCheck::check_modeled_ctors».obs matched with
    | .n0 (op17 := op) .. =>
      have := binop_sub_eq_zero_nat (by omega) (by omega) op
      omega
    | .other (m319 := m3) (m387 := m3a) (ev49 := load) (ld43 := ld) (ev154 := address)
        (heq233 := ci) (heq261 := nl) (heq289 := np) (heq317 := safe)
        (ev331 := val) (hm395 := alloc) (ev368 := sort) (ev412 := safety) (ev442 := result)
        (ev512 := proj) (ev561 := role) (op669 := op) (ev590 := rest) (hc671 := hc) .. =>
      rw [ci, nl, np, safe] at ld
      rw [np] at result
      obtain rfl := binop_add_one_nat op
      have extra : Heap.Extends m3 m3a := by rw [alloc]; exact Heap.Extends.snoc _ _
      exact ⟨_, _, _, _, _, _, _, _, _, _, _, _,
        fun _ hm => sub _ (by rw [hc]; simp [hm]), load, ld,
        address.heap_extends.trans <| val.heap_extends.trans <| extra.trans <|
          sort.heap_extends.trans safety.heap_extends,
        result, proj.heap_extends.trans role.heap_extends, _, _, _,
        fun _ hm => sub _ (by rw [hc]; simp [hm]), .inl rest⟩
  · match Obs.«KernelCheck::check_inductive_shape_ctors».obs matched with
    | .n0 (op17 := op) .. =>
      have := binop_sub_eq_zero_nat (by omega) (by omega) op
      omega
    | .other (m319 := m3) (m387 := m3a) (m592 := m5b) (m716 := m6)
        (ev49 := load) (ld43 := ld) (ev154 := address)
        (heq233 := ci) (heq261 := nl) (heq289 := np) (heq317 := safe)
        (ev331 := val) (hm395 := alloc) (ev368 := sort) (ev412 := safety) (ev442 := params)
        (ev488 := result) (ev558 := fields) (ev604 := props) (sg723 := pos) (ev737 := proj)
        (op862 := op) (ev767 := rest) (hc864 := hc) .. =>
      rw [ci, nl, np, safe] at ld
      rw [np] at result
      obtain rfl := binop_add_one_nat op
      have positivity : Heap.Extends m5b m6 := by
        cases pos with
        | n0 _ _ check _ => exact check.heap_extends
        | other _ _ hh _ => rw [hh]
      have extra : Heap.Extends m3 m3a := by rw [alloc]; exact Heap.Extends.snoc _ _
      exact ⟨_, _, _, _, _, _, _, _, _, _, _, _,
        fun _ hm => sub _ (by rw [hc]; simp [hm]), load, ld,
        address.heap_extends.trans <| val.heap_extends.trans <| extra.trans <|
          sort.heap_extends.trans <| safety.heap_extends.trans params.heap_extends,
        result, fields.heap_extends.trans <| props.heap_extends.trans <|
          positivity.trans proj.heap_extends,
        _, _, _, fun _ hm => sub _ (by rw [hc]; simp [hm]), .inr ⟨_, _, rest⟩⟩

private theorem constructorPinsFrom {calls : List (Call F)}
    {t : Ix.Kernel.RoleTable} {E : Ixon.Env} {ba : Bytes.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {k : Nat} {ind : Ixon.Inductive}
    {xrc xni xblk : SourceValue F} {facts : BlockFacts}
    (ht : t.check = .ok ()) (hS : LoadedReads.RunStore calls E) (hbd : Bounded calls)
    (typed : ∀ (j : Nat) (ct : Ixon.Constructor), ind.ctors[j]? = some ct →
      ∀ ty, (exprReader t (fun a => E.blobs.get? a) cb id
          (blockSelf t (ixAddr ba) ms)).read ct.typ = .ok ty →
        ty.allLevelParamsDefined (List.range ct.lvls.toNat) = true)
    (hcb : recordOf E (ixAddr ba) = some cb) (hms : cb.info = .muts ms)
    (hk : ms[k]? = some (.indc ind))
    (hk56 : k < 72057594037927936) (hnc56 : ind.ctors.size < 72057594037927936)
    (hnl32 : ind.lvls.toNat < 4294967296) (hnp56 : ind.params.toNat < 72057594037927936)
    (params : facts.nP = ind.params.toNat) (levels : facts.nLvls = ind.lvls.toNat) :
    ∀ (rem c : Nat), c + rem = ind.ctors.size →
      ∀ {h : Heap F}, Bytes.RepAddressRef addrTy h ba xblk →
        Traversal calls ind xrc xni xblk k c h →
        ∃ records, (ind.ctors.toList.drop c).mapM (ctorWireAt t E (ixAddr ba) cb ms) =
          some records ∧ ctorPins facts c records = .ok := by
  intro rem
  induction rem with
  | zero =>
    intro c hc h _ _
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    exact ⟨[], rfl, rfl⟩
  | succ rem ih =>
    intro c hc h rba ev
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub1, evc, ldc, before, evret, tail, rest⟩ :=
      ev.cons (by omega) hnc56
    obtain ⟨ext1, -, -, _, cb', ms', ind', ct, blobs, _, hhB, haB, hdeB, -, hms',
      hind', hct, hhp, hld, hraw, _, _, _, _, hcit⟩ :=
      Ingress.get_ci_cprj_origin_spec (RomBound.bounded_mono hbd sub1) rba evc
    have hcb_eq : cb' = cb := by
      rw [hS.recordOf_eq_recordAt] at hcb
      exact hS.record_eq hcb (Core.hashed_mono sub1 hhB) haB hdeB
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
    have safe := Assembly.repBoolField_zero_false (b := ct.isUnsafe) h8
    have hct' : ind.ctors[c]? = some ct := by rwa [← Array.getElem?_toList]
    have defined := typed c ct hct'
    have covered : ∀ x bs, (x, bs) ∈ blobs → E.blobs.get? x = some bs := by
      intro x bs mem
      obtain ⟨hashed, address⟩ := hhp (x, bs) mem
      have store := hS.blobs bs (Core.hashed_mono sub1 hashed)
      rwa [address] at store
    obtain ⟨declared, rawTy, annotated, depth, reader, rep, same⟩ :=
      rawReader ht hcnl (LoadedReads.blockSelf_ok t (ixAddr ba) ms)
        (LoadedReads.blockSelf_key t (ixAddr ba) ms) covered raw binder defined
    rw [← h6] at evret
    have checked := returned_fields (np := ct.params.toNat) (nf := ct.fields.toNat)
      (by omega) (rep.mono before) evret
    have count : ct.fields.toNat + facts.nP = piCount declared := by omega
    have after := ext1.trans <| before.trans <| evret.heap_extends.trans tail
    obtain ⟨records, seen, ok⟩ := ih (c + 1) (by omega)
      (Bytes.repAddressRef_heapMono₂ addrTy after rba) rest
    refine ⟨Ix.Kernel.Reader.ctorRecordOf ct declared :: records, ?_, ?_⟩
    · rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hct).1]
      have step : ctorWireAt t E (ixAddr ba) cb ms ct =
          some (Ix.Kernel.Reader.ctorRecordOf ct declared) := by
        unfold ctorWireAt
        rw [reader]
        rfl
      rw [(List.getElem?_eq_some_iff.mp hct).2]
      simp [List.mapM_cons, step, seen]
    · rw [ctorPins]
      simp only [Ix.Kernel.Reader.ctorRecordOf, safe, pos, nl.trans levels.symm, np.trans params.symm,
        count, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok]
private theorem checkedTraversal {calls : List (Call F)} {ind : Ixon.Inductive}
    {rc ty bp ap output : SourceValue F} {k : Nat}
    {h h' : Heap F} {cs : List (Call F)}
    (inside : ∀ cl ∈ cs, cl ∈ calls)
    (ev : ObsFn W "KernelCheck::check_const" [rc, .construct kciEnum "Induct"
      [.field (ind.lvls.toNat : F), ty, .field (ind.params.toNat : F), .field (ind.indices.toNat : F),
        .field (ind.ctors.size : F), .field 0, bp, .field (k : F)], ap] h output h' cs) :
    ∃ mid, Heap.Extends h mid ∧
      Traversal calls ind rc (.field (ind.indices.toNat : F)) bp k 0 mid := by
  match Obs.«KernelCheck::check_const».obs ev with
  | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) .. | .Axiom_other_other (hv37 := hv) ..
  | .Defn (hv269 := hv) .. | .Thm (hv526 := hv) .. | .Opaque (hv825 := hv) .. | .Quot (hv1076 := hv) .. =>
    simp [kciEnum] at hv
  | .Ctor_n0_n0 (hne1984 := hne) .. | .Ctor_n0_other (hne1984 := hne) ..
  | .Ctor_other_n0 (hne1984 := hne) .. | .Ctor_other_other (hne1984 := hne) ..
  | .Rec_n0 (hne1984 := hne) .. | .Rec_other (hne1984 := hne) .. =>
    exact (hne _ rfl rfl).elim
  | .Induct_other_other (hv1240 := hv) (hne1975 := hne) .. =>
    simp only [kciEnum, Value.construct.injEq, List.cons.injEq, true_and] at hv
    exact (hne hv.2.2.2.2.2.1.symm).elim
  | .Induct_n0 (m1283 := m2) (m1354 := m2b) (m1376 := m2a) (m1333 := m3)
      (m1427 := m3a) (m1492 := m7) (cs1529 := cs_sh)
      (ev14 := ev14) (hv1240 := hv) (ev1295 := evval) (hm1362 := hm2b) (hm1384 := hm2a)
      (ev1343 := evmb) (hm1435 := hm3a) (ev1408 := evs) (ev1452 := evsaf) (ev1482 := evmk)
      (ev1505 := evbm) (ev1531 := evsh) (hc1634 := hc) .. =>
    injection hv with _ _ hl
    injection hl with h1 hl; injection hl with h2 hl; injection hl with h3 hl
    injection hl with h4 hl; injection hl with h5 hl; injection hl with h6 hl
    injection hl with h7 hl; injection hl with h8 _
    subst h1 h2 h3 h4 h5 h6 h7 h8
    have ext2a : Heap.Extends m2 m2a := by rw [hm2a]; exact Heap.Extends.snoc _ _
    have ext2b : Heap.Extends m2a m2b := by rw [hm2b]; exact Heap.Extends.snoc _ _
    have ext3a : Heap.Extends m3 m3a := by rw [hm3a]; exact Heap.Extends.snoc _ _
    have ext07 := ev14.heap_extends.trans <| evval.heap_extends.trans <| ext2a.trans <|
      ext2b.trans <| evmb.heap_extends.trans <| ext3a.trans <| evs.heap_extends.trans <|
      evsaf.heap_extends.trans <| evmk.heap_extends.trans evbm.heap_extends
    match Obs.«KernelCheck::check_inductive_shape».obs evsh with
    | .run (m50 := ms0) (hm58 := hms0) (ev14 := evr) (ev75 := evf) (ev145 := evt)
        (ev200 := evct) (hc288 := hc_sh) .. =>
      have extra : Heap.Extends m7 ms0 := by rw [hms0]; exact Heap.Extends.snoc _ _
      have ext := ext07.trans <| extra.trans <| evr.heap_extends.trans <|
        evf.heap_extends.trans evt.heap_extends
      refine ⟨_, ext, _, _, _, ?_, .inr ⟨_, _, evct⟩⟩
      intro cl hm
      have sub : cl ∈ cs_sh := by rw [hc_sh]; simp [hm]
      exact inside cl (by rw [hc]; simp [sub])
  | .Induct_other_n0 (m1283 := m2) (m1354 := m2b) (m1376 := m2a) (m1333 := m3)
      (m1427 := m3a) (m1749 := m10) (m1841 := m10a)
      (ev14 := ev14) (hv1240 := hv) (ev1295 := evval) (hm1362 := hm2b) (hm1384 := hm2a)
      (ev1343 := evmb) (hm1435 := hm3a) (ev1408 := evs) (ev1452 := evsaf) (ev1482 := evmk)
      (ev1505 := evbm) (ev1663 := evri) (ev1711 := evhl) (ev1759 := evft)
      (hm1849 := hm10a) (ev1805 := evrs) (ev1866 := evct) (hc1974 := hc) .. =>
    injection hv with _ _ hl
    injection hl with h1 hl; injection hl with h2 hl; injection hl with h3 hl
    injection hl with h4 hl; injection hl with h5 hl; injection hl with h6 hl
    injection hl with h7 hl; injection hl with h8 _
    subst h1 h2 h3 h4 h5 h7 h8
    have ext2a : Heap.Extends m2 m2a := by rw [hm2a]; exact Heap.Extends.snoc _ _
    have ext2b : Heap.Extends m2a m2b := by rw [hm2b]; exact Heap.Extends.snoc _ _
    have ext3a : Heap.Extends m3 m3a := by rw [hm3a]; exact Heap.Extends.snoc _ _
    have ext10a : Heap.Extends m10 m10a := by rw [hm10a]; exact Heap.Extends.snoc _ _
    have ext := ev14.heap_extends.trans <| evval.heap_extends.trans <| ext2a.trans <|
      ext2b.trans <| evmb.heap_extends.trans <| ext3a.trans <| evs.heap_extends.trans <|
      evsaf.heap_extends.trans <| evmk.heap_extends.trans <| evbm.heap_extends.trans <|
      evri.heap_extends.trans <| evhl.heap_extends.trans <| evft.heap_extends.trans <|
      ext10a.trans evrs.heap_extends
    refine ⟨_, ext, _, _, _, ?_, .inl evct⟩
    intro cl hm
    exact inside cl (by rw [hc]; simp [hm])

/-- The common member-check evidence available in a top walk and in a
binding group. Every position is checked in the same context. -/
structure BlockChecks (calls : List (Call F)) (binding : _root_.Address) (t : Ix.Kernel.RoleTable)
    (E : Ixon.Env) (lim : Option Nat) (B : _root_.Address) (ms : Array Ixon.MutConst) : Prop where
  table : ∃ tb, Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨binding, tb⟩ = .ok t
  runStore : LoadedReads.RunStore calls E
  hashedStored : LoadedReads.HashedRecordsStored calls E
  member : ∀ k, k < ms.size → Claim.MemberCheckedLimAt calls binding t B ms k lim

theorem BlockChecks.of_walk {calls : List (Call F)} {E : Ixon.Env}
    {binding : _root_.Address} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    {seeds : List _root_.Address} {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    (walk : Claim.TopWalkCore calls binding t seeds E lim Top rank)
    {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    (reached : Top B) (record : recordOf E B = some cb) (block : cb.info = .muts ms) :
    BlockChecks calls binding t E lim B ms := by
  obtain ⟨obj, hc, checked⟩ := walk.checked B reached
  have sameObj := Option.some.inj (hc.symm.trans record)
  subst obj
  obtain ⟨ms0, info, all⟩ := checked.resolve_right (Claim.checked_not_block walk.runStore hc block)
  have sameMs := Ixon.ConstantInfo.muts.inj (info.symm.trans block)
  subst ms0
  exact ⟨walk.table, walk.runStore, walk.hashedStored, all⟩

/-- A checked member reaches the uniform gate on its own raw
constructor records under either dispatch. -/
theorem checked_constructorPins {calls : List (Call F)} {E : Ixon.Env}
    {binding : _root_.Address} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    (bound : Bounded calls)
    {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    {k : Nat} {ind : Ixon.Inductive}
    (walk : BlockChecks calls binding t E lim B ms) (record : recordOf E B = some cb) (logic : InLogic cb)
    (block : cb.info = .muts ms) (slot : ms[k]? = some (.indc ind))
    (facts : BlockFacts) (params : facts.nP = ind.params.toNat)
    (levels : facts.nLvls = ind.lvls.toNat) :
    ∃ records, ind.ctors.toList.mapM (ctorWireAt t E B cb ms) = some records ∧
      ctorPins facts 0 records = .ok := by
  have member := walk.member k (Array.getElem?_eq_some_iff.mp slot).1
  obtain ⟨_, typed, _⟩ := memberCheckedLimAt_ind_levelsOk walk.runStore bound record block logic slot member
  have safe : ind.isUnsafe = false := by
    unfold InLogic at logic
    rw [block] at logic
    exact (logic (.indc ind) (Array.mem_toList_iff.mpr (Array.mem_of_getElem? slot))).1
  obtain ⟨lt, recAt⟩ := LoadedReads.memberCheckedLimAt_record bound walk.runStore walk.hashedStored
    member slot
  obtain ⟨_, _, _, rc, ap, ptr, ci, _, _, _, _, _, ⟨_, addr, eq⟩, _, load, _, sub, held, verify,
    _, inside⟩ := Typing.memberCheckedLimAt_checkedLimAt bound member slot
  obtain ⟨_, _, _, _, hashed, atKey, exactRead, _, _, _, raw⟩ :=
    Ingress.get_ci_spec (RomBound.bounded_mono bound sub) addr load
  have same := walk.runStore.record_eq recAt (Core.hashed_mono sub hashed) (atKey.trans eq) exactRead
  rw [same] at raw
  simp only [Ingress.GetCIRawResult, memberProjection] at raw
  obtain ⟨_, _, cb', ms', ind', _, hh, ha, de, -, m, pos, loaded, nl, np, _, nc, i,
    ty, bp, ba, blockAddr, rep, shape, _⟩ := raw
  have owner := walk.runStore.record_eq ((walk.runStore.recordOf_eq_recordAt _).symm.trans record)
    (Core.hashed_mono sub hh) ha de
  subst cb'
  have members := Ixon.ConstantInfo.muts.inj (m.symm.trans block)
  subst ms'
  have idx : k.toUInt64.toNat = k := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt lt
  rw [idx, Array.getElem?_toList, slot] at pos
  have sameInd := Ixon.MutConst.indc.inj (Option.some.inj pos)
  subst ind'
  rw [idx] at i shape
  rw [Except.ok.inj (held.symm.trans loaded), shape, safe] at verify
  obtain ⟨_, ext, traversal⟩ := checkedTraversal (ind := ind) (k := k) inside verify
  obtain ⟨tb, admitted⟩ := walk.table
  have ht := ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp admitted).wellFormed
  have typed' : ∀ (j : Nat) (ct : Ixon.Constructor), ind.ctors[j]? = some ct →
      ∀ val, (exprReader t (fun a => E.blobs.get? a) cb id
          (blockSelf t (ixAddr ba) ms)).read ct.typ = .ok val →
        val.allLevelParamsDefined (List.range ct.lvls.toNat) = true := by
    rw [blockAddr]
    exact fun j ct atIndex => (typed j ct atIndex).2.1
  have atBlock : recordOf E (ixAddr ba) = some cb := by rw [blockAddr]; exact record
  have pins := constructorPinsFrom (ba := ba) (ms := ms) (cb := cb) (ind := ind) (k := k)
    (facts := facts) ht walk.runStore bound typed' atBlock block slot
    i nc nl np params levels ind.ctors.size 0 (by omega)
    (Bytes.repAddressRef_heapMono₂ addrTy ext rep) traversal
  simpa only [List.drop_zero, blockAddr] using pins

open Ix.Kernel.Inductives.Gate (Verdict ctorFieldsOf ctorsPins indPins IndRecord)
open Ix.Kernel.Reader (ctorRecordOf indRecordOf)

/-- A constructor consumed by the gate has the declared field count
also under the gate's own telescope-based computation. -/
private theorem fieldCounts {t : Ix.Kernel.RoleTable} {E : Ixon.Env}
    {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {facts : BlockFacts} :
    ∀ (ctors : List Ixon.Constructor) (records : List (CtorRecord .anon)) (i : Nat),
      ctors.mapM (ctorWireAt t E B cb ms) = some records →
      ctorPins facts i records = .ok →
      ctorFieldsOf facts.nP records = ctors.map (·.fields.toNat) := by
  intro ctors
  induction ctors with
  | nil =>
    intro records i read _
    cases read
    rfl
  | cons ct rest ih =>
    intro records i read pins
    rw [List.mapM_cons] at read
    obtain ⟨rec0, hrec, more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨rows, hrows, ret⟩ := Option.bind_eq_some_iff.mp more
    obtain rfl := Option.some.inj ret
    obtain ⟨type, _, rfl⟩ := Option.map_eq_some_iff.mp hrec
    rw [ctorPins] at pins
    split at pins <;> try cases pins
    split at pins <;> try cases pins
    split at pins <;> try cases pins
    split at pins <;> try cases pins
    split at pins <;> try cases pins
    rename_i eq
    have count : ct.fields.toNat + facts.nP = piCount type := by
      simpa [ctorRecordOf] using eq
    rw [ctorFieldsOf, List.map_cons, ih rows (i + 1) hrows pins]
    simp only [ctorRecordOf, ← count, Nat.add_sub_cancel]

def blockRecords (t : Ix.Kernel.RoleTable) (E : Ixon.Env)
    (B : _root_.Address) (cb : Ixon.Constant) (ms : Array Ixon.MutConst)
    (ind : Ixon.Inductive) : Option (List (CtorRecord .anon)) :=
  ind.ctors.toList.mapM (ctorWireAt t E B cb ms)

/-- Physical order of the authenticated inductive records. -/
def originalInductives (ms : Array Ixon.MutConst) : List Ixon.Inductive :=
  ms.toList.filterMap fun | .indc ind => some ind | _ => none

private theorem checkedRows {t : Ix.Kernel.RoleTable} {E : Ixon.Env} {B : _root_.Address}
    {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {facts : BlockFacts} :
    ∀ inds : List Ixon.Inductive,
      (∀ ind ∈ inds, ind.isUnsafe = false ∧ ind.lvls.toNat = facts.nLvls ∧
        ind.params.toNat = facts.nP ∧
        ∃ records, blockRecords t E B cb ms ind = some records ∧ ctorPins facts 0 records = .ok) →
      ∃ rows, inds.mapM (blockRecords t E B cb ms) = some rows ∧
        rows.length = inds.length ∧
        indPins facts (inds.map indRecordOf) (inds.map (·.indices.toNat)) = .ok ∧
        ctorsPins facts rows = .ok ∧
        rows.map (ctorFieldsOf facts.nP) = inds.map (fun i => i.ctors.toList.map (·.fields.toNat)) := by
  intro inds
  induction inds with
  | nil => intro _; exact ⟨[], rfl, rfl, rfl, rfl, rfl⟩
  | cons ind rest ih =>
    intro ok
    obtain ⟨safe, nl, np, first, read, pins⟩ := ok ind List.mem_cons_self
    obtain ⟨rows, built, len, ips, cps, counts⟩ := ih fun x h => ok x (List.mem_cons_of_mem _ h)
    have fields := fieldCounts (t := t) (E := E) (B := B) (cb := cb) (ms := ms)
      ind.ctors.toList first 0 read pins
    refine ⟨first :: rows, by simp [List.mapM_cons, read, built], by simp [len], ?_, ?_, ?_⟩
    · simp [indPins, indRecordOf, safe, nl, np, ips]
    · rw [ctorsPins, pins, cps]; rfl
    · simp [counts, fields]

private theorem checked_rows {calls : List (Call F)} {E : Ixon.Env}
    {binding : _root_.Address} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    (bound : Bounded calls)
    {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    (walk : BlockChecks calls binding t E lim B ms) (record : recordOf E B = some cb) (logic : InLogic cb)
    (block : cb.info = .muts ms) (facts : BlockFacts)
    (first : Ixon.Inductive) (slot : ms[0]? = some (.indc first))
    (params : facts.nP = first.params.toNat)
    (levels : ∀ ind ∈ originalInductives ms, ind.lvls.toNat = facts.nLvls) :
    let inds := originalInductives ms
    ∃ rows, inds.mapM (blockRecords t E B cb ms) = some rows ∧
      rows.length = inds.length ∧
      indPins facts (inds.map indRecordOf) (inds.map (·.indices.toNat)) = .ok ∧
      ctorsPins facts rows = .ok ∧
      rows.map (ctorFieldsOf facts.nP) = inds.map (fun i => i.ctors.toList.map (·.fields.toNat)) := by
  have member := walk.member 0 (Array.getElem?_eq_some_iff.mp slot).1
  have agree := (memberCheckedLimAt_ind_levelsOk walk.runStore bound record block logic slot member).2.2
  apply checkedRows
  intro ind mem
  have nl := levels ind mem
  obtain ⟨m, atM, selected⟩ := List.mem_filterMap.mp mem
  cases m with
  | defn | recr => cases selected
  | indc actual =>
    cases selected
    obtain ⟨k, atK⟩ := List.getElem?_of_mem atM
    rw [Array.getElem?_toList] at atK
    have np : facts.nP = ind.params.toNat := params.trans (congrArg UInt64.toNat (agree k ind atK))
    have safe := logic
    unfold InLogic at safe
    rw [block] at safe
    exact ⟨(safe _ atM).1, nl, np.symm, checked_constructorPins bound walk record logic block
      atK facts np nl.symm⟩

open IxVM.Refinement.Binding.FamilyOf (FamilyOfBlock)
open Ix.Kernel.Inductives.Gate (recordPins classShapes totalCtors)

private theorem zip_shapes {α β γ : Type} (f : α → β) (g : α → γ) (xs : List α) :
    (xs.map f).zip (xs.map g) = xs.map fun x => (f x, g x) := by
  induction xs <;> simp_all

private theorem original_members {ms : Array Ixon.MutConst}
    (all : ∀ m ∈ ms.toList, ∃ ind, m = .indc ind) :
    (originalInductives ms).map Ixon.MutConst.indc = ms.toList := by
  unfold originalInductives
  generalize ms.toList = xs at *
  induction xs with
  | nil => rfl
  | cons m xs ih =>
    obtain ⟨i, rfl⟩ := all m List.mem_cons_self
    specialize ih (fun x hx => all x (List.mem_cons_of_mem _ hx))
    simp only [List.filterMap_cons, List.map_cons, ih]

private theorem shape_at {E : Ixon.Env} :
    ∀ {es : List FlatEntry} {sh : List (Nat × List Nat)} {k : Nat} {a : _root_.Address},
      es.mapM (fun e => classShapeAt E e.addr) = some sh →
      (es.map FlatEntry.addr)[k]? = some a → sh[k]? = classShapeAt E a
  | [], _, _, _, _, atK => by simp at atK
  | e :: es, sh, k, a, read, atK => by
    rw [List.mapM_cons] at read
    obtain ⟨head, first, more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨rest, tail, last⟩ := Option.bind_eq_some_iff.mp more
    obtain rfl := Option.some.inj last
    cases k with
    | zero => simp at atK; subst a; exact first.symm
    | succ k => exact shape_at (es := es) (k := k) tail (by simpa using atK)

private theorem original_shapes {calls : List (Call F)} {E : Ixon.Env}
    {binding : _root_.Address} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    (bound : Bounded calls)
    {B rb : _root_.Address} {cb crb : Ixon.Constant} {ms rs : Array Ixon.MutConst}
    {es : List FlatEntry} {sh : List (Nat × List Nat)}
    (walk : BlockChecks calls binding t E lim B ms)
    (family : FamilyOfBlock E B cb ms rb crb rs (es.map FlatEntry.addr))
    (read : es.mapM (fun e => classShapeAt E e.addr) = some sh) :
    sh.take ms.size =
      (originalInductives ms).map (fun i => (i.indices.toNat, i.ctors.toList.map (·.fields.toNat))) := by
  have members := original_members family.block.indcs
  have count : (originalInductives ms).length = ms.size := by
    simpa only [List.length_map, Array.length_toList] using congrArg List.length members
  apply List.ext_getElem?
  intro k
  by_cases lt : k < ms.size
  · have ik : k < (originalInductives ms).length := by omega
    let ind := (originalInductives ms)[k]
    have slot : ms[k]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, ← members, List.getElem?_map, List.getElem?_eq_getElem ik]
      rfl
    obtain ⟨small, _⟩ := LoadedReads.memberCheckedLimAt_record bound walk.runStore
      walk.hashedStored (walk.member k lt) slot
    have idx : k.toUInt64.toNat = k := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt small
    rw [List.getElem?_take, ite_eq_left lt, shape_at read (family.originals _ _ slot),
      List.getElem?_map, List.getElem?_eq_getElem ik]
    simp [classShapeAt, family.block.members _ _ slot, memberProjection,
      idx, family.block.record, family.block.muts, slot, ind]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- Facts reconstructed from the original records and the generated class
order. Auxiliary positions use the records of the imported containers. -/
def wireFacts (first : Ixon.Inductive) (ms : Array Ixon.MutConst)
    (sh : List (Nat × List Nat)) (off : Nat) : BlockFacts :=
  { nP := first.params.toNat, nLvls := first.lvls.toNat
    memberIdx := (originalInductives ms).map (·.indices.toNat)
    auxIdx := (sh.drop ms.size).map Prod.fst
    auxCtorFields := (sh.drop ms.size).map Prod.snd
    large := off == 1, k := false }

private theorem assemble {first : Ixon.Inductive} {ms : Array Ixon.MutConst}
    {sh : List (Nat × List Nat)} {off : Nat}
    {rows : List (List (CtorRecord .anon))} {rs : List Ix.Kernel.Inductives.Gate.RecRecord}
    (len : rows.length = (originalInductives ms).length)
    (ip : indPins (wireFacts first ms sh off) ((originalInductives ms).map indRecordOf)
      ((originalInductives ms).map (·.indices.toNat)) = .ok)
    (cp : ctorsPins (wireFacts first ms sh off) rows = .ok)
    (counts : rows.map (ctorFieldsOf (wireFacts first ms sh off).nP) =
      (originalInductives ms).map (fun i => i.ctors.toList.map (·.fields.toNat)))
    (orig : sh.take ms.size =
      (originalInductives ms).map (fun i => (i.indices.toNat, i.ctors.toList.map (·.fields.toNat))))
    (rp : Ix.Kernel.Inductives.Gate.recPins (wireFacts first ms sh off) sh.length
      (totalCtors sh) rs sh = .ok) :
    classShapes (wireFacts first ms sh off) rows = sh ∧
    recordPins (wireFacts first ms sh off) ((originalInductives ms).map indRecordOf)
      rows rs = .ok := by
  let facts := wireFacts first ms sh off
  have full : classShapes facts rows = sh := by
    unfold classShapes
    rw [counts]
    change ((originalInductives ms).map (·.indices.toNat)).zip _ ++
      ((sh.drop ms.size).map Prod.fst).zip ((sh.drop ms.size).map Prod.snd) = sh
    rw [zip_shapes, ← orig, zip_shapes]
    simp
  refine ⟨full, ?_⟩
  have aux : facts.auxIdx.length = facts.auxCtorFields.length := by simp [facts, wireFacts]
  change indPins facts _ facts.memberIdx = .ok at ip
  change ctorsPins facts rows = .ok at cp
  change Ix.Kernel.Inductives.Gate.recPins facts sh.length (totalCtors sh) rs sh = .ok at rp
  change recordPins facts _ rows _ = .ok
  simp only [recordPins, full, List.length_map, len, aux, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, ip, cp, Verdict.andThen, rp]

open Aiur.Library.List
open IxVM.Refinement.Core (addrListEnum)

/-- Every traversal position loads the member's own projection and compares
the serialized universe count with the same value. -/
private theorem peer_levels {calls : List (Call F)} {E : Ixon.Env}
    {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    {xrc xs nl universeVal : SourceValue F}
    (store : LoadedReads.RunStore calls E) (bound : Bounded calls)
    (members : Typing.FamBlockRecord E B cb ms) :
    ∀ (addrs : List Bytes.Address) {x result : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h addrs x →
      (∀ cl ∈ cs, cl ∈ calls) →
      ObsFn W "KernelModeled::peers_agree_go" [xrc, xs, x, nl, universeVal] h result h' cs →
      ∀ a ∈ addrs, ∀ (k : Nat) (ind : Ixon.Inductive), k < 72057594037927936 →
        ms[k]? = some (.indc ind) → ixAddr a = memberAddr B k (.indc ind) →
        ind.lvls.toNat < 4294967296 ∧ nl = .field (ind.lvls.toNat : F) := by
  intro addrs
  induction addrs with
  | nil => intro _ _ _ _ _ _ _ _ _ mem; cases mem
  | cons a rest ih =>
    intro x result h h' cs rep sub obs
    match Obs.«KernelModeled::peers_agree_go».obs obs with
    | .Nil (ld_bolbylmd := ld) .. => cases Core.RepList.nil_of_load rep ld
    | .Cons (cs_hfhwssol := loadCs) (m_ccflogea := m1) (m_rlcqmuby := m2) (m_fhmedepo := m3) (ld_bolbylmd := ld) (ev_rytawere := load) (ld_pcpcqjsk := held)
        (heq_zjaynyah := eq) (sg_vbasjlfs := param) (hm_ukgrkazl := alloc)
        (ev_uibjrdri := sort) (ev_mltlktaf := test) (ev_jkruzzis := guards)
        (ev_grkdadky := recCall) (hc_gtnunfxa := children) .. =>
      obtain ⟨_, _, list, address, tail⟩ := Core.RepList.cons_of_load rep ld
      injection list with aeq restEq
      subst aeq restEq
      intro b mem k ind small slot member
      rcases List.mem_cons.mp mem with rfl | later
      · have inside : ∀ cl ∈ loadCs, cl ∈ calls := fun cl hcl => sub cl (by rw [children]; simp [hcl])
        obtain ⟨_, _, _, _, hashed, atKey, decoded, _, _, _, raw⟩ :=
          Ingress.get_ci_spec (RomBound.bounded_mono bound inside) address load
        have projection := members.members k _ slot
        rw [store.recordOf_eq_recordAt] at projection
        have same := store.record_eq projection (Core.hashed_mono inside hashed)
          (atKey.trans member) decoded
        rw [same] at raw
        simp only [Ingress.GetCIRawResult, memberProjection] at raw
        obtain ⟨_, _, cb', ms', ind', _, hh, ha, de, -, m, pos, loaded, lt, _, _, _, _,
          _, _, _, _, _, shape, _⟩ := raw
        have owner := store.record_eq ((store.recordOf_eq_recordAt _).symm.trans members.record)
          (Core.hashed_mono inside hh) ha de
        subst cb'
        obtain rfl := Ixon.ConstantInfo.muts.inj (m.symm.trans members.muts)
        have idx : k.toUInt64.toNat = k := by
          rw [UInt64.toNat_ofNat']
          exact Nat.mod_eq_of_lt (by omega)
        rw [idx, Array.getElem?_toList, slot] at pos
        obtain rfl := Ixon.MutConst.indc.inj (Option.some.inj pos)
        rw [loaded, shape] at held
        have name := (Value.construct.inj (Except.ok.inj held)).2.2
        exact ⟨lt, eq.symm.trans (List.cons.inj name).1.symm⟩
      · have agreement : Heap.Extends m1 m2 := by
          match param with
          | .n0 (he_abakbkzs := hh) .. | .other_n0 (he_qparyclv := hh) .. => rw [hh]
          | .other_other (ev_ctkfgwgg := first) (ev_doyvwzir := compare) .. =>
            exact first.heap_extends.trans compare.heap_extends
        have extended := load.heap_extends.trans <| agreement.trans <|
          (show Heap.Extends m2 m3 from by rw [alloc]; exact Heap.Extends.snoc _ _).trans <|
            sort.heap_extends.trans <| test.heap_extends.trans guards.heap_extends
        exact ih (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) extended tail)
          (fun cl hcl => sub cl (by rw [children]; simp [hcl])) recCall b later k ind small slot member

private theorem levels_of_family {calls : List (Call F)} {E : Ixon.Env}
    {binding : _root_.Address} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    {B rb : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {cs : List (Call F)}
    (store : LoadedReads.RunStore calls E) (bound : Bounded calls)
    (members : Typing.FamBlockRecord E B cb ms)
    (run : Typing.FamilyAlias.FamilyCallAtLim calls binding t B rb lim cs) :
    ∀ i, .indc i ∈ ms.toList → ∀ j, .indc j ∈ ms.toList → i.lvls = j.lvls := by
  obtain ⟨h, _, _, _, _, _, _, ⟨bB, addr, block⟩, _, ev, _, sub⟩ := run
  subst B
  match Obs.«KernelModeled::check_family».obs ev with
  | .run (cs511 := loadCs) (cs1201 := elimCs)
      (ev_wsivmatu := sg1) (ev126 := e1) (ev148 := e2) (ev194 := e3) (ev_yqjbwijz := e4)
      (ev231 := e5) (ev266 := e6) (ev309 := e7) (ev344 := e8) (ev403 := e9)
      (ev435 := e10) (ev465 := e11) (ev513 := load) (ev601 := len)
      (ev634 := count) (ev664 := params) (ev686 := addresses)
      (ev716 := e16) (ev759 := ctors) (ev817 := e18) (ev796 := e19) (ev852 := fam)
      (ev_ursqbimm := f1) (ev_srfmazjk := f2) (ev874 := recLen) (ev896 := f4)
      (ev960 := f5) (ev939 := f6) (ev1011 := f7) (ev990 := f8)
      (ev_edyzsqzv := f9) (ev_gkddqxhv := f10) (ev_ittpynob := f11) (ev_biaifgpd := f12)
      (ev1203 := elim) (hc1474 := children) .. =>
    have prefixHeap := sg1.heap_extends.trans <| e1.heap_extends.trans <| e2.heap_extends.trans <|
      e3.heap_extends.trans <| e4.heap_extends.trans <| e5.heap_extends.trans <|
      e6.heap_extends.trans <| e7.heap_extends.trans <| e8.heap_extends.trans <|
      e9.heap_extends.trans <| e10.heap_extends.trans e11.heap_extends
    have middle := len.heap_extends.trans (count.heap_extends.trans params.heap_extends)
    have rest := e16.heap_extends.trans <| ctors.heap_extends.trans <| e18.heap_extends.trans <|
      e19.heap_extends.trans <| fam.heap_extends.trans <| f1.heap_extends.trans <|
      f2.heap_extends.trans <| recLen.heap_extends.trans <| f4.heap_extends.trans <|
      f5.heap_extends.trans <| f6.heap_extends.trans <| f7.heap_extends.trans <|
      f8.heap_extends.trans <| f9.heap_extends.trans <| f10.heap_extends.trans <|
      f11.heap_extends.trans f12.heap_extends
    have loadSub : ∀ cl ∈ loadCs, cl ∈ calls := fun cl hm => sub cl (by rw [children]; simp [hm])
    have elimSub : ∀ cl ∈ elimCs, cl ∈ calls := fun cl hm => sub cl (by rw [children]; simp [hm])
    obtain ⟨_, ms', row, rep⟩ := Claim.load_block_head
      (Bytes.repAddressRef_heapMono₂ addrTy prefixHeap addr) load
    obtain ⟨same, -⟩ := (row.mono loadSub).record store members.record
    obtain ⟨-, -, -, -, -, shape⟩ := row
    have sameMs := Ixon.ConstantInfo.muts.inj ((same ▸ shape).symm.trans members.muts)
    subst ms'
    obtain ⟨-, addrs, represented, lengths, slots⟩ := build_recur_addrs_hashed_spec
      (Route.membersRep_of_repMutConstList
        (RepLinkedList.mono Ingress.repMutConst_heapMono₂ middle rep))
      (Bytes.repAddressRef_heapMono₂ addrTy (prefixHeap.trans (load.heap_extends.trans middle)) addr)
      addresses
    match Obs.«KernelModeled::block_elim».obs elim with
    | .run (x_nl := nl) (m151 := m151) (m27 := m27) (ev43 := first) (hm159 := alloc)
        (ev115 := sort) (ev176 := peers) (hc242 := choices) .. =>
      have extra : Heap.Extends m27 m151 := by rw [alloc]; exact Heap.Extends.snoc _ _
      have through := rest.trans <| first.heap_extends.trans <| extra.trans sort.heap_extends
      match Obs.«KernelModeled::peers_agree».obs peers with
      | .run (ev_cwpfahgn := walk) (hc_sgljalbe := body) .. =>
        have level := peer_levels store bound members addrs
          (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) through represented)
          (fun cl hm => elimSub cl (by rw [choices, body]; simp [hm])) walk
        have all : ∀ ind, .indc ind ∈ ms.toList →
            ind.lvls.toNat < 4294967296 ∧ nl = .field (ind.lvls.toNat : F) := by
          intro ind mem
          obtain ⟨k, atK⟩ := List.getElem?_of_mem mem
          have lt : k < addrs.length := lengths.symm ▸ (List.getElem?_eq_some_iff.mp atK).1
          obtain ⟨m, slot, small, image, -⟩ := slots k addrs[k] (List.getElem?_eq_getElem lt)
          obtain rfl := Option.some.inj (slot.symm.trans atK)
          rw [Array.getElem?_toList] at atK
          rw [← LoadedReads.memberAddr_eq_projAddr] at image
          exact level _ (List.getElem_mem lt) k ind small atK image
        intro i hi j hj
        obtain ⟨li, ei⟩ := all i hi
        obtain ⟨lj, ej⟩ := all j hj
        exact UInt64.toNat_inj.mp (natCast_inj_small (by omega) (by omega)
          (Value.field.inj (ei.symm.trans ej)))

/-- G1 on the wire readings. Relating index counts to the installer's
normalized telescopes is a separate requirement. -/
theorem checked_recordPins {calls : List (Call F)} {E : Ixon.Env}
    {binding : _root_.Address} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    (bound : Bounded calls)
    {B rb : _root_.Address} {cb crb : Ixon.Constant} {ms rs : Array Ixon.MutConst}
    {es : List FlatEntry} {off : Nat}
    (walk : BlockChecks calls binding t E lim B ms)
    (family : FamilyOfBlock E B cb ms rb crb rs (es.map FlatEntry.addr))
    (pins : FamilyPins t E ms rs es off)
    {cs : List (Call F)} {callBinding : _root_.Address} {callLimit : Option Nat}
    (run : Typing.FamilyAlias.FamilyCallAtLim calls callBinding t B rb callLimit cs) :
    ∃ (first : Ixon.Inductive) (sh : List (Nat × List Nat)) (rows : List (List (CtorRecord .anon))),
      ms[0]? = some (.indc first) ∧
      es.mapM (fun e => classShapeAt E e.addr) = some sh ∧
      (originalInductives ms).mapM (blockRecords t E B cb ms) = some rows ∧
      classShapes (wireFacts first ms sh off) rows = sh ∧
      recordPins (wireFacts first ms sh off) ((originalInductives ms).map indRecordOf)
        rows (recRecords rs.toList) = .ok := by
  obtain ⟨first, sh, slot, read, checked⟩ := pins.recPins_ok family
  let facts := wireFacts first ms sh off
  have levels := levels_of_family walk.runStore bound family.block run
  have firstMem : Ixon.MutConst.indc first ∈ ms.toList :=
    Array.mem_toList_iff.mpr (Array.mem_of_getElem? slot)
  have member : ∀ i ∈ originalInductives ms, Ixon.MutConst.indc i ∈ ms.toList := by
    intro i hi
    rw [← original_members family.block.indcs]
    exact List.mem_map_of_mem hi
  obtain ⟨rows, built, len, ip, cp, counts⟩ := checked_rows bound walk family.block.record
    family.block.logic family.block.muts facts first slot rfl
    (fun i hi => congrArg UInt64.toNat (levels i (member i hi) first firstMem))
  have orig := original_shapes bound walk family read
  obtain ⟨_, _, small, _⟩ := pins
  have elim : (if facts.large then 1 else 0) = off := by
    have either : off = 0 ∨ off = 1 := by omega
    rcases either with rfl | rfl <;> rfl
  have rp := checked facts rfl rfl elim rfl
  exact ⟨first, sh, rows, slot, read, built, assemble len ip cp counts orig rp⟩

/-- A top-walked member reaches the uniform gate on its own raw
constructor records under either dispatch. -/
theorem walked_constructorPins {calls : List (Call F)} {E : Ixon.Env}
    {binding : _root_.Address} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    {seeds : List _root_.Address} {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    (bound : Bounded calls) (walk : Claim.TopWalkCore calls binding t seeds E lim Top rank)
    {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    {k : Nat} {ind : Ixon.Inductive}
    (reached : Top B) (record : recordOf E B = some cb) (logic : InLogic cb)
    (block : cb.info = .muts ms) (slot : ms[k]? = some (.indc ind))
    (facts : BlockFacts) (params : facts.nP = ind.params.toNat)
    (levels : facts.nLvls = ind.lvls.toNat) :
    ∃ records, ind.ctors.toList.mapM (ctorWireAt t E B cb ms) = some records ∧
      ctorPins facts 0 records = .ok :=
  checked_constructorPins bound (.of_walk walk reached record block) record logic block slot
    facts params levels

theorem walked_rows {calls : List (Call F)} {E : Ixon.Env}
    {binding : _root_.Address} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    {seeds : List _root_.Address} {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    (bound : Bounded calls) (walk : Claim.TopWalkCore calls binding t seeds E lim Top rank)
    {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    (reached : Top B) (record : recordOf E B = some cb) (logic : InLogic cb)
    (block : cb.info = .muts ms) (facts : BlockFacts)
    (first : Ixon.Inductive) (slot : ms[0]? = some (.indc first))
    (params : facts.nP = first.params.toNat)
    (levels : ∀ ind ∈ originalInductives ms, ind.lvls.toNat = facts.nLvls) :
    let inds := originalInductives ms
    ∃ rows, inds.mapM (blockRecords t E B cb ms) = some rows ∧
      rows.length = inds.length ∧
      indPins facts (inds.map indRecordOf) (inds.map (·.indices.toNat)) = .ok ∧
      ctorsPins facts rows = .ok ∧
      rows.map (ctorFieldsOf facts.nP) = inds.map (fun i => i.ctors.toList.map (·.fields.toNat)) :=
  checked_rows bound (.of_walk walk reached record block) record logic block facts first slot params levels

theorem walked_recordPins {calls : List (Call F)} {E : Ixon.Env}
    {binding : _root_.Address} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    {seeds : List _root_.Address} {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    (bound : Bounded calls) (walk : Claim.TopWalkCore calls binding t seeds E lim Top rank)
    {B rb : _root_.Address} {cb crb : Ixon.Constant} {ms rs : Array Ixon.MutConst}
    {es : List FlatEntry} {off : Nat}
    (reached : Top B)
    (family : FamilyOfBlock E B cb ms rb crb rs (es.map FlatEntry.addr))
    (pins : FamilyPins t E ms rs es off)
    {cs : List (Call F)} {callBinding : _root_.Address} {callLimit : Option Nat}
    (run : Typing.FamilyAlias.FamilyCallAtLim calls callBinding t B rb callLimit cs) :
    ∃ (first : Ixon.Inductive) (sh : List (Nat × List Nat)) (rows : List (List (CtorRecord .anon))),
      ms[0]? = some (.indc first) ∧
      es.mapM (fun e => classShapeAt E e.addr) = some sh ∧
      (originalInductives ms).mapM (blockRecords t E B cb ms) = some rows ∧
      classShapes (wireFacts first ms sh off) rows = sh ∧
      recordPins (wireFacts first ms sh off) ((originalInductives ms).map indRecordOf)
        rows (recRecords rs.toList) = .ok :=
  checked_recordPins bound (.of_walk walk reached family.block.record family.block.muts)
    family pins run

/-- Wire-level G1 from a checked block and the same run's observed
family call. Store closure and level coverage are only needed on the
chosen record subset. The check supplies the order, header
flags and constructor field counts. -/
theorem walked_recordPins_of_call {calls : List (Call F)} {E R : Ixon.Env}
    {binding : _root_.Address} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    {seeds : List _root_.Address} {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    (bound : Bounded calls) (walk : Claim.TopWalkCore calls binding t seeds E lim Top rank)
    {B rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    (reached : Top B)
    (agree : ∀ y c c', recordOf R y = some c → recordOf E y = some c' → c = c')
    (closed : UsedClosed R) (held : Held R B)
    (refs : ∀ i ∈ usedRefIdxs crb, ∀ a, crb.refs[i]? = some a →
      Held R a ∨ a = rb ∨ ∃ k m, rs[k]? = some m ∧ a = memberAddr rb k m)
    (levels : StoreLevelsOk t E (Held R)) (params : StoreIndParamsOk E (Held R))
    (dispatch : ModeledAnswers calls (Held R) (ReconView.ofStore t E))
    (record : Typing.FamRecRecord E rb crb rs) (nonempty : rs.size ≠ 0)
    (safe : ∀ c, recordOf E B = some c → InLogic c)
    {cs : List (Call F)} {callBinding : _root_.Address} {callLimit : Option Nat}
    (run : Typing.FamilyAlias.FamilyCallAtLim calls callBinding t B rb callLimit cs) :
    ∃ (cb : Ixon.Constant) (ms : Array Ixon.MutConst) (es : List FlatEntry) (off : Nat)
        (first : Ixon.Inductive) (sh : List (Nat × List Nat)) (rows : List (List (CtorRecord .anon))),
      FamilyOfBlock E B cb ms rb crb rs (es.map FlatEntry.addr) ∧
      RecordFlat t E rb crb rs es ∧ BlockDerivedFlat t E B off es ∧
      ms[0]? = some (.indc first) ∧
      es.mapM (fun e => classShapeAt E e.addr) = some sh ∧
      (originalInductives ms).mapM (blockRecords t E B cb ms) = some rows ∧
      classShapes (wireFacts first ms sh off) rows = sh ∧
      recordPins (wireFacts first ms sh off) ((originalInductives ms).map indRecordOf)
        rows (recRecords rs.toList) = .ok := by
  obtain ⟨tb, admitted⟩ := walk.table
  have ht := ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp admitted).wellFormed
  have wf : t.wf = true := by unfold Ix.Kernel.RoleTable.wf; rw [ht]; rfl
  obtain ⟨cb, ms, es, off, family, flat, derived, pins⟩ :=
    familyPins_of_call ht wf walk.runStore walk.hashedStored bound agree closed held refs
      levels params dispatch record nonempty safe run
  obtain ⟨first, sh, rows, atFirst, shapes, read, classes, ok⟩ :=
    walked_recordPins bound walk reached family pins run
  exact ⟨cb, ms, es, off, first, sh, rows, family, flat, derived, atFirst, shapes, read, classes, ok⟩

end IxVM.Refinement.Binding.FamilyRecon

#guard_kernel_axioms IxVM.Refinement.Binding.FamilyRecon.walked_constructorPins [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Binding.FamilyRecon.walked_recordPins_of_call [propext, Classical.choice, Quot.sound]
