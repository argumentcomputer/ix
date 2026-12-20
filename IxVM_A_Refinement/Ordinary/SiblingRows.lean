import IxVM_A_Refinement.Ordinary.FlatMembers
import IxVM_A_Refinement.Ordinary.FirstMember
import IxVM_A_Refinement.Ordinary.PhysicalRows
import IxVM_A_Refinement.Lib.Words
import IxVM_A_Refinement.Ordinary.OrdinaryCircuit

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (addrTy addrListEnum)
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 200000

private theorem addrLength {xs : List ByteAddr} {value n : SV} {h h' : Heap F}
    {cs : List (Call F)} (rep : RepList addrListEnum AddressRef h xs value)
    (len : ObsFn Obs.W Obs.Names.«Lists::length<&[Field; 32]>» [value] h n h' cs) :
    n = .field (xs.length : F) := by
  have seen : ObsFn Obs.W (Instance.mk "Lists::length" [(Generic.Ty.field.array 32).ptr]).symbol
      [value] h n h' cs := by
    rw [Obs.Names.«Lists::length<&[Field; 32]>».symbol]
    exact len
  exact (Lib.Lists.length_spec seen
    (by rw [Obs.Names.«Lists::Node<&[Field; 32]>».symbol]; exact rep)).1

/-- The selected target of this class is the same address used to
check the major premise and generate the canonical recursor branches. -/
def Position (calls : List (Call F)) (entries : List SV) (endHeap : Heap F) (rc flat family np off k ci : SV) (m : Heap F) : Prop :=
  ∃ nl ty rp ni nm nn rules kb uns owner slot expected aux args levels p ns q parentCalls
      pnl pty pp pni nc safe pblk pidx own lvls elim form pre out post generation preLookup preMajor,
    ci = .construct Core.kciEnum "Rec" [nl, ty, rp, ni, nm, nn, rules, kb, uns, owner, slot] ∧
    Heap.Extends m preLookup ∧ FlatValues preLookup entries flat ∧ Heap.Extends post endHeap ∧
    Observed Obs.Names.«Lists::lookup<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
      [flat, k] preLookup (.tuple [expected, aux, args, levels]) preMajor ∧
    (∃ result sub, (∀ cl ∈ sub, cl ∈ calls) ∧ ObsFn Obs.W "KernelModeled::check_generated_major" [ty, np, nm, nn, ni, expected, aux, args, levels]
      preMajor result ns sub) ∧
    (∀ cl ∈ parentCalls, cl ∈ calls) ∧
    ObsFn Obs.W "Ingress::get_ci" [expected] ns p q parentCalls ∧
    loadValue q p = .ok (.construct Core.kciEnum "Induct" [pnl, pty, pp, pni, nc, safe, pblk, pidx]) ∧
    Heap.Extends q pre ∧ (∀ cl ∈ generation, cl ∈ calls) ∧
    ObsFn Obs.W "KernelCheck::canonical_rules_at_pos"
      [rc, flat, k, nc, pblk, pidx, np, nm, nn, lvls, family, own, rules, ty, pty, pnl, pni, elim, off, form]
      pre out post generation

/-- The actual sibling load, at the exact address and ordinal passed
to the generated header check. -/
def Visit (calls : List (Call F)) (entries : List SV) (endHeap : Heap F) (rc block locator originals flat family count np bnl off : SV)
    (i : Nat) (a : ByteAddr) : Prop :=
  ∃ ptr h m x ci bytes c blobs sub,
    AddressRef h a ptr ∧
    ObsFn Obs.W "Ingress::get_ci" [ptr] h x m sub ∧
    (∀ cl ∈ sub, cl ∈ calls) ∧
    (Hashed sub bytes ∧ Ingress.HashedPairs sub blobs) ∧ _root_.Address.blake3Pure bytes = Core.ixAddr a ∧
    Ixon.deConstantExact bytes = .ok c ∧
    Ingress.GetCIRawResult sub blobs m (Core.ixAddr a) c x ∧
    loadValue m x = .ok ci ∧
    Header rc block locator originals family ptr count np bnl off (.field (i : F)) ci m ∧
    Position calls entries endHeap rc flat family np off (.field (i : F)) ci m

theorem visits {calls : List (Call F)} {entries : List SV}
    {rc block locator originals flat own family count np bnl off : SV}
    (bound : Bounded calls) :
    ∀ (xs : List ByteAddr) (k : Nat) {todo form result : SV} {h h' : Heap F} {cs : List (Call F)},
      RepList addrListEnum AddressRef h xs todo → FlatValues h entries flat →
      (∀ cl ∈ cs, cl ∈ calls) →
      ObsFn Obs.W "KernelModeled::check_generated_recs"
        [rc, block, locator, originals, flat, own, family, todo, count, np, bnl, off,
         .field (k : F), form] h result h' cs →
      ∀ i a, xs[i]? = some a →
        Visit calls entries h' rc block locator originals flat family count np bnl off (k + i) a := by
  intro xs
  induction xs with
  | nil =>
    intro k _ _ _ _ _ _ _ _ _ _ i a hi
    cases hi
  | cons a rest ih =>
    intro k todo form result h h' cs represented representedFlat inside seen
    match Obs.«KernelModeled::check_generated_recs».obs seen with
    | .Nil (ld_bolbylmd := nil) .. => cases Lib.rep_nil_of_load represented nil
    | .Cons (m_hhjkvmed := parentHeap) (m_sdolyudw := levelHeap) (cs_bgubmney := loads)
        (ld_bolbylmd := cons) (ev_gvplgghb := load) (ld_wlteqzwl := held)
        (ev_bkzerpmv := check) (ev_nmmhlzok := selected) (ev_rzeezxjh := major)
        (ev_fcjknpdw := parent) (ld_chfoqvnw := parentShape) (sg_oilrznoi := branch) (ev_ioyfqqok := build)
        (ev_gkizwbda := canonical) (op_oytmuboa := increment) (ev_edzjiadz := later)
        (hc_gtnunfxa := children) .. =>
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
        have sub : ∀ cl ∈ loads, cl ∈ calls :=
          fun cl hm => inside cl (by rw [children]; simp [hm])
        obtain ⟨_, _, _, _, hash, eq, decode, _, _, pairs, raw⟩ :=
          Ingress.get_ci_spec (RomBound.bounded_mono bound sub) addr load
        rw [Nat.add_zero]
        exact ⟨_, _, _, _, _, _, _, _, _, addr, load, sub, ⟨hash, pairs⟩,
          eq, decode, raw, held, header check,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, rfl, check.heap_extends,
          FlatValues.mono (load.heap_extends.trans check.heap_extends) representedFlat,
          later.heap_extends, ⟨_, selected⟩, ⟨_, _, fun cl hit => inside cl (by rw [children]; simp [hit]), major⟩,
          fun cl hc => inside cl (by rw [children]; simp [hc]), parent, parentShape,
          extra.trans build.heap_extends, fun cl hc => inside cl (by rw [children]; simp [hc]), canonical⟩
      | succ i =>
        have ext := load.heap_extends.trans <| check.heap_extends.trans <|
          selected.heap_extends.trans <| major.heap_extends.trans <| parent.heap_extends.trans <|
          extra.trans <| build.heap_extends.trans canonical.heap_extends
        simp only [evalBinOp, Except.ok.injEq] at increment
        rw [← increment, ← Nat.cast_one (R := F), ← Nat.cast_add] at later
        rw [show k + (i + 1) = k + 1 + i by omega]
        exact ih (k + 1) (repList_heapMono₂ addrListEnum
            (Bytes.repAddressRef_heapMono₂ addrTy) ext tail) (FlatValues.mono ext representedFlat)
          (fun cl hm => inside cl (by rw [children]; simp [hm])) later i b (by simpa using atI)

/-- The constructor-derived class list as represented at the end of
the very same checker invocation. All its calls belong to the run. -/
def Generated (calls : List (Call F)) (a : ByteAddr) (block flat off : SV)
    (entries : List SV) (endHeap : Heap F) : Prop :=
  FlatValues endHeap entries flat ∧
  ∃ h m cs, AddressRef h a block ∧ Heap.Extends m endHeap ∧ (∀ cl ∈ cs, cl ∈ calls) ∧
    ObsFn Obs.W "KernelModeled::reconstruct_flat" [block, off] h flat m cs

/-- The reverse edge is a block of recursors, never a standalone
recursor or a partial family. The slot walk runs on the exact list of
projected addresses generated from that authenticated record. -/
def SiblingRows (calls : List (Call F)) (block locator : SV) (b a : ByteAddr)
    (endHeap : Heap F) : Prop :=
  ∃ (bytes : ByteArray) (c : Ixon.Constant) (ms : Array Ixon.MutConst) (xs : List ByteAddr)
      (clean originals flat own family np bnl off : SV) (start : Heap F) (entries : List SV),
    Hashed calls bytes ∧ _root_.Address.blake3Pure bytes = Core.ixAddr b ∧
    Ixon.deConstantExact bytes = .ok c ∧ c.info = .muts ms ∧ 1 < ms.size ∧ ms.size < 2 ^ 32 ∧
    (∀ m ∈ ms.toList, ∃ r, m = .recr r) ∧
    (∀ i m, ms[i]? = some m → Hashed calls (Ixon.serConstant
      ⟨Core.Specs.Callees.memberProjInfo (Core.ixAddr b) i m, #[], #[], #[], #[]⟩)) ∧
    RepList addrListEnum AddressRef start xs family ∧ xs.length = ms.size ∧
    xs.map Core.ixAddr = (ms.toList.mapIdx fun i m =>
      Core.projAddr (Core.Specs.Callees.memberProjInfo (Core.ixAddr b) i m)) ∧
    entries.length = ms.size ∧ (∀ i a, xs[i]? = some a →
      Visit calls entries endHeap clean block locator originals flat family (.field (ms.size : F)) np bnl off i a) ∧
    (∃ start₀ after₀, Observed "KernelModeled::reconstruct_flat" [block, off] start₀ flat after₀) ∧
    Counts calls a np bnl off ∧
    Slots clean block locator originals flat own family (.field (ms.size : F)) np bnl off
      family (.field 0) (.field 0) start endHeap ∧
    Generated calls a block flat off entries endHeap

theorem siblings {calls cs : List (Call F)} {block locator rc result : SV}
    {b a : ByteAddr} {h h' : Heap F}
    (bound : Bounded calls) (inside : ∀ cl ∈ cs, cl ∈ calls) (represented : AddressRef h b locator)
    (base : AddressRef h a block)
    (run : ObsFn Obs.W "KernelModeled::check_family" [rc, block, locator] h result h' cs) :
    SiblingRows calls block locator b a h' := by
  match Obs.«KernelModeled::check_family».obs run with
  | .run (m_hwqtkrfy := m0a) (m_ifxogjfc := m0b) (m_yhdvxgor := m0)
      (m_huvwyube := m1) (m_iqndlvvs := m2) (m_datanwab := m3)
      (ev_spdgszmw := clean) (ev_yqjbwijz := order) (ev_tffdhkaf := read)
      (ev601 := length) (ev634 := count) (ev664 := params)
      (ev_fhwfbkbu := orig) (ev_srfmazjk := roles) (ev_khhwlndz := elim)
      (ev_gewhgzoi := first) (ev_yqufphbw := recs) (ev_sxtmabtd := candidate)
      (m_ialrkdmk := hFlat) (v_qwfkpklj := flatValue) (ev_pwnldugi := nested) (ev_wgrdxpxq := n) (ev_dowjzuoi := many)
      (heq_rkkyjofg := big) (ev_qpbvzkmv := len) (heq_nogwvvze := same)
      (ev_ursqbimm := noRoles) (ev_dhyobyei := hdr) (hm_vjnynkbf := allocLvl)
      (ev_hfldupyl := blkLvl) (hm_mpzffpar := alloc)
      (ev_jklmnquz := peel) (sg_amvlpzzv := branch) (ev_vyyljjue := nAux)
      (ev_fjigjolm := aux) (ev_txlftlfq := refs) (ev_mijgdqjt := own)
      (cs_yhzkowid := gens) (ev_eyycsyxm := generate) (hc1474 := children) .. =>
    have toFirst := clean.heap_extends.trans <| order.heap_extends.trans <| read.heap_extends.trans <|
      length.heap_extends.trans <| count.heap_extends.trans <| params.heap_extends.trans <|
      orig.heap_extends.trans <| roles.heap_extends.trans elim.heap_extends
    have counts := firstMember bound (Bytes.repAddressRef_heapMono₂ addrTy toFirst base)
      (fun cl hit => inside cl (by rw [children]; simp [hit]))
      (fun cl hit => inside cl (by rw [children]; simp [hit])) elim first
    have ext := clean.heap_extends.trans <| order.heap_extends.trans <| read.heap_extends.trans <|
      length.heap_extends.trans <| count.heap_extends.trans <| params.heap_extends.trans <|
      orig.heap_extends.trans <| roles.heap_extends.trans <| elim.heap_extends.trans first.heap_extends
    have advance := candidate.heap_extends.trans <| nested.heap_extends.trans <|
      n.heap_extends.trans many.heap_extends
    have rows := checkedRows bound (fun cl hc => inside cl (by rw [children]; simp [hc]))
      (Bytes.repAddressRef_heapMono₂ addrTy ext represented) recs
    rw [big] at many
    rw [same] at len
    rcases rows with single | ⟨bytes, c, ms, xs, hash, address, exactRead, shape, small,
      records, projected, rep, size, projections⟩
    · have one := addrLength (repList_heapMono₂ addrListEnum
        (Bytes.repAddressRef_heapMono₂ addrTy) advance single) len
      rw [one] at many
      simp only [List.length_singleton, Nat.cast_one] at many
      exact absurd ((Lib.less_than_fields_field many).2.2.1.mp rfl) (Nat.lt_irrefl _)
    have exactSize := addrLength (repList_heapMono₂ addrListEnum
      (Bytes.repAddressRef_heapMono₂ addrTy) advance rep) len
    rw [size] at exactSize
    rw [exactSize] at many generate
    obtain ⟨_, lt, enough, _⟩ := Lib.less_than_fields_field many
    have nontrivial := enough.mp rfl
    have val : ((ms.size : F)).val = ms.size := ZMod.val_natCast_of_lt (by
      unfold Aiur.Library.U32.Goldilocks.modulus; omega)
    rw [val] at lt nontrivial
    have high : 1 < ms.size := by rwa [show (1 : F).val = 1 by decide] at nontrivial
    have extraLvl : Heap.Extends m0a m0b := by rw [allocLvl]; exact Heap.Extends.snoc _ _
    have extra : Heap.Extends m0 m1 := by rw [alloc]; exact Heap.Extends.snoc _ _
    have phase : Heap.Extends m2 m3 := by
      match branch with
      | .n0 (he_mbothnfu := eq) .. => rw [eq]
      | .other (ev_dnmtlibl := generated) .. => exact generated.heap_extends
    have forward := len.heap_extends.trans <| noRoles.heap_extends.trans <|
      hdr.heap_extends.trans <| extraLvl.trans <| blkLvl.heap_extends.trans <|
      extra.trans <| peel.heap_extends.trans <| phase.trans <|
      nAux.heap_extends.trans <| aux.heap_extends.trans <| refs.heap_extends.trans own.heap_extends
    have later := advance.trans forward
    obtain ⟨entries, eqCount, entriesRep⟩ := flat_values n
    have entriesSmall : entries.length < 2 ^ 39 :=
      RomBound.bounded_length_lt bound
        (c := ⟨Obs.Names.«Lists::length<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»,
          [flatValue], hFlat⟩) (inside _ (by rw [children]; simp)) (List.Mem.head _) entriesRep
    have sizeEq : entries.length = ms.size := Ingress.natCast_inj_56 (by omega) (by omega)
      (Value.field.inj (eqCount.symm.trans exactSize))
    have active := FlatValues.mono (n.heap_extends.trans (many.heap_extends.trans forward)) entriesRep
    have rep' := repList_heapMono₂ addrListEnum
      (Bytes.repAddressRef_heapMono₂ addrTy) later rep
    have visited := visits bound xs 0 rep' active
      (fun cl (hm : cl ∈ gens) => inside cl (by rw [children]; simp [hm])) (by simpa using generate)
    refine ⟨bytes, c, ms, xs, _, _, _, _, _, _, _, _, _, entries, hash, address, exactRead,
      shape, high, lt, records, projected, rep', size, projections, sizeEq, ?_, ?_, counts, slots generate, FlatValues.mono generate.heap_extends active, ?_⟩
    · intro i a atI
      simpa only [Nat.zero_add] using visited i a atI
    · match Obs.«KernelModeled::check_nested_aux».obs nested with
      | .run (ev_qdpidlal := gen) (he_kcelgdaj := result) .. =>
        rw [result]
        exact ⟨_, _, _, gen⟩
    · have before := ext.trans (recs.heap_extends.trans candidate.heap_extends)
      have after := n.heap_extends.trans (many.heap_extends.trans (forward.trans generate.heap_extends))
      match Obs.«KernelModeled::check_nested_aux».obs nested with
      | .run (ev_qdpidlal := gen) (ev75 := firstCount) (ev95 := secondCount)
          (ev129 := compare) (he_kcelgdaj := result) (he_uupfqxod := final) (hc157 := path) .. =>
        rw [result]
        rw [final] at after
        have through := firstCount.heap_extends.trans <| secondCount.heap_extends.trans <|
          compare.heap_extends.trans after
        exact ⟨_, _, _, Bytes.repAddressRef_heapMono₂ addrTy before base, through,
          fun cl hit => inside cl (by rw [children, path]; simp [hit]), gen⟩

def VerifiedSiblings (calls : List (Call F)) (d : Digest) : Prop :=
  OrdinaryFamilies calls d ∧
  ∀ rc block h,
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls →
    ∃ locator mid after b a, Observed "KernelModeled::family_locator" [block] h locator mid ∧
      AddressRef mid b locator ∧ AddressRef h a block ∧ SiblingRows calls block locator b a after

theorem siblings_source : SourceSoundBounded VerifiedSiblings := by
  intro d value heap calls observed bound
  refine ⟨ordinaryFamilies_source d value heap calls observed bound, ?_⟩
  intro rc block h member
  obtain ⟨out, after, cs, run, sub⟩ := observed.call_observed member
  change ObsFn Obs.W "KernelModeled::check_modeled_block" [rc, block] h out after cs at run
  obtain ⟨a, base⟩ := blockAddress bound sub run
  match Obs.«KernelModeled::check_modeled_block».obs run with
  | .run (ev_wnggyske := hint) (ev55 := check) (hc80 := parts) .. =>
    obtain ⟨raw, ld⟩ := locator_load hint
    obtain ⟨_, _, _, _, ext, read, child⟩ := locator_read check
    obtain ⟨bytes, _, _, _, _, _, _, _, _, pins, _⟩ :=
      Ingress.load_verified_constant_spec (Generic.Refinement.Stream.loadValue_extend ext ld) read
    have pointer := Ingress.repAddressRef_of_load_digestV (locator_digest hint ld pins)
    exact ⟨_, _, _, _, a, ⟨_, hint⟩, pointer, base,
      siblings bound (fun cl hc => sub cl (by rw [parts]; simp [hc])) pointer
        (Bytes.repAddressRef_heapMono₂ addrTy hint.heap_extends base) check⟩

theorem siblings_circuit : CircuitSound VerifiedSiblings :=
  circuitSound_of_bounded circuitToSource siblings_source

end IxVM_A.Ordinary
