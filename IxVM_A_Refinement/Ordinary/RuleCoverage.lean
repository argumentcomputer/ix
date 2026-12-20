import IxVM_A_Refinement.Ordinary.PrimaryProof

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (W ixAddr addrTy kciEnum kexprListEnum)

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 120000

def SamePointer (_ : Heap F) (p q : SV) : Prop := p = q

private theorem pointerMono : HeapMono₂ SamePointer := fun _ _ _ _ _ eq => eq

/-- Generating one body per constructor cannot silently end at an
earlier position. The projection load forces the constructor branch. -/
theorem populate_count {calls : List (Call F)} {b : ByteAddr} {num : Nat}
    {rc off block idx np nm nn us levels flat peers own aux sp elim : SV}
    (bounded : Bounded calls) (small : num < 72057594037927936)
    (index : ∃ i, idx = .field i) :
    ∀ (rem c : Nat), c + rem = num →
      ∀ {r : SV} {h h' : Heap F} {cs : List (Call F)},
        (∀ cl ∈ cs, cl ∈ calls) → AddressRef h b block →
        ObsFn W "KernelCheck::populate_rules"
          [rc, .field (num : F), off, block, idx, np, nm, nn, us, levels, flat, peers,
           own, aux, sp, .field (c : F), elim] h r h' cs →
        ∃ bodies : List SV, bodies.length = rem ∧ RepList kexprListEnum SamePointer h' bodies r := by
  obtain ⟨i, rfl⟩ := index
  intro rem
  induction rem with
  | zero =>
    intro c hc r h h' cs _ _ ev
    match Obs.«KernelCheck::populate_rules».obs ev with
    | .n0 (he28 := output) (hm27 := heap) .. =>
      cases output
      cases heap
      exact ⟨[], rfl, Lib.rep_store_nil h⟩
    | .other_Ctor (op17 := op) (hne33 := ne) .. | .other_other (op17 := op) (hne33 := ne) .. =>
      have : c = num := by omega
      subst c
      simp only [evalBinOp, sub_self, Except.ok.injEq] at op
      exact (ne op.symm).elim
  | succ rem ih =>
    intro c hc r h h' cs sub base ev
    match Obs.«KernelCheck::populate_rules».obs ev with
    | .n0 (op17 := op) .. =>
      have := binop_sub_eq_zero_nat (by omega) (by omega) op
      omega
    | .other_other (cs51 := loads) (ev53 := read) (ld47 := ld) (hne466 := ne)
        (hc478 := children) .. =>
      have inside : ∀ cl ∈ loads, cl ∈ calls := fun cl hit => sub cl (by rw [children]; simp [hit])
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, loaded, raw, _⟩ :=
        Ingress.get_ci_cprj_origin_spec (RomBound.bounded_mono bounded inside) base read
      obtain ⟨_, _, _, _, _, _, _, _, _, _, shape, _⟩ := raw
      exact (ne _ rfl ((Except.ok.inj (ld.symm.trans loaded)).trans shape)).elim
    | .other_Ctor (v158 := rhs) (ev53 := read) (ev171 := built)
        (he296 := output) (hm295 := heap) (op456 := inc) (ev320 := recursed)
        (hc465 := children) .. =>
      cases output
      cases heap
      obtain rfl := binop_add_one_nat inc
      have ext := read.heap_extends.trans built.heap_extends
      obtain ⟨bodies, count, rep⟩ := ih (c + 1) (by omega)
        (fun cl hit => sub cl (by rw [children]; simp [hit]))
        (Bytes.repAddressRef_heapMono₂ addrTy ext base) recursed
      exact ⟨rhs :: bodies, by simp [count], Lib.rep_store_cons pointerMono rfl rep⟩

private theorem same_bytes {calls : List (Call F)} (ok : ¬ HashConflict calls)
    {x y : ByteArray} (hx : Hashed calls x) (hy : Hashed calls y)
    (same : _root_.Address.blake3Pure x = _root_.Address.blake3Pure y) : x = y :=
  Classical.byContradiction fun ne => ok ⟨x,y,hx,hy,ne,same⟩

/-- Each stored rule uses the field count of the constructor loaded
at exactly its ordinal in the selected target. -/
theorem compare_fields {refs recur : List _root_.Address} {us : List Ixon.Univ}
    {sharing : List Ixon.Expr} {blobs : List (_root_.Address × ByteArray)}
    {xnp xnmot xnmin xblk xelim xty xmoff : SourceValue F} {numCtors : Nat}
    {calls : List (Call F)} {ba : Bytes.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {idx : Nat} {ind : Ixon.Inductive} {bytes : ByteArray}
    (unique : ¬ HashConflict calls) (hbd : Bounded calls)
    (hashed : Hashed calls bytes) (owner : _root_.Address.blake3Pure bytes = ixAddr ba)
    (hcb : Ixon.deConstantExact bytes = .ok cb) (hms : cb.info = .muts ms)
    (hind : ms[idx]? = some (.indc ind)) (hidx : idx < 72057594037927936)
    (hnc : numCtors < 72057594037927936) (hnct : numCtors = ind.ctors.size) :
    ∀ (rus : List Ixon.RecursorRule) (cbs : List SV) (pos : Nat)
      {xst xcan r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      pos + cbs.length = numCtors →
      Ingress.RawRulesRep refs recur us sharing blobs h pos rus xst →
      RepList kexprListEnum SamePointer h cbs xcan →
      AddressRef h ba xblk →
      (∀ cl ∈ cs, cl ∈ calls) →
      ObsFn W "KernelCheck::compare_rules"
        [xst, xcan, xnp, xnmot, xnmin, xblk, .field (idx : F), .field (numCtors : F),
          .field (pos : F), xelim, xty, xmoff] h r h' cs →
      rus.map (·.fields.toNat) = (ind.ctors.toList.drop pos).map (·.fields.toNat) := by
  intro rus
  induction rus with
  | nil =>
    intro cbs pos xst xcan r h h' cs hsum hrrep hcbs rba hsub ev
    match Obs.«KernelCheck::compare_rules».obs ev with
    | .Nil (ld_ztrqxjii := canonical) .. =>
      have eq := Core.RepList.nil_of_load hcbs canonical
      subst cbs
      rw [List.drop_eq_nil_of_le (by simp at hsum; simp; omega)]
      rfl
    | .Cons_Nil (heq_ztrdtals := impossible) .. =>
      exact absurd (Value.field.inj impossible) zero_ne_one
    | .Cons_Cons (ld12 := ld) .. =>
      cases hrrep with
      | nil cell => exact absurd (Core.load_cell cell ld).1 (by decide)
  | cons ru rest ih =>
    intro cbs pos xst xcan r h h' cs hsum hrrep hcbs rba hsub ev
    match Obs.«KernelCheck::compare_rules».obs ev with
    | .Nil (ld12 := ld) .. =>
      cases hrrep with
      | cons cell _ _ => exact absurd (Core.load_cell cell ld).1 (by decide)
    | .Cons_Nil (heq_ztrdtals := impossible) .. =>
      exact absurd (Value.field.inj impossible) zero_ne_one
    | .Cons_Cons (ld12 := ld) (heq100 := hpos) (ev125 := evlt)
        (cs163 := csci) (ev165 := evci) (ld159 := ldci) (heq288 := hnf)
        (ld302 := ld302) (ev390 := ev390) (ev439 := ev439) (ev507 := ev507)
        (ev553 := ev553) (ev610 := ev610) (op721 := op1) (ev639 := evrec) (hc744 := hc) .. =>
      cases hrrep with
      | cons cell head htail =>
        obtain ⟨_, hxs⟩ := Core.load_cell cell ld
        injection hxs with hval hxs; injection hxs with hrest_eq _; subst hrest_eq
        obtain ⟨hnf_lt, _, hmk, -⟩ := head
        rw [hmk] at hval
        injection hval with _ _ hargs
        injection hargs with _ hargs
        injection hargs with nf_eq _
        rw [hpos] at evci
        have inside : ∀ cl ∈ csci, cl ∈ calls := fun cl hm => hsub cl (by rw [hc]; simp [hm])
        obtain ⟨-, -, -, _, cb', ms', ind', ct, _, _, hash, addr, decode, -, hcb', hms', hct,
          -, load, raw, -⟩ := Ingress.get_ci_cprj_origin_spec (RomBound.bounded_mono hbd inside)
            (Bytes.repAddressRef_heapMono₂ addrTy evlt.heap_extends rba) evci
        rw [load] at ldci
        have eq : cb' = cb := by
          rw [same_bytes unique (Core.hashed_mono inside hash) hashed (addr.trans owner.symm)] at decode
          exact Except.ok.inj (decode.symm.trans hcb)
        subst cb'
        have same := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hms)
        subst ms'
        rw [fval_natCast (by omega), Array.getElem?_toList] at hms'
        have sameInd := Ixon.MutConst.indc.inj (Option.some.inj (hms'.symm.trans hind))
        subst ind'
        rw [fval_natCast (by omega)] at hct
        obtain ⟨-, -, -, fields_lt, -, _, _, _, -, -, rfl, -⟩ := raw
        simp only [kciEnum, Except.ok.injEq, Value.construct.injEq, List.cons.injEq, and_true,
          true_and] at ldci
        have eqFields : ru.fields.toNat = ct.fields.toNat := by
          have body := nf_eq.trans (hnf.trans ldci.2.2.2.2.2.2.1.symm)
          have val := congrArg ZMod.val (Value.field.inj body)
          rw [fval_natCast (by omega), fval_natCast (by omega)] at val
          exact val
        have ext_ci := evlt.heap_extends.trans evci.heap_extends
        obtain ⟨cb, crest, rfl, -, hcrest⟩ :=
          Core.RepList.cons_of_load (repList_heapMono₂ kexprListEnum pointerMono ext_ci hcbs) ld302
        obtain rfl := binop_add_one_nat op1
        have ext_rest : Heap.Extends _ _ :=
          ev390.heap_extends.trans <| ev439.heap_extends.trans <|
            ev507.heap_extends.trans <| ev553.heap_extends.trans ev610.heap_extends
        have tailEq := ih crest (pos + 1) (by simp at hsum; omega)
          (Ingress.RawRulesRep.mono (ext_ci.trans ext_rest) (fun _ hit => hit) htail)
          (repList_heapMono₂ kexprListEnum pointerMono ext_rest hcrest)
          (Bytes.repAddressRef_heapMono₂ addrTy (ext_ci.trans ext_rest) rba)
          (fun cl hm => hsub cl (by rw [hc]; simp [hm])) evrec
        rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hct).1]
        obtain ⟨i, rfl⟩ := List.getElem?_eq_some_iff.mp hct
        simp only [List.map_cons, eqFields, tailEq]

end IxVM_A.Ordinary
