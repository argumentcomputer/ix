import IxVM_A_Refinement.Ordinary.BlockAddress

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM.Refinement IxVM.Consistency

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 100000

/-- Every observed `KernelLevels::level_is_not_zero` call returns `.field 0` or `.field 1`. -/
theorem level_is_not_zero_bit {x_l r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn Obs.W "KernelLevels::level_is_not_zero" [x_l] h r h' cs) :
    r = .field 0 ∨ r = .field 1 := by
  have hmain : ∀ (fname : String) (args : List (SourceValue F)) (h : Heap F) (r : SourceValue F)
      (h' : Heap F) (cs : List (Call F)),
      ObsFn Obs.W fname args h r h' cs → fname = "KernelLevels::level_is_not_zero" →
      ∀ x_l, args = [x_l] → r = .field 0 ∨ r = .field 1 :=
    ObsFn.strong_induction (world := Obs.W)
      (fun fname args _ r _ _ => fname = "KernelLevels::level_is_not_zero" →
        ∀ x_l, args = [x_l] → r = .field 0 ∨ r = .field 1)
      (fun fname args h r h' cs ev ih hfn x_l hargs => by
        subst hfn hargs
        have d0 := ObsFn.function_inv (s := IxVM_A.source)
          IxVM_A.KernelLevels.level_is_not_zero.lookup
          (by simp [IxVM_A.KernelLevels.level_is_not_zero, ControlLower.hasControl]) ev
        simp only [IxVM_A.KernelLevels.level_is_not_zero] at d0
        obtain ⟨_, _, _, _, c1, c2, _, sel, dArm, hcM⟩ := d0.matchValue_inv
        -- Arm 1: Zero => 0
        rcases selectArm_cons_inv sel with ⟨_, rfl⟩ | ⟨_, sel⟩
        · obtain ⟨rfl, _, _⟩ := dArm.literal_inv; exact Or.inl rfl
        -- Arm 2: Param(_) => 0
        rcases selectArm_cons_inv sel with ⟨_, rfl⟩ | ⟨_, sel⟩
        · obtain ⟨rfl, _, _⟩ := dArm.literal_inv; exact Or.inl rfl
        -- Arm 3: Succ(_) => 1
        rcases selectArm_cons_inv sel with ⟨_, rfl⟩ | ⟨_, sel⟩
        · obtain ⟨rfl, _, _⟩ := dArm.literal_inv; exact Or.inr rfl
        -- Arm 4: Max(a, b) => match (...) { (0, 0) => 0, _ => 1 }
        rcases selectArm_cons_inv sel with ⟨_, rfl⟩ | ⟨_, sel⟩
        · obtain ⟨_, _, _, _, _, _, _, sel2, dArm2, _⟩ := dArm.matchValue_inv
          rcases selectArm_cons_inv sel2 with ⟨_, rfl⟩ | ⟨_, sel2⟩
          · obtain ⟨rfl, _, _⟩ := dArm2.literal_inv; exact Or.inl rfl
          · rcases selectArm_cons_inv sel2 with ⟨_, rfl⟩ | ⟨_, sel2⟩
            · obtain ⟨rfl, _, _⟩ := dArm2.literal_inv; exact Or.inr rfl
            · exact (selectArm_nil_inv sel2).elim
        -- Arm 5: IMax(_, b) => level_is_not_zero(b)
        rcases selectArm_cons_inv sel with ⟨_, rfl⟩ | ⟨_, sel⟩
        · obtain ⟨vs, _, _, cs', aArgs, evTail, hc⟩ := dArm.call_inv
          rw [instanceName_plain_some] at evTail
          obtain ⟨xb, vs', _, _, _, rfl, _, aNil, hcA⟩ := aArgs.cons_inv
          obtain ⟨rfl, _, hcN⟩ := aNil.nil_inv
          have hlt : cs'.length < cs.length := by
            rw [hcM, hc, hcA, hcN]; simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          exact ih _ _ _ _ _ _ hlt evTail rfl xb rfl
        · exact (selectArm_nil_inv sel).elim)
  exact hmain _ _ _ _ _ _ ev rfl x_l rfl

theorem DigestAt.agree {h m : Heap F} {ptr : SV} {xs ys : ByteArray}
    (ext : Heap.Extends h m) (left : DigestAt h ptr xs) (right : DigestAt m ptr ys) :
    _root_.Address.blake3Pure xs = _root_.Address.blake3Pure ys := by
  obtain ⟨v, a, rfl, ld, first⟩ := left
  obtain ⟨w, b, rfl, ld', second⟩ := right
  have same := Except.ok.inj ((Generic.Refinement.Stream.loadValue_extend ext ld).symm.trans ld')
  subst w
  have eq : Blake3.Pure.digest a = Blake3.Pure.digest b := by
    apply Vector.ext
    intro i hi
    exact Ingress.bv_inj (Except.ok.inj ((first i hi).symm.trans (second i hi)))
  rw [Ingress.blake3Pure_eq, Ingress.blake3Pure_eq, eq]

def ElimRead (calls : List (Call F)) (b : ByteAddr) (c : Ixon.Constant)
    (ms : Array Ixon.MutConst) (first : Ixon.Inductive) (off : SV) : Prop :=
  ∃ blobs h ty rc ctx level middle before after,
    Ingress.HashedPairs calls blobs ∧
    Ingress.RawConvExpr c.refs.toList (Ingress.blockRecurAddrs (Core.ixAddr b) ms.toList)
      c.univs.toList c.sharing.toList blobs h 4294967295 first.typ ty ∧
    Observed "KernelCheck::get_result_sort_level"
      [rc, ty, .field ((first.params.toNat + first.indices.toNat : Nat) : F), ctx] h level middle ∧
    Heap.Extends middle before ∧ Observed "KernelLevels::level_is_not_zero" [level] before off after

/-- Common header counts are read from slot zero of this block.
The elimination offset is one bit. -/
def Counts (calls : List (Call F)) (b : ByteAddr) (np bnl off : SV) : Prop :=
  ∃ (bytes : ByteArray) (c : Ixon.Constant) (ms : Array Ixon.MutConst) (first : Ixon.Inductive),
    Hashed calls bytes ∧ _root_.Address.blake3Pure bytes = Core.ixAddr b ∧
    Ixon.deConstantExact bytes = .ok c ∧ c.info = .muts ms ∧ ms[0]? = some (.indc first) ∧
    bnl = .field (first.lvls.toNat : F) ∧ np = .field (first.params.toNat : F) ∧
    first.lvls.toNat < 4294967296 ∧ first.params.toNat < 72057594037927936 ∧
    (off = .field 0 ∨ off = .field 1) ∧
    ((∀ x y, Hashed calls x → Hashed calls y →
      _root_.Address.blake3Pure x = _root_.Address.blake3Pure y → x = y) → ElimRead calls b c ms first off)

theorem firstMember {calls es cs : List (Call F)} {b : ByteAddr} {rc block originals np nl off output : SV}
    {h m last : Heap F}
    (bound : Bounded calls) (base : AddressRef m b block) (sub : ∀ cl ∈ cs, cl ∈ calls)
    (elimSub : ∀ cl ∈ es, cl ∈ calls)
    (elim : ObsFn Obs.W "KernelModeled::block_elim" [rc, originals] h (.tuple [nl, off]) m es)
    (visit : ObsFn Obs.W "KernelModeled::check_originals"
      [rc, block, originals, np, nl, .field 0] m output last cs) :
    Counts calls b np nl off := by
  match Obs.«KernelModeled::block_elim».obs elim with
  | .run (m27 := loadedHeap) (m151 := afterNil) (cs41 := firstCalls)
      (ld11 := cons) (ev43 := lookup) (ld37 := firstLoaded) (op147 := plus)
      (hm159 := allocate) (ev115 := sort) (ev176 := peers)
      (he213 := result) (ev232 := level) (hc242 := all) .. =>
    have bit := level_is_not_zero_bit level
    have offset := (List.cons.inj (List.cons.inj (Value.tuple.inj result)).2).1
    rw [← offset] at bit
    match Obs.«KernelModeled::check_originals».obs visit with
    | .Nil (ld_bolbylmd := nil) .. =>
      have list := Generic.Refinement.Stream.loadValue_extend elim.heap_extends cons
      exact absurd (Value.construct.inj (Except.ok.inj (list.symm.trans nil))).2.1 (by decide)
    | .Cons (ld_bolbylmd := firstCell) (cs_dhuytgng := loads) (ev_fnvkiccg := load) (ld_gyhswifc := held)
        (ev_rvcqomfz := owner) (heq_jvyjquuw := correct) (heq_cqbgafzc := slot)
        (heq_rgvolmzh := levels) (heq_tlokrjpg := params) (hc_gtnunfxa := children) .. =>
      have inside : ∀ cl ∈ loads, cl ∈ calls := fun cl hit => sub cl (by rw [children]; simp [hit])
      obtain ⟨a, bytes, raw, ref, ip, c, ms, ind, actual, _, digest, rawHash, rawRead, rawProj, parent, hashed, key, decoded, shape,
        member, small, _, _, indexEq, _, _, levelsEq, paramsEq, levelSmall, paramSmall, _⟩ :=
        targetParent (RomBound.bounded_mono bound inside) load held
      rw [correct] at owner
      have eq := (Lib.address_eq_spec owner actual
        (Bytes.repAddressRef_heapMono₂ Core.addrTy load.heap_extends base)).1
      have addr : a = b := by
        by_contra ne
        rw [ite_eq_right ne] at eq
        exact one_ne_zero (Value.field.inj eq)
      subst a
      have atZero : ip.idx.toNat = 0 := by
        have e := congrArg ZMod.val (Value.field.inj (indexEq.symm.trans slot))
        rw [ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega),
          ZMod.val_zero] at e
        exact e
      rw [atZero] at member
      refine ⟨bytes, c, ms, ind, Core.hashed_mono inside hashed, key, decoded, shape, member,
        levels.symm.trans levelsEq, params.symm.trans paramsEq, levelSmall, paramSmall, bit, ?_⟩
      intro unique
      have initial : ∀ cl ∈ firstCalls, cl ∈ calls :=
        fun cl hit => elimSub cl (by rw [all]; simp [hit])
      obtain ⟨a', data, raw', ref', ip', c', ms', ind', _, _, digest', rawHash', rawRead',
        rawProj', parent', hash', key', decode', shape', member', _, _, _, _, _, indices,
        _, parameters, _, _, blobs, hp, rawType⟩ :=
        targetParent (RomBound.bounded_mono bound initial) lookup firstLoaded
      have cells := Except.ok.inj ((Generic.Refinement.Stream.loadValue_extend elim.heap_extends cons).symm.trans firstCell)
      have firstEq := (List.cons.inj (Value.construct.inj cells).2.2).1
      rw [firstEq] at digest'
      have rawEq := unique _ _ (Core.hashed_mono initial rawHash') (Core.hashed_mono inside rawHash)
        (digest'.agree elim.heap_extends digest)
      subst raw'
      have refEq := Except.ok.inj (rawRead'.symm.trans rawRead)
      subst ref'
      have ipEq := Ixon.ConstantInfo.iPrj.inj (rawProj'.symm.trans rawProj)
      subst ip'
      have keyEq := parent'.symm.trans parent
      have dataEq := unique _ _ (Core.hashed_mono initial hash') (Core.hashed_mono inside hashed)
        (key'.trans (keyEq.trans key.symm))
      subst data
      have cEq := Except.ok.inj (decode'.symm.trans decoded)
      subst c'
      have msEq := Ixon.ConstantInfo.muts.inj (shape'.symm.trans shape)
      subst ms'
      rw [atZero] at member'
      have indEq := Ixon.MutConst.indc.inj (Option.some.inj (member'.symm.trans member))
      subst ind'
      rw [keyEq] at rawType
      have ext : Heap.Extends loadedHeap afterNil := by rw [allocate]; exact Heap.Extends.snoc _ _
      rw [parameters, indices] at plus
      simp only [evalBinOp, Except.ok.injEq] at plus
      rw [← plus, ← Nat.cast_add] at sort
      rw [← offset] at level
      exact ⟨blobs, _, _, _, _, _, _, _, _, Ingress.HashedPairs.sub initial hp,
        rawType.mono ext (fun _ hit => hit), ⟨_, sort⟩, peers.heap_extends, ⟨_, level⟩⟩

end IxVM_A.Ordinary
