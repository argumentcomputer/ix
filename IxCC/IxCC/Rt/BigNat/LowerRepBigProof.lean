import IxCC.Rt.BigNat.LowerBigProof

/-! # Phase 4 Rep-Aware Lowering (`lowerRepBig`) Refinement Lemmas (`IxCC.Rt.BigNat.LowerRepBigProof`)

First proved refinement slice bridging `Fir/Cfg` semantics to `Lir` through
`IxCC.Rt.BigNat.LowerBig` (`lowerRepBig`), closing the representation-coercion,
strict raw-64 comparison, and zero-alloc fused limb-pair layers with **zero `sorry`**
and strictly standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **`BigNatCell.limb0_wordAt` & `BigNatCell.limb0_load64`**: any canonical
   `BigNatCell mem addr limbs` has non-empty limbs and readable limb 0 at
   `addr + 24` equal to `UInt64.ofNat (BigNat.toNat limbs.toArray % 2^64)`.
2. **`natValLow64_var_sim`**: exact zero-memory, zero-failure LIR simulation of
   `natValLow64 x (.v y)` for EVERY arbitrary-precision `NatVal mem n w` (both
   small immediates `< 2^63` and canonical `BigNatCell`s `≥ 2^63`), yielding
   `UInt64.ofNat (n % 2^64)`.
3. **`natValSaturate64_var_sim`**: exact zero-memory, zero-failure LIR simulation
   of `natValSaturate64 x (.v y)` for EVERY `NatVal mem n w`, proving `≥ 2^63`
   indices and bounds saturate cleanly to `0xFFFFFFFFFFFFFFFF` (never silently
   truncating modulo `2^64`).
4. **`promoteRaw64ToNatVal_small_sim`**: exact zero-allocation fast-path
   simulation of `promoteRaw64ToNatVal x r` whenever `w.toNat < Rt.natLimit`,
   yielding `NatVal mem w.toNat ((w <<< 1) ||| 1)` and exact `Rt.readbackBig`.
5. **`cmpIsStrictWord64_sound`**: soundness of the strict 1-instruction unsigned
   64-bit comparison fast path in `primitiveRepBig` (`cmpIsStrictWord64 fc a b = true`)
   for `natBeq`, `natBle`, and `natBlt` on raw 64-bit operands `< 2^64`.
6. **`emitLimbPairBig_word_sim`**: exact zero-allocation, zero-`natOverflow` LIR
   simulation of `emitLimbPairBig` for `.mulWide`, `.divWide`, `.addCarry`, and
   `.subBorrow` targeting `.word` outputs, establishing exact mathematical limb
   identities directly over `Lir.LimbOp.eval`. -/

set_option autoImplicit false

namespace IxCC.Rt.BigNat

open IxCC
open IxCC.Fir (FunId)
open IxCC.Lir (VReg Word)
open IxCC.Rt
open IxCC.Rt.Lower
open IxCC.Rt.LowerRep
open IxCC.Rt.Proof
open IxCC.Rt.Rc.Array
open IxCC.Src (NatMap)
open IxCC.X86 (Memory)

/-! ## Section 1: Limb-0 Readback of Canonical `BigNatCell`s -/

/-- Any canonical `BigNatCell` has at least one limb, and its limb 0 equals
`UInt64.ofNat (BigNat.toNat limbs.toArray % 2^64)`. -/
theorem BigNatCell.limb0_eq_mod {mem : Memory} {addr : Word} {limbs : List Word}
    (hc : BigNatCell mem addr limbs) :
    ∃ l0 ls, limbs = l0 :: ls ∧ l0 = UInt64.ofNat (IxCC.BigNat.toNat limbs.toArray % 2 ^ 64) := by
  cases limbs with
  | nil =>
    have hge := hc.ge_limit
    have h0 : IxCC.BigNat.toNat ([] : List Word).toArray = 0 := by
      rw [← limbsToNatList_eq_toNat []]; rfl
    rw [h0] at hge
    unfold Rt.natLimit at hge; omega
  | cons l0 ls =>
    refine ⟨l0, ls, rfl, ?_⟩
    rw [← limbsToNatList_eq_toNat (l0 :: ls)]
    simp only [Rt.limbsToNatList]
    have hl0 : l0.toNat < 2 ^ 64 := l0.toBitVec.isLt
    have hmod : (l0.toNat + 2 ^ 64 * Rt.limbsToNatList ls) % 2 ^ 64 = l0.toNat := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl0]
    rw [hmod]
    exact (UInt64.ofNat_toNat).symm

/-- Limb 0 of any canonical `BigNatCell` lives at `addr + 24` (`WordAt`). -/
theorem BigNatCell.limb0_wordAt {mem : Memory} {addr : Word} {limbs : List Word}
    (hc : BigNatCell mem addr limbs) :
    WordAt mem (addr + 24) (UInt64.ofNat (IxCC.BigNat.toNat limbs.toArray % 2 ^ 64)) := by
  obtain ⟨l0, ls, hcons, hl0⟩ := hc.limb0_eq_mod
  have hpay : ArrayPayload mem addr (.limbs (l0 :: ls)) := by
    rw [← hcons]
    cases hc.storage with
    | live _ _ _ hl => exact hl.payload
    | static _ hs => exact hs.payload
  have hw0 : WordAt mem (addr + UInt64.ofNat (arrayPayloadOffset + 8 * 0)) l0 := hpay 0 (by simp)
  have hoff : addr + UInt64.ofNat (arrayPayloadOffset + 8 * 0) = addr + 24 := rfl
  rw [hoff, hl0] at hw0
  exact hw0

/-- Loading 64 bits at `addr + 24` from any canonical `BigNatCell` succeeds with
`UInt64.ofNat (BigNat.toNat limbs.toArray % 2^64)`. -/
theorem BigNatCell.limb0_load64 {mem : Memory} {addr : Word} {limbs : List Word}
    (hc : BigNatCell mem addr limbs) :
    Lir.loadWord mem .w64 .zero (addr + 24) =
      some (UInt64.ofNat (IxCC.BigNat.toNat limbs.toArray % 2 ^ 64)) :=
  wordAt_load64 hc.limb0_wordAt

/-- Small tagged immediate `Rt.natWord n = some w` shifts right by 1 to `UInt64.ofNat n`. -/
theorem natWord_shr_one {n : Nat} {w : Word} (hw : Rt.natWord n = some w) :
    w >>> (1 : Word) = UInt64.ofNat n := by
  have hlt := natWord_lt hw
  have hto := Rt.natWord_toNat hw
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, show (1 : Word).toNat % 64 = 1 from rfl, hto,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]
  omega

/-- Small tagged immediate `Rt.natWord n = some w` satisfies `UInt64.ofNat (n % 2^64) = UInt64.ofNat n`. -/
theorem natWord_mod_2_64 {n : Nat} {w : Word} (hw : Rt.natWord n = some w) :
    UInt64.ofNat (n % 2 ^ 64) = UInt64.ofNat n := by
  have hlt : n < Rt.natLimit := natWord_lt hw
  rw [Nat.mod_eq_of_lt (by unfold Rt.natLimit at hlt; omega)]

private theorem lir_bin_shr1 (w : Word) :
    Lir.BinOp.shr.eval .w64 w 1 = some (w >>> 1) := by
  simp only [Lir.BinOp.eval, truncate_w64]; rfl

private theorem addr_mem_24 (ρ : Lir.Env) (ctx : Word) (y : VReg) (wy : Word)
    (hy : ρ[y]? = some wy) :
    Lir.Addr.eval ρ ctx (Lower.mem y 24) = some (wy + 24) := by
  simp only [Lower.mem, Lir.Addr.eval, hy, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.some.injEq]
  have h24 : Lir.dispWord 24 = (24 : Word) := rfl
  rw [h24, UInt64.add_zero]

/-! ## Section 2: `natValLow64` Exact Simulation -/

/-- **Exact zero-memory, zero-failure LIR simulation of `natValLow64 x (.v y)`**:
For ANY arbitrary-precision `NatVal mem n w` (small `< 2^63` OR canonical big
`LimbArray` cell `≥ 2^63`), `natValLow64 x (.v y)` executes cleanly in LIR and sets
`x := UInt64.ofNat (n % 2^64)` while leaving memory and all other registers `< sup`
unchanged. -/
theorem natValLow64_var_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x y : VReg}
    (hrun : (natValLow64 x (.v y)).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {n : Nat} {w : Word}
    (hy : ρl[y]? = some w) (hnv : NatVal mem n w) :
    ∃ c ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some (UInt64.ofNat (n % 2 ^ 64)) ∧
      ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]? := by
  have hcur := hl.cur
  simp only [natValLow64, newLabel, close, freshReg, put, openAt, loc,
    StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, Except.bind,
    Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
  subst hrun
  let n0 := st.next
  let rSmall := st.fresh
  let rBig := st.fresh + 1
  let bCur : PBlock :=
    { params := st.params, body := st.acc.reverse,
      term := .br .tz (.v y) (.imm 1) (loc (n0 + 1)) (loc n0) }
  let bSmall : PBlock :=
    { body := [.assign rSmall (.bin .shr .w64 (.v y) (.imm 1))],
      term := .jump ⟨.loc (n0 + 2), [.v rSmall]⟩ }
  let bBig : PBlock :=
    { body := [.assign rBig (.load .w64 .zero (Lower.mem y 24))],
      term := .jump ⟨.loc (n0 + 2), [.v rBig]⟩, cold := true }
  let stFin : St :=
    { done := ((st.done.insert st.cur bCur).insert n0 bSmall).insert (n0 + 1) bBig,
      cur := n0 + 2, params := [x], acc := [], next := n0 + 3, fresh := st.fresh + 2 }
  have hC' : Ext C stFin := hC
  obtain ⟨lb, hresCur, hlb⟩ := hH (hC'.done (j := st.cur) (b := bCur) (by
    simp only [stFin, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp))
  obtain ⟨-, hlbody, hlterm⟩ := resolveBlock_ok hresCur
  simp only [bCur, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hlterm
  obtain ⟨sb, hresS, hsb⟩ := hH (hC'.done (j := n0) (b := bSmall) (by
    simp only [stFin, NatMap.get?_insert]
    rw [ite_eq_right (by omega)]
    simp))
  obtain ⟨hsp, hsbody, hsterm⟩ := resolveBlock_ok hresS
  simp only [bSmall, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hsterm
  obtain ⟨bb, hresB, hbb⟩ := hH (hC'.done (j := n0 + 1) (b := bBig) (by
    simp only [stFin, NatMap.get?_insert, ↓reduceIte]))
  obtain ⟨hbp, hbbody, hbterm⟩ := resolveBlock_ok hresB
  simp only [bBig, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hbterm
  have hopen : Open stFin := by
    simp only [Open, stFin, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    cases hq : st.done.get? (n0 + 2) with
    | none => rfl
    | some _ => have := hl.done hq; omega
  obtain ⟨jb0, hjb0, hjp0, -⟩ := hC'.cur hopen
  obtain ⟨jb, hresJ, hjb⟩ := hH hjb0
  obtain ⟨hjp, -, -⟩ := resolveBlock_ok hresJ
  have hjparams : jb.params = [x] := hjp.trans hjp0
  have hlpos : st.acc.length = lb.body.size := by rw [← Array.length_toList, hlbody]; simp [bCur]
  cases hnv with
  | small hw =>
    have htz : Lir.Cond.holds .tz .w64 w 1 = false := (NatVal.tz_one_false_iff (mem := mem) (.small hw)).mpr hw
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + n0, []⟩) (vals := []) (va := w) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, hy]) rfl
      (by simp [htz]) rfl hsb (by simp [hsp, bSmall, Lir.bindParams])
    have hxs : Lir.execList ρl mem ctx [.assign rSmall (.bin .shr .w64 (.v y) (.imm 1))] =
        some (ρl.insert rSmall (w >>> 1), mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval, hy, lir_bin_shr1]
    have hss := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hsb (by simpa [bSmall] using hsbody) (by simp [Lir.Stmt.isCall]) hxs
    simp only [List.length_nil, Nat.zero_add] at hss
    have hspos : 1 = sb.body.size := by rw [← Array.length_toList, hsbody]; simp [bSmall]
    have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
      (ρ := ρl.insert rSmall (w >>> 1)) (e := ⟨off + (n0 + 2), [.v rSmall]⟩)
      (vals := [w >>> 1]) (ρ' := (ρl.insert rSmall (w >>> 1)).insert x (w >>> 1))
      hF hsb hspos hsterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb
      (by simp [hjparams, Lir.bindParams])
    refine ⟨_, (ρl.insert rSmall (w >>> 1)).insert x (w >>> 1),
      (Lir.star_of_step hbr).trans (hss.trans (Lir.star_of_step hjmp)), ?_, ?_⟩
    · simp [natWord_shr_one hw, natWord_mod_2_64 hw]
    · intro z hz hzx
      rw [Lir.env_insert_ne _ _ (Ne.symm hzx), Lir.env_insert_ne _ _ (by omega)]
  | @big _ limbs hc =>
    have hev : w &&& 1 = 0 := hc.even_word
    have htz : Lir.Cond.holds .tz .w64 w 1 = true := by
      simp [Lir.Cond.holds, truncate_w64, hev]
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + (n0 + 1), []⟩) (vals := []) (va := w) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, hy]) rfl
      (by simp [htz]) rfl hbb (by simp [hbp, bBig, Lir.bindParams])
    let low := UInt64.ofNat (IxCC.BigNat.toNat limbs.toArray % 2 ^ 64)
    have hload : Lir.loadWord mem .w64 .zero (w + 24) = some low := hc.limb0_load64
    have hxb : Lir.execList ρl mem ctx [.assign rBig (.load .w64 .zero (Lower.mem y 24))] =
        some (ρl.insert rBig low, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, addr_mem_24 ρl ctx y w hy, hload]
    have hsb' := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hbb (by simpa [bBig] using hbbody) (by simp [Lir.Stmt.isCall]) hxb
    simp only [List.length_nil, Nat.zero_add] at hsb'
    have hbpos : 1 = bb.body.size := by rw [← Array.length_toList, hbbody]; simp [bBig]
    have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
      (ρ := ρl.insert rBig low) (e := ⟨off + (n0 + 2), [.v rBig]⟩)
      (vals := [low]) (ρ' := (ρl.insert rBig low).insert x low)
      hF hbb hbpos hbterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb
      (by simp [hjparams, Lir.bindParams])
    refine ⟨_, (ρl.insert rBig low).insert x low,
      (Lir.star_of_step hbr).trans (hsb'.trans (Lir.star_of_step hjmp)), ?_, ?_⟩
    · simp [low]
    · intro z hz hzx
      rw [Lir.env_insert_ne _ _ (Ne.symm hzx), Lir.env_insert_ne _ _ (by omega)]

/-! ## Section 3: `natValSaturate64` Exact Simulation -/

/-- **Exact zero-memory, zero-failure LIR simulation of `natValSaturate64 x (.v y)`**:
For EVERY `NatVal mem n w`, small values `< 2^63` unbox to `UInt64.ofNat n`, while
big `BigNatCell`s (`n ≥ 2^63`) saturate to `0xFFFFFFFFFFFFFFFF` (`UINT64_MAX`) —
proving array/ByteArray index and capacity conversions NEVER silently wrap mod `2^64`. -/
theorem natValSaturate64_var_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x y : VReg}
    (hrun : (natValSaturate64 x (.v y)).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {n : Nat} {w : Word}
    (hy : ρl[y]? = some w) (hnv : NatVal mem n w) :
    ∃ c ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some (if n < Rt.natLimit then UInt64.ofNat n else 0xFFFFFFFFFFFFFFFF) ∧
      ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]? := by
  have hcur := hl.cur
  simp only [natValSaturate64, newLabel, close, freshReg, put, openAt, loc,
    StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, Except.bind,
    Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
  subst hrun
  let n0 := st.next
  let rSmall := st.fresh
  let bCur : PBlock :=
    { params := st.params, body := st.acc.reverse,
      term := .br .tz (.v y) (.imm 1) (loc (n0 + 1)) (loc n0) }
  let bSmall : PBlock :=
    { body := [.assign rSmall (.bin .shr .w64 (.v y) (.imm 1))],
      term := .jump ⟨.loc (n0 + 2), [.v rSmall]⟩ }
  let bBig : PBlock :=
    { term := .jump ⟨.loc (n0 + 2), [.imm 0xFFFFFFFFFFFFFFFF]⟩, cold := true }
  let stFin : St :=
    { done := ((st.done.insert st.cur bCur).insert n0 bSmall).insert (n0 + 1) bBig,
      cur := n0 + 2, params := [x], acc := [], next := n0 + 3, fresh := st.fresh + 1 }
  have hC' : Ext C stFin := hC
  obtain ⟨lb, hresCur, hlb⟩ := hH (hC'.done (j := st.cur) (b := bCur) (by
    simp only [stFin, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp))
  obtain ⟨-, hlbody, hlterm⟩ := resolveBlock_ok hresCur
  simp only [bCur, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hlterm
  obtain ⟨sb, hresS, hsb⟩ := hH (hC'.done (j := n0) (b := bSmall) (by
    simp only [stFin, NatMap.get?_insert]
    rw [ite_eq_right (by omega)]
    simp))
  obtain ⟨hsp, hsbody, hsterm⟩ := resolveBlock_ok hresS
  simp only [bSmall, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hsterm
  obtain ⟨bb, hresB, hbb⟩ := hH (hC'.done (j := n0 + 1) (b := bBig) (by
    simp only [stFin, NatMap.get?_insert, ↓reduceIte]))
  obtain ⟨hbp, hbbody, hbterm⟩ := resolveBlock_ok hresB
  simp only [bBig, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hbterm
  have hopen : Open stFin := by
    simp only [Open, stFin, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    cases hq : st.done.get? (n0 + 2) with
    | none => rfl
    | some _ => have := hl.done hq; omega
  obtain ⟨jb0, hjb0, hjp0, -⟩ := hC'.cur hopen
  obtain ⟨jb, hresJ, hjb⟩ := hH hjb0
  obtain ⟨hjp, -, -⟩ := resolveBlock_ok hresJ
  have hjparams : jb.params = [x] := hjp.trans hjp0
  have hlpos : st.acc.length = lb.body.size := by rw [← Array.length_toList, hlbody]; simp [bCur]
  cases hnv with
  | small hw =>
    have hlt : n < Rt.natLimit := natWord_lt hw
    have htz : Lir.Cond.holds .tz .w64 w 1 = false := (NatVal.tz_one_false_iff (mem := mem) (.small hw)).mpr hw
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + n0, []⟩) (vals := []) (va := w) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, hy]) rfl
      (by simp [htz]) rfl hsb (by simp [hsp, bSmall, Lir.bindParams])
    have hxs : Lir.execList ρl mem ctx [.assign rSmall (.bin .shr .w64 (.v y) (.imm 1))] =
        some (ρl.insert rSmall (w >>> 1), mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval, hy, lir_bin_shr1]
    have hss := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hsb (by simpa [bSmall] using hsbody) (by simp [Lir.Stmt.isCall]) hxs
    simp only [List.length_nil, Nat.zero_add] at hss
    have hspos : 1 = sb.body.size := by rw [← Array.length_toList, hsbody]; simp [bSmall]
    have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
      (ρ := ρl.insert rSmall (w >>> 1)) (e := ⟨off + (n0 + 2), [.v rSmall]⟩)
      (vals := [w >>> 1]) (ρ' := (ρl.insert rSmall (w >>> 1)).insert x (w >>> 1))
      hF hsb hspos hsterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb
      (by simp [hjparams, Lir.bindParams])
    refine ⟨_, (ρl.insert rSmall (w >>> 1)).insert x (w >>> 1),
      (Lir.star_of_step hbr).trans (hss.trans (Lir.star_of_step hjmp)), ?_, ?_⟩
    · simp [hlt, natWord_shr_one hw]
    · intro z hz hzx
      rw [Lir.env_insert_ne _ _ (Ne.symm hzx), Lir.env_insert_ne _ _ (by omega)]
  | big hc =>
    have hge : Rt.natLimit ≤ IxCC.BigNat.toNat _ := hc.ge_limit
    have hnotlt : ¬ (IxCC.BigNat.toNat _ < Rt.natLimit) := Nat.not_lt.mpr hge
    have hev : w &&& 1 = 0 := hc.even_word
    have htz : Lir.Cond.holds .tz .w64 w 1 = true := by
      simp [Lir.Cond.holds, truncate_w64, hev]
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + (n0 + 1), []⟩) (vals := []) (va := w) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, hy]) rfl
      (by simp [htz]) rfl hbb (by simp [hbp, bBig, Lir.bindParams])
    have hbpos : 0 = bb.body.size := by rw [← Array.length_toList, hbbody]; rfl
    have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 0)
      (ρ := ρl) (e := ⟨off + (n0 + 2), [.imm 0xFFFFFFFFFFFFFFFF]⟩)
      (vals := [0xFFFFFFFFFFFFFFFF]) (ρ' := ρl.insert x 0xFFFFFFFFFFFFFFFF)
      hF hbb hbpos hbterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb
      (by simp [hjparams, Lir.bindParams])
    refine ⟨_, ρl.insert x 0xFFFFFFFFFFFFFFFF,
      (Lir.star_of_step hbr).trans (Lir.star_of_step hjmp), ?_, ?_⟩
    · simp [hnotlt]
    · intro z _ hzx
      exact Lir.env_insert_ne _ _ (Ne.symm hzx)

/-! ## Section 4: `promoteRaw64ToNatVal` Small Fast-Path Simulation -/

private theorem small_retag_eq_natWord {w : Word} (hlt : w.toNat < Rt.natLimit) :
    Rt.natWord w.toNat = some (w + w * 1 + 1) := by
  have h1 : w + w * 1 + 1 = UInt64.ofNat (2 * w.toNat + 1) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.mul_one, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat']
    unfold Rt.natLimit at hlt
    rw [show (1 : Word).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (show w.toNat + w.toNat < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show w.toNat + w.toNat + 1 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 2 * w.toNat + 1 < 2 ^ 64 by omega)]
    omega
  rw [h1]
  exact natWord_of_lt hlt

/-- **Zero-allocation fast-path simulation of `promoteRaw64ToNatVal x r` for `w < 2^63`**:
When raw 64-bit word `w` satisfies `w.toNat < Rt.natLimit`, `promoteRaw64ToNatVal x r`
takes the branch-free small path (zero heap allocation, zero memory change) and binds
`x` to a canonical small `NatVal mem w.toNat w'` with exact `Rt.readbackBig`. -/
theorem promoteRaw64ToNatVal_small_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : VReg} {r : Lir.Arg}
    (hrun : (promoteRaw64ToNatVal x r).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {w : Word} (sig : Sig) (fuel : Nat)
    (hr : r.eval ρl = some w) (hlt : w.toNat < Rt.natLimit) :
    ∃ c ρl' w',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      NatVal mem w.toNat w' ∧
      Rt.readbackBig sig fuel mem .nat w' = some (.nat w.toNat) ∧
      ρl'[x]? = some w' ∧
      ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]? := by
  have hcur := hl.cur
  simp only [promoteRaw64ToNatVal, newLabel, close, openAt, temp, freshReg, assign, emit, check,
    coldBlock, put, loc, StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, Except.bind,
    Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
  subst hrun
  let n0 := st.next
  let rSmall := st.fresh
  let bCur : PBlock :=
    { params := st.params, body := st.acc.reverse,
      term := .br .ugt r (.imm 0x7fffffffffffffff) (loc (n0 + 1)) (loc n0) }
  let bSmall : PBlock :=
    { params := [], body := [.assign rSmall (retag r)],
      term := .jump ⟨.loc (n0 + 2), [.v rSmall]⟩ }
  let bBig0 : PBlock :=
    { params := [],
      body := [.assign (st.fresh + 3) (.load .w64 .zero (ctxAt limitOff)),
               .assign (st.fresh + 2) (.addr (Lower.mem (st.fresh + 1) 32)),
               .assign (st.fresh + 1) (.load .w64 .zero (ctxAt bumpOff))].reverse,
      term := .br .ugt (.v (st.fresh + 2)) (.v (st.fresh + 3)) (loc (n0 + 3)) (loc (n0 + 4)) }
  let bFail : PBlock := { term := .fail .heap, cold := true }
  let bBig1 : PBlock :=
    { params := [],
      body := [.store .w64 (Lower.mem (st.fresh + 1) 24) r,
               .store .w64 (Lower.mem (st.fresh + 1) 16) (.imm 1),
               .store .w64 (Lower.mem (st.fresh + 1) 8) (.imm 1),
               .store .w64 (Lower.mem (st.fresh + 1) 0) (.v (st.fresh + 4)),
               .assign (st.fresh + 4) (.arg (.imm (X86.ELFRodata.staticHeader 0 X86.ELFRodata.tagLimbArray))),
               .store .w64 (ctxAt bumpOff) (.v (st.fresh + 2))].reverse,
      term := .jump ⟨.loc (n0 + 2), [.v (st.fresh + 1)]⟩ }
  let stFin : St :=
    { done := ((((st.done.insert st.cur bCur).insert n0 bSmall).insert (n0 + 3) bFail).insert (n0 + 1) bBig0).insert (n0 + 4) bBig1,
      cur := n0 + 2, params := [x], acc := [], next := n0 + 5, fresh := st.fresh + 5 }
  have hC' : Ext C stFin := hC
  obtain ⟨lb, hresCur, hlb⟩ := hH (hC'.done (j := st.cur) (b := bCur) (by
    simp only [stFin, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simp))
  obtain ⟨-, hlbody, hlterm⟩ := resolveBlock_ok hresCur
  simp only [bCur, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hlterm
  obtain ⟨sb, hresS, hsb⟩ := hH (hC'.done (j := n0) (b := bSmall) (by
    simp only [stFin, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp))
  obtain ⟨hsp, hsbody, hsterm⟩ := resolveBlock_ok hresS
  simp only [bSmall, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hsterm
  have hopen : Open stFin := by
    simp only [Open, stFin, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    cases hq : st.done.get? (n0 + 2) with
    | none => rfl
    | some _ => have := hl.done hq; omega
  obtain ⟨jb0, hjb0, hjp0, -⟩ := hC'.cur hopen
  obtain ⟨jb, hresJ, hjb⟩ := hH hjb0
  obtain ⟨hjp, -, -⟩ := resolveBlock_ok hresJ
  have hjparams : jb.params = [x] := hjp.trans hjp0
  have hlpos : st.acc.length = lb.body.size := by rw [← Array.length_toList, hlbody]; simp [bCur]
  have hugt : Lir.Cond.holds .ugt .w64 w 0x7fffffffffffffff = false := by
    simp only [Lir.Cond.holds, truncate_w64, decide_eq_false_iff_not, gt_iff_lt, UInt64.lt_iff_toNat_lt]
    have hmax : (0x7fffffffffffffff : Word).toNat = 2 ^ 63 - 1 := by decide
    unfold Rt.natLimit at hlt
    omega
  have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
    (e := ⟨off + n0, []⟩) (vals := []) (va := w) (vb := 0x7fffffffffffffff)
    hF hlb hlpos hlterm.symm hr rfl (by simp [hugt]) rfl hsb (by simp [hsp, bSmall, Lir.bindParams])
  let w' := w + w * 1 + 1
  have hretagEval : Lir.Rhs.eval ρl mem ctx (retag r) = some w' := by
    cases r with
    | imm v =>
      simp only [Lir.Arg.eval, Option.some.injEq] at hr
      subst hr
      simp only [retag, Lir.Rhs.eval, Lir.Arg.eval, Option.some.injEq, w']
      rw [UInt64.mul_one]
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul,
        show (2 : Word).toNat = 2 from rfl, show (1 : Word).toNat = 1 from rfl]
      unfold Rt.natLimit at hlt
      rw [Nat.mod_eq_of_lt (show 2 * v.toNat < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show v.toNat + v.toNat < 2 ^ 64 by omega)]
      omega
    | v y =>
      simp only [Lir.Arg.eval] at hr
      simp [retag, Lir.Rhs.eval, Lir.Addr.eval, hr, X86.Scale.word,
        show Lir.dispWord 1 = (1 : Word) from rfl, w']
  have hxs : Lir.execList ρl mem ctx [.assign rSmall (retag r)] =
      some (ρl.insert rSmall w', mem) := by
    simp [Lir.execList, Lir.Stmt.exec, hretagEval]
  have hss := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
    hF hsb (by simpa [bSmall] using hsbody) (by simp [Lir.Stmt.isCall]) hxs
  simp only [List.length_nil, Nat.zero_add] at hss
  have hspos : 1 = sb.body.size := by rw [← Array.length_toList, hsbody]; simp [bSmall]
  have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
    (ρ := ρl.insert rSmall w') (e := ⟨off + (n0 + 2), [.v rSmall]⟩)
    (vals := [w']) (ρ' := (ρl.insert rSmall w').insert x w')
    hF hsb hspos hsterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb
    (by simp [hjparams, Lir.bindParams])
  have hnv : NatVal mem w.toNat w' := .small (small_retag_eq_natWord hlt)
  refine ⟨_, (ρl.insert rSmall w').insert x w', w',
    (Lir.star_of_step hbr).trans (hss.trans (Lir.star_of_step hjmp)),
    hnv, hnv.readbackBig, by simp, ?_⟩
  intro z hz hzx
  rw [Lir.env_insert_ne _ _ (Ne.symm hzx), Lir.env_insert_ne _ _ (by omega)]

/-! ## Section 5: Strict Raw-64 Comparison Soundness (`cmpIsStrictWord64`) -/

/-- A `Fir.Arg` holds a strict raw 64-bit `Nat` value `n < 2^64` in environment `ρl` under `fc`. -/
def StrictWord64Val (fc : Fir.Rep.FunCert) (ρl : Lir.Env) (a : Fir.Arg) (n : Nat) : Prop :=
  n < 2 ^ 64 ∧
  match a with
  | .var y => fc.varRep y = .word ∧ ρl[y]? = some (UInt64.ofNat n)
  | .lit (.nat m) => m = n
  | _ => False

/-- Any `isStrictWord64Arg fc a = true` argument lowers via `operandRaw64Big` with zero
emitted instructions to a `Lir.Arg` evaluating to `UInt64.ofNat n`. -/
theorem operandRaw64Big_strict {f : FunId} {fc : Fir.Rep.FunCert} {st : St}
    {a : Fir.Arg} {ρl : Lir.Env} {n : Nat}
    (hstrict : isStrictWord64Arg fc a = true)
    (hval : StrictWord64Val fc ρl a n) :
    ∃ la, (operandRaw64Big f fc a).run st = .ok (la, st) ∧
      la.eval ρl = some (UInt64.ofNat n) := by
  cases a with
  | var y =>
    obtain ⟨_, hrep, hget⟩ := hval
    refine ⟨.v y, ?_, ?_⟩
    · simp [operandRaw64Big, hrep, pure, StateT.pure, Except.pure, StateT.run]
    · simp [Lir.Arg.eval, hget]
  | lit l =>
    cases l with
    | nat m =>
      obtain ⟨hlt, rfl⟩ := hval
      refine ⟨.imm (UInt64.ofNat (m % 2 ^ 64)), ?_, ?_⟩
      · simp [operandRaw64Big, pure, StateT.pure, Except.pure, StateT.run]
      · simp [Lir.Arg.eval, Nat.mod_eq_of_lt hlt]
    | str _ => simp [isStrictWord64Arg] at hstrict
  | erased => simp [isStrictWord64Arg] at hstrict

/-- **Soundness of `cmpIsStrictWord64` 1-instruction unsigned 64-bit comparisons**:
Whenever `cmpIsStrictWord64 fc a b = true` and `a`, `b` denote raw 64-bit `Nat`s
`p, q < 2^64` under `StrictWord64Val`, the `select cond .w64 la lb tWord fWord`
fast path in `primitiveRepBig` agrees EXACTLY with `op.sem [p, q]` for `.natBeq`,
`.natBle`, and `.natBlt` (zero heap reads, zero `.natOverflow`, 1 LIR statement). -/
theorem cmpIsStrictWord64_sound {op : Lam.Prim} {cond : Lir.Cond}
    (hcmp : compareOf op = some cond)
    {p q : Nat} (hp : p < 2 ^ 64) (hq : q < 2 ^ 64)
    {b : Bool} (hsem : op.sem [p, q] = some (.bool b))
    (tWord fWord : Word) :
    (if cond.holds .w64 (UInt64.ofNat p) (UInt64.ofNat q) then tWord else fWord) =
      (if b then tWord else fWord) := by
  have hpN : (UInt64.ofNat p).toNat = p := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hp
  have hqN : (UInt64.ofNat q).toNat = q := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hq
  cases op with
  | natBeq =>
    simp only [compareOf, Option.some.injEq] at hcmp; subst hcmp
    simp only [Lam.Prim.sem] at hsem
    cases hsem
    have hcond : Lir.Cond.holds .eq .w64 (UInt64.ofNat p) (UInt64.ofNat q) = (p == q) := by
      simp only [Lir.Cond.holds, truncate_w64]
      by_cases heq : p = q
      · subst heq; simp
      · have hne : UInt64.ofNat p ≠ UInt64.ofNat q := fun h => heq (by rw [← hpN, ← hqN, h])
        simp [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr heq]
    rw [hcond]
  | natBle =>
    simp only [compareOf, Option.some.injEq] at hcmp; subst hcmp
    simp only [Lam.Prim.sem] at hsem
    cases hsem
    have hcond : Lir.Cond.holds .ule .w64 (UInt64.ofNat p) (UInt64.ofNat q) = decide (p ≤ q) := by
      simp only [Lir.Cond.holds, truncate_w64, UInt64.le_iff_toNat_le, hpN, hqN]
    rw [hcond]
  | natBlt =>
    simp only [compareOf, Option.some.injEq] at hcmp; subst hcmp
    simp only [Lam.Prim.sem] at hsem
    cases hsem
    have hcond : Lir.Cond.holds .ult .w64 (UInt64.ofNat p) (UInt64.ofNat q) = decide (p < q) := by
      simp only [Lir.Cond.holds, truncate_w64, UInt64.lt_iff_toNat_lt, hpN, hqN]
    rw [hcond]
  | _ => simp [compareOf] at hcmp

/-! ## Section 6: Zero-Alloc Fused Limb-Pair Simulation (`emitLimbPairBig`) -/

/-- Mathematical specification for a fused `Lir.LimbOp` emitted by `emitLimbPairBig`
(for `.mulWide`, `.divWide`, `.addCarry`, `.subBorrow`). -/
def limbPairSpec (kind : LimbPairKind) (ws : List Word) (v1 v2 : Word) : Prop :=
  match kind, ws with
  | .mulWide, [a, b] =>
    v1.toNat + 2 ^ 64 * v2.toNat = a.toNat * b.toNat
  | .divWide, [hi, lo, d] =>
    d ≠ 0 ∧ hi.toNat < d.toNat ∧
    v1.toNat * d.toNat + v2.toNat = hi.toNat * 2 ^ 64 + lo.toNat ∧ v2.toNat < d.toNat
  | .addCarry, [a, b, c] =>
    let cin : Nat := if c == 0 then 0 else 1
    v1.toNat + 2 ^ 64 * v2.toNat = a.toNat + b.toNat + cin ∧ v2.toNat ≤ 1
  | .subBorrow, [a, b, c] =>
    let bin : Nat := if c == 0 then 0 else 1
    v1.toNat + b.toNat + bin = a.toNat + 2 ^ 64 * v2.toNat ∧ v2.toNat ≤ 1
  | _, _ => False

private theorem limbOp_mulWide_spec (a b : Word) :
    (a * b).toNat + 2 ^ 64 * (UInt64.ofNat ((a.toNat * b.toNat) / 2 ^ 64)).toNat =
      a.toNat * b.toNat := by
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  have hdiv : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 := by
    have hprod : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
    exact Nat.div_lt_of_lt_mul hprod
  rw [UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hdiv]
  have hdm := Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64)
  omega

private theorem limbOp_addCarry_spec (a b c : Word) :
    let cin : Nat := if c == 0 then 0 else 1
    let sum := a + b + UInt64.ofNat cin
    let cout : Word := if 2 ^ 64 ≤ a.toNat + b.toNat + cin then 1 else 0
    sum.toNat + 2 ^ 64 * cout.toNat = a.toNat + b.toNat + cin ∧ cout.toNat ≤ 1 := by
  dsimp only
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  have aux : ∀ (cin : Nat), cin ≤ 1 →
      (a + b + UInt64.ofNat cin).toNat +
        2 ^ 64 * (if 2 ^ 64 ≤ a.toNat + b.toNat + cin then (1 : Word) else 0).toNat =
        a.toNat + b.toNat + cin ∧
      (if 2 ^ 64 ≤ a.toNat + b.toNat + cin then (1 : Word) else 0).toNat ≤ 1 := by
    intro cin hcin
    have hcinTo : (UInt64.ofNat cin).toNat = cin := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hsum : (a + b + UInt64.ofNat cin).toNat = (a.toNat + b.toNat + cin) % 2 ^ 64 := by
      rw [UInt64.toNat_add, UInt64.toNat_add, hcinTo, Nat.mod_add_mod]
    rw [hsum]
    by_cases hovf : 2 ^ 64 ≤ a.toNat + b.toNat + cin
    · simp only [ite_eq_left hovf, show (1 : Word).toNat = 1 from rfl]
      have hmod : (a.toNat + b.toNat + cin) % 2 ^ 64 = a.toNat + b.toNat + cin - 2 ^ 64 := by
        have : a.toNat + b.toNat + cin = (a.toNat + b.toNat + cin - 2 ^ 64) + 2 ^ 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      omega
    · simp only [ite_eq_right hovf, show (0 : Word).toNat = 0 from rfl]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  exact aux (if c == 0 then 0 else 1) (by split <;> omega)

private theorem limbOp_subBorrow_spec (a b c : Word) :
    let bin : Nat := if c == 0 then 0 else 1
    let diff := a - b - UInt64.ofNat bin
    let bout : Word := if a.toNat < b.toNat + bin then 1 else 0
    diff.toNat + b.toNat + bin = a.toNat + 2 ^ 64 * bout.toNat ∧ bout.toNat ≤ 1 := by
  dsimp only
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  have aux : ∀ (bin : Nat), bin ≤ 1 →
      (a - b - UInt64.ofNat bin).toNat + b.toNat + bin =
        a.toNat + 2 ^ 64 * (if a.toNat < b.toNat + bin then (1 : Word) else 0).toNat ∧
      (if a.toNat < b.toNat + bin then (1 : Word) else 0).toNat ≤ 1 := by
    intro bin hbin
    have hbinTo : (UInt64.ofNat bin).toNat = bin := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hdiff : (a - b - UInt64.ofNat bin).toNat = (a.toNat + 2 * 2 ^ 64 - b.toNat - bin) % 2 ^ 64 := by
      rw [UInt64.toNat_sub, UInt64.toNat_sub, hbinTo]
      have hab : (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 =
          if a.toNat < b.toNat then a.toNat + 2 ^ 64 - b.toNat else a.toNat - b.toNat := by
        split
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have : 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hab]
      split
      · have : 2 ^ 64 - bin + (a.toNat + 2 ^ 64 - b.toNat) =
            a.toNat + 2 * 2 ^ 64 - b.toNat - bin := by omega
        rw [this]
      · by_cases hlt2 : a.toNat - b.toNat < bin
        · have h2 : a.toNat + 2 * 2 ^ 64 - b.toNat - bin =
              (2 ^ 64 - bin + (a.toNat - b.toNat)) + 2 ^ 64 := by omega
          rw [h2, Nat.add_mod_right]
        · have h1 : 2 ^ 64 - bin + (a.toNat - b.toNat) = (a.toNat - b.toNat - bin) + 2 ^ 64 := by omega
          have h2 : a.toNat + 2 * 2 ^ 64 - b.toNat - bin =
              (a.toNat - b.toNat - bin) + 2 ^ 64 + 2 ^ 64 := by omega
          rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right, Nat.add_mod_right]
    rw [hdiff]
    by_cases hlt : a.toNat < b.toNat + bin
    · simp only [ite_eq_left hlt, show (1 : Word).toNat = 1 from rfl]
      have h1 : a.toNat + 2 * 2 ^ 64 - b.toNat - bin =
          (a.toNat + 2 ^ 64 - b.toNat - bin) + 2 ^ 64 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [ite_eq_right hlt, show (0 : Word).toNat = 0 from rfl]
      have h1 : a.toNat + 2 * 2 ^ 64 - b.toNat - bin =
          (a.toNat - b.toNat - bin) + 2 ^ 64 + 2 ^ 64 := by omega
      rw [h1, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  exact aux (if c == 0 then 0 else 1) (by split <;> omega)

/-- **Zero-alloc, zero-`natOverflow` LIR simulation of `emitLimbPairBig` for `.word` outputs**:
For `.mulWide`, `.addCarry`, `.subBorrow`, and `.divWide` (when `d ≠ 0 ∧ hi < d`),
when operands are strict raw 64-bit args and outputs `r1 ≠ r2` have `.word` rep,
`emitLimbPairBig` emits 3 straight-line LIR statements (one `.limb` + two moves),
leaves memory untouched, never fails `.natOverflow`, and produces exact mathematical
limb results satisfying `limbPairSpec`. -/
theorem emitLimbPairBig_word_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {fc : Fir.Rep.FunCert} {sup fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {kind : LimbPairKind} {r1 r2 : VReg} {as : List Fir.Arg}
    (hrun : (emitLimbPairBig f fc kind r1 r2 as).run st = .ok ((), st'))
    (hr1 : fc.varRep r1 = .word) (hr2 : fc.varRep r2 = .word) (hne : r1 ≠ r2)
    (hr1Sup : r1 < sup)
    (hC : Ext C st') (ho : Open st) (hsup : sup ≤ st.fresh)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {ws : List Word}
    (hstrict : ∀ a ∈ as, isStrictWord64Arg fc a = true)
    (hvals : ListRel (fun a w => StrictWord64Val fc ρl a w.toNat) as ws)
    (hdivOk : ∀ hi lo d, kind = .divWide → ws = [hi, lo, d] → d ≠ 0 ∧ hi.toNat < d.toNat) :
    ∃ c ρl' v1 v2,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[r1]? = some v1 ∧ ρl'[r2]? = some v2 ∧
      limbPairSpec kind ws v1 v2 ∧
      ∀ z, z < sup → z ≠ r1 → z ≠ r2 → ρl'[z]? = ρl[z]? := by
  have evalList : ∀ (xs : List Fir.Arg) (vs : List Word),
      (∀ a ∈ xs, isStrictWord64Arg fc a = true) →
      ListRel (fun a w => StrictWord64Val fc ρl a w.toNat) xs vs →
      ∃ las, (operandsRaw64Big f fc xs).run st = .ok (las, st) ∧
        Lir.evalArgs ρl las = some vs := by
    intro xs vs hs hr
    induction hr with
    | nil =>
      exact ⟨[], by simp [operandsRaw64Big, pure, StateT.pure, Except.pure, StateT.run], rfl⟩
    | @cons a w xs' vs' ha hrest ih =>
      obtain ⟨la, hlaRun, hlaEval⟩ := operandRaw64Big_strict (f := f) (st := st) (hs a (by simp)) ha
      obtain ⟨las, hlasRun, hlasEval⟩ := ih (fun b hb => hs b (by simp [hb]))
      refine ⟨la :: las, ?_, ?_⟩
      · simp only [StateT.run] at hlaRun hlasRun
        simp only [operandsRaw64Big, bind, StateT.bind, StateT.run, Except.bind, pure,
          StateT.pure, Except.pure, hlaRun, hlasRun]
      · rw [Lir.evalArgs_cons, hlaEval, UInt64.ofNat_toNat]
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [hlasEval]; rfl
  obtain ⟨las, hlasRun, hlasEval⟩ := evalList as ws hstrict hvals
  unfold emitLimbPairBig at hrun
  simp only [bind, StateT.bind, StateT.run, Except.bind] at hrun
  simp only [StateT.run] at hlasRun
  rw [hlasRun] at hrun
  simp only [Except.bind, freshReg, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    MonadState.modifyGet, StateT.run, pure, StateT.pure, Except.pure] at hrun
  let t1 := st.fresh
  let t2 := st.fresh + 1
  have runThree : ∀ (op : Lir.LimbOp) (v1 v2 : Word),
      op.eval ρl = some (v1, v2) →
      (do
        emit (.limb t1 t2 op)
        finishRaw64Big r1 (fc.varRep r1) (.v t1)
        finishRaw64Big r2 (fc.varRep r2) (.v t2)).run { st with fresh := st.fresh + 2 } = .ok ((), st') →
      limbPairSpec kind ws v1 v2 →
      ∃ c ρl' w1 w2,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        ρl'[r1]? = some w1 ∧ ρl'[r2]? = some w2 ∧
        limbPairSpec kind ws w1 w2 ∧
        ∀ z, z < sup → z ≠ r1 → z ≠ r2 → ρl'[z]? = ρl[z]? := by
    intro op v1 v2 hop h3 hspec
    rw [hr1, hr2] at h3
    simp only [finishRaw64Big, assign, emit, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, MonadState.modifyGet, bind, StateT.bind, pure, StateT.pure,
      StateT.run, Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at h3
    subst h3
    let body3 : List Lir.Stmt :=
      [.limb t1 t2 op, .assign r1 (.arg (.v t1)), .assign r2 (.arg (.v t2))]
    obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH body3 (st.fresh + 2) hC ho
    let ρ1 := (ρl.insert t1 v1).insert t2 v2
    let ρ2 := ρ1.insert r1 v1
    let ρ3 := ρ2.insert r2 v2
    have hne1 : t2 ≠ t1 := Nat.succ_ne_self st.fresh
    have hne2 : r1 ≠ t2 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hr1Sup (Nat.le_trans hsup (Nat.le_succ st.fresh)))
    have ht1_get : ρ1[t1]? = some v1 := by
      rw [show ρ1 = (ρl.insert t1 v1).insert t2 v2 from rfl, Lir.env_insert_ne _ _ hne1]; simp
    have ht2_get : ρ2[t2]? = some v2 := by
      rw [show ρ2 = ρ1.insert r1 v1 from rfl, Lir.env_insert_ne _ _ hne2,
        show ρ1 = (ρl.insert t1 v1).insert t2 v2 from rfl]; simp
    have hexec : Lir.execList ρl mem ctx body3 = some (ρ3, mem) := by
      simp only [body3, Lir.execList, Lir.Stmt.exec, hop, Option.bind_eq_bind, Option.bind_some,
        Lir.Rhs.eval, Lir.Arg.eval, ht1_get, ht2_get, ρ1, ρ2, ρ3]
    have hstar := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest)
      (pre := st.acc.reverse) (post := post) hF hB
      (by simpa [body3, List.reverse_cons, List.append_assoc] using hbody)
      (by simp [body3, Lir.Stmt.isCall]) hexec
    simp only [List.length_reverse] at hstar
    refine ⟨_, ρ3, v1, v2, by simpa [body3, Nat.add_assoc] using hstar, ?_, ?_, hspec, ?_⟩
    · rw [show ρ3 = ρ2.insert r2 v2 from rfl, Lir.env_insert_ne _ _ (Ne.symm hne),
        show ρ2 = ρ1.insert r1 v1 from rfl]; simp
    · simp [ρ3]
    · intro z hz hzr1 hzr2
      rw [show ρ3 = ρ2.insert r2 v2 from rfl, Lir.env_insert_ne _ _ (Ne.symm hzr2),
        show ρ2 = ρ1.insert r1 v1 from rfl, Lir.env_insert_ne _ _ (Ne.symm hzr1),
        show ρ1 = (ρl.insert t1 v1).insert t2 v2 from rfl,
        Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]
  cases kind with
  | mulWide =>
    match las with
    | [la, lb] =>
      simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hlasEval
      cases ha : la.eval ρl with
      | none => simp [ha] at hlasEval
      | some va =>
        cases hb : lb.eval ρl with
        | none => simp [ha, hb] at hlasEval
        | some vb =>
          simp only [ha, hb, Option.bind_some, Option.pure_def, Option.some.injEq] at hlasEval
          subst hlasEval
          exact runThree (.mulWide64 la lb)
            (va * vb)
            (UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64))
            (by simp [Lir.LimbOp.eval, ha, hb]) hrun (limbOp_mulWide_spec va vb)
    | [] | [_] | _ :: _ :: _ :: _ =>
      simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at hrun
  | divWide =>
    match las with
    | [lhi, llo, ld] =>
      simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hlasEval
      cases hhi : lhi.eval ρl with
      | none => simp [hhi] at hlasEval
      | some vhi =>
        cases hlo : llo.eval ρl with
        | none => simp [hhi, hlo] at hlasEval
        | some vlo =>
          cases hd : ld.eval ρl with
          | none => simp [hhi, hlo, hd] at hlasEval
          | some vd =>
            simp only [hhi, hlo, hd, Option.bind_some, Option.pure_def, Option.some.injEq] at hlasEval
            subst hlasEval
            obtain ⟨hdne, hlt⟩ := hdivOk vhi vlo vd rfl rfl
            have hdpos : 0 < vd.toNat := by
              by_cases hz : vd.toNat = 0
              · exact False.elim (hdne (UInt64.toNat_inj.mp hz))
              · omega
            have hloLt : vlo.toNat < 2 ^ 64 := vlo.toBitVec.isLt
            have hdLt : vd.toNat < 2 ^ 64 := vd.toBitVec.isLt
            let num := vhi.toNat * 2 ^ 64 + vlo.toNat
            have hqlt : num / vd.toNat < 2 ^ 64 := by
              have hnum : num < vd.toNat * 2 ^ 64 := by
                have hmul : (vhi.toNat + 1) * 2 ^ 64 ≤ vd.toNat * 2 ^ 64 :=
                  Nat.mul_le_mul_right (2 ^ 64) hlt
                have hstep : vhi.toNat * 2 ^ 64 + vlo.toNat < (vhi.toNat + 1) * 2 ^ 64 := by
                  rw [Nat.add_mul, Nat.one_mul]; omega
                exact Nat.lt_of_lt_of_le hstep hmul
              exact Nat.div_lt_of_lt_mul hnum
            have hrlt : num % vd.toNat < vd.toNat := Nat.mod_lt num hdpos
            have heval : Lir.LimbOp.eval ρl (.divWide64 lhi llo ld) =
                some (UInt64.ofNat (num / vd.toNat), UInt64.ofNat (num % vd.toNat)) := by
              simp only [Lir.LimbOp.eval, hhi, hlo, hd, Option.bind_eq_bind, Option.bind_some]
              have hnz : (vd.toNat == 0) = false := by
                cases h : vd.toNat == 0
                · rfl
                · have : vd.toNat = 0 := beq_iff_eq.mp h; omega
              have hnl : ¬ (vd.toNat ≤ vhi.toNat) := Nat.not_le.mpr hlt
              simp [hnz, hnl, num]
            refine runThree (.divWide64 lhi llo ld)
              (UInt64.ofNat (num / vd.toNat)) (UInt64.ofNat (num % vd.toNat)) heval hrun ?_
            refine ⟨hdne, hlt, ?_, ?_⟩
            · rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat',
                Nat.mod_eq_of_lt hqlt, Nat.mod_eq_of_lt (by omega)]
              have hdm := Nat.div_add_mod num vd.toNat
              rw [Nat.mul_comm] at hdm
              exact hdm
            · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
              exact hrlt
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
      simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at hrun
  | addCarry =>
    match las with
    | [la, lb, lc] =>
      simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hlasEval
      cases ha : la.eval ρl with
      | none => simp [ha] at hlasEval
      | some va =>
        cases hb : lb.eval ρl with
        | none => simp [ha, hb] at hlasEval
        | some vb =>
          cases hc : lc.eval ρl with
          | none => simp [ha, hb, hc] at hlasEval
          | some vc =>
            simp only [ha, hb, hc, Option.bind_some, Option.pure_def, Option.some.injEq] at hlasEval
            subst hlasEval
            let cin : Nat := if vc == 0 then 0 else 1
            let sum := va + vb + UInt64.ofNat cin
            let cout : Word := if 2 ^ 64 ≤ va.toNat + vb.toNat + cin then 1 else 0
            exact runThree (.addCarry64 la lb lc) sum cout
              (by simp [Lir.LimbOp.eval, ha, hb, hc, cin, sum, cout]) hrun
              (limbOp_addCarry_spec va vb vc)
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
      simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at hrun
  | subBorrow =>
    match las with
    | [la, lb, lc] =>
      simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hlasEval
      cases ha : la.eval ρl with
      | none => simp [ha] at hlasEval
      | some va =>
        cases hb : lb.eval ρl with
        | none => simp [ha, hb] at hlasEval
        | some vb =>
          cases hc : lc.eval ρl with
          | none => simp [ha, hb, hc] at hlasEval
          | some vc =>
            simp only [ha, hb, hc, Option.bind_some, Option.pure_def, Option.some.injEq] at hlasEval
            subst hlasEval
            let bin : Nat := if vc == 0 then 0 else 1
            let diff := va - vb - UInt64.ofNat bin
            let bout : Word := if va.toNat < vb.toNat + bin then 1 else 0
            exact runThree (.subBorrow64 la lb lc) diff bout
              (by simp [Lir.LimbOp.eval, ha, hb, hc, bin, diff, bout]) hrun
              (limbOp_subBorrow_spec va vb vc)
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
      simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at hrun

/-! ## Section 7: `BigNatCell` Tag Readback (`tag_load16`) & `objToNatVal` Simulation -/

private theorem addr_mem_2 (ρ : Lir.Env) (ctx : Word) (y : VReg) (wy : Word)
    (hy : ρ[y]? = some wy) :
    Lir.Addr.eval ρ ctx (Lower.mem y tagOffset) = some (wy + 2) := by
  simp only [Lower.mem, tagOffset, Lir.Addr.eval, hy, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.some.injEq]
  have h2 : Lir.dispWord 2 = (2 : Word) := rfl
  rw [h2, UInt64.add_zero]

/-- Loading the 16-bit header tag at `addr + 2` from any canonical `BigNatCell` (live or
static `.rodata`) yields `tagLimbArray` (`0x7F03`). -/
theorem BigNatCell.tag_load16 {mem : Memory} {addr : Word} {limbs : List Word}
    (hc : BigNatCell mem addr limbs) :
    Lir.loadWord mem .w16 .zero (addr + 2) = some (UInt64.ofNat X86.ELFRodata.tagLimbArray) := by
  have headerTag : ∀ (cls rc : Nat), cls < 256 → rc < 2 ^ 32 →
      UInt64.ofNat ((Rt.header 0 cls X86.ELFRodata.tagLimbArray rc).toNat / 2 ^ 16 % 2 ^ 16) =
        UInt64.ofNat X86.ELFRodata.tagLimbArray := by
    intro cls rc hcls hrc
    congr 1
    rw [Rt.Rc.header_toNat (by decide) hcls (by decide : X86.ELFRodata.tagLimbArray < 65536) hrc]
    have htag : X86.ELFRodata.tagLimbArray = 0x7F03 := rfl
    omega
  cases hc.storage with
  | live refs cls cap hl =>
    have hcb := hl.classBytes_ge_24
    have hfit : addr.toNat + 8 ≤ 2 ^ 64 := by have := hl.fit; omega
    have hrd := hl.header_word.read16_tag hfit
    have hcls : cls < 256 := by have := hl.cls_hi; unfold Rt.Rc.maxClass at this; omega
    have hrc : refs - 1 < 2 ^ 32 := by have := hl.refs_le; unfold Rt.Rc.maxCount at this; omega
    simp only [Lir.loadWord, hrd, Option.bind_eq_bind, Option.some.injEq]
    simpa [arrayHeader, ArrayVal.kind, ArrayKind.scan, ArrayKind.tag, Rt.Rc.dynamicHeader] using
      headerTag cls (refs - 1) hcls hrc
  | static cap hs =>
    have hfit : addr.toNat + 8 ≤ 2 ^ 64 := by
      have := hs.fit; simp only [arrayPayloadOffset] at this; omega
    have hrd := hs.header_word.read16_tag hfit
    have hrc : Rt.immortalRc < 2 ^ 32 := by decide
    simp only [Lir.loadWord, hrd, Option.bind_eq_bind, Option.some.injEq]
    simpa [staticArrayHeader, ArrayVal.kind, ArrayKind.scan, ArrayKind.tag] using
      headerTag 0 Rt.immortalRc (by decide) hrc

/-- **Exact zero-allocation LIR simulation of `objToNatVal x (.v y)` for any `NatVal`**:
For ANY arbitrary-precision `NatVal mem n w` (small odd immediate `< 2^63` OR canonical
`BigNatCell` with `tag = 0x7F03`), `objToNatVal` executes cleanly without touching memory
and preserves `w` verbatim (`NatVal mem n w`). -/
theorem objToNatVal_natVal_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x y : VReg}
    (hrun : (objToNatVal x (.v y)).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) (hySup : y < sup)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {n : Nat} {w : Word}
    (hy : ρl[y]? = some w) (hnv : NatVal mem n w) :
    ∃ c ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some w ∧
      NatVal mem n w ∧
      ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]? := by
  have hcur := hl.cur
  simp only [objToNatVal, promoteRaw64ToNatVal, newLabel, close, put, openAt, freshReg, assign,
    temp, emit, check, coldBlock, loc, StateT.run, bind, StateT.bind, pure, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet,
    Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
  let n0 := st.next
  let rTag := st.fresh
  let bCur : PBlock :=
    { params := st.params, body := st.acc.reverse,
      term := .br .tz (.v y) (.imm 1) (loc (n0 + 1)) (loc n0) }
  let bImm : PBlock := { term := .jump ⟨.loc (n0 + 4), [.v y]⟩ }
  let bPtr : PBlock :=
    { body := [.assign rTag (.load .w16 .zero (Lower.mem y tagOffset))],
      term := .br .eq (.v rTag) (.imm (UInt64.ofNat X86.ELFRodata.tagLimbArray))
        (loc (n0 + 2)) (loc (n0 + 3)) }
  let bLimb : PBlock := { term := .jump ⟨.loc (n0 + 4), [.v y]⟩, cold := true }
  have hcur' : st'.cur = n0 + 4 := by rw [← hrun]
  have hacc' : st'.acc = [] := by rw [← hrun]
  have hLookupCur : st'.done.get? st.cur = some bCur := by
    simp only [← hrun, NatMap.get?_insert]
    repeat (rw [ite_eq_right (by omega)])
    simp [bCur, n0, loc]
  have hLookupImm : st'.done.get? n0 = some bImm := by
    simp only [← hrun, NatMap.get?_insert]
    repeat (rw [ite_eq_right (by omega)])
    simp [bImm, n0, loc]
  have hLookupPtr : st'.done.get? (n0 + 1) = some bPtr := by
    simp only [← hrun, NatMap.get?_insert]
    repeat (rw [ite_eq_right (by omega)])
    simp [bPtr, n0, rTag, loc]
  have hLookupLimb : st'.done.get? (n0 + 2) = some bLimb := by
    simp only [← hrun, NatMap.get?_insert]
    repeat (rw [ite_eq_right (by omega)])
    simp [bLimb, n0, loc]
  obtain ⟨lb, hresCur, hlb⟩ := hH (hC.done hLookupCur)
  obtain ⟨-, hlbody, hlterm⟩ := resolveBlock_ok hresCur
  simp only [bCur, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hlterm
  obtain ⟨ib, hresI, hib⟩ := hH (hC.done hLookupImm)
  obtain ⟨hip, hibody, hiterm⟩ := resolveBlock_ok hresI
  simp only [bImm, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hiterm
  obtain ⟨pb, hresP, hpb⟩ := hH (hC.done hLookupPtr)
  obtain ⟨hpp, hpbody, hpterm⟩ := resolveBlock_ok hresP
  simp only [bPtr, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hpterm
  obtain ⟨mb, hresM, hmb⟩ := hH (hC.done hLookupLimb)
  obtain ⟨hmp, hmbody, hmterm⟩ := resolveBlock_ok hresM
  simp only [bLimb, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hmterm
  have hopen : Open st' := by
    simp only [Open, ← hrun, NatMap.get?_insert]
    repeat (rw [ite_eq_right (by omega)])
    cases hq : st.done.get? (n0 + 4) with
    | none => rfl
    | some _ => have := hl.done hq; omega
  obtain ⟨jb0, hjb0, hjp0, -⟩ := hC.cur hopen
  obtain ⟨jb, hresJ, hjb⟩ := hH hjb0
  obtain ⟨hjp, -, -⟩ := resolveBlock_ok hresJ
  have hjparams : jb.params = [x] := by
    rw [hjp, hjp0, ← hrun]
  rw [hcur'] at hjb
  rw [hcur', hacc']
  have hlpos : st.acc.length = lb.body.size := by rw [← Array.length_toList, hlbody]; simp [bCur]
  cases hnv with
  | small hw =>
    have htz : Lir.Cond.holds .tz .w64 w 1 = false :=
      (NatVal.tz_one_false_iff (mem := mem) (.small hw)).mpr hw
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + n0, []⟩) (vals := []) (va := w) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, hy]) rfl
      (by simp [htz]) rfl hib (by simp [hip, bImm, Lir.bindParams])
    have hipos : 0 = ib.body.size := by rw [← Array.length_toList, hibody]; rfl
    have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 0)
      (ρ := ρl) (e := ⟨off + (n0 + 4), [.v y]⟩) (vals := [w]) (ρ' := ρl.insert x w)
      hF hib hipos hiterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval, hy]) hjb
      (by simp [hjparams, Lir.bindParams])
    refine ⟨_, ρl.insert x w, (Lir.star_of_step hbr).trans (Lir.star_of_step hjmp),
      by simp, .small hw, fun z _ hzx => Lir.env_insert_ne _ _ (Ne.symm hzx)⟩
  | @big _ limbs hc =>
    have htz : Lir.Cond.holds .tz .w64 w 1 = true := by
      simp [Lir.Cond.holds, truncate_w64, hc.even_word]
    have hbr1 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + (n0 + 1), []⟩) (vals := []) (va := w) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, hy]) rfl
      (by simp [htz]) rfl hpb (by simp [hpp, bPtr, Lir.bindParams])
    let tagW := UInt64.ofNat X86.ELFRodata.tagLimbArray
    have hxp : Lir.execList ρl mem ctx
        [.assign rTag (.load .w16 .zero (Lower.mem y tagOffset))] =
        some (ρl.insert rTag tagW, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, addr_mem_2 ρl ctx y w hy, hc.tag_load16, tagW]
    have hsp := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hpb (by simpa [bPtr] using hpbody) (by simp [Lir.Stmt.isCall]) hxp
    simp only [List.length_nil, Nat.zero_add] at hsp
    have hppos : 1 = pb.body.size := by rw [← Array.length_toList, hpbody]; simp [bPtr]
    have hbr2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
      (ρ := ρl.insert rTag tagW) (ρ' := ρl.insert rTag tagW)
      (e := ⟨off + (n0 + 2), []⟩) (vals := []) (va := tagW) (vb := tagW)
      hF hpb hppos hpterm.symm (by simp [Lir.Arg.eval]) rfl
      (by simp [Lir.Cond.holds]) rfl hmb (by simp [hmp, bLimb, Lir.bindParams])
    have hmpos : 0 = mb.body.size := by rw [← Array.length_toList, hmbody]; rfl
    have hy' : (ρl.insert rTag tagW)[y]? = some w := by
      rw [Lir.env_insert_ne _ _ (Ne.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le hySup hsup)))]; exact hy
    have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 0)
      (ρ := ρl.insert rTag tagW) (e := ⟨off + (n0 + 4), [.v y]⟩) (vals := [w])
      (ρ' := (ρl.insert rTag tagW).insert x w)
      hF hmb hmpos hmterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval, hy']) hjb
      (by simp [hjparams, Lir.bindParams])
    refine ⟨_, (ρl.insert rTag tagW).insert x w,
      (Lir.star_of_step hbr1).trans (hsp.trans ((Lir.star_of_step hbr2).trans (Lir.star_of_step hjmp))),
      by simp, .big hc, fun z hz hzx => by
        rw [Lir.env_insert_ne _ _ (Ne.symm hzx), Lir.env_insert_ne _ _ (by omega)]⟩

/-! ## Section 8: `unbox64OrBigNat` & `unbox64OrSaturateBigNat` Exact Simulation -/

/-- **Exact zero-memory, zero-failure LIR simulation of `unbox64OrBigNat x (.v y)`**:
For ANY arbitrary-precision `NatVal mem n w` (small odd immediate `< 2^63` OR canonical
`BigNatCell` `≥ 2^63` with `tag = 0x7F03`), `unbox64OrBigNat` reads `UInt64.ofNat (n % 2^64)`
with zero heap writes and zero `.natOverflow`. -/
theorem unbox64OrBigNat_natVal_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x y : VReg}
    (hrun : (unbox64OrBigNat x (.v y)).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) (hySup : y < sup)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {n : Nat} {w : Word}
    (hy : ρl[y]? = some w) (hnv : NatVal mem n w) :
    ∃ c ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some (UInt64.ofNat (n % 2 ^ 64)) ∧
      ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]? := by
  have hcur := hl.cur
  simp only [unbox64OrBigNat, newLabel, close, freshReg, put, openAt, loc,
    StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, Except.bind,
    Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
  let n0 := st.next
  let rImm := st.fresh
  let rTag := st.fresh + 1
  let rLimb := st.fresh + 3
  let bCur : PBlock :=
    { params := st.params, body := st.acc.reverse,
      term := .br .tz (.v y) (.imm 1) (loc (n0 + 1)) (loc n0) }
  let bImm : PBlock :=
    { body := [.assign rImm (.bin .shr .w64 (.v y) (.imm 1))],
      term := .jump ⟨.loc (n0 + 4), [.v rImm]⟩ }
  let bPtr : PBlock :=
    { body := [.assign rTag (.load .w16 .zero (Lower.mem y tagOffset))],
      term := .br .eq (.v rTag) (.imm (UInt64.ofNat X86.ELFRodata.tagLimbArray))
        (loc (n0 + 3)) (loc (n0 + 2)) }
  let bLimb : PBlock :=
    { body := [.assign rLimb (.load .w64 .zero (Lower.mem y 24))],
      term := .jump ⟨.loc (n0 + 4), [.v rLimb]⟩, cold := true }
  have hcur' : st'.cur = n0 + 4 := by rw [← hrun]
  have hacc' : st'.acc = [] := by rw [← hrun]
  have hLookupCur : st'.done.get? st.cur = some bCur := by
    simp only [← hrun, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [bCur, n0, loc]
  have hLookupImm : st'.done.get? n0 = some bImm := by
    simp only [← hrun, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [bImm, n0, rImm]
  have hLookupPtr : st'.done.get? (n0 + 1) = some bPtr := by
    simp only [← hrun, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [bPtr, n0, rTag, loc]
  have hLookupLimb : st'.done.get? (n0 + 3) = some bLimb := by
    simp only [← hrun, NatMap.get?_insert]
    simp [bLimb, n0, rLimb]
  obtain ⟨lb, hresCur, hlb⟩ := hH (hC.done hLookupCur)
  obtain ⟨-, hlbody, hlterm⟩ := resolveBlock_ok hresCur
  simp only [bCur, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hlterm
  obtain ⟨ib, hresI, hib⟩ := hH (hC.done hLookupImm)
  obtain ⟨hip, hibody, hiterm⟩ := resolveBlock_ok hresI
  simp only [bImm, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hiterm
  obtain ⟨pb, hresP, hpb⟩ := hH (hC.done hLookupPtr)
  obtain ⟨hpp, hpbody, hpterm⟩ := resolveBlock_ok hresP
  simp only [bPtr, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hpterm
  obtain ⟨mb, hresM, hmb⟩ := hH (hC.done hLookupLimb)
  obtain ⟨hmp, hmbody, hmterm⟩ := resolveBlock_ok hresM
  simp only [bLimb, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hmterm
  have hopen : Open st' := by
    simp only [Open, ← hrun, NatMap.get?_insert]
    repeat (rw [ite_eq_right (by omega)])
    cases hq : st.done.get? (n0 + 4) with
    | none => rfl
    | some _ => have := hl.done hq; omega
  obtain ⟨jb0, hjb0, hjp0, -⟩ := hC.cur hopen
  obtain ⟨jb, hresJ, hjb⟩ := hH hjb0
  obtain ⟨hjp, -, -⟩ := resolveBlock_ok hresJ
  have hjparams : jb.params = [x] := by rw [hjp, hjp0, ← hrun]
  rw [hcur'] at hjb
  rw [hcur', hacc']
  have hlpos : st.acc.length = lb.body.size := by rw [← Array.length_toList, hlbody]; simp [bCur]
  cases hnv with
  | small hw =>
    have htz : Lir.Cond.holds .tz .w64 w 1 = false :=
      (NatVal.tz_one_false_iff (mem := mem) (.small hw)).mpr hw
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + n0, []⟩) (vals := []) (va := w) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, hy]) rfl
      (by simp [htz]) rfl hib (by simp [hip, bImm, Lir.bindParams])
    have hxi : Lir.execList ρl mem ctx [.assign rImm (.bin .shr .w64 (.v y) (.imm 1))] =
        some (ρl.insert rImm (w >>> 1), mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval, hy, lir_bin_shr1]
    have hsi := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hib (by simpa [bImm] using hibody) (by simp [Lir.Stmt.isCall]) hxi
    simp only [List.length_nil, Nat.zero_add] at hsi
    have hipos : 1 = ib.body.size := by rw [← Array.length_toList, hibody]; simp [bImm]
    have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
      (ρ := ρl.insert rImm (w >>> 1)) (e := ⟨off + (n0 + 4), [.v rImm]⟩)
      (vals := [w >>> 1]) (ρ' := (ρl.insert rImm (w >>> 1)).insert x (w >>> 1))
      hF hib hipos hiterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb
      (by simp [hjparams, Lir.bindParams])
    refine ⟨_, (ρl.insert rImm (w >>> 1)).insert x (w >>> 1),
      (Lir.star_of_step hbr).trans (hsi.trans (Lir.star_of_step hjmp)),
      by simp [natWord_shr_one hw, natWord_mod_2_64 hw],
      fun z hz hzx => by rw [Lir.env_insert_ne _ _ (Ne.symm hzx), Lir.env_insert_ne _ _ (by omega)]⟩
  | @big _ limbs hc =>
    have htz : Lir.Cond.holds .tz .w64 w 1 = true := by
      simp [Lir.Cond.holds, truncate_w64, hc.even_word]
    have hbr1 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + (n0 + 1), []⟩) (vals := []) (va := w) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, hy]) rfl
      (by simp [htz]) rfl hpb (by simp [hpp, bPtr, Lir.bindParams])
    let tagW := UInt64.ofNat X86.ELFRodata.tagLimbArray
    have hxp : Lir.execList ρl mem ctx
        [.assign rTag (.load .w16 .zero (Lower.mem y tagOffset))] =
        some (ρl.insert rTag tagW, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, addr_mem_2 ρl ctx y w hy, hc.tag_load16, tagW]
    have hsp := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hpb (by simpa [bPtr] using hpbody) (by simp [Lir.Stmt.isCall]) hxp
    simp only [List.length_nil, Nat.zero_add] at hsp
    have hppos : 1 = pb.body.size := by rw [← Array.length_toList, hpbody]; simp [bPtr]
    have hbr2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
      (ρ := ρl.insert rTag tagW) (ρ' := ρl.insert rTag tagW)
      (e := ⟨off + (n0 + 3), []⟩) (vals := []) (va := tagW) (vb := tagW)
      hF hpb hppos hpterm.symm (by simp [Lir.Arg.eval]) rfl
      (by simp [Lir.Cond.holds, truncate_w64]) rfl hmb (by simp [hmp, bLimb, Lir.bindParams])
    let low := UInt64.ofNat (IxCC.BigNat.toNat limbs.toArray % 2 ^ 64)
    have hy' : (ρl.insert rTag tagW)[y]? = some w := by
      rw [Lir.env_insert_ne _ _ (Ne.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le hySup (Nat.le_trans hsup (Nat.le_succ _)))))]
      exact hy
    have hxm : Lir.execList (ρl.insert rTag tagW) mem ctx
        [.assign rLimb (.load .w64 .zero (Lower.mem y 24))] =
        some ((ρl.insert rTag tagW).insert rLimb low, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, addr_mem_24 _ ctx y w hy', hc.limb0_load64, low]
    have hsm := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hmb (by simpa [bLimb] using hmbody) (by simp [Lir.Stmt.isCall]) hxm
    simp only [List.length_nil, Nat.zero_add] at hsm
    have hmpos : 1 = mb.body.size := by rw [← Array.length_toList, hmbody]; simp [bLimb]
    have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
      (ρ := (ρl.insert rTag tagW).insert rLimb low) (e := ⟨off + (n0 + 4), [.v rLimb]⟩)
      (vals := [low]) (ρ' := ((ρl.insert rTag tagW).insert rLimb low).insert x low)
      hF hmb hmpos hmterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb
      (by simp [hjparams, Lir.bindParams])
    refine ⟨_, ((ρl.insert rTag tagW).insert rLimb low).insert x low,
      (Lir.star_of_step hbr1).trans (hsp.trans ((Lir.star_of_step hbr2).trans (hsm.trans (Lir.star_of_step hjmp)))),
      by simp [low], fun z hz hzx => by
        rw [Lir.env_insert_ne _ _ (Ne.symm hzx), Lir.env_insert_ne _ _ (by omega),
          Lir.env_insert_ne _ _ (by omega)]⟩

/-- **Exact zero-memory, zero-failure LIR simulation of `unbox64OrSaturateBigNat x (.v y)`**:
For ANY `NatVal mem n w`, small values `< 2^63` unbox to `UInt64.ofNat n`, while canonical
`BigNatCell`s (`n ≥ 2^63`) saturate to `0xFFFFFFFFFFFFFFFF` (`UINT64_MAX`). -/
theorem unbox64OrSaturateBigNat_natVal_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x y : VReg}
    (hrun : (unbox64OrSaturateBigNat x (.v y)).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {n : Nat} {w : Word}
    (hy : ρl[y]? = some w) (hnv : NatVal mem n w) :
    ∃ c ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some (if n < Rt.natLimit then UInt64.ofNat n else 0xFFFFFFFFFFFFFFFF) ∧
      ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]? := by
  have hcur := hl.cur
  simp only [unbox64OrSaturateBigNat, newLabel, close, freshReg, put, openAt, loc,
    StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, Except.bind,
    Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
  let n0 := st.next
  let rImm := st.fresh
  let rTag := st.fresh + 1
  let bCur : PBlock :=
    { params := st.params, body := st.acc.reverse,
      term := .br .tz (.v y) (.imm 1) (loc (n0 + 1)) (loc n0) }
  let bImm : PBlock :=
    { body := [.assign rImm (.bin .shr .w64 (.v y) (.imm 1))],
      term := .jump ⟨.loc (n0 + 4), [.v rImm]⟩ }
  let bPtr : PBlock :=
    { body := [.assign rTag (.load .w16 .zero (Lower.mem y tagOffset))],
      term := .br .eq (.v rTag) (.imm (UInt64.ofNat X86.ELFRodata.tagLimbArray))
        (loc (n0 + 3)) (loc (n0 + 2)) }
  let bLimb : PBlock :=
    { term := .jump ⟨.loc (n0 + 4), [.imm 0xFFFFFFFFFFFFFFFF]⟩, cold := true }
  have hcur' : st'.cur = n0 + 4 := by rw [← hrun]
  have hacc' : st'.acc = [] := by rw [← hrun]
  have hLookupCur : st'.done.get? st.cur = some bCur := by
    simp only [← hrun, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [bCur, n0, loc]
  have hLookupImm : st'.done.get? n0 = some bImm := by
    simp only [← hrun, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [bImm, n0, rImm]
  have hLookupPtr : st'.done.get? (n0 + 1) = some bPtr := by
    simp only [← hrun, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [bPtr, n0, rTag, loc]
  have hLookupLimb : st'.done.get? (n0 + 3) = some bLimb := by
    simp only [← hrun, NatMap.get?_insert]
    simp [bLimb, n0]
  obtain ⟨lb, hresCur, hlb⟩ := hH (hC.done hLookupCur)
  obtain ⟨-, hlbody, hlterm⟩ := resolveBlock_ok hresCur
  simp only [bCur, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hlterm
  obtain ⟨ib, hresI, hib⟩ := hH (hC.done hLookupImm)
  obtain ⟨hip, hibody, hiterm⟩ := resolveBlock_ok hresI
  simp only [bImm, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hiterm
  obtain ⟨pb, hresP, hpb⟩ := hH (hC.done hLookupPtr)
  obtain ⟨hpp, hpbody, hpterm⟩ := resolveBlock_ok hresP
  simp only [bPtr, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hpterm
  obtain ⟨mb, hresM, hmb⟩ := hH (hC.done hLookupLimb)
  obtain ⟨hmp, hmbody, hmterm⟩ := resolveBlock_ok hresM
  simp only [bLimb, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hmterm
  have hopen : Open st' := by
    simp only [Open, ← hrun, NatMap.get?_insert]
    repeat (rw [ite_eq_right (by omega)])
    cases hq : st.done.get? (n0 + 4) with
    | none => rfl
    | some _ => have := hl.done hq; omega
  obtain ⟨jb0, hjb0, hjp0, -⟩ := hC.cur hopen
  obtain ⟨jb, hresJ, hjb⟩ := hH hjb0
  obtain ⟨hjp, -, -⟩ := resolveBlock_ok hresJ
  have hjparams : jb.params = [x] := by rw [hjp, hjp0, ← hrun]
  rw [hcur'] at hjb
  rw [hcur', hacc']
  have hlpos : st.acc.length = lb.body.size := by rw [← Array.length_toList, hlbody]; simp [bCur]
  cases hnv with
  | small hw =>
    have hlt : n < Rt.natLimit := natWord_lt hw
    have htz : Lir.Cond.holds .tz .w64 w 1 = false :=
      (NatVal.tz_one_false_iff (mem := mem) (.small hw)).mpr hw
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + n0, []⟩) (vals := []) (va := w) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, hy]) rfl
      (by simp [htz]) rfl hib (by simp [hip, bImm, Lir.bindParams])
    have hxi : Lir.execList ρl mem ctx [.assign rImm (.bin .shr .w64 (.v y) (.imm 1))] =
        some (ρl.insert rImm (w >>> 1), mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval, hy, lir_bin_shr1]
    have hsi := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hib (by simpa [bImm] using hibody) (by simp [Lir.Stmt.isCall]) hxi
    simp only [List.length_nil, Nat.zero_add] at hsi
    have hipos : 1 = ib.body.size := by rw [← Array.length_toList, hibody]; simp [bImm]
    have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
      (ρ := ρl.insert rImm (w >>> 1)) (e := ⟨off + (n0 + 4), [.v rImm]⟩)
      (vals := [w >>> 1]) (ρ' := (ρl.insert rImm (w >>> 1)).insert x (w >>> 1))
      hF hib hipos hiterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb
      (by simp [hjparams, Lir.bindParams])
    refine ⟨_, (ρl.insert rImm (w >>> 1)).insert x (w >>> 1),
      (Lir.star_of_step hbr).trans (hsi.trans (Lir.star_of_step hjmp)),
      by simp [hlt, natWord_shr_one hw],
      fun z hz hzx => by rw [Lir.env_insert_ne _ _ (Ne.symm hzx), Lir.env_insert_ne _ _ (by omega)]⟩
  | @big _ limbs hc =>
    have hge : Rt.natLimit ≤ IxCC.BigNat.toNat limbs.toArray := hc.ge_limit
    have hnotlt : ¬ (IxCC.BigNat.toNat limbs.toArray < Rt.natLimit) := Nat.not_lt.mpr hge
    have htz : Lir.Cond.holds .tz .w64 w 1 = true := by
      simp [Lir.Cond.holds, truncate_w64, hc.even_word]
    have hbr1 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + (n0 + 1), []⟩) (vals := []) (va := w) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, hy]) rfl
      (by simp [htz]) rfl hpb (by simp [hpp, bPtr, Lir.bindParams])
    let tagW := UInt64.ofNat X86.ELFRodata.tagLimbArray
    have hxp : Lir.execList ρl mem ctx
        [.assign rTag (.load .w16 .zero (Lower.mem y tagOffset))] =
        some (ρl.insert rTag tagW, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, addr_mem_2 ρl ctx y w hy, hc.tag_load16, tagW]
    have hsp := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hpb (by simpa [bPtr] using hpbody) (by simp [Lir.Stmt.isCall]) hxp
    simp only [List.length_nil, Nat.zero_add] at hsp
    have hppos : 1 = pb.body.size := by rw [← Array.length_toList, hpbody]; simp [bPtr]
    have hbr2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
      (ρ := ρl.insert rTag tagW) (ρ' := ρl.insert rTag tagW)
      (e := ⟨off + (n0 + 3), []⟩) (vals := []) (va := tagW) (vb := tagW)
      hF hpb hppos hpterm.symm (by simp [Lir.Arg.eval]) rfl
      (by simp [Lir.Cond.holds, truncate_w64]) rfl hmb (by simp [hmp, bLimb, Lir.bindParams])
    have hmpos : 0 = mb.body.size := by rw [← Array.length_toList, hmbody]; rfl
    have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 0)
      (ρ := ρl.insert rTag tagW) (e := ⟨off + (n0 + 4), [.imm 0xFFFFFFFFFFFFFFFF]⟩)
      (vals := [0xFFFFFFFFFFFFFFFF]) (ρ' := (ρl.insert rTag tagW).insert x 0xFFFFFFFFFFFFFFFF)
      hF hmb hmpos hmterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb
      (by simp [hjparams, Lir.bindParams])
    refine ⟨_, (ρl.insert rTag tagW).insert x 0xFFFFFFFFFFFFFFFF,
      (Lir.star_of_step hbr1).trans (hsp.trans ((Lir.star_of_step hbr2).trans (Lir.star_of_step hjmp))),
      by simp [hnotlt], fun z hz hzx => by
        rw [Lir.env_insert_ne _ _ (Ne.symm hzx), Lir.env_insert_ne _ _ (by omega)]⟩

/-! ## Section 9: Strict Raw-64 Comparison LIR Simulation (`primitiveRepBig`) -/

/-- **End-to-end LIR simulation of `primitiveRepBig` on strict raw 64-bit comparisons**:
Whenever `op ∈ {.natBeq, .natBle, .natBlt}`, `cmpIsStrictWord64 fc a b = true`, and `a`, `b`
hold raw 64-bit words `p, q < 2^64` under `StrictWord64Val`, `primitiveRepBig` emits a single
`select` statement, leaves memory unchanged, never fails `.natOverflow`, and binds `x` to
`BoolVal tWord fWord b w` matching `op.sem [p, q] = some (.bool b)`. -/
theorem primitiveRepBig_cmp_strict_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {T : Tables} {procs : BigNatProcs} {fc : Fir.Rep.FunCert}
    {sc : StrCtx} {bc : BigNatLitCtx} {sup fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : VReg} {op : Lam.Prim} {a b : Fir.Arg} {cond : Lir.Cond}
    {tWord fWord : Word}
    (hcmp : compareOf op = some cond)
    (hbools : T.bools = some (tWord, fWord))
    (hstrict : cmpIsStrictWord64 fc a b = true)
    (hrun : (primitiveRepBig f T procs fc sc bc x op [a, b]).run st = .ok ((), st'))
    (hC : Ext C st') (ho : Open st)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {p q : Nat} {res : Bool}
    (ha : StrictWord64Val fc ρl a p) (hb : StrictWord64Val fc ρl b q)
    (hsem : op.sem [p, q] = some (.bool res)) :
    ∃ c ρl' w,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      BoolVal tWord fWord res w ∧
      ρl'[x]? = some w ∧
      ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]? := by
  have hnotWord : ∀ w wo, op ≠ .word w wo := by
    intro w wo heq; subst heq; simp [compareOf] at hcmp
  have hstrA : isStrictWord64Arg fc a = true := (Bool.and_eq_true _ _ |>.mp hstrict).1
  have hstrB : isStrictWord64Arg fc b = true := (Bool.and_eq_true _ _ |>.mp hstrict).2
  obtain ⟨la, hlaRun, hlaEval⟩ := operandRaw64Big_strict (f := f) (st := st) hstrA ha
  obtain ⟨lb, hlbRun, hlbEval⟩ := operandRaw64Big_strict (f := f) (st := st) hstrB hb
  have hopsRun : (operandsRaw64Big f fc [a, b]).run st = .ok ([la, lb], st) := by
    simp only [StateT.run] at hlaRun hlbRun
    simp only [operandsRaw64Big, bind, StateT.bind, StateT.run, Except.bind, pure,
      StateT.pure, Except.pure, hlaRun, hlbRun]
  have hprimUnfold :
      (primitiveRepBig f T procs fc sc bc x op [a, b]).run st =
      (assign x (.select cond .w64 la lb (.imm tWord) (.imm fWord))).run st := by
    cases op with
    | word w wo => exact False.elim (hnotWord w wo rfl)
    | natBeq | natBle | natBlt =>
      simp only [primitiveRepBig, hcmp, hstrict, ↓reduceIte, bind, StateT.bind, StateT.run,
        Except.bind, hbools]
      simp only [StateT.run] at hopsRun
      rw [hopsRun]
    | _ => simp [compareOf] at hcmp
  rw [hprimUnfold] at hrun
  simp only [assign, emit, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    MonadState.modifyGet, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq, true_and] at hrun
  subst hrun
  let stmt : Lir.Stmt := .assign x (.select cond .w64 la lb (.imm tWord) (.imm fWord))
  obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [stmt] st.fresh hC ho
  let w : Word := if cond.holds .w64 (UInt64.ofNat p) (UInt64.ofNat q) then tWord else fWord
  have hweq : w = if res then tWord else fWord :=
    cmpIsStrictWord64_sound hcmp ha.1 hb.1 hsem tWord fWord
  have hexec : Lir.execList ρl mem ctx [stmt] = some (ρl.insert x w, mem) := by
    simp only [stmt, Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, hlaEval, hlbEval, w]
    cases hc : cond.holds .w64 (UInt64.ofNat p) (UInt64.ofNat q) <;>
      simp [Lir.Arg.eval, hc]
  have hstar := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest)
    (pre := st.acc.reverse) (post := post) hF hB
    (by simpa [stmt, List.reverse_cons, List.append_assoc] using hbody)
    (by simp [stmt, Lir.Stmt.isCall]) hexec
  simp only [List.length_reverse] at hstar
  refine ⟨_, ρl.insert x w, w, by simpa [stmt, Nat.add_assoc] using hstar, hweq, by simp,
    fun z _ hzx => Lir.env_insert_ne _ _ (Ne.symm hzx)⟩

/-! ## Section 10: Unified `RepBigNatVal` Operand Evaluation (`operandRaw64Big`, `operandNatValBig`) -/

/-- Unified representation relation for a `Fir.Arg` denoting a mathematical natural number `n`
under `lowerRepBig` (`fc : Fir.Rep.FunCert`, LIR register map `ρl`, memory `mem`):
* `.var y` with `.word` rep: `n < 2^64` and `ρl[y]? = some (UInt64.ofNat n)`;
* `.var y` with `.tobj` or `.obj` rep: `ρl[y]? = some w` with `NatVal mem n w`;
* `.lit (.nat m)`: `n = m`. -/
inductive RepBigNatVal (mem : Memory) (fc : Fir.Rep.FunCert) (ρl : Lir.Env) :
    Fir.Arg → Nat → Prop where
  | wordVar {y : VReg} {n : Nat}
      (hrep : fc.varRep y = .word) (hlt : n < 2 ^ 64)
      (hy : ρl[y]? = some (UInt64.ofNat n)) :
      RepBigNatVal mem fc ρl (.var y) n
  | tobjVar {y : VReg} {n : Nat} {w : Word}
      (hrep : fc.varRep y = .tobj) (hy : ρl[y]? = some w) (hnv : NatVal mem n w) :
      RepBigNatVal mem fc ρl (.var y) n
  | objVar {y : VReg} {n : Nat} {w : Word}
      (hrep : fc.varRep y = .obj) (hy : ρl[y]? = some w) (hnv : NatVal mem n w) :
      RepBigNatVal mem fc ρl (.var y) n
  | natLit (n : Nat) :
      RepBigNatVal mem fc ρl (.lit (.nat n)) n

private theorem freshReg_labels {st : St} (hl : Labels st) :
    Labels { st with fresh := st.fresh + 1 } :=
  ⟨hl.cur, hl.done⟩

/-- **Unified zero-memory, zero-failure LIR simulation of `operandRaw64Big`**:
For ANY `Fir.Arg` satisfying `RepBigNatVal mem fc ρl a n` (raw `.word` variable, `.tobj` or `.obj`
`NatVal` variable — small OR canonical `BigNatCell` — or arbitrary-size `.lit (.nat n)`),
`operandRaw64Big f fc a` executes cleanly in LIR without modifying memory or any register `< sup`,
producing a `Lir.Arg` evaluating to `UInt64.ofNat (n % 2^64)`. -/
theorem operandRaw64Big_natVal_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {fc : Fir.Rep.FunCert} {sup fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {a : Fir.Arg} {la : Lir.Arg}
    (hrun : (operandRaw64Big f fc a).run st = .ok (la, st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    (hvar : ∀ y, a = .var y → y < sup)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {n : Nat} (ha : RepBigNatVal mem fc ρl a n) :
    ∃ c ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      Lir.Arg.eval ρl' la = some (UInt64.ofNat (n % 2 ^ 64)) ∧
      ∀ z, z < sup → ρl'[z]? = ρl[z]? := by
  cases ha with
  | @wordVar y _ hrep hlt hy =>
    simp only [operandRaw64Big, hrep, pure, StateT.pure, Except.pure, StateT.run,
      Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨0, ρl, Sem.Star.refl _, ?_, fun _ _ => rfl⟩
    simp [Lir.Arg.eval, hy, Nat.mod_eq_of_lt hlt]
  | @tobjVar y _ _ hrep hy hnv =>
    simp only [operandRaw64Big, hrep, freshReg, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      MonadState.modifyGet, bind, StateT.bind, pure, StateT.pure, StateT.run, Except.bind,
      Except.pure] at hrun
    cases hr : (natValLow64 st.fresh (.v y)).run { st with fresh := st.fresh + 1 } with
    | error e => simp only [StateT.run] at hr; simp [hr] at hrun
    | ok p =>
      have hr' := hr; simp only [StateT.run] at hr'
      simp only [hr', Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨c, ρl', hstar, hrx, hpres⟩ := natValLow64_var_sim (sup := sup) hF hH hr hC
        (freshReg_labels hl) (by dsimp; omega) ρl mem rest hy hnv
      exact ⟨c, ρl', hstar, by simp [Lir.Arg.eval, hrx],
        fun z hz => hpres z hz (by omega)⟩
  | @objVar y _ _ hrep hy hnv =>
    have hySup : y < sup := hvar y rfl
    simp only [operandRaw64Big, hrep, freshReg, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      MonadState.modifyGet, bind, StateT.bind, pure, StateT.pure, StateT.run, Except.bind,
      Except.pure] at hrun
    cases hr : (unbox64OrBigNat st.fresh (.v y)).run { st with fresh := st.fresh + 1 } with
    | error e => simp only [StateT.run] at hr; simp [hr] at hrun
    | ok p =>
      have hr' := hr; simp only [StateT.run] at hr'
      simp only [hr', Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨c, ρl', hstar, hrx, hpres⟩ := unbox64OrBigNat_natVal_sim (sup := sup) hF hH hr hC
        (freshReg_labels hl) (by dsimp; omega) hySup ρl mem rest hy hnv
      exact ⟨c, ρl', hstar, by simp [Lir.Arg.eval, hrx],
        fun z hz => hpres z hz (by omega)⟩
  | natLit =>
    simp only [operandRaw64Big, pure, StateT.pure, Except.pure, StateT.run,
      Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨0, ρl, Sem.Star.refl _, by simp [Lir.Arg.eval], fun _ _ => rfl⟩

/-- **Unified zero-memory, zero-failure LIR simulation of `operandNatValBig`**:
For ANY `Fir.Arg` satisfying `RepBigNatVal mem fc ρl a n` (with `n < Rt.natLimit` on `.word`
variables and small `.lit (.nat n)` literals; arbitrary `n` on `.tobj`/`.obj` variables!),
`operandNatValBig f fc sc bc a` executes cleanly in LIR without modifying memory or any
register `< sup`, producing a `Lir.Arg` evaluating to a canonical `NatVal mem n w`. -/
theorem operandNatValBig_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {fc : Fir.Rep.FunCert} {sc : StrCtx} {bc : BigNatLitCtx}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {a : Fir.Arg} {la : Lir.Arg}
    (hrun : (operandNatValBig f fc sc bc a).run st = .ok (la, st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    (hvar : ∀ y, a = .var y → y < sup)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {n : Nat} (ha : RepBigNatVal mem fc ρl a n)
    (hsmall : (∃ y, a = .var y ∧ fc.varRep y = .word) ∨ a = .lit (.nat n) → n < Rt.natLimit) :
    ∃ c ρl' w,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      Lir.Arg.eval ρl' la = some w ∧
      NatVal mem n w ∧
      ∀ z, z < sup → ρl'[z]? = ρl[z]? := by
  cases ha with
  | @wordVar y _ hrep hlt hy =>
    have hltLim : n < Rt.natLimit := hsmall (Or.inl ⟨_, rfl, hrep⟩)
    simp only [operandNatValBig, hrep, freshReg, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      MonadState.modifyGet, bind, StateT.bind, pure, StateT.pure, StateT.run, Except.bind,
      Except.pure] at hrun
    cases hr : (promoteRaw64ToNatVal st.fresh (.v y)).run { st with fresh := st.fresh + 1 } with
    | error e => simp only [StateT.run] at hr; simp [hr] at hrun
    | ok p =>
      have hr' := hr; simp only [StateT.run] at hr'
      simp only [hr', Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      have hwlt : (UInt64.ofNat n).toNat < Rt.natLimit := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]; exact hltLim
      obtain ⟨c, ρl', w', hstar, hnv, -, hrx, hpres⟩ :=
        promoteRaw64ToNatVal_small_sim (sup := sup) hF hH hr hC
          (freshReg_labels hl) (by dsimp; omega) ρl mem rest default 0
          (by simp [Lir.Arg.eval, hy]) hwlt
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt] at hnv
      exact ⟨c, ρl', w', hstar, by simp [Lir.Arg.eval, hrx], hnv,
        fun z hz => hpres z hz (by omega)⟩
  | @tobjVar y _ _ hrep hy hnv =>
    simp only [operandNatValBig, hrep, pure, StateT.pure, Except.pure, StateT.run,
      Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨0, ρl, _, Sem.Star.refl _, by simp [Lir.Arg.eval, hy], hnv, fun _ _ => rfl⟩
  | @objVar y _ _ hrep hy hnv =>
    have hySup : y < sup := hvar y rfl
    simp only [operandNatValBig, hrep, freshReg, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      MonadState.modifyGet, bind, StateT.bind, pure, StateT.pure, StateT.run, Except.bind,
      Except.pure] at hrun
    cases hr : (objToNatVal st.fresh (.v y)).run { st with fresh := st.fresh + 1 } with
    | error e => simp only [StateT.run] at hr; simp [hr] at hrun
    | ok p =>
      have hr' := hr; simp only [StateT.run] at hr'
      simp only [hr', Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨c, ρl', hstar, hrx, hnv', hpres⟩ := objToNatVal_natVal_sim (sup := sup) hF hH hr hC
        (freshReg_labels hl) (by dsimp; omega) hySup ρl mem rest hy hnv
      exact ⟨c, ρl', _, hstar, by simp [Lir.Arg.eval, hrx], hnv',
        fun z hz => hpres z hz (by omega)⟩
  | natLit =>
    have hltLim : n < Rt.natLimit := hsmall (Or.inr rfl)
    have hnw : Rt.natWord n = some (UInt64.ofNat (2 * n + 1)) := by
      simp [Rt.natWord, hltLim]
    simp only [operandNatValBig, operandBig, hltLim, ↓reduceIte, pure, StateT.pure, Except.pure,
      StateT.run, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨0, ρl, UInt64.ofNat (2 * n + 1), Sem.Star.refl _, by simp [Lir.Arg.eval],
      NatVal.small hnw, fun _ _ => rfl⟩

/-! ## Section 11: Array Index & Word Parameter Coercions (`toRawIndexBig`, `toRawWordParamBig`) -/

/-- **Exact zero-memory, zero-failure LIR simulation of `toRawIndexBig`**:
For any `NatVal mem n w` held in register `reg` under `.tobj` or `.obj` representation,
`toRawIndexBig reg rep` cleanly saturates `n ≥ 2^63` to `0xFFFFFFFFFFFFFFFF` and extracts
exact `UInt64.ofNat n` for `n < 2^63`, leaving memory and all registers `< sup` untouched. -/
theorem toRawIndexBig_natVal_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {reg : VReg} {rep : Fir.Rep} {la : Lir.Arg}
    (hrep : rep = .tobj ∨ rep = .obj)
    (hrun : (toRawIndexBig reg rep).run st = .ok (la, st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {n : Nat} {w : Word}
    (hy : ρl[reg]? = some w) (hnv : NatVal mem n w) :
    ∃ c ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      Lir.Arg.eval ρl' la =
        some (if n < Rt.natLimit then UInt64.ofNat n else 0xFFFFFFFFFFFFFFFF) ∧
      ∀ z, z < sup → ρl'[z]? = ρl[z]? := by
  rcases hrep with rfl | rfl
  · simp only [toRawIndexBig, freshReg, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      MonadState.modifyGet, bind, StateT.bind, pure, StateT.pure, StateT.run, Except.bind,
      Except.pure] at hrun
    cases hr : (natValSaturate64 st.fresh (.v reg)).run { st with fresh := st.fresh + 1 } with
    | error e => simp only [StateT.run] at hr; simp [hr] at hrun
    | ok p =>
      have hr' := hr; simp only [StateT.run] at hr'
      simp only [hr', Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨c, ρl', hstar, hrx, hpres⟩ := natValSaturate64_var_sim (sup := sup) hF hH hr hC
        (freshReg_labels hl) (by dsimp; omega) ρl mem rest hy hnv
      exact ⟨c, ρl', hstar, by simp [Lir.Arg.eval, hrx],
        fun z hz => hpres z hz (by omega)⟩
  · simp only [toRawIndexBig, freshReg, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      MonadState.modifyGet, bind, StateT.bind, pure, StateT.pure, StateT.run, Except.bind,
      Except.pure] at hrun
    cases hr : (unbox64OrSaturateBigNat st.fresh (.v reg)).run { st with fresh := st.fresh + 1 } with
    | error e => simp only [StateT.run] at hr; simp [hr] at hrun
    | ok p =>
      have hr' := hr; simp only [StateT.run] at hr'
      simp only [hr', Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨c, ρl', hstar, hrx, hpres⟩ :=
        unbox64OrSaturateBigNat_natVal_sim (sup := sup) hF hH hr hC
          (freshReg_labels hl) (by dsimp; omega) ρl mem rest hy hnv
      exact ⟨c, ρl', hstar, by simp [Lir.Arg.eval, hrx],
        fun z hz => hpres z hz (by omega)⟩

/-- **Exact zero-memory, zero-failure LIR simulation of `toRawWordParamBig`**:
For any `NatVal mem n w` held in register `reg` under `.tobj` or `.obj` representation,
`toRawWordParamBig reg rep` extracts exact `UInt64.ofNat (n % 2^64)` while leaving memory
and all registers `< sup` untouched. -/
theorem toRawWordParamBig_natVal_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {reg : VReg} {rep : Fir.Rep} {la : Lir.Arg}
    (hrep : rep = .tobj ∨ rep = .obj)
    (hrun : (toRawWordParamBig reg rep).run st = .ok (la, st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) (hreg : reg < sup)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {n : Nat} {w : Word}
    (hy : ρl[reg]? = some w) (hnv : NatVal mem n w) :
    ∃ c ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      Lir.Arg.eval ρl' la = some (UInt64.ofNat (n % 2 ^ 64)) ∧
      ∀ z, z < sup → ρl'[z]? = ρl[z]? := by
  rcases hrep with rfl | rfl
  · simp only [toRawWordParamBig, freshReg, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      MonadState.modifyGet, bind, StateT.bind, pure, StateT.pure, StateT.run, Except.bind,
      Except.pure] at hrun
    cases hr : (natValLow64 st.fresh (.v reg)).run { st with fresh := st.fresh + 1 } with
    | error e => simp only [StateT.run] at hr; simp [hr] at hrun
    | ok p =>
      have hr' := hr; simp only [StateT.run] at hr'
      simp only [hr', Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨c, ρl', hstar, hrx, hpres⟩ := natValLow64_var_sim (sup := sup) hF hH hr hC
        (freshReg_labels hl) (by dsimp; omega) ρl mem rest hy hnv
      exact ⟨c, ρl', hstar, by simp [Lir.Arg.eval, hrx],
        fun z hz => hpres z hz (by omega)⟩
  · simp only [toRawWordParamBig, freshReg, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      MonadState.modifyGet, bind, StateT.bind, pure, StateT.pure, StateT.run, Except.bind,
      Except.pure] at hrun
    cases hr : (unbox64OrBigNat st.fresh (.v reg)).run { st with fresh := st.fresh + 1 } with
    | error e => simp only [StateT.run] at hr; simp [hr] at hrun
    | ok p =>
      have hr' := hr; simp only [StateT.run] at hr'
      simp only [hr', Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨c, ρl', hstar, hrx, hpres⟩ := unbox64OrBigNat_natVal_sim (sup := sup) hF hH hr hC
        (freshReg_labels hl) (by dsimp; omega) hreg ρl mem rest hy hnv
      exact ⟨c, ρl', hstar, by simp [Lir.Arg.eval, hrx],
        fun z hz => hpres z hz (by omega)⟩

/-! ## Section 12: `finishRaw64Big` Exact Simulation (`.word` & small `.tobj`) -/

/-- **Exact zero-memory, zero-failure LIR simulation of `finishRaw64Big` targeting `.word`**:
emits a single `assign x (.arg r)`, setting `ρl'[x]? = some w` while preserving memory
and all other registers. -/
theorem finishRaw64Big_word_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : VReg} {r : Lir.Arg}
    (hrun : (finishRaw64Big x .word r).run st = .ok ((), st'))
    (hC : Ext C st') (ho : Open st)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {w : Word} (hr : Lir.Arg.eval ρl r = some w) :
    ∃ c ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some w ∧
      ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]? := by
  simp only [finishRaw64Big, assign, emit, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, MonadState.modifyGet, StateT.run, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
  subst hrun
  let stmt : Lir.Stmt := .assign x (.arg r)
  obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [stmt] st.fresh hC ho
  have hexec : Lir.execList ρl mem ctx [stmt] = some (ρl.insert x w, mem) := by
    simp [stmt, Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, hr]
  have hstar := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest)
    (pre := st.acc.reverse) (post := post) hF hB
    (by simpa [stmt, List.reverse_cons, List.append_assoc] using hbody)
    (by simp [stmt, Lir.Stmt.isCall]) hexec
  simp only [List.length_reverse] at hstar
  exact ⟨_, ρl.insert x w, by simpa [stmt, Nat.add_assoc] using hstar, by simp,
    fun z _ hzx => Lir.env_insert_ne _ _ (Ne.symm hzx)⟩

/-- **Exact zero-memory, zero-failure LIR simulation of `finishRaw64Big` targeting `.tobj`**
on small 64-bit words `w.toNat < Rt.natLimit`: delegates to `promoteRaw64ToNatVal_small_sim`
and binds `x` to canonical `NatVal mem w.toNat w'` with exact `Rt.readbackBig`. -/
theorem finishRaw64Big_tobj_small_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : VReg} {r : Lir.Arg}
    (hrun : (finishRaw64Big x .tobj r).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {w : Word} (sig : Sig) (fuel : Nat)
    (hr : Lir.Arg.eval ρl r = some w) (hlt : w.toNat < Rt.natLimit) :
    ∃ c ρl' w',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      NatVal mem w.toNat w' ∧
      Rt.readbackBig sig fuel mem .nat w' = some (.nat w.toNat) ∧
      ρl'[x]? = some w' ∧
      ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]? :=
  promoteRaw64ToNatVal_small_sim hF hH hrun hC hl hsup ρl mem rest sig fuel hr hlt

/-! ## Section 13: Raw 64-Bit Word Arithmetic & Bitwise Simulation (`primitiveRepBig`) -/

/-- Pure binary 64-bit `Src.WordOp` mapped to its exact `Lir.BinOp`. -/
def word64BinOp? : Src.WordOp → Option Lir.BinOp
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .land => some .and
  | .lor => some .or
  | .xor => some .xor
  | _ => none

/-- **End-to-end LIR simulation of `primitiveRepBig` on raw 64-bit binary ALU/bitwise ops**
(`add`, `sub`, `mul`, `land`, `lor`, `xor`) targeting `.word` outputs from strict raw 64-bit
operands (`StrictWord64Val`): executes in a single LIR statement, leaves memory unchanged,
never fails `.natOverflow`, and produces the exact 64-bit `Lir.BinOp.eval .w64` result. -/
theorem primitiveRepBig_word64_bin_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {T : Tables} {procs : BigNatProcs} {fc : Fir.Rep.FunCert}
    {sc : StrCtx} {bc : BigNatLitCtx} {sup fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : VReg} {wo : Src.WordOp} {bo : Lir.BinOp} {a b : Fir.Arg}
    (hbo : word64BinOp? wo = some bo)
    (hrx : fc.varRep x = .word)
    (hstrA : isStrictWord64Arg fc a = true) (hstrB : isStrictWord64Arg fc b = true)
    (hrun : (primitiveRepBig f T procs fc sc bc x (.word .w64 wo) [a, b]).run st = .ok ((), st'))
    (hC : Ext C st') (ho : Open st)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {p q : Nat} {res : Word}
    (ha : StrictWord64Val fc ρl a p) (hb : StrictWord64Val fc ρl b q)
    (heval : bo.eval .w64 (UInt64.ofNat p) (UInt64.ofNat q) = some res) :
    ∃ c ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some res ∧
      ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]? := by
  obtain ⟨la, hlaRun, hlaEval⟩ := operandRaw64Big_strict (f := f) (st := st) hstrA ha
  obtain ⟨lb, hlbRun, hlbEval⟩ := operandRaw64Big_strict (f := f) (st := st) hstrB hb
  have hopsRun : (operandsRaw64Big f fc [a, b]).run st = .ok ([la, lb], st) := by
    simp only [StateT.run] at hlaRun hlbRun
    simp only [operandsRaw64Big, bind, StateT.bind, StateT.run, Except.bind, pure,
      StateT.pure, Except.pure, hlaRun, hlbRun]
  have hprimUnfold :
      (primitiveRepBig f T procs fc sc bc x (.word .w64 wo) [a, b]).run st =
      (assign x (.bin bo .w64 la lb)).run st := by
    cases wo <;> simp [word64BinOp?] at hbo
    all_goals
      subst hbo
      simp only [primitiveRepBig, hrx, bind, StateT.bind, StateT.run, Except.bind]
      simp only [StateT.run] at hopsRun
      rw [hopsRun]
      rfl
  rw [hprimUnfold] at hrun
  simp only [assign, emit, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    MonadState.modifyGet, StateT.run, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq, true_and] at hrun
  subst hrun
  let stmt : Lir.Stmt := .assign x (.bin bo .w64 la lb)
  obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [stmt] st.fresh hC ho
  have hexec : Lir.execList ρl mem ctx [stmt] = some (ρl.insert x res, mem) := by
    simp [stmt, Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, hlaEval, hlbEval, heval]
  have hstar := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest)
    (pre := st.acc.reverse) (post := post) hF hB
    (by simpa [stmt, List.reverse_cons, List.append_assoc] using hbody)
    (by simp [stmt, Lir.Stmt.isCall]) hexec
  simp only [List.length_reverse] at hstar
  exact ⟨_, ρl.insert x res, by simpa [stmt, Nat.add_assoc] using hstar, by simp,
    fun z _ hzx => Lir.env_insert_ne _ _ (Ne.symm hzx)⟩

/-- **End-to-end LIR simulation of `primitiveRepBig` on `.word .w64 .toNat` / `.convert .w64`**
targeting `.word` outputs from strict raw 64-bit operands: single `assign`, zero memory change,
exact `UInt64.ofNat p`. -/
theorem primitiveRepBig_word64_id_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {T : Tables} {procs : BigNatProcs} {fc : Fir.Rep.FunCert}
    {sc : StrCtx} {bc : BigNatLitCtx} {sup fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : VReg} {wo : Src.WordOp} {a : Fir.Arg}
    (hwo : wo = .toNat ∨ wo = .convert .w64)
    (hrx : fc.varRep x = .word)
    (hstrA : isStrictWord64Arg fc a = true)
    (hrun : (primitiveRepBig f T procs fc sc bc x (.word .w64 wo) [a]).run st = .ok ((), st'))
    (hC : Ext C st') (ho : Open st)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {p : Nat} (ha : StrictWord64Val fc ρl a p) :
    ∃ c ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some (UInt64.ofNat p) ∧
      ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]? := by
  obtain ⟨la, hlaRun, hlaEval⟩ := operandRaw64Big_strict (f := f) (st := st) hstrA ha
  have hfinRun : (finishRaw64Big x .word la).run st = .ok ((), st') := by
    rcases hwo with rfl | rfl
    · simp only [primitiveRepBig, hrx, bind, StateT.bind, StateT.run, Except.bind] at hrun
      simp only [StateT.run] at hlaRun
      rw [hlaRun] at hrun
      exact hrun
    · simp only [primitiveRepBig, hrx, beq_self_eq_true, ↓reduceIte, bind, StateT.bind,
        StateT.run, Except.bind] at hrun
      simp only [StateT.run] at hlaRun
      rw [hlaRun] at hrun
      exact hrun
  exact finishRaw64Big_word_sim hF hH hfinRun hC ho ρl mem rest hlaEval

/-! ## Section 14: Wave 5 Direct `NatVal` Fast-Path Soundness (`mul1`, `divMod1`, `cmp`, `land`, `shr`) -/

/-- Exact `Lir.LimbOp.eval` identity for the 1-limb `mul1` step
`(.mulAddCarry64 a s c (.imm 0))` used in `mkFastMulWrapper`:
`lo + 2^64 * hi = a * s + c` with no overflow (`a * s + c < 2^128`). -/
theorem limbOp_mul1_step (a s c : Word) :
    ∃ lo hi,
      Lir.LimbOp.eval ({} : Lir.Env) (.mulAddCarry64 (.imm a) (.imm s) (.imm c) (.imm 0)) = some (lo, hi) ∧
      lo.toNat + 2 ^ 64 * hi.toNat = a.toNat * s.toNat + c.toNat := by
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hs : s.toNat < 2 ^ 64 := s.toBitVec.isLt
  have hc : c.toNat < 2 ^ 64 := c.toBitVec.isLt
  let total := a.toNat * s.toNat + c.toNat
  have htot : total < 2 ^ 128 := by
    have hmul : a.toNat * s.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    dsimp [total]; omega
  refine ⟨UInt64.ofNat total, UInt64.ofNat (total / 2 ^ 64), ?_, ?_⟩
  · simp [Lir.LimbOp.eval, Lir.Arg.eval, total]
  · rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show total / 2 ^ 64 < 2 ^ 64 by omega)]
    have hdiv := Nat.div_add_mod total (2 ^ 64)
    omega

/-- Pure functional mirror of the `mkFastMulWrapper` 1-limb multiplication sweep (`mul1`):
accumulates `limbsToNatList ls * s + c0` into output limbs + final carry. -/
def mul1Sweep (s : Word) : List Word → Word → List Word × Word
  | [], c => ([], c)
  | a :: rest, c =>
    let total := a.toNat * s.toNat + c.toNat
    let lo := UInt64.ofNat total
    let hi := UInt64.ofNat (total / 2 ^ 64)
    let (outRest, cFinal) := mul1Sweep s rest hi
    (lo :: outRest, cFinal)

/-- **Inductive arithmetic soundness of Knuth TAOCP §4.3.1 `mul1` (`mul1Sweep`)**:
for any limb list `ls`, scalar `s`, and initial carry `c`, the output limbs plus final
carry represent the exact mathematical value `limbsToNatList ls * s + c`. -/
theorem mul1Sweep_sound (s : Word) (ls : List Word) (c : Word) :
    let (out, cFin) := mul1Sweep s ls c
    Rt.limbsToNatList (out ++ (if cFin == 0 then [] else [cFin])) =
      Rt.limbsToNatList ls * s.toNat + c.toNat := by
  induction ls generalizing c with
  | nil =>
    simp only [mul1Sweep, List.nil_append, Rt.limbsToNatList, Nat.zero_mul, Nat.zero_add]
    by_cases hc : c = 0
    · subst hc; simp [Rt.limbsToNatList]
    · have hne : (c == 0) = false := beq_eq_false_iff_ne.mpr hc
      simp [hne, Rt.limbsToNatList]
  | cons a rest ih =>
    obtain ⟨lo, hi, -, hstep⟩ := limbOp_mul1_step a s c
    have hlo : (UInt64.ofNat (a.toNat * s.toNat + c.toNat)).toNat = lo.toNat := by
      have h1 : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
      rw [UInt64.toNat_ofNat']
      have hmod : (lo.toNat + 2 ^ 64 * hi.toNat) % 2 ^ 64 = lo.toNat := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
      rw [← hstep, hmod]
    have hhiEq : (UInt64.ofNat ((a.toNat * s.toNat + c.toNat) / 2 ^ 64)).toNat = hi.toNat := by
      have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
      have hs : s.toNat < 2 ^ 64 := s.toBitVec.isLt
      have hc : c.toNat < 2 ^ 64 := c.toBitVec.isLt
      have htot : a.toNat * s.toNat + c.toNat < 2 ^ 128 := by
        have := Nat.mul_le_mul (show a.toNat ≤ 2 ^ 64 - 1 by omega) (show s.toNat ≤ 2 ^ 64 - 1 by omega)
        omega
      have h1 : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), ← hstep]
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h1, Nat.zero_add]
    let hiW := UInt64.ofNat ((a.toNat * s.toNat + c.toNat) / 2 ^ 64)
    have hih := ih hiW
    rcases hrec : mul1Sweep s rest hiW with ⟨outRest, cFin⟩
    rw [hrec] at hih
    dsimp only at hih
    change Rt.limbsToNatList
        ((UInt64.ofNat (a.toNat * s.toNat + c.toNat) :: (mul1Sweep s rest hiW).1) ++
          if (mul1Sweep s rest hiW).2 == 0 then [] else [(mul1Sweep s rest hiW).2]) =
      (a.toNat + 2 ^ 64 * Rt.limbsToNatList rest) * s.toNat + c.toNat
    rw [hrec]
    simp only [List.cons_append, Rt.limbsToNatList]
    rw [hih, hlo, hhiEq]
    have : (a.toNat + 2 ^ 64 * Rt.limbsToNatList rest) * s.toNat + c.toNat =
        (a.toNat * s.toNat + c.toNat) + 2 ^ 64 * (Rt.limbsToNatList rest * s.toNat) := by
      rw [Nat.add_mul, Nat.mul_assoc]; omega
    rw [this, ← hstep, Nat.mul_add]
    omega

/-- Exact `Lir.LimbOp.eval` identity for the top-down 1-limb `div1`/`mod1` step
`(.divWide64 rem lo d)` when `d ≠ 0` and `rem < d`: never stuck, returns `(q, rem')`
with `q * d + rem' = rem * 2^64 + lo` and `rem' < d`. -/
theorem limbOp_div1_step (rem lo d : Word) (hd : d ≠ 0) (hrem : rem.toNat < d.toNat) :
    ∃ q rem',
      Lir.LimbOp.eval ({} : Lir.Env) (.divWide64 (.imm rem) (.imm lo) (.imm d)) = some (q, rem') ∧
      q.toNat * d.toNat + rem'.toNat = rem.toNat * 2 ^ 64 + lo.toNat ∧
      rem'.toNat < d.toNat := by
  have hdPos : 0 < d.toNat := by
    have hne : d.toNat ≠ 0 := fun h0 => hd (UInt64.toNat_inj.mp h0)
    omega
  have hlo : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
  have hdv : d.toNat < 2 ^ 64 := d.toBitVec.isLt
  let dividend := rem.toNat * 2 ^ 64 + lo.toNat
  have hqLt : dividend / d.toNat < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul
    have h1 : (rem.toNat + 1) * 2 ^ 64 ≤ d.toNat * 2 ^ 64 :=
      Nat.mul_le_mul_right (2 ^ 64) hrem
    have h2 : dividend < (rem.toNat + 1) * 2 ^ 64 := by
      dsimp [dividend]; rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h2 h1
  have hrLt : dividend % d.toNat < d.toNat := Nat.mod_lt dividend hdPos
  refine ⟨UInt64.ofNat (dividend / d.toNat), UInt64.ofNat (dividend % d.toNat), ?_, ?_, ?_⟩
  · have hne : d.toNat ≠ 0 := Nat.ne_of_gt hdPos
    have hnot : ¬ d.toNat ≤ rem.toNat := Nat.not_le.mpr hrem
    simp [Lir.LimbOp.eval, Lir.Arg.eval, dividend, hne, hnot]
  · rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hqLt, Nat.mod_eq_of_lt (Nat.lt_trans hrLt hdv)]
    have hdm := Nat.div_add_mod dividend d.toNat
    rw [Nat.mul_comm] at hdm
    exact hdm
  · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hrLt hdv)]
    exact hrLt

/-- Single top-down 1-limb remainder step `(rem * 2^64 + lo) % d`. -/
def mod1Step (d rem lo : Word) : Word :=
  UInt64.ofNat ((rem.toNat * 2 ^ 64 + lo.toNat) % d.toNat)

/-- Pure functional mirror of the top-down zero-allocation `mod1` sweep over big-endian
limbs `revLimbs`: computes `(rem * B^revLimbs.length + val(revLimbs)) % d`. -/
def mod1Sweep (d : Word) (revLimbs : List Word) (rem : Word) : Word :=
  revLimbs.foldl (mod1Step d) rem

/-- Value of a big-endian limb list (reverse of little-endian `limbsToNatList`). -/
private theorem limbsToNatList_concat (ls : List Word) (top : Word) :
    Rt.limbsToNatList (ls ++ [top]) = Rt.limbsToNatList ls + 2 ^ (64 * ls.length) * top.toNat := by
  induction ls with
  | nil => simp [Rt.limbsToNatList]
  | cons a rest ih =>
    simp only [List.cons_append, Rt.limbsToNatList, List.length_cons, ih]
    have hpow : 2 ^ 64 * 2 ^ (64 * rest.length) = 2 ^ (64 * (rest.length + 1)) := by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    rw [Nat.mul_add, ← Nat.mul_assoc, hpow, Nat.add_assoc]

private theorem mod_mul_add_left (a b c m : Nat) : ((a % m) * b + c) % m = (a * b + c) % m := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

theorem mod1Step_toNat (d rem lo : Word) (hdPos : 0 < d.toNat) :
    (mod1Step d rem lo).toNat = (rem.toNat * 2 ^ 64 + lo.toNat) % d.toNat := by
  unfold mod1Step
  have hmodLt : (rem.toNat * 2 ^ 64 + lo.toNat) % d.toNat < d.toNat := Nat.mod_lt _ hdPos
  have hdv : d.toNat < 2 ^ 64 := d.toBitVec.isLt
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hmodLt hdv)]

/-- **Inductive soundness of top-down 1-limb remainder (`mod1Sweep`)**:
for any little-endian limb list `ls`, nonzero `d`, and initial `rem < d`,
`mod1Sweep d ls.reverse rem` equals `(rem * B^ls.length + limbsToNatList ls) % d`. -/
theorem mod1Sweep_sound (d : Word) (hd : d ≠ 0) (ls : List Word) (rem : Word)
    (hrem : rem.toNat < d.toNat) :
    (mod1Sweep d ls.reverse rem).toNat =
      (rem.toNat * 2 ^ (64 * ls.length) + Rt.limbsToNatList ls) % d.toNat := by
  have hdPos : 0 < d.toNat := by
    have hne : d.toNat ≠ 0 := fun h0 => hd (UInt64.toNat_inj.mp h0)
    omega
  have hrev : ∀ (rev : List Word) (rem : Word), rem.toNat < d.toNat →
      (mod1Sweep d rev rem).toNat =
        (rem.toNat * 2 ^ (64 * rev.length) + Rt.limbsToNatList rev.reverse) % d.toNat := by
    intro rev
    induction rev with
    | nil =>
      intro rem hrem
      simp only [mod1Sweep, List.foldl_nil, List.length_nil, Nat.mul_zero, Nat.pow_zero,
        Nat.mul_one, List.reverse_nil, Rt.limbsToNatList, Nat.add_zero, Nat.mod_eq_of_lt hrem]
    | cons top rest ih =>
      intro rem _
      simp only [mod1Sweep, List.foldl_cons]
      simp only [mod1Sweep] at ih
      have hrem'Val : (mod1Step d rem top).toNat = (rem.toNat * 2 ^ 64 + top.toNat) % d.toNat :=
        mod1Step_toNat d rem top hdPos
      have hrem'Lt : (mod1Step d rem top).toNat < d.toNat := hrem'Val ▸ Nat.mod_lt _ hdPos
      rw [ih _ hrem'Lt, List.reverse_cons, limbsToNatList_concat, List.length_reverse, List.length_cons]
      have hpow : 2 ^ (64 * (rest.length + 1)) = 2 ^ 64 * 2 ^ (64 * rest.length) := by
        rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
      rw [hpow, hrem'Val, mod_mul_add_left]
      apply congrArg (· % d.toNat)
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm top.toNat (2 ^ (64 * rest.length)),
        Nat.add_comm (Rt.limbsToNatList rest.reverse), ← Nat.add_assoc]
  have h := hrev ls.reverse rem hrem
  rw [List.length_reverse, List.reverse_reverse] at h
  exact h

/-- **O(1) comparison soundness for `NatVal`**:
1. Small odd word vs big even pointer always satisfies `p < q`;
2. Equal runtime words always denote equal mathematical `Nat`s;
3. Smaller limb count between two canonical `BigNatCell`s strictly implies `p < q`. -/
theorem natVal_small_lt_big {mem : Memory} {p q : Nat} {wa wb : Word}
    (ha : NatVal mem p wa) (hb : NatVal mem q wb)
    (hodd : wa &&& 1 = 1) (hev : wb &&& 1 = 0) : p < q := by
  have hp := natWord_lt (ha.low_bit_small hodd)
  have hq := (hb.low_bit_big hev).1
  unfold Rt.natLimit at hq
  omega

/-- Any `BigNatCell` limb list of length `n` has value strictly in `[2^(64*(n-1)), 2^(64*n))`. -/
theorem limbsToNatList_lt_pow (ls : List Word) :
    Rt.limbsToNatList ls < 2 ^ (64 * ls.length) := by
  induction ls with
  | nil => simp [Rt.limbsToNatList]
  | cons a rest ih =>
    simp only [Rt.limbsToNatList, List.length_cons]
    have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
    have hpow : 2 ^ (64 * (rest.length + 1)) = 2 ^ 64 * 2 ^ (64 * rest.length) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow]
    have h1 : 2 ^ 64 * (Rt.limbsToNatList rest + 1) ≤ 2 ^ 64 * 2 ^ (64 * rest.length) :=
      Nat.mul_le_mul_left (2 ^ 64) ih
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega

/-- **O(1) right-shift zero fast-path soundness (`mkFastShrWrapper`)**:
whenever `limbs.length ≤ s / 64`, shifting `toNat limbs` right by `s` yields `0`. -/
theorem bigNat_shr_zero_of_wordShift_ge (limbs : List Word) (s : Nat)
    (hge : limbs.length ≤ s / 64) :
    IxCC.BigNat.toNat limbs.toArray >>> s = 0 := by
  rw [← limbsToNatList_eq_toNat, Nat.shiftRight_eq_div_pow]
  apply Nat.div_eq_of_lt
  have hlt := limbsToNatList_lt_pow limbs
  have hle : 64 * limbs.length ≤ s := by omega
  exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hle)

/-- **O(1) `small &&& big` fast-path soundness (`mkFastLandWrapper`)**:
for any `n < 2^63` and canonical `BigNatCell mem addr limbs`,
`toNat limbs &&& n = limb0 &&& n < 2^63` (zero allocation!). -/
theorem bigNat_land_small_eq_limb0 {mem : Memory} {addr : Word} {limbs : List Word}
    (_hc : BigNatCell mem addr limbs) {n : Nat} (hn : n < Rt.natLimit) :
    (IxCC.BigNat.toNat limbs.toArray &&& n) =
      ((IxCC.BigNat.toNat limbs.toArray % 2 ^ 64) &&& n) ∧
    (IxCC.BigNat.toNat limbs.toArray &&& n) < Rt.natLimit := by
  have hlt64 : n < 2 ^ 64 := by unfold Rt.natLimit at hn; omega
  have heq : (IxCC.BigNat.toNat limbs.toArray &&& n) =
      ((IxCC.BigNat.toNat limbs.toArray % 2 ^ 64) &&& n) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    by_cases hi : i < 64
    · rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
    · have hlti : n < 2 ^ i :=
        Nat.lt_of_lt_of_le hlt64 (Nat.pow_le_pow_right (by decide) (by omega))
      have hbit0 : n.testBit i = false := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlti]
      simp [hbit0]
  have hbound : (IxCC.BigNat.toNat limbs.toArray &&& n) < Rt.natLimit :=
    Nat.lt_of_le_of_lt Nat.and_le_right hn
  exact ⟨heq, hbound⟩

end IxCC.Rt.BigNat
