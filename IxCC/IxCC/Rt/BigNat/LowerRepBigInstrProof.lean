import IxCC.Rt.BigNat.LowerRepBigPrimRepProof
import IxCC.Rt.Proof.OpsAlloc

/-!
# Instruction Refinement for `lowerRepBig`

Simulates `allocRepBig`, `projRepBig`, `emitLimbPairBig`, and non-call `instrRepBig`
under `rc.enabled = false` against `Own.evalRhs .immortal`, preserving `BigHeapAt`
and `RepEnvRel` with zero `.fail .natOverflow`.
-/

set_option autoImplicit false

namespace IxCC.Rt.BigNat

open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Src (Width WordOp NatMap)
open IxCC.Fir (FunId)
open IxCC.Rt.Lower
open IxCC.Rt.LowerRep
open IxCC.Rt.Proof
open IxCC.Rt.Proof.LowerRep

/-! ## Section 1: Constructor Layout & `allocStores` Heap Extension -/

/-- Certificate compatibility with unannotated constructors: any constructor in `T.ctors`
omitted from `cert.ctorRep?` has zero scalar fields. -/
def CtorCertOk (T : Tables) (cert : Fir.Rep.Cert) : Prop :=
  ∀ c : Fir.CtorInfo, Fir.CtorInfo.ofKey T.ctors c.key = some c →
    cert.ctorRep? c.key = none → c.nscalar = 0

/-- Field `i` of `allocLayout cert c` matches `cert.fieldRep c.key i`. -/
theorem allocLayout_fieldRep {T : Tables} {cert : Fir.Rep.Cert} {c : Fir.CtorInfo}
    (hcert : CtorCertOk T cert) (hcInfo : Fir.CtorInfo.ofKey T.ctors c.key = some c)
    (harity : (allocLayout cert c).1 + (allocLayout cert c).2.1 = c.arity)
    {i : Nat} (hi : i < c.arity) :
    (allocLayout cert c).2.2.getD i .tobj = cert.fieldRep c.key i := by
  unfold allocLayout at harity ⊢
  unfold Fir.Rep.Cert.fieldRep
  cases hcr : cert.ctorRep? c.key with
  | some cr =>
    simp only [hcr, Fir.Rep.CtorRep.fieldRep] at harity ⊢
    by_cases hlt : i < cr.nobj
    · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate]
      simp [hlt]
    · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
        List.getElem?_replicate]
      have : i - cr.nobj < cr.nscalar := by omega
      simp [this]
  | none =>
    have hns : c.nscalar = 0 := hcert c hcInfo hcr
    simp only [hcr, hns, Nat.add_zero] at harity ⊢
    simp only [List.replicate_zero, List.append_nil, List.getD_eq_getElem?_getD,
      List.getElem?_replicate, harity]
    simp [hi]

/-- Bytes outside `[a + 8 + 8*k, a + 8 + 8*(k + ws.length))` are preserved by `storeFields`. -/
theorem storeFields_bytes_out {m : Memory} {a p : Word} :
    ∀ (k : Nat) (ws : List Word),
      a.toNat + 8 + 8 * (k + ws.length) ≤ 2 ^ 64 →
      (p.toNat < a.toNat + 8 + 8 * k ∨ a.toNat + 8 + 8 * (k + ws.length) ≤ p.toNat) →
      (storeFields m a k ws).bytes p = m.bytes p
  | _, [], _, _ => rfl
  | k, w :: ws, hfit, hout => by
    simp only [storeFields]
    rw [storeFields_bytes_out (k + 1) ws (by simp at hfit ⊢; omega)
      (by simp at hout ⊢; omega)]
    simp only [Memory.write]
    have hak : (a + UInt64.ofNat (8 + 8 * k)).toNat = a.toNat + (8 + 8 * k) :=
      addr_toNat (by simp at hfit; omega)
    exact writeLittle_bytes_out (n := 8) (by decide) (by rw [hak]; simp at hfit; omega)
      (by rw [hak]; simp at hout; omega)

/-- `allocStores` advances `BumpAt` to `e = b + (8 + 8 * ws.length)` and gives `BigHeapExt`. -/
theorem allocStores_bump_and_ext {ctx b lim lo hi : Word} {m : Memory} {ws : List Word}
    (hb : BumpAt ctx m b lim) (hfit : b.toNat + 8 + 8 * ws.length ≤ lim.toNat) :
    let e := b + UInt64.ofNat (8 + 8 * ws.length)
    let m' := allocStores m ctx b e lo hi ws
    BumpAt ctx m' e lim ∧ BigHeapExt ctx m m' ∧ b.toNat ≤ e.toNat := by
  intro e m'
  have hctx := hb.ctxLo
  have h40 := ctx40_toNat hctx
  have h32 := ctx32_toNat hctx
  have hstart := hb.start
  have hlim := hb.limitLt
  have hfit63 : b.toNat + 8 + 8 * ws.length < 2 ^ 63 := by omega
  have he : e.toNat = b.toNat + 8 + 8 * ws.length := by
    rw [show b.toNat + 8 + 8 * ws.length = b.toNat + (8 + 8 * ws.length) by omega]
    exact addr_toNat (by omega)
  have hbumpW : WordAt m' (ctx - 40) e :=
    allocStores_bump (fun i hi => hb.bumpWord.readable i hi) hctx hfit63 hstart
  have hlimW : WordAt m' (ctx - 32) lim :=
    allocStores_keep hb.limitWord hctx hfit63 (by omega) (Or.inl (by omega))
  have hb' : BumpAt ctx m' e lim := {
    ctxLo := hctx
    bumpWord := hbumpW
    limitWord := hlimW
    bumpWritable := fun j hj => by simp only [m', allocStores_writable]; exact hb.bumpWritable j hj
    start := by omega
    bumpLe := by omega
    limitLt := hlim
    bumpAligned := by have := hb.bumpAligned; omega
    free := fun k hk hkl => by
      simp only [m', allocStores_readable, allocStores_writable]
      exact hb.free k (by omega) hkl
  }
  have hext : BigHeapExt ctx m m' := by
    refine Or.inr ⟨b, e, lim, hb, hb', by omega, allocStores_readable .., allocStores_writable .., ?_⟩
    intro p hp
    simp only [m', allocStores]
    have h1 : p.toNat < b.toNat + 8 + 8 * 0 ∨ b.toNat + 8 + 8 * (0 + ws.length) ≤ p.toNat := by
      rcases hp with h | ⟨_, h⟩ | h <;> omega
    rw [storeFields_bytes_out 0 ws (by omega) h1]
    simp only [Memory.write, X86.Width.bytes]
    have hb4 : (b + 4).toNat = b.toNat + 4 := add4_toNat (by omega)
    rw [writeLittle_bytes_out (n := 4) (by decide) (by rw [hb4]; omega) (by rw [hb4]; rcases hp with h | ⟨_, h⟩ | h <;> omega)]
    rw [writeLittle_bytes_out (n := 4) (by decide) (by omega) (by rcases hp with h | ⟨_, h⟩ | h <;> omega)]
    rw [writeLittle_bytes_out (n := 8) (by decide) (by rw [h40]; omega) (by rw [h40]; rcases hp with h | ⟨_, h⟩ | h <;> omega)]
  exact ⟨hb', hext, by omega⟩

/-- Extending `BigHeapAt` with a newly allocated constructor cell via `allocStores`. -/
theorem allocStores_bigHeapAt {T : Tables} {cert : Fir.Rep.Cert} {Pw : List Word}
    {H : Own.Heap} {ctx b lim : Word} {m : Memory}
    (h : BigHeapAt T cert Pw H ctx m b lim)
    {c : Fir.CtorInfo} {vs : List Own.RVal} {ws : List Word}
    (hcert : CtorCertOk T cert) (hcInfo : Fir.CtorInfo.ofKey T.ctors c.key = some c)
    (hok : CtorOk T c) (hfl : c.fieldless = false)
    (hlayout : (allocLayout cert c).1 + (allocLayout cert c).2.1 = c.arity)
    (hlen : vs.length = c.arity) (hsmall : vs.length ≤ maxFields)
    (hwsLen : ws.length = vs.length)
    (hfields : ∀ i v w, vs[i]? = some v → ws[i]? = some w →
      RepValBig T Pw ctx b lim m ((allocLayout cert c).2.2.getD i .tobj) v w)
    (hfit : b.toNat + 8 + 8 * ws.length ≤ lim.toNat) :
    let e := b + UInt64.ofNat (8 + 8 * ws.length)
    let m' := allocStores m ctx b e
      (UInt64.ofNat (headerLow (allocLayout cert c).1 0 c.tag))
      (UInt64.ofNat immortalRc) ws
    BigHeapAt T cert (Pw ++ [b])
      { cells := H.cells.push (.live 1 .static { ctor := c, fields := vs }) }
      ctx m' e lim ∧ BigHeapExt ctx m m' ∧ b.toNat ≤ e.toNat := by
  intro e m'
  obtain ⟨hb', hext, hble⟩ := allocStores_bump_and_ext (lo := UInt64.ofNat (headerLow (allocLayout cert c).1 0 c.tag))
    (hi := UInt64.ofNat immortalRc) h.bumpAt hfit
  have hctx := h.bumpAt.ctxLo
  have hstart := h.bumpAt.start
  have hlim := h.bumpAt.limitLt
  have hfit63 : b.toNat + 8 + 8 * ws.length < 2 ^ 63 := by omega
  have he : e.toNat = b.toNat + 8 + 8 * ws.length := by
    rw [show b.toNat + 8 + 8 * ws.length = b.toNat + (8 + 8 * ws.length) by omega]
    exact addr_toNat (by omega)
  have hPpre : Pw <+: Pw ++ [b] := ⟨[b], rfl⟩
  have hnobjLe : (allocLayout cert c).1 ≤ maxFields := by omega
  have hnewCell : BigCellAt T cert (Pw ++ [b]) ctx e lim m' b { ctor := c, fields := vs } := {
    ctor := hok
    fieldless := hfl
    arity := hlen
    layout_arity := hlayout
    small := hsmall
    aligned := h.bumpAt.bumpAligned
    header := allocStores_header
      (fun k hk hk' => (h.bumpAt.free k hk (by omega)).1) hctx hfit63 hstart hnobjLe hok.tag
    fields := fun i v hi => by
      have hiLt : i < vs.length := (List.getElem?_eq_some_iff.1 hi).1
      have hiW : i < ws.length := by omega
      let w := ws[i]
      have hw : ws[i]? = some w := List.getElem?_eq_getElem hiW
      have hrv := hfields i v w hi hw
      rw [allocLayout_fieldRep hcert hcInfo hlayout (by omega)] at hrv
      refine ⟨w, allocStores_field (fun k hk hk' => (h.bumpAt.free k (by omega) (by omega)).1) hfit63 hw,
        hrv.mono h.bumpAt hb' hext hble hPpre⟩
  }
  refine ⟨⟨hb', by simp [h.len], ?_, ?_⟩, hext, hble⟩
  · intro ℓ hℓ
    simp only [Array.size_push] at hℓ
    by_cases hlt : ℓ < H.cells.size
    · obtain ⟨a, rc, bd, hP, hH, hc, hlo, hhi⟩ := h.cells ℓ hlt
      refine ⟨a, rc, bd, ?_, ?_, hc.mono h.bumpAt hb' hext hble hPpre hlo hhi, hlo, Nat.le_trans hhi hble⟩
      · rw [List.getElem?_append_left (by rw [h.len]; exact hlt)]; exact hP
      · rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]; exact hH
    · have heq : ℓ = H.cells.size := by omega
      subst heq
      refine ⟨b, 1, { ctor := c, fields := vs }, ?_, ?_, hnewCell, hstart, ?_⟩
      · rw [List.getElem?_append_right (by rw [h.len]; exact Nat.le_refl _), h.len]; simp
      · rw [Array.getElem?_push_size]
      · simp only [cellSize]; omega
  · intro ℓ ℓ' a a' rc bd hlt hP hP' hH
    by_cases hlt' : ℓ' < H.cells.size
    · have hlt1 : ℓ < H.cells.size := Nat.lt_trans hlt hlt'
      rw [List.getElem?_append_left (by rw [h.len]; exact hlt1)] at hP
      rw [List.getElem?_append_left (by rw [h.len]; exact hlt')] at hP'
      rw [Array.getElem?_push_lt hlt1, ← Array.getElem?_eq_getElem hlt1] at hH
      exact h.ordered ℓ ℓ' a a' rc bd hlt hP hP' hH
    · have hlt1 : ℓ < H.cells.size := by
        have hlen' : ℓ' < (Pw ++ [b]).length := (List.getElem?_eq_some_iff.1 hP').1
        simp [h.len] at hlen'; omega
      have heq' : ℓ' = H.cells.size := by
        have hlen' : ℓ' < (Pw ++ [b]).length := (List.getElem?_eq_some_iff.1 hP').1
        simp [h.len] at hlen'; omega
      subst heq'
      rw [List.getElem?_append_left (by rw [h.len]; exact hlt1)] at hP
      rw [List.getElem?_append_right (by rw [h.len]; exact Nat.le_refl _), h.len] at hP'
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hP'; subst hP'
      rw [Array.getElem?_push_lt hlt1, ← Array.getElem?_eq_getElem hlt1] at hH
      obtain ⟨_, _, _, hhi⟩ := h.cell hP hH
      exact hhi

/-! ## Section 2: `allocRepBig_sim` -/

theorem emitIncCallArgs_disabled {rc : RcCtx} (hrc : rc.enabled = false)
    (fc : Fir.Rep.FunCert) (liveAfter : Src.NatSet) (as : List Fir.Arg) (mutFlags : List Bool) :
    emitIncCallArgs rc fc liveAfter as mutFlags = pure () := by
  simp [emitIncCallArgs, callIncVars, hrc]

theorem allocRepBig_sim {f : FunId} {T : Tables} {cert : Fir.Rep.Cert} {fc : Fir.Rep.FunCert}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} {procs : BigNatProcs} {tWord fWord : Word}
    {lp : Lir.Program} {ctx : Word}
    (hrc : rc.enabled = false)
    (hcert : CtorCertOk T cert)
    (henv : BigNatRuntimeEnv lp ctx procs sc bc tWord fWord)
    {D : Nat → Prop} {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : VReg} {c : Fir.CtorInfo} {as : List Fir.Arg} {κ : Own.Kind}
    {liveAfter : Src.NatSet}
    (hcInfo : Fir.CtorInfo.ofKey T.ctors c.key = some c)
    (hrepX : fc.varRep x ≠ .word)
    (hrun : (allocRepBig f T cert fc x c as sc bc rc liveAfter).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh) (hx : x < sup)
    {Pw : List Word} {H H' : Own.Heap} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory}
    {rest : List Lir.Frame} {b lim : Word} {v : Own.RVal}
    (hheap : BigHeapAt T cert Pw H ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (hcompat : ∀ i a, as[i]? = some a → ArgCompatRep fc a ((allocLayout cert c).2.2.getD i .tobj))
    (hvars : ∀ a ∈ as, ∀ y, a = .var y → ¬ D y)
    (hvalWord : ∀ i a va, as[i]? = some a → Own.evalArg ρ a = some va →
      (allocLayout cert c).2.2.getD i .tobj = .word →
      (∃ n, va = .lit (.nat n) ∧ n < 2 ^ 64) ∨
      (va = .erased ∧ (a = .erased ∨ ∃ y, a = .var y ∧ fc.varRep y = .word)))
    (hvalProm : ∀ i a va, as[i]? = some a → Own.evalArg ρ a = some va →
      ((allocLayout cert c).2.2.getD i .tobj = .tobj ∨ (allocLayout cert c).2.2.getD i .tobj = .obj) →
      ∀ y, a = .var y → fc.varRep y = .word → ∃ n, va = .lit (.nat n))
    (hr : Own.evalRhs .immortal (ownTables T) ρ H (.alloc c as κ) = .ok (v, H')) :
    (∃ cSteps ρl' mem' b' Pw' w,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) cSteps
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      BigHeapExt ctx mem mem' ∧ BigHeapAt T cert Pw' H' ctx mem' b' lim ∧
      b.toNat ≤ b'.toNat ∧ Pw <+: Pw' ∧
      RepValBig T Pw' ctx b' lim mem' (fc.varRep x) v w ∧
      ρl'[x]? = some w ∧
      ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  unfold allocRepBig at hrun
  simp only [hrc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hcInfo] at hrun
  have hnat : isNatKey T c.key = false := by
    cases hn : isNatKey T c.key
    · rfl
    · simp only [hn, ↓reduceIte] at hrun
      simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, bind, StateT.bind,
        Except.bind] at hrun
  simp only [hnat, Bool.false_eq_true, ↓reduceIte] at hrun
  change ((let (nobj, nscalar, fieldReps) := allocLayout cert c
    let totalArity := nobj + nscalar
    if as.length != totalArity || totalArity != c.arity then
      throw (Error.form f s!"an allocation of {as.length} fields for {totalArity}")
    else if c.tag > maxTag then throw (Error.layout f s!"constructor tag {c.tag} above {maxTag}")
    else if totalArity == 0 then assign x (.arg (.imm (ctor0Word c.tag)))
    else if totalArity > maxFields then throw (Error.layout f s!"{totalArity} fields, above {maxFields}")
    else do
      emitIncCallArgs rc fc liveAfter as (List.replicate nobj true ++ List.replicate nscalar false)
      let las ← operandsAtRepsBig f fc as fieldReps sc bc
      if las.any (· == Lir.Arg.v x) then throw (Error.form f "an allocation reads the variable it defines")
      assign x (.load .w64 .zero (ctxAt bumpOff))
      let e ← freshReg
      assign e (.addr (Lower.mem x (cellBytes totalArity)))
      let l ← temp (.load .w64 .zero (ctxAt limitOff))
      check .heap fun ok bad => .br .ugt (.v e) l bad ok
      emit (.store .w64 (ctxAt bumpOff) (.v e))
      emit (.store .w32 (Lower.mem x 0) (.imm (UInt64.ofNat (headerLow nobj 0 c.tag))))
      emit (.store .w32 (Lower.mem x 4) (.imm (UInt64.ofNat immortalRc)))
      las.zipIdx.forM fun (a, i) => emit (.store .w64 (Lower.mem x (fieldOffset i)) a)) : M Unit).run st = .ok ((), st') at hrun
  generalize hlay : allocLayout cert c = lay at hrun
  rcases lay with ⟨nobj, nscalar, fieldReps⟩
  dsimp only at hrun
  have hAr : ¬ (as.length != nobj + nscalar || nobj + nscalar != c.arity) = true := by
    intro h; simp only [h, ↓reduceIte] at hrun
    simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun
  simp only [Bool.not_eq_true] at hAr
  simp only [hAr, Bool.false_eq_true, ↓reduceIte] at hrun
  have hlenAs : as.length = nobj + nscalar := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hAr; exact hAr.1
  have hlenTot : nobj + nscalar = c.arity := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hAr; exact hAr.2
  have htag : c.tag ≤ maxTag := by
    by_cases hgt : c.tag > maxTag
    · simp only [hgt, ↓reduceIte] at hrun
      simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun
    · omega
  have hnotTag : ¬ c.tag > maxTag := by omega
  simp only [hnotTag, ↓reduceIte] at hrun
  have hok : CtorOk T c := ⟨hcInfo, hnat, htag⟩
  obtain ⟨vs, hvs, hvlen, hcase⟩ := evalRhs_alloc hr
  by_cases hzero : nobj + nscalar = 0
  · have hfl : c.fieldless = true := by simp [Fir.CtorInfo.fieldless, ← hlenTot, hzero]
    rcases hcase with ⟨-, rfl, rfl⟩ | ⟨hfl', -⟩
    · simp only [hzero, beq_self_eq_true, ↓reduceIte] at hrun
      rw [assign_run] at hrun; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrun; subst hrun
      obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign x (.arg (.imm (ctor0Word c.tag)))] st.fresh hC ho
      have hxe : Lir.execList ρl mem ctx [.assign x (.arg (.imm (ctor0Word c.tag)))] =
          some (ρl.insert x (ctor0Word c.tag), mem) := by simp [lir_eval]
      have hst := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := post)
        hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
      simp only [List.length_reverse] at hst
      left
      refine ⟨0, ρl.insert x (ctor0Word c.tag), mem, b, Pw, ctor0Word c.tag,
        by simpa [List.length_cons] using hst, .refl ctx mem, hheap, Nat.le_refl _, List.prefix_refl Pw, ?_,
        by simp, fun z _ hzx => Lir.env_insert_ne _ _ (Ne.symm hzx)⟩
      cases hrx : fc.varRep x with
      | word => exact absurd hrx hrepX
      | tobj | obj => exact ⟨rfl, hok, hfl⟩
      | erased => trivial
    · rw [hfl] at hfl'; cases hfl'
  · have hfl : c.fieldless = false := by
      simp only [Fir.CtorInfo.fieldless, beq_eq_false_iff_ne]; omega
    rcases hcase with ⟨hfl', -⟩ | ⟨-, rfl, rfl⟩
    · rw [hfl] at hfl'; cases hfl'
    have hzb : (nobj + nscalar == 0) = false := beq_false_of_ne hzero
    simp only [hzb, Bool.false_eq_true, ↓reduceIte] at hrun
    have hmax : nobj + nscalar ≤ maxFields := by
      by_cases hgt : nobj + nscalar > maxFields
      · simp only [hgt, ↓reduceIte] at hrun
        simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun
      · omega
    have hnotMax : ¬ nobj + nscalar > maxFields := by omega
    simp only [hnotMax, ↓reduceIte, emitIncCallArgs_disabled hrc, pure_bind] at hrun
    obtain ⟨las, st1, hops, hrest⟩ := run_bind hrun
    have hnxBool : (las.any (· == .v x)) = false := by
      cases hny : las.any (· == .v x)
      · rfl
      · simp only [hny, ↓reduceIte] at hrest
        simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, bind, StateT.bind,
          Except.bind] at hrest
    have hnx : ∀ la ∈ las, la ≠ .v x := by
      intro la hla heq; subst heq
      have := List.any_eq_false.1 hnxBool (.v x) hla
      simp at this
    simp only [hnxBool, Bool.false_eq_true, ↓reduceIte] at hrest
    let ss1 : List Lir.Stmt :=
      [.assign x (.load .w64 .zero (ctxAt bumpOff)),
       .assign st1.fresh (.addr (Lower.mem x (cellBytes (nobj + nscalar)))),
       .assign (st1.fresh + 1) (.load .w64 .zero (ctxAt limitOff))]
    let ss2 : List Lir.Stmt :=
      [.store .w64 (ctxAt bumpOff) (.v st1.fresh),
       .store .w32 (Lower.mem x 0) (.imm (UInt64.ofNat (headerLow nobj 0 c.tag))),
       .store .w32 (Lower.mem x 4) (.imm (UInt64.ofNat immortalRc))]
    let brTerm : PTerm := .br .ugt (.v st1.fresh) (.v (st1.fresh + 1)) (loc st1.next) (loc (st1.next + 1))
    have hrestEq :
        st' = CheckSt st1 .heap ss1 (ss2 ++ fieldStmts x las 0) brTerm (st1.fresh + 1 + 1) := by
      have hkey : (do
          assign x (.load .w64 .zero (ctxAt bumpOff))
          let e ← freshReg
          assign e (.addr (Lower.mem x (cellBytes (nobj + nscalar))))
          let l ← temp (.load .w64 .zero (ctxAt limitOff))
          check .heap fun ok bad => .br .ugt (.v e) l bad ok
          emit (.store .w64 (ctxAt bumpOff) (.v e))
          emit (.store .w32 (Lower.mem x 0) (.imm (UInt64.ofNat (headerLow nobj 0 c.tag))))
          emit (.store .w32 (Lower.mem x 4) (.imm (UInt64.ofNat immortalRc)))
          las.zipIdx.forM fun (a, i) => emit (.store .w64 (Lower.mem x (fieldOffset i)) a)).run st1 =
          ((las.zipIdx 0).forM fun (p : Lir.Arg × Nat) => emit (.store .w64 (Lower.mem x (fieldOffset p.2)) p.1)).run
            (CheckSt st1 .heap ss1 ss2 brTerm (st1.fresh + 1 + 1)) := rfl
      rw [hkey, forM_stores_run] at hrest
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrest
      rw [← hrest]; simp [CheckSt, ss1, ss2, brTerm]
    subst hrestEq
    obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandsAtRepsBig_safe f fc as fieldReps sc bc hops hl ho
    have hGcheck : Grows st1 (CheckSt st1 .heap ss1 (ss2 ++ fieldStmts x las 0) brTerm (st1.fresh + 1 + 1)) := {
      next := by dsimp [CheckSt]; omega
      fresh := Nat.le_succ_of_le (Nat.le_succ _)
      done := fun {j} {b0} hj => by
        have hltj : j < st1.next := hl1.done hj
        simp only [CheckSt, NatMap.get?_insert]
        have h1 : j ≠ st1.cur := by intro heq; subst heq; rw [ho1] at hj; cases hj
        have h2 : j ≠ st1.next := by omega
        rw [ite_eq_right h1, ite_eq_right h2]
        exact hj
      cur := fun _ => Or.inr ⟨{ params := st1.params, body := (ss1.reverse ++ st1.acc).reverse, term := brTerm },
        by simp [CheckSt, NatMap.get?_insert], rfl, ⟨ss1, by simp⟩⟩
    }
    have hC1 : Ext C st1 := hGcheck.ext hC
    have hevalIdx : ∀ (i : Nat) a va, as[i]? = some a → vs[i]? = some va → Own.evalArg ρ a = some va := by
      clear hrun hrest hops hGcheck hC1 hcompat hvalWord hvalProm hvars
      have haux : ∀ (as' : List Fir.Arg) (vs' : List Own.RVal), Own.evalArgs ρ as' = some vs' →
          ∀ (i : Nat) a va, as'[i]? = some a → vs'[i]? = some va → Own.evalArg ρ a = some va := by
        intro as'
        induction as' with
        | nil => intro _ _ _ _ _ h; simp at h
        | cons a0 restA ih =>
          intro vs' hvs' i a va ha hv
          simp only [Own.evalArgs] at hvs'
          cases h1 : Own.evalArg ρ a0 with | none => simp [h1] at hvs' | some v0 =>
          cases h2 : Own.evalArgs ρ restA with | none => simp [h1, h2] at hvs' | some vsR =>
          simp only [h1, h2, Option.some.injEq] at hvs'; subst hvs'
          cases i with
          | zero => simp at ha hv; subst ha; subst hv; exact h1
          | succ j => simp only [List.getElem?_cons_succ] at ha hv; exact ih vsR h2 j a va ha hv
      exact haux as vs hvs
    have hcompat' : ∀ i a, as[i]? = some a → ArgCompatRep fc a (fieldReps.getD i .tobj) := by
      intro i a ha; have := hcompat i a ha; simpa [hlay] using this
    have hvalWord' : ∀ i a va, as[i]? = some a → vs[i]? = some va → fieldReps.getD i .tobj = .word →
        (∃ n, va = .lit (.nat n) ∧ n < 2 ^ 64) ∨
        (va = .erased ∧ (a = .erased ∨ ∃ y, a = .var y ∧ fc.varRep y = .word)) := by
      intro i a va ha hva hrw
      exact hvalWord i a va ha (hevalIdx i a va ha hva) (by simpa [hlay] using hrw)
    have hvalProm' : ∀ i a va, as[i]? = some a → vs[i]? = some va →
        (fieldReps.getD i .tobj = .tobj ∨ fieldReps.getD i .tobj = .obj) →
        ∀ y, a = .var y → fc.varRep y = .word → ∃ n, va = .lit (.nat n) := by
      intro i a va ha hva hro y hy hwy
      exact hvalProm i a va ha (hevalIdx i a va ha hva) (by simpa [hlay] using hro) y hy hwy
    rcases operandsAtRepsBig_full_sim henv hF hH hops hC1 hl ho hsup hheap.bumpAt hρ hvs hcompat' hvars hvalWord' hvalProm' with
      ⟨c1, ρl1, mem1, b1, ws, hst1, hext1, hb1, hble1, hlas1, hread1, hwsLen, hrel1, hfr1⟩ | hfail1
    · obtain ⟨b1', hheap1, hble1'⟩ := hheap.of_ext hext1
      have hb1eq : b1' = b1 := hheap1.bumpAt.unique_bump hb1
      rcases hb1eq.symm with rfl
      obtain ⟨⟨lb, hlb, hlbody, hlterm⟩, hfailBlk, ⟨cb, post, hcb, hcbp, hcbody⟩⟩ :=
        check_code hH hC hl1 ho1
      simp only [brTerm, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind,
        pure, Except.pure, Except.ok.injEq] at hlterm
      let e : Word := b1 + UInt64.ofNat (cellBytes (nobj + nscalar))
      let ρl2 := ((ρl1.insert x b1).insert st1.fresh e).insert (st1.fresh + 1) lim
      have hx1 : Lir.execList ρl1 mem1 ctx ss1 = some (ρl2, mem1) := by
        simp only [ss1, Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, eval_bumpOff, eval_limitOff,
          Option.bind_eq_bind, Option.bind_some, Lir.loadWord, hb1.bumpWord.read64, hb1.limitWord.read64,
          eval_mem (Lir.env_insert_self ρl1 x b1) (cellBytes (nobj + nscalar))]
        rfl
      have hst_ss1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st1.acc.reverse) (post := [])
        hF hlb (by simpa using hlbody) (by simp [ss1, Lir.Stmt.isCall]) hx1
      simp only [List.length_reverse, ss1, List.length_cons, List.length_nil] at hst_ss1
      have hpos : st1.acc.length + 3 = lb.body.size := by
        rw [← Array.length_toList, hlbody]; simp [ss1]
      have hre : (Lir.Arg.v st1.fresh).eval ρl2 = some e := by
        simp only [Lir.Arg.eval_v, ρl2]
        rw [Lir.env_insert_ne _ _ (Nat.succ_ne_self st1.fresh), Lir.env_insert_self]
      have hrl : (Lir.Arg.v (st1.fresh + 1)).eval ρl2 = some lim := by
        simp [ρl2]
      have hst_ss1' : Sem.Star (Lir.semStep lp)
          (Lir.atState mem1 ctx fn (off + st1.cur) st1.acc.length ρl1 rest) 0
          (Lir.atState mem1 ctx fn (off + st1.cur) (st1.acc.length + 3) ρl2 rest) := by
        simpa [ss1] using hst_ss1
      by_cases hgt : Lir.Cond.holds .ugt .w64 e lim = true
      · -- Heap exhausted: branches to `.fail .heap` (`FailsNoOvf`)
        have hbr := Lir.br_at (p := lp) (mem := mem1) (ctx := ctx) (rest := rest) (ρ := ρl2) (ρ' := ρl2)
          (e := ⟨off + st1.next, []⟩) (vals := []) (va := e) (vb := lim)
          hF hlb hpos hlterm.symm hre hrl (by simp [hgt]) rfl hfailBlk (by simp [Lir.bindParams])
        have hflStep := Lir.fail_at (p := lp) (mem := mem1) (ctx := ctx) (rest := rest)
          (ρ := ρl2) (r := .heap) (pos := 0) hF hfailBlk (by simp) rfl
        right
        exact ⟨_, _, .heap, (hst1.trans hst_ss1').trans (Lir.star_of_step hbr), Lir.semStep_fail.2 hflStep, by decide⟩
      · -- Cell fits below limit: execute stores and extend `BigHeapAt`
        simp only [Bool.not_eq_true] at hgt
        have hbr := Lir.br_at (p := lp) (mem := mem1) (ctx := ctx) (rest := rest) (ρ := ρl2) (ρ' := ρl2)
          (e := ⟨off + (st1.next + 1), []⟩) (vals := []) (va := e) (vb := lim)
          hF hlb hpos hlterm.symm hre hrl (by simp [hgt]) rfl hcb (by simp [hcbp, Lir.bindParams])
        simp only [Lir.holds_ugt, decide_eq_false_iff_not] at hgt
        have hcs : cellBytes (nobj + nscalar) = 8 + 8 * ws.length := by
          unfold cellBytes; omega
        have heEq : e = b1 + UInt64.ofNat (8 + 8 * ws.length) := by simp [e, hcs]
        have hlim := hb1.limitLt
        have hbl := hb1.bumpLe
        have heNat : e.toNat = b1.toNat + 8 + 8 * ws.length := by
          rw [heEq, show b1.toNat + 8 + 8 * ws.length = b1.toNat + (8 + 8 * ws.length) by omega]
          exact addr_toNat (by unfold maxFields at hmax; omega)
        have hfit : b1.toNat + 8 + 8 * ws.length ≤ lim.toNat := by
          rw [UInt64.lt_iff_toNat_lt, heNat] at hgt; omega
        have hxlt1 : x < st1.fresh := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hx hsup) hg1.fresh
        have hfx2 : ρl2[x]? = some b1 := by
          simp only [ρl2]
          rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hxlt1)),
            Lir.env_insert_ne _ _ (Nat.ne_of_gt hxlt1), Lir.env_insert_self]
        have hlas2 : Lir.evalArgs ρl2 las = some ws := by
          rw [Rt.Proof.evalArgs_agree (sup := st1.fresh) (x := x) (ρ := ρl1) (fun z hz hzx => by
            simp only [ρl2]
            rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hz)),
              Lir.env_insert_ne _ _ (Nat.ne_of_gt hz),
              Lir.env_insert_ne _ _ (Ne.symm hzx)]) hread1 hnx]
          exact hlas1
        have hnoCall : ∀ s ∈ ss2 ++ fieldStmts x las 0, s.isCall = false := by
          simp only [ss2, List.mem_append, List.mem_cons, List.not_mem_nil]
          rintro s ((rfl | rfl | rfl | h) | h)
          · rfl
          · rfl
          · rfl
          · cases h
          · exact fieldStmts_noCall x las 0 s h
        have hxs2 := exec_allocStores (x := x) (f0 := st1.fresh) (las := las) (ws := ws)
          (lo := UInt64.ofNat (headerLow nobj 0 c.tag)) (hi := UInt64.ofNat immortalRc)
          hfx2 (by simp only [ρl2]; rw [Lir.env_insert_ne _ _ (Nat.succ_ne_self st1.fresh), Lir.env_insert_self])
          hlas2 hb1.bumpWritable (fun k hk hk' => (hb1.free k hk (by omega)).2) (by omega)
        have hst_ss2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := post)
          hF hcb (by simpa using hcbody) hnoCall hxs2
        simp only [List.length_nil, Nat.zero_add] at hst_ss2
        have hfieldsRel : ∀ i v w, vs[i]? = some v → ws[i]? = some w →
            RepValBig T Pw ctx b1 lim mem1 ((allocLayout cert c).2.2.getD i .tobj) v w := by
          rw [hlay]; exact hrel1
        obtain ⟨hheap2, hext2, hble2⟩ := allocStores_bigHeapAt hheap1 hcert hcInfo hok hfl
          (by rw [hlay]; exact hlenTot) hvlen (by omega) hwsLen hfieldsRel hfit
        simp only [hlay] at hheap2 hext2
        rw [← heEq] at hheap2 hext2 hble2
        have hstar := ((hst1.trans hst_ss1').trans (Lir.star_of_step hbr)).trans hst_ss2
        have hstar' : Sem.Star (Lir.semStep lp)
            (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest)
            (c1 + 0 + (decide (off + (st1.next + 1) ≤ off + st1.cur)).toNat + 0)
            (Lir.atState (allocStores mem1 ctx b1 e (UInt64.ofNat (headerLow nobj 0 c.tag)) (UInt64.ofNat immortalRc) ws)
              ctx fn (off + (CheckSt st1 Sem.Resource.heap ss1 (ss2 ++ fieldStmts x las 0) brTerm (st1.fresh + 1 + 1)).cur)
              (CheckSt st1 Sem.Resource.heap ss1 (ss2 ++ fieldStmts x las 0) brTerm (st1.fresh + 1 + 1)).acc.length ρl2 rest) := by
          simpa [CheckSt, List.length_reverse, Nat.add_comm] using hstar
        left
        refine ⟨_, ρl2, _, e, Pw ++ [b1], b1, hstar', hext1.trans hext2, hheap2,
          Nat.le_trans hble1 hble2, ⟨[b1], rfl⟩, ?_, hfx2, ?_⟩
        · cases hrx : fc.varRep x with
          | word => exact absurd hrx hrepX
          | tobj | obj =>
            show (Pw ++ [b1])[H.cells.size]? = some b1
            rw [List.getElem?_append_right (by rw [hheap.len]; exact Nat.le_refl _), hheap.len]; simp
          | erased => trivial
        · intro z hz hzx
          have hz1 : z < st1.fresh := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hz hsup) hg1.fresh
          simp only [ρl2]
          rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hz1)),
            Lir.env_insert_ne _ _ (Nat.ne_of_gt hz1),
            Lir.env_insert_ne _ _ (Ne.symm hzx)]
          exact hfr1 z (Nat.lt_of_lt_of_le hz hsup)
    · exact Or.inr hfail1

/-! ## Section 3: `projRepBig_sim` -/

theorem projRepBig_sim {f : FunId} {T : Tables} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {fc : Fir.Rep.FunCert} {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} {tWord fWord : Word}
    {lp : Lir.Program} {ctx : Word}
    (hrc : rc.enabled = false)
    (henv : BigNatRuntimeEnv lp ctx procs sc bc tWord fWord)
    {D : Nat → Prop} {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x y : VReg} {c : Key.CtorKey} {i : Nat}
    {liveAfter liveTerm : Src.NatSet} {restI : List Cfg.Instr}
    (hrun : (projRepBig f T procs cert fc x y c i rc liveAfter liveTerm restI).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh) (hx : x < sup)
    {Pw : List Word} {H : Own.Heap} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory}
    {rest : List Lir.Frame} {b lim : Word} {v : Own.RVal}
    (hheap : BigHeapAt T cert Pw H ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (hliveY : ¬ D y)
    (hyRep : fc.varRep y = .tobj ∨ fc.varRep y = .obj)
    (hsuccRep : T.known.natSucc = some c → fc.varRep x ≠ .word)
    (hfieldRep : T.known.natSucc ≠ some c →
      (cert.fieldRep c i = .obj → fc.varRep x ≠ .tobj) ∧
      (cert.fieldRep c i = .erased → fc.varRep x = .erased) ∧
      (cert.fieldRep c i = .word → (fc.varRep x = .obj ∨ fc.varRep x = .tobj) → ∃ n, v = .lit (.nat n)) ∧
      (cert.fieldRep c i ≠ .word → fc.varRep x = .word → ∃ n, v = .lit (.nat n) ∧ n < 2 ^ 64))
    (hr : Own.evalRhs .immortal (ownTables T) ρ H (.proj y c i) = .ok (v, H)) :
    (∃ cSteps ρl' mem' b' w,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) cSteps
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
      RepValBig T Pw ctx b' lim mem' (fc.varRep x) v w ∧
      ρl'[x]? = some w ∧
      ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  simp only [Own.evalRhs, ownTables] at hr
  cases hyρ : ρ.get? y with
  | none => simp [hyρ] at hr
  | some vy =>
    simp only [hyρ] at hr
    cases hctor : vy.asCtor T.known H with
    | none => simp [hctor] at hr
    | some cfs =>
      rcases cfs with ⟨c', fs⟩
      simp only [hctor] at hr
      split at hr
      · rename_i hceq; rcases hceq.symm with rfl
        cases hfi : fs[i]? with
        | none => simp [hfi, Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind] at hr
        | some vi =>
          simp only [hfi, Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind,
            Sem.Result.ok.injEq, Prod.mk.injEq, and_true] at hr
          subst hr
          obtain ⟨wy, hρy, hvy⟩ := hρ.val hyρ hliveY
          have hyLt : y < sup := hρ.dom hyρ
          have hySt : y < st.fresh := Nat.lt_of_lt_of_le hyLt hsup
          unfold projRepBig at hrun
          simp only [hrc, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrun
          by_cases hns : T.known.natSucc = some c
          · -- `Nat.succ` projection: `vy` must be `.lit (.nat (n + 1))`
            have hnsB : (T.known.natSucc == some c) = true := by simp [hns]
            simp only [hnsB, ↓reduceIte] at hrun
            have hvyNat : ∃ n, vy = .lit (.nat (n + 1)) ∧ vi = .lit (.nat n) ∧ i = 0 := by
              cases vy with
              | lit l =>
                cases l with
                | nat k =>
                  cases k with
                  | zero =>
                    simp only [Own.RVal.asCtor, Option.map_eq_some_iff] at hctor
                    obtain ⟨_, -, h1⟩ := hctor
                    obtain ⟨-, rfl⟩ := Prod.mk.inj h1
                    simp at hfi
                  | succ n =>
                    simp only [Own.RVal.asCtor, hns, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hctor
                    obtain ⟨-, rfl⟩ := hctor
                    cases i with
                    | zero => simp at hfi; subst hfi; exact ⟨n, rfl, rfl, rfl⟩
                    | succ j => simp at hfi
                | str _ => simp [Own.RVal.asCtor] at hctor
              | ctor0 c0 =>
                simp only [Own.RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at hctor
                obtain ⟨-, rfl⟩ := hctor; simp at hfi
              | erased => simp [Own.RVal.asCtor] at hctor
              | loc ℓ =>
                simp only [Own.RVal.asCtor] at hctor
                cases hcl : H.cell? ℓ with
                | none => simp [hcl] at hctor
                | some cl =>
                  cases cl with
                  | dead => simp [hcl] at hctor
                  | live rc0 mode bd =>
                    simp only [hcl, Option.some.injEq, Prod.mk.injEq] at hctor
                    obtain ⟨hckey, -⟩ := hctor
                    have hPw : Pw[ℓ]? = some wy := by rcases hyRep with h | h <;> rw [h] at hvy <;> exact hvy
                    obtain ⟨-, hcell, -, -⟩ := hheap.cell hPw hcl
                    have hnotNat := hcell.ctor.notNat
                    simp only [isNatKey, hckey, hns, beq_self_eq_true, Bool.or_true] at hnotNat
                    cases hnotNat
            obtain ⟨n, rfl, rfl, rfl⟩ := hvyNat
            simp only [beq_self_eq_true, ↓reduceIte] at hrun
            have hretNotW := hsuccRep hns
            rcases hyRep with hyT | hyO
            · have hyOB : (fc.varRep y == .obj) = false := by rw [hyT]; rfl
              simp only [hyOB, Bool.false_eq_true, ↓reduceIte] at hrun
              rw [hyT] at hvy
              rcases natSuccPeelBig_safe_sim henv.pred hF hH hrun hC hl hsup hyLt
                  ρl mem rest hheap.bumpAt hρy hvy with
                ⟨c1, ρl1, mem1, b1, w1, hst1, hext1, hb1, hble1, hnv1, hrx1, hfr1⟩ | hfail1
              · left
                refine ⟨c1, ρl1, mem1, b1, w1, hst1, hext1, hb1, hble1, ?_, hrx1, hfr1⟩
                cases hrx : fc.varRep x with
                | word => exact absurd hrx hretNotW
                | tobj => exact hnv1
                | obj => exact Or.inl hnv1
                | erased => trivial
              · exact Or.inr hfail1
            · simp only [hyO, BEq.rfl, ↓reduceIte] at hrun
              obtain ⟨yn, st1, hfr, hrest1⟩ := run_bind hrun
              rw [freshReg_run] at hfr; simp only [Except.ok.injEq, Prod.mk.injEq] at hfr; obtain ⟨rfl, rfl⟩ := hfr
              obtain ⟨_, st2, hobj, hpeel⟩ := run_bind hrest1
              have hl1 : Labels { st with fresh := st.fresh + 1 } := ⟨hl.cur, hl.done⟩
              obtain ⟨hgObj, hl2, ho2⟩ := SafeM.objToNatVal_safe st.fresh (.v y) hobj hl1 ho
              have hC2 : Ext C st2 := (SafeM.natPredBig_safe procs x (.v st.fresh) hpeel hl2 ho2).1.ext hC
              rw [hyO] at hvy
              rcases objToNatVal_full_sim (sup := st.fresh + 1) hF hH hobj hC2 hl1 (Nat.le_refl _)
                  (Nat.lt_succ_of_lt hySt) ρl mem rest hheap.bumpAt hρy hvy with
                ⟨c1, ρl1, mem1, b1, w1, hst1, hext1, hb1, hble1, hnv1, hryn1, hfr1⟩ | hfail1
              · rcases natSuccPeelBig_safe_sim henv.pred hF hH hpeel hC hl2 (Nat.le_refl _)
                    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hgObj.fresh)
                    ρl1 mem1 rest hb1 hryn1 hnv1 with
                  ⟨c2, ρl2, mem2, b2, w2, hst2, hext2, hb2, hble2, hnv2, hrx2, hfr2⟩ | hfail2
                · left
                  refine ⟨c1 + c2, ρl2, mem2, b2, w2, hst1.trans hst2, hext1.trans hext2, hb2,
                    Nat.le_trans hble1 hble2, ?_, hrx2, ?_⟩
                  · cases hrx : fc.varRep x with
                    | word => exact absurd hrx hretNotW
                    | tobj => exact hnv2
                    | obj => exact Or.inl hnv2
                    | erased => trivial
                  · intro z hz hzx
                    have hz1 : z < st.fresh := Nat.lt_of_lt_of_le hz hsup
                    rw [hfr2 z (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hz1) hgObj.fresh) hzx,
                      hfr1 z (Nat.lt_succ_of_lt hz1) (Nat.ne_of_lt hz1)]
                · exact Or.inr (hfail2.prepend hst1)
              · exact Or.inr hfail1
          · -- Non-`natSucc`: `vy` must be a live heap cell `.loc ℓ`
            have hnsB : (T.known.natSucc == some c) = false := by
              simp only [beq_eq_false_iff_ne]; exact hns
            simp only [hnsB, Bool.false_eq_true, ↓reduceIte] at hrun
            have hnz : (T.known.natZero == some c) = false := by
              cases h0 : T.known.natZero == some c
              · rfl
              · simp only [h0, ↓reduceIte] at hrun
                simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun
            simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hrun
            have hloc : ∃ ℓ rc0 mode bd, vy = .loc ℓ ∧ H.cell? ℓ = some (.live rc0 mode bd) ∧
                bd.ctor.key = c ∧ bd.fields = fs := by
              cases vy with
              | loc ℓ =>
                simp only [Own.RVal.asCtor] at hctor
                cases hcl : H.cell? ℓ with
                | none => simp [hcl] at hctor
                | some cl =>
                  cases cl with
                  | dead => simp [hcl] at hctor
                  | live rc0 mode bd =>
                    simp only [hcl, Option.some.injEq, Prod.mk.injEq] at hctor
                    exact ⟨ℓ, rc0, mode, bd, rfl, hcl, hctor.1, hctor.2⟩
              | ctor0 c0 =>
                simp only [Own.RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at hctor
                obtain ⟨-, rfl⟩ := hctor; simp at hfi
              | lit l =>
                cases l with
                | str _ => simp [Own.RVal.asCtor] at hctor
                | nat k =>
                  cases k with
                  | zero =>
                    simp only [Own.RVal.asCtor, Option.map_eq_some_iff] at hctor
                    obtain ⟨_, -, h1⟩ := hctor; obtain ⟨-, rfl⟩ := Prod.mk.inj h1; simp at hfi
                  | succ n =>
                    simp only [Own.RVal.asCtor, Option.map_eq_some_iff] at hctor
                    obtain ⟨k0, hk0, h1⟩ := hctor; obtain ⟨rfl, -⟩ := Prod.mk.inj h1
                    exact absurd hk0 hns
              | erased => simp [Own.RVal.asCtor] at hctor
            obtain ⟨ℓ, rc0, mode, bd, rfl, hcl, hckey, rfl⟩ := hloc
            have hPw : Pw[ℓ]? = some wy := by rcases hyRep with h | h <;> rw [h] at hvy <;> exact hvy
            obtain ⟨-, hcell, -, -⟩ := hheap.cell hPw hcl
            have hinfo : Fir.CtorInfo.ofKey T.ctors c = some bd.ctor := by rw [← hckey]; exact hcell.ctor.table
            simp only [hinfo] at hrun
            have hiLt : i < bd.ctor.arity := by
              have := (List.getElem?_eq_some_iff.1 hfi).1; rw [hcell.arity] at this; exact this
            simp only [hiLt, ↓reduceIte] at hrun
            obtain ⟨wf, hwfAt, hwfRep⟩ := hcell.fields i vi hfi
            rw [hckey] at hwfRep
            have hload : Lir.Rhs.eval ρl mem ctx (.load .w64 .zero (Lower.mem y (fieldOffset i))) = some wf :=
              load_word (by rw [fieldOffset_nat]; exact eval_mem hρy (8 + 8 * i)) hwfAt
            obtain ⟨hObjNoTobj, hErased, hWordNat, hToWord⟩ := hfieldRep hns
            by_cases h1 : cert.fieldRep c i = .word ∧ fc.varRep x = .obj
            · obtain ⟨hfr, hrx⟩ := h1
              simp only [hfr, hrx, BEq.rfl, Bool.and_self, ↓reduceIte] at hrun
              obtain ⟨tmp, st1, hfrReg, hrest1⟩ := run_bind hrun
              rw [freshReg_run] at hfrReg; simp only [Except.ok.injEq, Prod.mk.injEq] at hfrReg; obtain ⟨rfl, rfl⟩ := hfrReg
              obtain ⟨_, st2, hass, hbox⟩ := run_bind hrest1
              rw [assign_run] at hass; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hass; subst hass
              have hl2 : Labels { st with fresh := st.fresh + 1, acc := .assign st.fresh (.load .w64 .zero (Lower.mem y (fieldOffset i))) :: st.acc } :=
                ⟨hl.cur, hl.done⟩
              have hC2 : Ext C { st with fresh := st.fresh + 1, acc := .assign st.fresh (.load .w64 .zero (Lower.mem y (fieldOffset i))) :: st.acc } :=
                (SafeM.box64_safe x (.v st.fresh) hbox hl2 ho).1.ext hC
              obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign st.fresh (.load .w64 .zero (Lower.mem y (fieldOffset i)))] (st.fresh + 1) hC2 ho
              have hxe : Lir.execList ρl mem ctx [.assign st.fresh (.load .w64 .zero (Lower.mem y (fieldOffset i)))] =
                  some (ρl.insert st.fresh wf, mem) := by simp [Lir.execList, Lir.Stmt.exec, hload]
              have hst1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := post)
                hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
              simp only [List.length_reverse] at hst1
              obtain ⟨n, rfl⟩ := hWordNat hfr (Or.inl hrx)
              rw [hfr] at hwfRep
              obtain ⟨hnLt, rfl⟩ := hwfRep
              rcases box64_full_sim (sup := st.fresh + 1) hF hH hbox hC hl2 ho (Nat.le_refl _)
                  (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hx hsup)) (fun z hz => by cases hz; exact Nat.lt_succ_self _)
                  (ρl.insert st.fresh (UInt64.ofNat n)) mem rest hheap.bumpAt
                  (by simp [Lir.Arg.eval] : (Lir.Arg.v st.fresh).eval (ρl.insert st.fresh (UInt64.ofNat n)) = some (UInt64.ofNat n)) with
                ⟨c2, ρl2, mem2, b2, hst2, hext2, hb2, hble2, hsbx2, hrx2, hfr2⟩ | hfail2
              · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hnLt] at hsbx2
                have hst1' : Sem.Star (Lir.semStep lp)
                    (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
                    (Lir.atState mem ctx fn (off + st.cur) (st.acc.length + 1) (ρl.insert st.fresh (UInt64.ofNat n)) rest) := by
                  simpa [List.length_cons] using hst1
                left
                refine ⟨0 + c2, ρl2, mem2, b2, b, hst1'.trans hst2,
                  hext2, hb2, hble2, ?_, hrx2, ?_⟩
                · rw [hrx]; exact Or.inr hsbx2
                · intro z hz hzx
                  have hz1 : z < st.fresh := Nat.lt_of_lt_of_le hz hsup
                  rw [hfr2 z (Nat.lt_succ_of_lt hz1) hzx, Lir.env_insert_ne _ _ (Nat.ne_of_gt hz1)]
              · exact Or.inr (hfail2.prepend (by simpa [List.length_cons] using hst1))
            · have h1B : (cert.fieldRep c i == .word && fc.varRep x == .obj) = false := by
                simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                by_cases ha : cert.fieldRep c i = .word
                · exact Or.inr (fun hb => h1 ⟨ha, hb⟩)
                · exact Or.inl ha
              simp only [h1B, Bool.false_eq_true, ↓reduceIte] at hrun
              by_cases h2 : cert.fieldRep c i = .word ∧ fc.varRep x = .tobj
              · obtain ⟨hfr, hrx⟩ := h2
                simp only [hfr, hrx, BEq.rfl, Bool.and_self, ↓reduceIte] at hrun
                obtain ⟨tmp, st1, hfrReg, hrest1⟩ := run_bind hrun
                rw [freshReg_run] at hfrReg; simp only [Except.ok.injEq, Prod.mk.injEq] at hfrReg; obtain ⟨rfl, rfl⟩ := hfrReg
                obtain ⟨_, st2, hass, hprom⟩ := run_bind hrest1
                rw [assign_run] at hass; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hass; subst hass
                have hl2 : Labels { st with fresh := st.fresh + 1, acc := .assign st.fresh (.load .w64 .zero (Lower.mem y (fieldOffset i))) :: st.acc } :=
                  ⟨hl.cur, hl.done⟩
                have hC2 : Ext C { st with fresh := st.fresh + 1, acc := .assign st.fresh (.load .w64 .zero (Lower.mem y (fieldOffset i))) :: st.acc } :=
                  (SafeM.promoteRaw64ToNatVal_safe x (.v st.fresh) hprom hl2 ho).1.ext hC
                obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign st.fresh (.load .w64 .zero (Lower.mem y (fieldOffset i)))] (st.fresh + 1) hC2 ho
                have hxe : Lir.execList ρl mem ctx [.assign st.fresh (.load .w64 .zero (Lower.mem y (fieldOffset i)))] =
                    some (ρl.insert st.fresh wf, mem) := by simp [Lir.execList, Lir.Stmt.exec, hload]
                have hst1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := post)
                  hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
                simp only [List.length_reverse] at hst1
                obtain ⟨n, rfl⟩ := hWordNat hfr (Or.inr hrx)
                rw [hfr] at hwfRep
                obtain ⟨hnLt, rfl⟩ := hwfRep
                rcases promoteRaw64ToNatVal_full_sim (sup := st.fresh + 1) hF hH hprom hC hl2 (Nat.le_refl _)
                    (fun z hz => by cases hz; exact Nat.lt_succ_self _)
                    (ρl.insert st.fresh (UInt64.ofNat n)) mem rest hheap.bumpAt
                    (by simp [Lir.Arg.eval] : (Lir.Arg.v st.fresh).eval (ρl.insert st.fresh (UInt64.ofNat n)) = some (UInt64.ofNat n)) with
                  ⟨c2, ρl2, mem2, b2, w2, hst2, hext2, hb2, hble2, hnv2, hrx2, hfr2⟩ | hfail2
                · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hnLt] at hnv2
                  have hst1' : Sem.Star (Lir.semStep lp)
                      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
                      (Lir.atState mem ctx fn (off + st.cur) (st.acc.length + 1) (ρl.insert st.fresh (UInt64.ofNat n)) rest) := by
                    simpa [List.length_cons] using hst1
                  left
                  refine ⟨0 + c2, ρl2, mem2, b2, w2, hst1'.trans hst2,
                    hext2, hb2, hble2, ?_, hrx2, ?_⟩
                  · rw [hrx]; exact hnv2
                  · intro z hz hzx
                    have hz1 : z < st.fresh := Nat.lt_of_lt_of_le hz hsup
                    rw [hfr2 z (Nat.lt_succ_of_lt hz1) hzx, Lir.env_insert_ne _ _ (Nat.ne_of_gt hz1)]
                · exact Or.inr (hfail2.prepend (by simpa [List.length_cons] using hst1))
              · have h2B : (cert.fieldRep c i == .word && fc.varRep x == .tobj) = false := by
                  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                  by_cases ha : cert.fieldRep c i = .word
                  · exact Or.inr (fun hb => h2 ⟨ha, hb⟩)
                  · exact Or.inl ha
                simp only [h2B, Bool.false_eq_true, ↓reduceIte] at hrun
                by_cases h3 : cert.fieldRep c i ≠ .word ∧ fc.varRep x = .word
                · obtain ⟨hfrNe, hrx⟩ := h3
                  have h3B : (cert.fieldRep c i != .word && fc.varRep x == .word) = true := by
                    simp [hfrNe, hrx]
                  simp only [h3B, ↓reduceIte] at hrun
                  obtain ⟨tmp, st1, hfrReg, hrest1⟩ := run_bind hrun
                  rw [freshReg_run] at hfrReg; simp only [Except.ok.injEq, Prod.mk.injEq] at hfrReg; obtain ⟨rfl, rfl⟩ := hfrReg
                  obtain ⟨_, st2, hass, hunb⟩ := run_bind hrest1
                  rw [assign_run] at hass; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hass; subst hass
                  have hl2 : Labels { st with fresh := st.fresh + 1, acc := .assign st.fresh (.load .w64 .zero (Lower.mem y (fieldOffset i))) :: st.acc } :=
                    ⟨hl.cur, hl.done⟩
                  have hC2 : Ext C { st with fresh := st.fresh + 1, acc := .assign st.fresh (.load .w64 .zero (Lower.mem y (fieldOffset i))) :: st.acc } :=
                    (SafeM.unbox64OrBigNat_safe x (.v st.fresh) hunb hl2 ho).1.ext hC
                  obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign st.fresh (.load .w64 .zero (Lower.mem y (fieldOffset i)))] (st.fresh + 1) hC2 ho
                  have hxe : Lir.execList ρl mem ctx [.assign st.fresh (.load .w64 .zero (Lower.mem y (fieldOffset i)))] =
                      some (ρl.insert st.fresh wf, mem) := by simp [Lir.execList, Lir.Stmt.exec, hload]
                  have hst1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := post)
                    hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
                  simp only [List.length_reverse] at hst1
                  obtain ⟨n, rfl, hnLt⟩ := hToWord hfrNe hrx
                  have hobjF : SafeNatVal ctx b lim mem n wf ∨ SafeBoxedAt ctx b lim mem wf n := by
                    cases hfr : cert.fieldRep c i with
                    | word => exact absurd hfr hfrNe
                    | tobj => rw [hfr] at hwfRep; exact Or.inl hwfRep
                    | obj => rw [hfr] at hwfRep; exact hwfRep
                    | erased => have := hErased hfr; rw [hrx] at this; cases this
                  obtain ⟨c2, ρl2, hst2, hrx2, hfr2⟩ :=
                    unbox64OrBigNat_full_sim (sup := st.fresh + 1) hF hH hunb hC hl2 (Nat.le_refl _)
                      (Nat.lt_succ_self _)
                      (ρl.insert st.fresh wf) mem rest
                      (by simp : (ρl.insert st.fresh wf)[st.fresh]? = some wf) hobjF
                  have hst1' : Sem.Star (Lir.semStep lp)
                      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
                      (Lir.atState mem ctx fn (off + st.cur) (st.acc.length + 1) (ρl.insert st.fresh wf) rest) := by
                    simpa [List.length_cons] using hst1
                  left
                  refine ⟨0 + c2, ρl2, mem, b, UInt64.ofNat (n % 2 ^ 64),
                    hst1'.trans hst2, .refl ctx mem, hheap.bumpAt, Nat.le_refl _,
                    by rw [hrx, Nat.mod_eq_of_lt hnLt]; exact ⟨hnLt, rfl⟩, hrx2, ?_⟩
                  intro z hz hzx
                  have hz1 : z < st.fresh := Nat.lt_of_lt_of_le hz hsup
                  rw [hfr2 z (Nat.lt_succ_of_lt hz1) hzx, Lir.env_insert_ne _ _ (Nat.ne_of_gt hz1)]
                · -- Direct load: `assign x (.load .w64 .zero (mem y (fieldOffset i)))`
                  have h3B : (cert.fieldRep c i != .word && fc.varRep x == .word) = false := by
                    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]
                    by_cases ha : cert.fieldRep c i = .word
                    · exact Or.inl ha
                    · exact Or.inr (fun hb => h3 ⟨ha, hb⟩)
                  simp only [h3B, Bool.false_eq_true, ↓reduceIte] at hrun
                  obtain ⟨_, st1, hass, hpure⟩ := run_bind hrun
                  rw [assign_run] at hass; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hass; subst hass
                  simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hpure
                  subst hpure
                  obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign x (.load .w64 .zero (Lower.mem y (fieldOffset i)))] st.fresh hC ho
                  have hxe : Lir.execList ρl mem ctx [.assign x (.load .w64 .zero (Lower.mem y (fieldOffset i)))] =
                      some (ρl.insert x wf, mem) := by simp [Lir.execList, Lir.Stmt.exec, hload]
                  have hst1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := post)
                    hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
                  simp only [List.length_reverse] at hst1
                  have hrepOut : RepValBig T Pw ctx b lim mem (fc.varRep x) vi wf := by
                    cases hfr : cert.fieldRep c i with
                    | word =>
                      cases hrx : fc.varRep x with
                      | word => rw [hfr] at hwfRep; exact hwfRep
                      | obj => exact absurd ⟨hfr, hrx⟩ h1
                      | tobj => exact absurd ⟨hfr, hrx⟩ h2
                      | erased => trivial
                    | tobj =>
                      cases hrx : fc.varRep x with
                      | word => exact absurd ⟨by rw [hfr]; decide, hrx⟩ h3
                      | tobj => rw [hfr] at hwfRep; exact hwfRep
                      | obj => rw [hfr] at hwfRep; exact hwfRep.tobj_to_obj
                      | erased => trivial
                    | obj =>
                      cases hrx : fc.varRep x with
                      | word => exact absurd ⟨by rw [hfr]; decide, hrx⟩ h3
                      | tobj => exact absurd hrx (hObjNoTobj hfr)
                      | obj => rw [hfr] at hwfRep; exact hwfRep
                      | erased => trivial
                    | erased =>
                      rw [hErased hfr]; trivial
                  left
                  refine ⟨0, ρl.insert x wf, mem, b, wf, by simpa [List.length_cons] using hst1,
                    .refl ctx mem, hheap.bumpAt, Nat.le_refl _, hrepOut, by simp,
                    fun z _ hzx => Lir.env_insert_ne _ _ (Ne.symm hzx)⟩
      · simp at hr

/-! ## Section 4: `emitLimbPairBig_sim` -/

/-- Helper: `Own.evalArg` agrees after inserting a variable `x1` when `a ≠ .var x1`. -/
theorem evalArg_insert_ne {ρ : Own.Env} {x1 : Fir.Var} {v1 : Own.RVal} {a : Fir.Arg}
    (hne : a ≠ .var x1) :
    Own.evalArg (ρ.insert x1 v1) a = Own.evalArg ρ a := by
  cases a with
  | var y =>
    have hyx : y ≠ x1 := fun h => hne (by rw [h])
    simp [Own.evalArg, NatMap.get?_insert, hyx]
  | lit _ | erased => rfl

/-- Helper: `Own.evalArgs` agrees after inserting `x1` when `as.any (· == .var x1) = false`. -/
theorem evalArgs_insert_not_mem {ρ : Own.Env} {x1 : Fir.Var} {v1 : Own.RVal} :
    ∀ {as : List Fir.Arg}, as.any (· == .var x1) = false →
      Own.evalArgs (ρ.insert x1 v1) as = Own.evalArgs ρ as
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [Own.evalArgs, evalArg_insert_ne h.1, evalArgs_insert_not_mem h.2]

private theorem matchLimbPair_shape {x1 x2 : Fir.Var} {rhs1 rhs2 : Own.Rhs}
    {kind : LimbPairKind} {r1 r2 : VReg} {as : List Fir.Arg}
    (hmatch : matchLimbPair (.bind x1 rhs1) (.bind x2 rhs2) = some (kind, r1, r2, as)) :
    ∃ o1 o2, rhs1 = .fir (.prim (.word .w64 o1) as) ∧
      rhs2 = .fir (.prim (.word .w64 o2) as) ∧
      x1 ≠ x2 ∧ as.any (· == .var x1) = false ∧
      ((kind = .mulWide ∧ ((o1 = .mulWideLo ∧ o2 = .mulWideHi ∧ r1 = x1 ∧ r2 = x2) ∨
                           (o1 = .mulWideHi ∧ o2 = .mulWideLo ∧ r1 = x2 ∧ r2 = x1))) ∨
       (kind = .divWide ∧ ((o1 = .divWideQ ∧ o2 = .divWideR ∧ r1 = x1 ∧ r2 = x2) ∨
                           (o1 = .divWideR ∧ o2 = .divWideQ ∧ r1 = x2 ∧ r2 = x1))) ∨
       (kind = .addCarry ∧ ((o1 = .addCarryLo ∧ o2 = .addCarryOut ∧ r1 = x1 ∧ r2 = x2) ∨
                            (o1 = .addCarryOut ∧ o2 = .addCarryLo ∧ r1 = x2 ∧ r2 = x1))) ∨
       (kind = .subBorrow ∧ ((o1 = .subBorrowLo ∧ o2 = .subBorrowOut ∧ r1 = x1 ∧ r2 = x2) ∨
                             (o1 = .subBorrowOut ∧ o2 = .subBorrowLo ∧ r1 = x2 ∧ r2 = x1)))) := by
  cases rhs1 with
  | alloc _ _ _ | proj _ _ _ => simp [matchLimbPair] at hmatch
  | fir e1 =>
    cases e1 with
    | arg _ | ctor _ _ | proj _ _ _ | call _ _ => simp [matchLimbPair] at hmatch
    | prim p1 as1 =>
      cases p1 with
      | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd | natBeq | natBle
      | natLand | natLor | natXor | natShl | natShr | natPred | natBlt | arr _ =>
        simp [matchLimbPair] at hmatch
      | word w1 o1 =>
        cases w1 with
        | w8 | w16 | w32 => simp [matchLimbPair] at hmatch
        | w64 =>
          cases rhs2 with
          | alloc _ _ _ | proj _ _ _ => simp [matchLimbPair] at hmatch
          | fir e2 =>
            cases e2 with
            | arg _ | ctor _ _ | proj _ _ _ | call _ _ => simp [matchLimbPair] at hmatch
            | prim p2 as2 =>
              cases p2 with
              | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd | natBeq | natBle
              | natLand | natLor | natXor | natShl | natShr | natPred | natBlt | arr _ =>
                simp [matchLimbPair] at hmatch
              | word w2 o2 =>
                cases w2 with
                | w8 | w16 | w32 => simp [matchLimbPair] at hmatch
                | w64 =>
                  simp only [matchLimbPair] at hmatch
                  split at hmatch
                  · cases hmatch
                  · rename_i hcond
                    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or] at hcond
                    have hne : x1 ≠ x2 := hcond.1.1
                    have hasEq : as1 = as2 := Classical.not_not.mp hcond.1.2
                    subst hasEq
                    have hnotInF : as1.any (· == .var x1) = false := Bool.eq_false_iff.2 hcond.2
                    cases o1 <;> try cases hmatch
                    all_goals (cases o2 <;> try cases hmatch)
                    all_goals (rcases as1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> cases hmatch)
                    all_goals exact ⟨_, _, rfl, rfl, hne, hnotInF, by simp⟩

private theorem wordSem_ne_bool {w : Width} {o : WordOp} {ns : List Nat} {b : Bool}
    (h : Lam.wordSem w o ns = some (.bool b)) : False := by
  rcases ns with _ | ⟨a, _ | ⟨b0, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩
  · simp [Lam.wordSem] at h
  · simp only [Lam.wordSem] at h
    split at h
    · cases h
    · split at h <;> cases h
  · simp only [Lam.wordSem] at h
    split at h
    · cases h
    · split at h <;> cases h
  · simp only [Lam.wordSem] at h
    split at h
    · cases h
    · split at h
      · cases h3 : o.eval3 w a b0 c with
        | none => rw [h3] at h; cases h
        | some r => rw [h3] at h; cases h
      · cases h
  · simp [Lam.wordSem] at h

private theorem wordSem_arity2_len {w : Width} {o : WordOp} {ns : List Nat} {r : Src.PrimResult}
    (ha : o.arity = 2) (h : Lam.wordSem w o ns = some r) : ∃ a b, ns = [a, b] := by
  rcases ns with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩
  · simp [Lam.wordSem] at h
  · simp [Lam.wordSem, ha] at h
  · exact ⟨a, b, rfl⟩
  · simp [Lam.wordSem, ha] at h
  · simp [Lam.wordSem] at h

private theorem wordSem_arity3_len {w : Width} {o : WordOp} {ns : List Nat} {r : Src.PrimResult}
    (ha : o.arity = 3) (h : Lam.wordSem w o ns = some r) : ∃ a b c, ns = [a, b, c] := by
  rcases ns with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩
  · simp [Lam.wordSem] at h
  · simp [Lam.wordSem, ha] at h
  · simp [Lam.wordSem, ha] at h
  · exact ⟨a, b, c, rfl⟩
  · simp [Lam.wordSem] at h

private theorem emitLimbPairBig_suffix {f : FunId} {T : Tables} {fc : Fir.Rep.FunCert}
    {lp : Lir.Program} {ctx : Word}
    {D : Nat → Prop} {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st1 st' : St} {as : List Fir.Arg} {las : List Lir.Arg}
    {x1 x2 : Fir.Var} {r1 r2 : VReg} {ns : List Nat} {n1 n2 : Nat}
    {lop : Lir.LimbOp} {wlo whi : Word}
    (hxne : x1 ≠ x2)
    (hops : (operandsRaw64Big f fc as).run st = .ok (las, st1))
    (hsuf : (do emit (.limb st1.fresh (st1.fresh + 1) lop)
                finishRaw64Big r1 (fc.varRep r1) (.v st1.fresh)
                finishRaw64Big r2 (fc.varRep r2) (.v (st1.fresh + 1))).run
              { st1 with fresh := st1.fresh + 1 + 1 } = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    (hr1Sup : r1 < sup) (hr2Sup : r2 < sup)
    {Pw : List Word} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory}
    {rest : List Lir.Frame} {b lim : Word}
    (hb : BumpAt ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (hvs : Own.evalArgs ρ as = some (ns.map (fun n => Own.RVal.lit (.nat n))))
    (hvars : ∀ a ∈ as, ∀ y, a = .var y → ¬ D y ∧ fc.varRep y ≠ .erased)
    (hlimb : ∀ ρl1, Lir.evalArgs ρl1 las = some (ns.map (fun k => UInt64.ofNat (k % 2 ^ 64))) →
      ∃ ρl2, Lir.Stmt.exec ρl1 mem ctx (.limb st1.fresh (st1.fresh + 1) lop) = some (ρl2, mem) ∧
        ρl2[st1.fresh]? = some wlo ∧ ρl2[st1.fresh + 1]? = some whi ∧
        ∀ z, z ≠ st1.fresh → z ≠ st1.fresh + 1 → ρl2[z]? = ρl1[z]?)
    (hord : (r1 = x1 ∧ r2 = x2 ∧ wlo.toNat = n1 ∧ whi.toNat = n2) ∨
            (r1 = x2 ∧ r2 = x1 ∧ wlo.toNat = n2 ∧ whi.toNat = n1)) :
    (∃ cSteps ρl' mem' b' w1 w2,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) cSteps
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
      RepValBig T Pw ctx b' lim mem' (fc.varRep x1) (.lit (.nat n1)) w1 ∧
      RepValBig T Pw ctx b' lim mem' (fc.varRep x2) (.lit (.nat n2)) w2 ∧
      ρl'[x1]? = some w1 ∧ ρl'[x2]? = some w2 ∧
      ∀ z, z < sup → z ≠ x1 → z ≠ x2 → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandsRaw64Big_safe f fc as hops hl ho
  obtain ⟨_, st4, hem, hrest4⟩ := run_bind hsuf
  rw [emit_run] at hem; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hem; subst hem
  obtain ⟨_, st5, hfin1, hfin2⟩ := run_bind hrest4
  let st4' : St := { st1 with fresh := st1.fresh + 1 + 1, acc := .limb st1.fresh (st1.fresh + 1) lop :: st1.acc }
  have hl4 : Labels st4' := ⟨hl1.cur, hl1.done⟩
  obtain ⟨hgF1, hl5, ho5⟩ := SafeM.finishRaw64Big_safe r1 (fc.varRep r1) (.v st1.fresh) hfin1 hl4 ho1
  obtain ⟨hgF2, -, -⟩ := SafeM.finishRaw64Big_safe r2 (fc.varRep r2) (.v (st1.fresh + 1)) hfin2 hl5 ho5
  have hC4 : Ext C st4' := (hgF1.trans hgF2).ext hC
  have hC5 : Ext C st5 := hgF2.ext hC
  have hG14 : Grows st1 st4' := {
    next := Nat.le_refl _
    fresh := Nat.le_succ_of_le (Nat.le_succ _)
    done := fun hj => hj
    cur := fun ho1' => Or.inl ⟨rfl, ho1', rfl, ⟨[.limb st1.fresh (st1.fresh + 1) lop], by simp [st4']⟩⟩
  }
  have hC1 : Ext C st1 := (hG14.trans (hgF1.trans hgF2)).ext hC
  obtain ⟨c1, ρl1, ws1, hst1, hlas1, -, hrel1, hfr1⟩ :=
    operandsRaw64Big_full_sim (rest := rest) hF hH hops hC1 hl ho hsup hρ hvs hvars
  have hws1Eq : ws1 = ns.map (fun k => UInt64.ofNat (k % 2 ^ 64)) := by
    clear hvs hops hst1 hlas1 hfr1 hlimb hsuf hfin1 hfin2 hC4 hC5 hC1
    induction hrel1 with
    | nil => rfl
    | cons hhd _ ih => simp [hhd, ih]
  rw [hws1Eq] at hlas1
  obtain ⟨ρl2, hlexec, ht1, ht2, hfrL⟩ := hlimb ρl1 hlas1
  obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.limb st1.fresh (st1.fresh + 1) lop] (st1.fresh + 1 + 1) hC4 ho1
  have hxe : Lir.execList ρl1 mem ctx [.limb st1.fresh (st1.fresh + 1) lop] = some (ρl2, mem) := by
    simp [Lir.execList, hlexec]
  have hstL := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st1.acc.reverse) (post := post)
    hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
  simp only [List.length_reverse] at hstL
  have hstL' : Sem.Star (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st1.cur) st1.acc.length ρl1 rest) 0
      (Lir.atState mem ctx fn (off + st4'.cur) st4'.acc.length ρl2 rest) := by
    simpa [st4', List.length_cons] using hstL
  have hst01 : Sem.Star (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) (c1 + 0)
      (Lir.atState mem ctx fn (off + st4'.cur) st4'.acc.length ρl2 rest) :=
    hst1.trans hstL'
  have hr1lt : r1 < st1.fresh := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hr1Sup hsup) hg1.fresh
  have hr2lt : r2 < st1.fresh := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hr2Sup hsup) hg1.fresh
  have hst4F : st4'.fresh = st1.fresh + 1 + 1 := rfl
  rcases finishRaw64Big_full_sim (sup := st1.fresh + 1 + 1) hF hH hfin1 hC5 hl4 ho1
      (by rw [hst4F]; exact Nat.le_refl _)
      (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hr1lt))
      (fun z hz => by cases hz; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _))
      ρl2 mem rest hb (by simp [Lir.Arg.eval, ht1] : (Lir.Arg.v st1.fresh).eval ρl2 = some wlo) with
    ⟨c2, ρl3, mem3, b3, wRes1, hst2, hext2, hb3, hble2, hrv1, hrr1, hfr2⟩ | hfail2
  · have ht2' : ρl3[st1.fresh + 1]? = some whi := by
      rw [hfr2 (st1.fresh + 1) (Nat.lt_succ_self _) (Nat.ne_of_gt (Nat.lt_succ_of_lt hr1lt)), ht2]
    have hgF1F : st1.fresh + 1 + 1 ≤ st5.fresh := by rw [← hst4F]; exact hgF1.fresh
    rcases finishRaw64Big_full_sim (sup := st5.fresh) hF hH hfin2 hC hl5 ho5 (Nat.le_refl _)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hr2lt)) hgF1F)
        (fun z hz => by cases hz; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hgF1F)
        ρl3 mem3 rest hb3 (by simp [Lir.Arg.eval, ht2'] : (Lir.Arg.v (st1.fresh + 1)).eval ρl3 = some whi) with
      ⟨c3, ρl4, mem4, b4, wRes2, hst3, hext3, hb4, hble3, hrv2, hrr2, hfr3⟩ | hfail3
    · have hrr1' : ρl4[r1]? = some wRes1 := by
        have hr1ne2 : r1 ≠ r2 := by
          rcases hord with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
          · exact hxne
          · exact hxne.symm
        rw [hfr3 r1 (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hr1lt)) hgF1F) hr1ne2, hrr1]
      have hrv1' : RepValBig T Pw ctx b4 lim mem4 (fc.varRep r1) (.lit (.nat wlo.toNat)) wRes1 :=
        hrv1.mono hb3 hb4 hext3 hble3 (List.prefix_refl Pw)
      have hstarAll : Sem.Star (Lir.semStep lp)
          (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest)
          (c1 + 0 + c2 + c3)
          (Lir.atState mem4 ctx fn (off + st'.cur) st'.acc.length ρl4 rest) :=
        (hst01.trans hst2).trans hst3
      have hframeAll : ∀ z, z < sup → z ≠ r1 → z ≠ r2 → ρl4[z]? = ρl[z]? := by
        intro z hz hzr1 hzr2
        have hz1 : z < st1.fresh := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hz hsup) hg1.fresh
        rw [hfr3 z (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hz1)) hgF1F) hzr2,
          hfr2 z (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hz1)) hzr1,
          hfrL z (Nat.ne_of_lt hz1) (Nat.ne_of_lt (Nat.lt_succ_of_lt hz1)),
          hfr1 z (Nat.lt_of_lt_of_le hz hsup)]
      rcases hord with ⟨rfl, rfl, hwlo, hwhi⟩ | ⟨rfl, rfl, hwlo, hwhi⟩
      · exact Or.inl ⟨_, ρl4, mem4, b4, wRes1, wRes2, hstarAll, hext2.trans hext3, hb4,
          Nat.le_trans hble2 hble3, by rwa [← hwlo], by rwa [← hwhi], hrr1', hrr2, hframeAll⟩
      · exact Or.inl ⟨_, ρl4, mem4, b4, wRes2, wRes1, hstarAll, hext2.trans hext3, hb4,
          Nat.le_trans hble2 hble3, by rwa [← hwhi], by rwa [← hwlo], hrr2, hrr1',
          fun z hz hzx1 hzx2 => hframeAll z hz hzx2 hzx1⟩
    · exact Or.inr (hfail3.prepend (hst01.trans hst2))
  · exact Or.inr (hfail2.prepend hst01)

private theorem throw_run_ne_ok {α : Type} {e : Error} {st st' : St} {a : α}
    (h : (throw e : M α).run st = .ok (a, st')) : False := by
  simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at h

private theorem emitLimbPairBig_mulWide {f : FunId} {T : Tables} {fc : Fir.Rep.FunCert}
    {lp : Lir.Program} {ctx : Word}
    {D : Nat → Prop} {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st1 st' : St} {as : List Fir.Arg} {la lb : Lir.Arg}
    {x1 x2 : Fir.Var} {r1 r2 : VReg} {o1 o2 : WordOp} {ns : List Nat} {n1 n2 : Nat}
    (hxne : x1 ≠ x2)
    (hops : (operandsRaw64Big f fc as).run st = .ok ([la, lb], st1))
    (hrest3 : (do
        emit (.limb st1.fresh (st1.fresh + 1) (.mulWide64 la lb))
        finishRaw64Big r1 (fc.varRep r1) (.v st1.fresh)
        finishRaw64Big r2 (fc.varRep r2) (.v (st1.fresh + 1))).run
      { st1 with fresh := st1.fresh + 1 + 1 } = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    (hr1Sup : r1 < sup) (hr2Sup : r2 < sup)
    {Pw : List Word} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory}
    {rest : List Lir.Frame} {b lim : Word}
    (hb : BumpAt ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (hvs : Own.evalArgs ρ as = some (ns.map (fun n => Own.RVal.lit (.nat n))))
    (hvars : ∀ a ∈ as, ∀ y, a = .var y → ¬ D y ∧ fc.varRep y ≠ .erased)
    (hsem1 : Lam.wordSem .w64 o1 ns = some (.nat n1))
    (hsem2 : Lam.wordSem .w64 o2 ns = some (.nat n2))
    (hmw : (o1 = .mulWideLo ∧ o2 = .mulWideHi ∧ r1 = x1 ∧ r2 = x2) ∨
           (o1 = .mulWideHi ∧ o2 = .mulWideLo ∧ r1 = x2 ∧ r2 = x1)) :
    (∃ cSteps ρl' mem' b' w1 w2,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) cSteps
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
      RepValBig T Pw ctx b' lim mem' (fc.varRep x1) (.lit (.nat n1)) w1 ∧
      RepValBig T Pw ctx b' lim mem' (fc.varRep x2) (.lit (.nat n2)) w2 ∧
      ρl'[x1]? = some w1 ∧ ρl'[x2]? = some w2 ∧
      ∀ z, z < sup → z ≠ x1 → z ≠ x2 → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  have ho1a : o1.arity = 2 := by rcases hmw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  obtain ⟨a, bN, rfl⟩ := wordSem_arity2_len ho1a hsem1
  obtain ⟨-, -, haLt, hbLt, hn1Eq⟩ := Lam.wordSem_two hsem1
  obtain ⟨-, -, -, -, hn2Eq⟩ := Lam.wordSem_two hsem2
  have haLt' : a < 2 ^ 64 := by simpa [Width.size, Width.bits] using haLt
  have hbLt' : bN < 2 ^ 64 := by simpa [Width.size, Width.bits] using hbLt
  let wa : Word := UInt64.ofNat a
  let wb : Word := UInt64.ofNat bN
  have hwaTo : wa.toNat = a := by simp [wa, UInt64.toNat_ofNat', Nat.mod_eq_of_lt haLt']
  have hwbTo : wb.toNat = bN := by simp [wb, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hbLt']
  let loW : Word := wa * wb
  let hiW : Word := UInt64.ofNat (wa.toNat * wb.toNat / 2 ^ 64)
  have hloN : loW.toNat = (WordOp.eval .w64 .mulWideLo a bN).val := rawMulWideLo_toNat hwaTo hwbTo
  have hhiN : hiW.toNat = (WordOp.eval .w64 .mulWideHi a bN).val := rawMulWideHi_toNat hwaTo hwbTo
  refine emitLimbPairBig_suffix (lop := .mulWide64 la lb) (wlo := loW) (whi := hiW)
    hF hH hxne hops hrest3 hC hl ho hsup hr1Sup hr2Sup hb hρ hvs hvars ?_ ?_
  · intro ρl1 hlas1
    simp only [List.map_cons, List.map_nil, Nat.mod_eq_of_lt haLt', Nat.mod_eq_of_lt hbLt',
      Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hlas1
    cases hla : la.eval ρl1 with | none => simp [hla] at hlas1 | some wa' =>
    cases hlb : lb.eval ρl1 with | none => simp [hla, hlb] at hlas1 | some wb' =>
    simp [hla, hlb] at hlas1; obtain ⟨rfl, rfl⟩ := hlas1
    refine ⟨(ρl1.insert st1.fresh loW).insert (st1.fresh + 1) hiW, ?_, ?_, ?_, ?_⟩
    · simp only [Lir.Stmt.exec, Lir.LimbOp.eval, hla, hlb, Option.bind_eq_bind, Option.bind_some, loW, hiW, wa, wb]
    · rw [Lir.env_insert_ne _ _ (Nat.succ_ne_self _), Lir.env_insert_self]
    · rw [Lir.env_insert_self]
    · intro z hz1 hz2; rw [Lir.env_insert_ne _ _ (Ne.symm hz2), Lir.env_insert_ne _ _ (Ne.symm hz1)]
  · rcases hmw with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, by rw [hloN, hn1Eq], by rw [hhiN, hn2Eq]⟩
    · exact Or.inr ⟨rfl, rfl, by rw [hloN, hn2Eq], by rw [hhiN, hn1Eq]⟩

private theorem eval3_divWideQ (hi lo d : Nat) : WordOp.eval3 .w64 .divWideQ hi lo d =
    (if hi < d then some (.word .w64 ((hi * Width.size .w64 + lo) / d)) else none) := rfl

private theorem eval3_divWideR (hi lo d : Nat) : WordOp.eval3 .w64 .divWideR hi lo d =
    (if hi < d then some (.word .w64 ((hi * Width.size .w64 + lo) % d)) else none) := rfl

private theorem wordResult_val_word (w : Width) (n : Nat) : (Src.WordResult.word w n).val = n := rfl

private theorem width_size_w64 : Width.size .w64 = 2 ^ 64 := by rw [Width.size, Width.bits]

private theorem divWide_eval3_spec {hiN loN dN : Nat} {res1 res2 : Src.WordResult} {o1 o2 : WordOp}
    (hdw : (o1 = .divWideQ ∧ o2 = .divWideR) ∨ (o1 = .divWideR ∧ o2 = .divWideQ))
    (h1 : WordOp.eval3 .w64 o1 hiN loN dN = some res1)
    (h2 : WordOp.eval3 .w64 o2 hiN loN dN = some res2) :
    hiN < dN ∧
    ((o1 = .divWideQ ∧ res1.val = (hiN * 2 ^ 64 + loN) / dN ∧ res2.val = (hiN * 2 ^ 64 + loN) % dN) ∨
     (o1 = .divWideR ∧ res1.val = (hiN * 2 ^ 64 + loN) % dN ∧ res2.val = (hiN * 2 ^ 64 + loN) / dN)) := by
  rcases hdw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [eval3_divWideQ] at h1; rw [eval3_divWideR] at h2
    by_cases hlt : hiN < dN
    · rw [ite_eq_left hlt] at h1 h2
      have h1v := congrArg Src.WordResult.val (Option.some.inj h1)
      have h2v := congrArg Src.WordResult.val (Option.some.inj h2)
      rw [wordResult_val_word, width_size_w64] at h1v h2v
      exact ⟨hlt, Or.inl ⟨rfl, h1v.symm, h2v.symm⟩⟩
    · rw [ite_eq_right hlt] at h1; cases h1
  · rw [eval3_divWideR] at h1; rw [eval3_divWideQ] at h2
    by_cases hlt : hiN < dN
    · rw [ite_eq_left hlt] at h1 h2
      have h1v := congrArg Src.WordResult.val (Option.some.inj h1)
      have h2v := congrArg Src.WordResult.val (Option.some.inj h2)
      rw [wordResult_val_word, width_size_w64] at h1v h2v
      exact ⟨hlt, Or.inr ⟨rfl, h1v.symm, h2v.symm⟩⟩
    · rw [ite_eq_right hlt] at h1; cases h1

private theorem divWide_exec_spec {ρl : Lir.Env} {mem : Memory} {ctx : Word} {t : VReg}
    {lhi llo ld : Lir.Arg} {hiN loN dN : Nat}
    (hhiLt : hiN < 2 ^ 64) (hloLt : loN < 2 ^ 64) (hdLt : dN < 2 ^ 64) (hhiLtD : hiN < dN)
    (h1 : lhi.eval ρl = some (UInt64.ofNat hiN))
    (h2 : llo.eval ρl = some (UInt64.ofNat loN))
    (h3 : ld.eval ρl = some (UInt64.ofNat dN)) :
    let qW : Word := UInt64.ofNat ((hiN * 2 ^ 64 + loN) / dN)
    let rW : Word := UInt64.ofNat ((hiN * 2 ^ 64 + loN) % dN)
    ∃ ρl2, Lir.Stmt.exec ρl mem ctx (.limb t (t + 1) (.divWide64 lhi llo ld)) = some (ρl2, mem) ∧
      ρl2[t]? = some qW ∧ ρl2[t + 1]? = some rW ∧
      ∀ z, z ≠ t → z ≠ t + 1 → ρl2[z]? = ρl[z]? := by
  intro qW rW
  have hwhiTo : (UInt64.ofNat hiN).toNat = hiN := by simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hhiLt]
  have hwloTo : (UInt64.ofNat loN).toNat = loN := by simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hloLt]
  have hwdTo : (UInt64.ofNat dN).toNat = dN := by simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hdLt]
  have hcondF : ((UInt64.ofNat dN).toNat == 0 || decide ((UInt64.ofNat dN).toNat ≤ (UInt64.ofNat hiN).toNat)) = false := by
    rw [hwdTo, hwhiTo]
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    omega
  refine ⟨(ρl.insert t qW).insert (t + 1) rW, ?_, ?_, ?_, ?_⟩
  · simp only [Lir.Stmt.exec, Lir.LimbOp.eval, h1, h2, h3, Option.bind_eq_bind, Option.bind_some]
    rw [hcondF]; simp only [Bool.false_eq_true, ↓reduceIte, hwhiTo, hwloTo, hwdTo]; rfl
  · rw [Lir.env_insert_ne _ _ (Nat.succ_ne_self _), Lir.env_insert_self]
  · rw [Lir.env_insert_self]
  · intro z hz1 hz2; rw [Lir.env_insert_ne _ _ (Ne.symm hz2), Lir.env_insert_ne _ _ (Ne.symm hz1)]

private theorem emitLimbPairBig_divWide {f : FunId} {T : Tables} {fc : Fir.Rep.FunCert}
    {lp : Lir.Program} {ctx : Word}
    {D : Nat → Prop} {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st1 st' : St} {as : List Fir.Arg} {lhi llo ld : Lir.Arg}
    {x1 x2 : Fir.Var} {r1 r2 : VReg} {o1 o2 : WordOp} {ns : List Nat} {n1 n2 : Nat}
    (hxne : x1 ≠ x2)
    (hops : (operandsRaw64Big f fc as).run st = .ok ([lhi, llo, ld], st1))
    (hrest3 : (do
        emit (.limb st1.fresh (st1.fresh + 1) (.divWide64 lhi llo ld))
        finishRaw64Big r1 (fc.varRep r1) (.v st1.fresh)
        finishRaw64Big r2 (fc.varRep r2) (.v (st1.fresh + 1))).run
      { st1 with fresh := st1.fresh + 1 + 1 } = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    (hr1Sup : r1 < sup) (hr2Sup : r2 < sup)
    {Pw : List Word} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory}
    {rest : List Lir.Frame} {b lim : Word}
    (hb : BumpAt ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (hvs : Own.evalArgs ρ as = some (ns.map (fun n => Own.RVal.lit (.nat n))))
    (hvars : ∀ a ∈ as, ∀ y, a = .var y → ¬ D y ∧ fc.varRep y ≠ .erased)
    (hsem1 : Lam.wordSem .w64 o1 ns = some (.nat n1))
    (hsem2 : Lam.wordSem .w64 o2 ns = some (.nat n2))
    (hdw : (o1 = .divWideQ ∧ o2 = .divWideR ∧ r1 = x1 ∧ r2 = x2) ∨
           (o1 = .divWideR ∧ o2 = .divWideQ ∧ r1 = x2 ∧ r2 = x1)) :
    (∃ cSteps ρl' mem' b' w1 w2,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) cSteps
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
      RepValBig T Pw ctx b' lim mem' (fc.varRep x1) (.lit (.nat n1)) w1 ∧
      RepValBig T Pw ctx b' lim mem' (fc.varRep x2) (.lit (.nat n2)) w2 ∧
      ρl'[x1]? = some w1 ∧ ρl'[x2]? = some w2 ∧
      ∀ z, z < sup → z ≠ x1 → z ≠ x2 → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  have ho1a : o1.arity = 3 := by rcases hdw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  obtain ⟨hiN, loN, dN, rfl⟩ := wordSem_arity3_len ho1a hsem1
  obtain ⟨-, -, hhiLt, hloLt, hdLt, res1, hres1, hn1Eq⟩ := Lam.wordSem_three hsem1
  obtain ⟨-, -, -, -, -, res2, hres2, hn2Eq⟩ := Lam.wordSem_three hsem2
  have hhiLt' : hiN < 2 ^ 64 := by simpa [Width.size, Width.bits] using hhiLt
  have hloLt' : loN < 2 ^ 64 := by simpa [Width.size, Width.bits] using hloLt
  have hdLt' : dN < 2 ^ 64 := by simpa [Width.size, Width.bits] using hdLt
  have hdwPair : (o1 = .divWideQ ∧ o2 = .divWideR) ∨ (o1 = .divWideR ∧ o2 = .divWideQ) := by
    rcases hdw with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  obtain ⟨hhiLtD, hvals⟩ := divWide_eval3_spec hdwPair hres1 hres2
  have hdivLt : (hiN * 2 ^ 64 + loN) / dN < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul
    have hmul : (hiN + 1) * 2 ^ 64 ≤ dN * 2 ^ 64 := Nat.mul_le_mul_right _ hhiLtD
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [Nat.mul_comm]
    omega
  have hremLt : (hiN * 2 ^ 64 + loN) % dN < 2 ^ 64 :=
    Nat.lt_trans (Nat.mod_lt _ (by omega)) hdLt'
  let qW : Word := UInt64.ofNat ((hiN * 2 ^ 64 + loN) / dN)
  let rW : Word := UInt64.ofNat ((hiN * 2 ^ 64 + loN) % dN)
  have hqN : qW.toNat = (hiN * 2 ^ 64 + loN) / dN := by
    simp [qW, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hdivLt]
  have hrN : rW.toNat = (hiN * 2 ^ 64 + loN) % dN := by
    simp [rW, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hremLt]
  refine emitLimbPairBig_suffix (lop := .divWide64 lhi llo ld) (wlo := qW) (whi := rW)
    hF hH hxne hops hrest3 hC hl ho hsup hr1Sup hr2Sup hb hρ hvs hvars ?_ ?_
  · intro ρl1 hlas1
    simp only [List.map_cons, List.map_nil, Nat.mod_eq_of_lt hhiLt', Nat.mod_eq_of_lt hloLt',
      Nat.mod_eq_of_lt hdLt', Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hlas1
    cases h1 : lhi.eval ρl1 with | none => simp [h1] at hlas1 | some w1' =>
    cases h2 : llo.eval ρl1 with | none => simp [h1, h2] at hlas1 | some w2' =>
    cases h3 : ld.eval ρl1 with | none => simp [h1, h2, h3] at hlas1 | some w3' =>
    simp [h1, h2, h3] at hlas1; obtain ⟨rfl, rfl, rfl⟩ := hlas1
    exact divWide_exec_spec hhiLt' hloLt' hdLt' hhiLtD h1 h2 h3
  · rcases hdw with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rcases hvals with ⟨-, hv1, hv2⟩ | ⟨hbad, -⟩
      · exact Or.inl ⟨rfl, rfl, by rw [hqN, hn1Eq, hv1], by rw [hrN, hn2Eq, hv2]⟩
      · cases hbad
    · rcases hvals with ⟨hbad, -⟩ | ⟨-, hv1, hv2⟩
      · cases hbad
      · exact Or.inr ⟨rfl, rfl, by rw [hqN, hn2Eq, hv2], by rw [hrN, hn1Eq, hv1]⟩

private theorem emitLimbPairBig_addCarry {f : FunId} {T : Tables} {fc : Fir.Rep.FunCert}
    {lp : Lir.Program} {ctx : Word}
    {D : Nat → Prop} {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st1 st' : St} {as : List Fir.Arg} {la lb lc : Lir.Arg}
    {x1 x2 : Fir.Var} {r1 r2 : VReg} {o1 o2 : WordOp} {ns : List Nat} {n1 n2 : Nat}
    (hxne : x1 ≠ x2)
    (hops : (operandsRaw64Big f fc as).run st = .ok ([la, lb, lc], st1))
    (hrest3 : (do
        emit (.limb st1.fresh (st1.fresh + 1) (.addCarry64 la lb lc))
        finishRaw64Big r1 (fc.varRep r1) (.v st1.fresh)
        finishRaw64Big r2 (fc.varRep r2) (.v (st1.fresh + 1))).run
      { st1 with fresh := st1.fresh + 1 + 1 } = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    (hr1Sup : r1 < sup) (hr2Sup : r2 < sup)
    {Pw : List Word} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory}
    {rest : List Lir.Frame} {b lim : Word}
    (hb : BumpAt ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (hvs : Own.evalArgs ρ as = some (ns.map (fun n => Own.RVal.lit (.nat n))))
    (hvars : ∀ a ∈ as, ∀ y, a = .var y → ¬ D y ∧ fc.varRep y ≠ .erased)
    (hsem1 : Lam.wordSem .w64 o1 ns = some (.nat n1))
    (hsem2 : Lam.wordSem .w64 o2 ns = some (.nat n2))
    (hac : (o1 = .addCarryLo ∧ o2 = .addCarryOut ∧ r1 = x1 ∧ r2 = x2) ∨
           (o1 = .addCarryOut ∧ o2 = .addCarryLo ∧ r1 = x2 ∧ r2 = x1)) :
    (∃ cSteps ρl' mem' b' w1 w2,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) cSteps
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
      RepValBig T Pw ctx b' lim mem' (fc.varRep x1) (.lit (.nat n1)) w1 ∧
      RepValBig T Pw ctx b' lim mem' (fc.varRep x2) (.lit (.nat n2)) w2 ∧
      ρl'[x1]? = some w1 ∧ ρl'[x2]? = some w2 ∧
      ∀ z, z < sup → z ≠ x1 → z ≠ x2 → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  have ho1a : o1.arity = 3 := by rcases hac with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  obtain ⟨aN, bN, cN, rfl⟩ := wordSem_arity3_len ho1a hsem1
  obtain ⟨-, -, haLt, hbLt, hcLt, res1, hres1, hn1Eq⟩ := Lam.wordSem_three hsem1
  obtain ⟨-, -, -, -, -, res2, hres2, hn2Eq⟩ := Lam.wordSem_three hsem2
  have haLt' : aN < 2 ^ 64 := by simpa [Width.size, Width.bits] using haLt
  have hbLt' : bN < 2 ^ 64 := by simpa [Width.size, Width.bits] using hbLt
  have hcLt' : cN < 2 ^ 64 := by simpa [Width.size, Width.bits] using hcLt
  let wa : Word := UInt64.ofNat aN
  let wb : Word := UInt64.ofNat bN
  let wc : Word := UInt64.ofNat cN
  let cin : Nat := if cN == 0 then 0 else 1
  let sv : Word := wa + wb + UInt64.ofNat cin
  let co : Word := if wa.toNat + wb.toNat + cin ≥ 2 ^ 64 then 1 else 0
  have hwaTo : wa.toNat = aN := by simp [wa, UInt64.toNat_ofNat', Nat.mod_eq_of_lt haLt']
  have hwbTo : wb.toNat = bN := by simp [wb, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hbLt']
  have hwcTo : wc.toNat = cN := by simp [wc, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hcLt']
  have hcinEq : (if wc == 0 then 0 else 1) = cin := by
    simp only [cin, beq_iff_eq]
    by_cases hc0 : cN = 0
    · subst hc0; simp [wc]
    · have : wc ≠ 0 := fun h => hc0 (by rw [← hwcTo, h]; rfl)
      simp [hc0, this]
  have hsvN : sv.toNat = (aN + bN + cin) % Width.size .w64 := by
    have h := rawAddCarryLo_toNat hwaTo hwbTo hwcTo
    dsimp only at h; rw [hcinEq] at h; exact h
  have hcoN : co.toNat = if Width.size .w64 ≤ aN + bN + cin then 1 else 0 := by
    have h := rawAddCarryOut_toNat hwaTo hwbTo hwcTo
    dsimp only at h; rw [hcinEq] at h; exact h
  refine emitLimbPairBig_suffix (lop := .addCarry64 la lb lc) (wlo := sv) (whi := co)
    hF hH hxne hops hrest3 hC hl ho hsup hr1Sup hr2Sup hb hρ hvs hvars ?_ ?_
  · intro ρl1 hlas1
    simp only [List.map_cons, List.map_nil, Nat.mod_eq_of_lt haLt', Nat.mod_eq_of_lt hbLt',
      Nat.mod_eq_of_lt hcLt', Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hlas1
    cases h1 : la.eval ρl1 with | none => simp [h1] at hlas1 | some w1' =>
    cases h2 : lb.eval ρl1 with | none => simp [h1, h2] at hlas1 | some w2' =>
    cases h3 : lc.eval ρl1 with | none => simp [h1, h2, h3] at hlas1 | some w3' =>
    simp [h1, h2, h3] at hlas1; obtain ⟨rfl, rfl, rfl⟩ := hlas1
    refine ⟨(ρl1.insert st1.fresh sv).insert (st1.fresh + 1) co, ?_, ?_, ?_, ?_⟩
    · simp only [Lir.Stmt.exec, Lir.LimbOp.eval, h1, h2, h3, Option.bind_eq_bind, Option.bind_some,
        hcinEq, sv, co, wa, wb, wc]
    · rw [Lir.env_insert_ne _ _ (Nat.succ_ne_self _), Lir.env_insert_self]
    · rw [Lir.env_insert_self]
    · intro z hz1 hz2; rw [Lir.env_insert_ne _ _ (Ne.symm hz2), Lir.env_insert_ne _ _ (Ne.symm hz1)]
  · rcases hac with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · simp only [WordOp.eval3, Option.some.injEq] at hres1 hres2
      rcases hres1 with rfl; rcases hres2 with rfl
      exact Or.inl ⟨rfl, rfl, by rw [hn1Eq]; simpa [Src.WordResult.val, cin] using hsvN,
        by rw [hn2Eq]; simpa [Src.WordResult.val, cin] using hcoN⟩
    · simp only [WordOp.eval3, Option.some.injEq] at hres1 hres2
      rcases hres1 with rfl; rcases hres2 with rfl
      exact Or.inr ⟨rfl, rfl, by rw [hn2Eq]; simpa [Src.WordResult.val, cin] using hsvN,
        by rw [hn1Eq]; simpa [Src.WordResult.val, cin] using hcoN⟩

private theorem emitLimbPairBig_subBorrow {f : FunId} {T : Tables} {fc : Fir.Rep.FunCert}
    {lp : Lir.Program} {ctx : Word}
    {D : Nat → Prop} {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st1 st' : St} {as : List Fir.Arg} {la lb lc : Lir.Arg}
    {x1 x2 : Fir.Var} {r1 r2 : VReg} {o1 o2 : WordOp} {ns : List Nat} {n1 n2 : Nat}
    (hxne : x1 ≠ x2)
    (hops : (operandsRaw64Big f fc as).run st = .ok ([la, lb, lc], st1))
    (hrest3 : (do
        emit (.limb st1.fresh (st1.fresh + 1) (.subBorrow64 la lb lc))
        finishRaw64Big r1 (fc.varRep r1) (.v st1.fresh)
        finishRaw64Big r2 (fc.varRep r2) (.v (st1.fresh + 1))).run
      { st1 with fresh := st1.fresh + 1 + 1 } = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    (hr1Sup : r1 < sup) (hr2Sup : r2 < sup)
    {Pw : List Word} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory}
    {rest : List Lir.Frame} {b lim : Word}
    (hb : BumpAt ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (hvs : Own.evalArgs ρ as = some (ns.map (fun n => Own.RVal.lit (.nat n))))
    (hvars : ∀ a ∈ as, ∀ y, a = .var y → ¬ D y ∧ fc.varRep y ≠ .erased)
    (hsem1 : Lam.wordSem .w64 o1 ns = some (.nat n1))
    (hsem2 : Lam.wordSem .w64 o2 ns = some (.nat n2))
    (hsb : (o1 = .subBorrowLo ∧ o2 = .subBorrowOut ∧ r1 = x1 ∧ r2 = x2) ∨
           (o1 = .subBorrowOut ∧ o2 = .subBorrowLo ∧ r1 = x2 ∧ r2 = x1)) :
    (∃ cSteps ρl' mem' b' w1 w2,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) cSteps
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
      RepValBig T Pw ctx b' lim mem' (fc.varRep x1) (.lit (.nat n1)) w1 ∧
      RepValBig T Pw ctx b' lim mem' (fc.varRep x2) (.lit (.nat n2)) w2 ∧
      ρl'[x1]? = some w1 ∧ ρl'[x2]? = some w2 ∧
      ∀ z, z < sup → z ≠ x1 → z ≠ x2 → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  have ho1a : o1.arity = 3 := by rcases hsb with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  obtain ⟨aN, bN, cN, rfl⟩ := wordSem_arity3_len ho1a hsem1
  obtain ⟨-, -, haLt, hbLt, hcLt, res1, hres1, hn1Eq⟩ := Lam.wordSem_three hsem1
  obtain ⟨-, -, -, -, -, res2, hres2, hn2Eq⟩ := Lam.wordSem_three hsem2
  have haLt' : aN < 2 ^ 64 := by simpa [Width.size, Width.bits] using haLt
  have hbLt' : bN < 2 ^ 64 := by simpa [Width.size, Width.bits] using hbLt
  have hcLt' : cN < 2 ^ 64 := by simpa [Width.size, Width.bits] using hcLt
  let wa : Word := UInt64.ofNat aN
  let wb : Word := UInt64.ofNat bN
  let wc : Word := UInt64.ofNat cN
  let bin : Nat := if cN == 0 then 0 else 1
  let dv : Word := wa - wb - UInt64.ofNat bin
  let bo : Word := if wa.toNat < wb.toNat + bin then 1 else 0
  have hwaTo : wa.toNat = aN := by simp [wa, UInt64.toNat_ofNat', Nat.mod_eq_of_lt haLt']
  have hwbTo : wb.toNat = bN := by simp [wb, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hbLt']
  have hwcTo : wc.toNat = cN := by simp [wc, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hcLt']
  have hbinEq : (if wc == 0 then 0 else 1) = bin := by
    simp only [bin, beq_iff_eq]
    by_cases hc0 : cN = 0
    · subst hc0; simp [wc]
    · have : wc ≠ 0 := fun h => hc0 (by rw [← hwcTo, h]; rfl)
      simp [hc0, this]
  have hdvN : dv.toNat =
      if aN < bN + bin then Width.size .w64 + aN - (bN + bin) else aN - (bN + bin) := by
    have h := rawSubBorrowLo_toNat hwaTo hwbTo hwcTo
    dsimp only at h; rw [hbinEq] at h; exact h
  have hboN : bo.toNat = if aN < bN + bin then 1 else 0 := by
    have h := rawSubBorrowOut_toNat hwaTo hwbTo hwcTo
    dsimp only at h; rw [hbinEq] at h; exact h
  refine emitLimbPairBig_suffix (lop := .subBorrow64 la lb lc) (wlo := dv) (whi := bo)
    hF hH hxne hops hrest3 hC hl ho hsup hr1Sup hr2Sup hb hρ hvs hvars ?_ ?_
  · intro ρl1 hlas1
    simp only [List.map_cons, List.map_nil, Nat.mod_eq_of_lt haLt', Nat.mod_eq_of_lt hbLt',
      Nat.mod_eq_of_lt hcLt', Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hlas1
    cases h1 : la.eval ρl1 with | none => simp [h1] at hlas1 | some w1' =>
    cases h2 : lb.eval ρl1 with | none => simp [h1, h2] at hlas1 | some w2' =>
    cases h3 : lc.eval ρl1 with | none => simp [h1, h2, h3] at hlas1 | some w3' =>
    simp [h1, h2, h3] at hlas1; obtain ⟨rfl, rfl, rfl⟩ := hlas1
    refine ⟨(ρl1.insert st1.fresh dv).insert (st1.fresh + 1) bo, ?_, ?_, ?_, ?_⟩
    · simp only [Lir.Stmt.exec, Lir.LimbOp.eval, h1, h2, h3, Option.bind_eq_bind, Option.bind_some,
        hbinEq, dv, bo, wa, wb, wc]
    · rw [Lir.env_insert_ne _ _ (Nat.succ_ne_self _), Lir.env_insert_self]
    · rw [Lir.env_insert_self]
    · intro z hz1 hz2; rw [Lir.env_insert_ne _ _ (Ne.symm hz2), Lir.env_insert_ne _ _ (Ne.symm hz1)]
  · rcases hsb with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · simp only [WordOp.eval3, Option.some.injEq] at hres1 hres2
      rcases hres1 with rfl; rcases hres2 with rfl
      exact Or.inl ⟨rfl, rfl, by rw [hn1Eq]; simpa [Src.WordResult.val, bin] using hdvN,
        by rw [hn2Eq]; simpa [Src.WordResult.val, bin] using hboN⟩
    · simp only [WordOp.eval3, Option.some.injEq] at hres1 hres2
      rcases hres1 with rfl; rcases hres2 with rfl
      exact Or.inr ⟨rfl, rfl, by rw [hn2Eq]; simpa [Src.WordResult.val, bin] using hdvN,
        by rw [hn1Eq]; simpa [Src.WordResult.val, bin] using hboN⟩

theorem emitLimbPairBig_sim {f : FunId} {T : Tables} {fc : Fir.Rep.FunCert}
    {lp : Lir.Program} {ctx : Word}
    {D : Nat → Prop} {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {i1 i2 : Cfg.Instr} {kind : LimbPairKind} {r1 r2 : VReg} {as : List Fir.Arg}
    (hmatch : matchLimbPair i1 i2 = some (kind, r1, r2, as))
    (hrun : (emitLimbPairBig f fc kind r1 r2 as).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    (hr1Sup : r1 < sup) (hr2Sup : r2 < sup)
    {Pw : List Word} {H : Own.Heap} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory}
    {rest : List Lir.Frame} {b lim : Word}
    {x1 x2 : Fir.Var} {rhs1 rhs2 : Own.Rhs} {v1 v2 : Own.RVal}
    (hi1 : i1 = .bind x1 rhs1) (hi2 : i2 = .bind x2 rhs2)
    (hb : BumpAt ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (hvars : ∀ a ∈ as, ∀ y, a = .var y → ¬ D y ∧ fc.varRep y ≠ .erased)
    (hev1 : Own.evalRhs .immortal (ownTables T) ρ H rhs1 = .ok (v1, H))
    (hev2 : Own.evalRhs .immortal (ownTables T) (ρ.insert x1 v1) H rhs2 = .ok (v2, H)) :
    (∃ cSteps ρl' mem' b' w1 w2,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) cSteps
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
      RepValBig T Pw ctx b' lim mem' (fc.varRep x1) v1 w1 ∧
      RepValBig T Pw ctx b' lim mem' (fc.varRep x2) v2 w2 ∧
      ρl'[x1]? = some w1 ∧ ρl'[x2]? = some w2 ∧
      ∀ z, z < sup → z ≠ x1 → z ≠ x2 → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  subst hi1; subst hi2
  obtain ⟨o1, o2, rfl, rfl, hxne, hnotIn, hpair⟩ := matchLimbPair_shape hmatch
  simp only [Own.evalRhs, Own.primResult, evalArgs_insert_not_mem hnotIn] at hev1 hev2
  cases hvs : Own.evalArgs ρ as with
  | none => simp [hvs] at hev1
  | some vs =>
    simp only [hvs] at hev1 hev2
    cases hna : Own.natArgs vs with
    | none => simp [hna, Sem.Result.map, Sem.Result.bind] at hev1
    | some ns =>
      simp only [hna] at hev1 hev2
      have hvsMap : vs = ns.map (fun n => Own.RVal.lit (.nat n)) := natArgs_eq_map hna
      rw [hvsMap] at hvs
      cases hsem1 : (Lam.Prim.word .w64 o1).sem ns with
      | none => simp [hsem1, Sem.Result.map, Sem.Result.bind] at hev1
      | some pr1 =>
        cases hsem2 : (Lam.Prim.word .w64 o2).sem ns with
        | none => simp [hsem2, Sem.Result.map, Sem.Result.bind] at hev2
        | some pr2 =>
          cases pr1 with
          | bool _ => exact False.elim (wordSem_ne_bool (by simpa [Lam.Prim.sem] using hsem1))
          | nat n1 =>
            cases pr2 with
            | bool _ => exact False.elim (wordSem_ne_bool (by simpa [Lam.Prim.sem] using hsem2))
            | nat n2 =>
              simp only [hsem1, hsem2, Sem.Result.map, Sem.Result.bind, Sem.Result.ok.injEq, Prod.mk.injEq, and_true] at hev1 hev2
              subst hev1; subst hev2
              unfold emitLimbPairBig at hrun
              obtain ⟨las, st1, hops, hrest1⟩ := run_bind hrun
              obtain ⟨t1, st2, hfr1R, hrest2⟩ := run_bind hrest1
              obtain ⟨t2, st3, hfr2R, hrest3⟩ := run_bind hrest2
              rw [freshReg_run] at hfr1R; simp only [Except.ok.injEq, Prod.mk.injEq] at hfr1R; obtain ⟨rfl, rfl⟩ := hfr1R
              rw [freshReg_run] at hfr2R; simp only [Except.ok.injEq, Prod.mk.injEq] at hfr2R; obtain ⟨rfl, rfl⟩ := hfr2R
              clear hrest1 hrest2
              simp only [Lam.Prim.sem] at hsem1 hsem2
              rcases hpair with ⟨rfl, hmw⟩ | ⟨rfl, hdw⟩ | ⟨rfl, hac⟩ | ⟨rfl, hsb⟩
              · rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩
                · exact False.elim (throw_run_ne_ok hrest3)
                · exact False.elim (throw_run_ne_ok hrest3)
                · exact emitLimbPairBig_mulWide hF hH hxne hops hrest3 hC hl ho hsup hr1Sup hr2Sup hb hρ hvs hvars hsem1 hsem2 hmw
                · exact False.elim (throw_run_ne_ok hrest3)
              · rcases las with _ | ⟨lhi, _ | ⟨llo, _ | ⟨ld, _ | ⟨_, _⟩⟩⟩⟩
                · exact False.elim (throw_run_ne_ok hrest3)
                · exact False.elim (throw_run_ne_ok hrest3)
                · exact False.elim (throw_run_ne_ok hrest3)
                · exact emitLimbPairBig_divWide hF hH hxne hops hrest3 hC hl ho hsup hr1Sup hr2Sup hb hρ hvs hvars hsem1 hsem2 hdw
                · exact False.elim (throw_run_ne_ok hrest3)
              · rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨lc, _ | ⟨_, _⟩⟩⟩⟩
                · exact False.elim (throw_run_ne_ok hrest3)
                · exact False.elim (throw_run_ne_ok hrest3)
                · exact False.elim (throw_run_ne_ok hrest3)
                · exact emitLimbPairBig_addCarry hF hH hxne hops hrest3 hC hl ho hsup hr1Sup hr2Sup hb hρ hvs hvars hsem1 hsem2 hac
                · exact False.elim (throw_run_ne_ok hrest3)
              · rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨lc, _ | ⟨_, _⟩⟩⟩⟩
                · exact False.elim (throw_run_ne_ok hrest3)
                · exact False.elim (throw_run_ne_ok hrest3)
                · exact False.elim (throw_run_ne_ok hrest3)
                · exact emitLimbPairBig_subBorrow hF hH hxne hops hrest3 hC hl ho hsup hr1Sup hr2Sup hb hρ hvs hvars hsem1 hsem2 hsb
                · exact False.elim (throw_run_ne_ok hrest3)

/-! ## Section 5: Unified Non-Call `instrRepBig_sim` -/

/-- Representation side-condition for a single non-call instruction `ins` evaluated at `(ρ, H)`
producing `(v, H')`. -/
def InstrRepOk (T : Tables) (cert : Fir.Rep.Cert) (fc : Fir.Rep.FunCert)
    (D : Nat → Prop) (ρ : Own.Env) (v : Own.RVal) : Cfg.Instr → Prop
  | .bind x (.fir (.arg a)) =>
    ArgCompatRep fc a (fc.varRep x) ∧
    (∀ y, a = .var y → ¬ D y) ∧
    (fc.varRep x = .word → (∃ n, v = .lit (.nat n) ∧ n < 2 ^ 64) ∨
      (v = .erased ∧ (a = .erased ∨ ∃ y, a = .var y ∧ fc.varRep y = .word))) ∧
    ((fc.varRep x = .tobj ∨ fc.varRep x = .obj) →
      ∀ y, a = .var y → fc.varRep y = .word → ∃ n, v = .lit (.nat n))
  | .bind x (.fir (.prim op as)) =>
    (∀ a ∈ as, ∀ y, a = .var y → ¬ D y ∧ fc.varRep y ≠ .erased) ∧
    ((∀ w wo, op ≠ .word w wo) → fc.varRep x = .tobj ∨ fc.varRep x = .obj ∨ fc.varRep x = .erased)
  | .bind x (.alloc c as _) =>
    Fir.CtorInfo.ofKey T.ctors c.key = some c ∧
    fc.varRep x ≠ .word ∧
    (∀ i a, as[i]? = some a → ArgCompatRep fc a ((allocLayout cert c).2.2.getD i .tobj)) ∧
    (∀ a ∈ as, ∀ y, a = .var y → ¬ D y) ∧
    (∀ i a va, as[i]? = some a → Own.evalArg ρ a = some va →
      (allocLayout cert c).2.2.getD i .tobj = .word →
      (∃ n, va = .lit (.nat n) ∧ n < 2 ^ 64) ∨
      (va = .erased ∧ (a = .erased ∨ ∃ y, a = .var y ∧ fc.varRep y = .word))) ∧
    (∀ i a va, as[i]? = some a → Own.evalArg ρ a = some va →
      ((allocLayout cert c).2.2.getD i .tobj = .tobj ∨ (allocLayout cert c).2.2.getD i .tobj = .obj) →
      ∀ y, a = .var y → fc.varRep y = .word → ∃ n, va = .lit (.nat n))
  | .bind x (.proj y c i) =>
    ¬ D y ∧ (fc.varRep y = .tobj ∨ fc.varRep y = .obj) ∧
    (T.known.natSucc = some c → fc.varRep x ≠ .word) ∧
    (T.known.natSucc ≠ some c →
      (cert.fieldRep c i = .obj → fc.varRep x ≠ .tobj) ∧
      (cert.fieldRep c i = .erased → fc.varRep x = .erased) ∧
      (cert.fieldRep c i = .word → (fc.varRep x = .obj ∨ fc.varRep x = .tobj) → ∃ n, v = .lit (.nat n)) ∧
      (cert.fieldRep c i ≠ .word → fc.varRep x = .word → ∃ n, v = .lit (.nat n) ∧ n < 2 ^ 64))
  | _ => True

/-- Unified simulation for every non-call instruction (`.arg`, `.prim`, `.alloc`, `.proj`)
lowered by `instrRepBig` under `rc.enabled = false` with zero `.fail .natOverflow`. -/
theorem instrRepBig_sim {f : FunId} {T : Tables} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {fc : Fir.Rep.FunCert} {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} {tWord fWord : Word}
    {lp : Lir.Program} {ctx : Word}
    (hnoOvf : LirProgramNoOvf lp)
    (hrc : rc.enabled = false)
    (hcert : CtorCertOk T cert)
    (hT : BoolsOk T)
    (hbool : T.bools = some (tWord, fWord))
    (hnoRodata : bc.rodataAddrs = [])
    (henv : BigNatRuntimeEnv lp ctx procs sc bc tWord fWord)
    {D : Nat → Prop} {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : VReg} {rhs : Own.Rhs}
    {liveAfter liveTerm : Src.NatSet} {restI : List Cfg.Instr}
    (hnonCall : ∀ g as, rhs ≠ .fir (.call g as))
    (hrun : (instrRepBig f T procs cert fc (.bind x rhs) sc bc rc liveAfter liveTerm restI).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh) (hx : x < sup)
    {Pw : List Word} {H H' : Own.Heap} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory}
    {rest : List Lir.Frame} {b lim : Word} {v : Own.RVal}
    (hheap : BigHeapAt T cert Pw H ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (hok : InstrRepOk T cert fc D ρ v (.bind x rhs))
    (hr : Own.evalRhs .immortal (ownTables T) ρ H rhs = .ok (v, H')) :
    (∃ cSteps ρl' mem' b' Pw' w,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) cSteps
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      BigHeapExt ctx mem mem' ∧ BigHeapAt T cert Pw' H' ctx mem' b' lim ∧
      b.toNat ≤ b'.toNat ∧ Pw <+: Pw' ∧
      RepValBig T Pw' ctx b' lim mem' (fc.varRep x) v w ∧
      ρl'[x]? = some w ∧
      ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  cases rhs with
  | fir r =>
    cases r with
    | arg a =>
      obtain ⟨hcompatA, hvarA, hwordA, hpromA⟩ := hok
      simp only [Own.evalRhs] at hr
      cases ha : Own.evalArg ρ a with
      | none => simp [ha] at hr
      | some va =>
        simp only [ha, Sem.Result.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have hrun' : (do let la ← operandAtRepBig f fc a (fc.varRep x) sc bc; assign x (.arg la)).run st = .ok ((), st') := by
          unfold instrRepBig at hrun
          cases a <;> simpa [hrc] using hrun
        obtain ⟨la, st1, hop, hass⟩ := run_bind hrun'
        rw [assign_run] at hass; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hass; subst hass
        obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandAtRepBig_safe f fc a (fc.varRep x) sc bc hop hl ho
        have hC1 : Ext C st1 := (SafeM.assign_safe x (.arg la) (assign_run _ _ _) hl1 ho1).1.ext hC
        rcases operandAtRepBig_full_sim henv hF hH hop hC1 hl ho hsup hheap.bumpAt hρ ha hcompatA hvarA hwordA hpromA with
          ⟨c1, ρl1, mem1, b1, w1, hst1, hext1, hb1, hble1, hla1, -, hrv1, hfr1⟩ | hfail1
        · obtain ⟨b1', hheap1, _⟩ := hheap.of_ext hext1
          have hb1eq : b1' = b1 := hheap1.bumpAt.unique_bump hb1; rcases hb1eq.symm with rfl
          obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign x (.arg la)] st1.fresh hC ho1
          have hxe : Lir.execList ρl1 mem1 ctx [.assign x (.arg la)] = some (ρl1.insert x w1, mem1) := by
            simp [lir_eval, hla1]
          have hst2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st1.acc.reverse) (post := post)
            hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
          simp only [List.length_reverse] at hst2
          left
          refine ⟨c1 + 0, ρl1.insert x w1, mem1, b1, Pw, w1,
            hst1.trans (by simpa [List.length_cons] using hst2), hext1, hheap1, hble1, List.prefix_refl Pw,
            hrv1, by simp, fun z hz hzx => by
              rw [Lir.env_insert_ne _ _ (Ne.symm hzx)]; exact hfr1 z (Nat.lt_of_lt_of_le hz hsup)⟩
        · exact Or.inr hfail1
    | prim op as =>
      obtain ⟨hvars, hretRep⟩ := hok
      obtain ⟨rfl, hres⟩ := primitiveRepBig_sim hnoOvf hT hbool hnoRodata henv hF hH hrun hC hl ho hsup hx
          hheap.bumpAt hρ hr hvars hretRep
      rcases hres with
        ⟨c1, ρl1, mem1, b1, w1, hst1, hext1, hb1, hble1, hrv1, hrx1, hfr1⟩ | hfail1
      · obtain ⟨b1', hheap1, _⟩ := hheap.of_ext hext1
        have hb1eq : b1' = b1 := hheap1.bumpAt.unique_bump hb1; rcases hb1eq.symm with rfl
        exact Or.inl ⟨c1, ρl1, mem1, b1, Pw, w1, hst1, hext1, hheap1, hble1, List.prefix_refl Pw, hrv1, hrx1, hfr1⟩
      · exact Or.inr hfail1
    | call g as => exact absurd rfl (hnonCall g as)
    | ctor _ _ | proj _ _ _ => simp [Own.evalRhs] at hr
  | alloc c as κ =>
    obtain ⟨hcInfo, hrepX, hcompat, hvars, hvalWord, hvalProm⟩ := hok
    exact allocRepBig_sim hrc hcert henv hF hH hcInfo hrepX hrun hC hl ho hsup hx hheap hρ hcompat hvars hvalWord hvalProm hr
  | proj y c i =>
    obtain ⟨hliveY, hyRep, hsuccRep, hfieldRep⟩ := hok
    have hH' : H' = H := by
      simp only [Own.evalRhs] at hr
      cases hy : ρ.get? y with | none => simp [hy] at hr | some vy =>
      simp only [hy] at hr
      cases hc : vy.asCtor (ownTables T).known H with | none => simp [hc] at hr | some cfs =>
      simp only [hc] at hr
      split at hr
      · cases hf : cfs.2[i]? <;> simp [hf, Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind] at hr
        exact hr.2.symm
      · simp at hr
    subst hH'
    rcases projRepBig_sim hrc henv hF hH hrun hC hl ho hsup hx hheap hρ hliveY hyRep hsuccRep hfieldRep hr with
      ⟨c1, ρl1, mem1, b1, w1, hst1, hext1, hb1, hble1, hrv1, hrx1, hfr1⟩ | hfail1
    · obtain ⟨b1', hheap1, _⟩ := hheap.of_ext hext1
      have hb1eq : b1' = b1 := hheap1.bumpAt.unique_bump hb1; rcases hb1eq.symm with rfl
      exact Or.inl ⟨c1, ρl1, mem1, b1, Pw, w1, hst1, hext1, hheap1, hble1, List.prefix_refl Pw, hrv1, hrx1, hfr1⟩
    · exact Or.inr hfail1

end IxCC.Rt.BigNat
