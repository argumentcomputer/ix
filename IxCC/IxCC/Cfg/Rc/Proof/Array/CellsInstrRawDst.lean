import IxCC.Cfg.Rc.Proof.Array.CellsInstrCompare
import IxCC.Cfg.Rc.Proof.Array.CellsRawDst
import IxCC.Cfg.Rc.Proof.Array.RawLower
import IxCC.Cfg.Rc.Proof.Array.CellsLowerMono

/-! # A `Nat` primitive into a raw register, through cells (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`x := op as` for a `Nat` primitive that is no comparison, with `x` kept raw at width `w` and the
primitive not lowered on raw words (`CellTables.rawNat64` false): the operands are coerced to
tagged words, the primitive runs into a fresh register `t`, and `x := untagW w t failHere`.

The model's natural is below `w.size` and below `2^63` (`hfit`), so the model binds the literal
itself and leaves the heap alone, and the untagging tail (`rawDst_tail_star`) reaches its join with
the raw word of the natural in `x`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-- The value `placeNat` places holds the natural on the heap it leaves. -/
theorem placeNat_natIn (H : Own.Heap true) (n : Nat) :
    (Own.Plain.placeNat H n).1.natIn (Own.Plain.placeNat H n).2 = some n := by
  unfold Own.Plain.placeNat
  split
  · rfl
  · rename_i h
    simp [Own.Heap.alloc, Own.RVal.natIn, Own.Heap.cell?, Own.natCell?, Own.natBody,
      Nat.le_of_not_lt h]

theorem mono_rawDstTail (w : Src.Width) (x t : VReg) : Mono (rawDstTail w x t) := by
  unfold rawDstTail assign
  exact Mono.bind' (mono_untagW w t) fun _ => Mono.emit' _

/-- Binding a raw `x` keeps `CellsEnvRel`, given `x`'s raw word and the other registers below
the bound. -/
theorem CellsEnvRel.insertRawDst {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {fd : Cfg.Fun} {addresses addresses' : AddressMap} {S S' : StaticSet} {bound : Nat}
    {fr : Cfg.Frame} {ρl ρl' : Lir.Env} (h : CellsEnvRel R W fd addresses S bound fr ρl)
    {x : Nat} {v : Own.RVal} {w : Src.Width} (hx : x < bound) (hxw : R.varWidth fr.fn x = some w)
    {word : Word} (hxv : ρl'[x]? = some word) (hrv : RawValW w v word)
    (hkeep : ∀ y, y < bound → y ≠ x → ρl'[y]? = ρl[y]?)
    (haddr : ∀ y l, fr.env.get? y = some (.loc l) → addresses' l = addresses l)
    (hS : ∀ a n, S a n → S' a n)
    (himm : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth fr.fn) fd) (fr.env.insert x v))
    (hwl : W.mem fr.fn x = true → NatCells.WordLits.IsWord v) (rest : List Cfg.Instr) :
    CellsEnvRel R W fd addresses' S' bound { fr with rest, env := fr.env.insert x v } ρl' where
  words := {
    dom := fun {y u} hy => by
      rw [Src.NatMap.get?_insert] at hy
      split at hy
      · rename_i e
        subst e
        exact hx
      · exact h.words.dom hy
    word := fun {y u} hy hD => by
      rw [Src.NatMap.get?_insert] at hy
      split at hy
      · rename_i e
        subst e
        exact absurd (omitW_of_raw hxw) hD
      · rename_i ne
        obtain ⟨w', hw, hρ⟩ := h.words.word hy hD
        exact ⟨w', hw.transfer hS (fun l hl => haddr y l (hl ▸ hy)),
          (hkeep y (h.words.dom hy) ne).trans hρ⟩ }
  raws := h.raws.insert_raw_of h.words.dom hxw hrv hxv hkeep
  imm := himm
  wl := NatCells.WordLits.frameWL_insert h.wl hwl rest

/-- `instrRaw` of a `Nat` primitive that is no comparison into a raw `x`, not lowered on raw
words. -/
theorem instrRaw_natRawDst_eq {f : Fir.FunId} {R : Rt.NatCells.CellTables} {x : VReg}
    {op : Lam.Prim} {as : List Fir.Arg} {w : Src.Width} (hop : Rt.NatCells.isNatPrim op = true)
    (hcmp : compareOf op = none) (hxw : R.varWidth f x = some w)
    (h64 : R.rawNat64 f x op as = false) (hfold : Rt.NatCells.litFold op as = none) :
    Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op as))) =
      Rt.NatCells.withCoercedArgs f R (List.replicate as.length none) as (fun las => do
        let t ← freshReg
        Rt.NatCells.primCells f R.base R.slow Rt.NatCells.failHere t op las (as.map (R.known f))
        assign x (.arg (← Rt.NatCells.untagW w t Rt.NatCells.failHere))) := by
  cases op <;> simp [Rt.NatCells.isNatPrim] at hop <;> simp [compareOf] at hcmp <;>
    simp only [Rt.NatCells.instrRaw, compareOf, hxw, h64, hfold, Bool.false_eq_true, ↓reduceIte]

/-- **A `Nat` primitive into a raw register through cells**, not folded (`litFold`). With the
model's natural below the width's bound and below `2^63` (`hfit`), the run reaches its end with a
`SlowStep` from `H` to the model's heap, the register relation with `x` bound, and every register
below `st.fresh` other than `x` kept; or it stops with `.heap`. -/
theorem instrRaw_natRawDst_sim {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs} {fd : Cfg.Fun}
    {P : Cfg.Program} {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk P lay L W f fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    {blk : Cfg.Block} (hb : blk ∈ fd.blocks) {x : VReg} {op : Lam.Prim} {as : List Fir.Arg}
    (hi : Cfg.Instr.bind x (.fir (.prim op as)) ∈ blk.body)
    (hop : Rt.NatCells.isNatPrim op = true) (hcmp : compareOf op = none)
    {w : Src.Width} (hxw : R.varWidth f x = some w) (h64 : R.rawNat64 f x op as = false)
    (hfold : Rt.NatCells.litFold op as = none)
    {st st' : St}
    (hrun : (Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op as)))).run st = .ok (true, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) {bound : Nat} (hsup : bound ≤ st.fresh)
    (hx : x < bound) (hgcd : lp.funcs[R.base.natGcd]? = some Procs.natGcd)
    {ok : Own.Body → Prop} (hcover : EntriesCover R.slow lp (ownTables R.base) ok)
    {inc uq p : Nat} (hinc : R.slow.inc = some inc) (hu : R.slow.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk lp t wrapId ll)
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    (hnat : ∀ m, ok (Own.natBody m))
    {addresses : AddressMap} {S : StaticSet} {fr : Cfg.Frame} {ρl : Lir.Env}
    {H H' : Own.Heap true} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (hfn : fr.fn = f) (rel : CellsEnvRel R W fd addresses S bound fr ρl)
    (himmT : ∀ y, R.immVar f y = (Rt.NatCells.immVarsOf (R.varWidth f) fd).contains y)
    (hlive : ∀ a ∈ as, LiveArg (Rt.Proof.Fused R.base fd) a)
    {v : Own.RVal}
    (heval : Own.Plain.evalRhs (ownTables R.base) fr.env H (.prim op as) = .ok (v, H'))
    (hdup : ∀ vs, Own.evalArgs fr.env as = some vs → ∀ u ∈ vs, Own.Rc.CanDup H u)
    (hlocs : ∀ y l, fr.env.get? y = some (.loc l) → ∃ rc m b, H.cell? l = some (.live rc m b))
    (hlit : ∀ k, .lit (.nat k) ∈ as → k < 2 ^ 63)
    (htag64 : ∀ y u, .var y ∈ as → R.varWidth f y = some .w64 → fr.env.get? y = some u →
      ∀ k, u.natIn H = some k → k < 2 ^ 63)
    (hfit : ∀ k, v.natIn H' = some k → k < w.size ∧ k < 2 ^ 63)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S)
    (rest : List Lir.Frame) :
    (∃ mem' addresses' bump' slots' lists' S' ρl' c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      SlowStep ok H addresses mem S H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [v])
        ctx base bump' limit regionBytes slots' lists' S' ∧
      (∀ rs, CellsEnvRel R W fd addresses' S' bound
        { fr with rest := rs, env := fr.env.insert x v } ρl') ∧
      (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]?)) ∨
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) (clock + c)
      (.resource .heap) := by
  subst hfn
  rw [instrRaw_natRawDst_eq hop hcmp hxw h64 hfold] at hrun
  obtain ⟨las, s1, hco, hk⟩ := withCoercedArgsCells_true hrun
  obtain ⟨s2, hpc, htail⟩ := rawDst_split hk
  obtain ⟨vs, ns, res, hvs, hns, hsem, hep⟩ := evalRhs_natPrim_args hop heval
  obtain ⟨n, rfl⟩ := sem_nat_of_compareOf_none hop hcmp hsem
  have hdec := notDec_of_compareOf_none hcmp
  have hpl : Own.Plain.placeNat H n = (v, H') :=
    evalPrim_nat hep hns hsem (scalarImm_of_compareOf_none hop hcmp)
  obtain ⟨hnw, hn63⟩ := hfit n (by have h := placeNat_natIn H n; rw [hpl] at h; exact h)
  have hpl0 : Own.Plain.placeNat H n = (.lit (.nat n), H) := by
    simp [Own.Plain.placeNat, Own.natCellMin, hn63]
  rw [hpl0] at hpl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpl
  obtain ⟨g, hg, -, hent⟩ := hcover.entry op (mem_natPrims hop)
  have hws : ∀ w ∈ List.replicate as.length (none : Option Src.Width), w = none :=
    fun w hw => List.eq_of_mem_replicate hw
  obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs_cells fr.fn R _ as hco hl ho
  obtain ⟨hlen, hkz⟩ := coerceArgs_known rel.raws rel.imm himmT hws hco hvs hns
  have hgP := primCells_grows (ctx := ctx) (st := { s1 with fresh := s1.fresh + 1 }) hF hH hgcd
    hpc ⟨hl1.cur, hl1.done⟩ ho1 (isWord_of_isNatPrim hop) hg hinc hu
    (listRel_of_zip (by simp [hlen]) hkz) hsem
    (fun h => absurd h hdec)
  obtain ⟨hg2, hl2, ho2⟩ := hgP
  have hCt : Ext C s2 := (mono_rawDstTail w x s1.fresh htail hl2 ho2).1.ext hC
  have hC1 : Ext C s1 := let h := hg2.ext hCt; ⟨h.done, h.cur⟩
  obtain ⟨ρ1, hstar1, hkeep1, hargs, hreads⟩ := coerceTagged_star (mem := mem) (ctx := ctx)
    (rest := rest) hF hH hws hco hC1 hl ho hsup rel.words rel.raws hlive hvs hns hlit htag64
  have hrep := slowArg_natRep inv hargs hns
  have hkn : KnownArgs las (as.map (R.known fr.fn)) ns :=
    knownArgs_of_zip (by simp [hlen]) hkz
  have hreads' : ∀ a ∈ las, ArgReads (s1.fresh + 1) a :=
    fun a ha y hy => Nat.lt_succ_of_lt (hreads a ha y hy)
  rcases primCells_nat_star (st := { s1 with fresh := s1.fresh + 1 }) hF hH hgcd hpc hCt
      ⟨hl1.cur, hl1.done⟩ ho1
      (isWord_of_isNatPrim hop) hdec hg hinc hu hwrap hp hok huq hnat (hent hdec) hargs hreads'
      hrep hkn (hdup vs hvs) hns hsem inv rest with
    ⟨uw, mem'', r, H'', a'', b'', sl'', li'', S'', ρj, c, hstar2, hxj, hkeep2, hpl', hss, hvw,
      -, -⟩ | ⟨c, hheap⟩
  · rw [hpl0] at hpl'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpl'
    have hrep2 : NatRep mem'' n uw := cellWord_natRep_natIn hss.inv rfl (.inl hvw)
    obtain ⟨ρl', hstar3, hxr, hkeep3⟩ := rawDst_tail_star (ctx := ctx) (rest := rest) hF hH htail
      hC hl2 ho2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hg2.fresh) hxj hrep2 hnw
    have hkeep : ∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]? := fun y hy hyx => by
      have hy1 : y < s1.fresh := Nat.lt_of_lt_of_le hy hg1.fresh
      rw [hkeep3 y (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hy1) hg2.fresh) hyx,
        hkeep2 y (Nat.lt_succ_of_lt hy1) (Nat.ne_of_lt hy1), hkeep1 y hy]
    have haddr : ∀ y l, fr.env.get? y = some (.loc l) → a'' l = addresses l := fun y l hy =>
      let ⟨rc, m, b', hc⟩ := hlocs y l hy
      hss.addrs l rc m b' hc
    have himm' : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth fr.fn) fd)
        (fr.env.insert x (.lit (.nat n))) :=
      immVarsOf_bind (T := ownTables R.base) hdefs rel.raws rel.imm hb hi
        (fun _ => ⟨vs, _, hvs, hep⟩)
    have hwl : W.mem fr.fn x = true → NatCells.WordLits.IsWord (.lit (.nat n)) := fun hm => by
      rcases NatCells.WordLits.wordRhs_prim (hfun.bind blk hb x _ hi hm) with
        ⟨w', wop, rfl, -⟩ | ⟨aop, rfl⟩ <;> simp [Rt.NatCells.isNatPrim] at hop
    exact .inl ⟨mem'', a'', b'', sl'', li'', S'', ρl', _, hstar1.trans (hstar2.trans hstar3),
      hss,
      fun rs => rel.insertRawDst (v := .lit (.nat n)) hx hxw hxr ⟨hnw, rfl⟩
        (fun y hy hyx => hkeep y (Nat.lt_of_lt_of_le hy hsup) hyx) haddr hss.statics himm' hwl rs,
      hkeep⟩
  · refine .inr ⟨c, fun clock => ?_⟩
    simpa using Sem.Reaches.star hstar1 (hheap clock)


/-! ## (D): a primitive on raw 64-bit words -/

/-- An operand that is not wide (`CellTables.wideOperand`), neither erased nor a string, denotes a
natural below `2^64`, given that a tagged register certified below `2^64` holds one. -/
theorem rawOperand_below {f : Fir.FunId} {R : Rt.NatCells.CellTables} {mem : Memory}
    {ρl : Lir.Env} {a : Fir.Arg} {n : Nat} (hop : RawOperand f R mem ρl a n)
    (hne : a ≠ .erased) (hstr : ∀ s, a ≠ .lit (.str s)) (hw : R.wideOperand f a = false)
    (hbelow : ∀ y, a = .var y → R.below64 f y = true → n < 2 ^ 64) : n < 2 ^ 64 := by
  cases a with
  | var y =>
    cases hvw : R.varWidth f y with
    | some w =>
      obtain ⟨hlt, -⟩ := hop.raw y w rfl hvw
      exact Nat.lt_of_lt_of_le hlt (width_size_le_u64 w)
    | none =>
      cases him : R.immVar f y with
      | true => exact Nat.lt_trans (hop.imm y rfl hvw him) (by decide)
      | false =>
        apply hbelow y rfl
        simpa [Rt.NatCells.CellTables.wideOperand, hvw, him] using hw
  | lit l =>
    cases l with
    | nat m =>
      rw [← hop.lit m rfl]
      simpa [Rt.NatCells.CellTables.wideOperand] using hw
    | str s => exact absurd rfl (hstr s)
  | erased => exact absurd rfl hne

/-- **The operands of a primitive on raw words.** On operands none of which is wide
(`CellTables.wideOperand`), each holding a natural in the model, with a tagged register certified
below `2^64` holding a natural below `2^64`, every operand is a `RawOperand` of its natural and
every natural is below `2^64`. -/
theorem rawOperands_below {f : Fir.FunId} {R : Rt.NatCells.CellTables} {fd : Cfg.Fun}
    {ok : Own.Body → Prop} {H : Own.Heap true} {addresses : AddressMap}
    {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Word} {S : StaticSet} {bound : Nat}
    {ρ : Own.Env} {ρl : Lir.Env}
    (words : CellWords addresses S (OmitW (R.varWidth f) (Rt.Proof.Fused R.base fd)) bound ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl)
    (himm : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth f) fd) ρ)
    (himmT : ∀ y, R.immVar f y = (Rt.NatCells.immVarsOf (R.varWidth f) fd).contains y)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S) :
    ∀ {as : List Fir.Arg} {vs : List Own.RVal} {ns : List Nat},
      (∀ a ∈ as, LiveArg (Rt.Proof.Fused R.base fd) a) →
      (∀ a ∈ as, R.wideOperand f a = false) →
      (∀ y u k, .var y ∈ as → R.below64 f y = true → ρ.get? y = some u →
        u.natIn H = some k → k < 2 ^ 64) →
      Own.evalArgs ρ as = some vs → Own.Plain.natArgsIn H vs = some ns →
      ListRel (RawOperand f R mem ρl) as ns ∧ ∀ n ∈ ns, n < 2 ^ 64
  | [], vs, ns, _, _, _, hvs, hns => by
    simp only [Own.evalArgs, Option.some.injEq] at hvs
    subst hvs
    simp only [Own.Plain.natArgsIn, Option.some.injEq] at hns
    subst hns
    exact ⟨.nil, by simp⟩
  | a :: as, vs, ns, hlive, hwide, hb, hvs, hns => by
    simp only [Own.evalArgs] at hvs
    cases ha : Own.evalArg ρ a with
    | none => simp [ha] at hvs
    | some v =>
      cases has : Own.evalArgs ρ as with
      | none => simp [ha, has] at hvs
      | some vs' =>
        simp only [ha, has, Option.some.injEq] at hvs
        subst hvs
        cases hn : v.natIn H with
        | none => simp [Own.Plain.natArgsIn, hn] at hns
        | some n =>
          cases hns' : Own.Plain.natArgsIn H vs' with
          | none => simp [Own.Plain.natArgsIn, hn, hns'] at hns
          | some ns' =>
            simp only [Own.Plain.natArgsIn, hn, hns', Option.some.injEq] at hns
            subst hns
            obtain ⟨hop, hne⟩ := rawOperand_of_rel words raws himm himmT inv
              (hlive a List.mem_cons_self) ha hn
            obtain ⟨hrel, hlt⟩ := rawOperands_below words raws himm himmT inv
              (fun a' h => hlive a' (List.mem_cons_of_mem _ h))
              (fun a' h => hwide a' (List.mem_cons_of_mem _ h))
              (fun y u k h => hb y u k (List.mem_cons_of_mem _ h)) has hns'
            have hstr : ∀ s, a ≠ .lit (.str s) := by
              rintro s rfl
              simp only [Own.evalArg, Option.some.injEq] at ha
              subst ha
              simp [Own.RVal.natIn] at hn
            refine ⟨.cons hop hrel, fun m hm => ?_⟩
            rcases List.mem_cons.mp hm with rfl | hm
            · refine rawOperand_below hop hne hstr (hwide a List.mem_cons_self)
                fun y hy hbl => hb y v m (by rw [← hy]; exact List.mem_cons_self) hbl ?_ hn
              rw [← ha, hy]
              rfl
            · exact hlt m hm

theorem evalArg_of_mem {ρ : Own.Env} :
    ∀ {as : List Fir.Arg} {vs : List Own.RVal}, Own.evalArgs ρ as = some vs →
      ∀ a ∈ as, ∃ v, Own.evalArg ρ a = some v
  | [], _, _, a, ha => absurd ha List.not_mem_nil
  | b :: as, vs, h, a, ha => by
    simp only [Own.evalArgs] at h
    cases hb : Own.evalArg ρ b with
    | none => simp [hb] at h
    | some v =>
      cases has : Own.evalArgs ρ as with
      | none => simp [hb, has] at h
      | some vs' =>
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨v, hb⟩
        · exact evalArg_of_mem has a ha

theorem listRel_ofNat : ∀ {ns : List Nat}, (∀ n ∈ ns, n < 2 ^ 64) →
    ListRel (fun n w => n < 2 ^ 64 ∧ w = UInt64.ofNat n) ns (ns.map UInt64.ofNat)
  | [], _ => .nil
  | n :: _, h => .cons ⟨h n List.mem_cons_self, rfl⟩
      (listRel_ofNat fun m hm => h m (List.mem_cons_of_mem _ hm))

/-- **`coerceArgs` at width 64 in the cell layout**: on operands denoting `ns` below `2^64` as
`RawOperand` describes, the code reaches the continuation with the raw words of `ns`, with no
clock step, the memory unchanged and the registers below `st.fresh` kept. -/
theorem coerceRawArgs_star {f : Fir.FunId} {R : Rt.NatCells.CellTables} {lp : Lir.Program}
    {ctx : Word} {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {mem : Memory} {rest : List Lir.Frame} :
    ∀ {as : List Fir.Arg} {ns : List Nat} {st st' : St} {las : List Lir.Arg} {ρl : Lir.Env},
    (Rt.NatCells.coerceArgs f R (List.replicate as.length (some .w64)) as).run st =
      .ok (some las, st') →
    Ext C st' → Labels st → Open st → (∀ a ∈ as, ∀ y, a = .var y → y < st.fresh) →
    ListRel (RawOperand f R mem ρl) as ns → (∀ n ∈ ns, n < 2 ^ 64) →
    ∃ ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧
      Lir.evalArgs ρl' las = some (ns.map UInt64.ofNat) ∧ ∀ la ∈ las, ArgReads st'.fresh la
  | [], _, st, st', las, ρl, hrun, _, _, _, _, hrel, _ => by
    cases hrel
    simp only [Rt.NatCells.coerceArgs, StateT.run, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨ρl, Sem.Star.refl _, fun _ _ => rfl, rfl, by simp⟩
  | a :: as, ns, st, st', las, ρl, hrun, hC, hl, ho, hr, hrel, hlt => by
    cases hrel with
    | cons hop hrel =>
    simp only [Rt.NatCells.coerceArgs, List.length_cons, List.replicate_succ, List.headD,
      List.tail, Rt.NatCells.coerceAt] at hrun
    obtain ⟨o, s₁, h1, h2⟩ := run_bind hrun
    cases o with
    | none =>
      simp [StateT.run, pure, StateT.pure, Except.pure] at h2
    | some la =>
      obtain ⟨o', s₂, h3, h4⟩ := run_bind h2
      cases o' with
      | none => simp [StateT.run, pure, StateT.pure, Except.pure] at h4
      | some las' =>
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
          Option.some.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h4
        obtain ⟨hg1, hl1, ho1⟩ := mono_toRaw_cells f R a h1 hl ho
        obtain ⟨hg2, -, -⟩ := mono_coerceArgs_cells f R _ as h3 hl1 ho1
        obtain ⟨ρ1, hs1, hk1, he1, hrd1⟩ := (toRaw_star_cells (ctx := ctx) (rest := rest) hF hH
          h1 (hg2.ext hC) hl ho (hr a List.mem_cons_self) hop).1 (hlt _ List.mem_cons_self)
        have hrel' := rawOperands_agree hk1 hrel fun a' ha' => hr a' (List.mem_cons_of_mem _ ha')
        obtain ⟨ρ2, hs2, hk2, he2, hrd2⟩ := coerceRawArgs_star hF hH h3 hC hl1 ho1
          (fun a' ha' y hy => Nat.lt_of_lt_of_le (hr a' (List.mem_cons_of_mem _ ha') y hy)
            hg1.fresh) hrel' (fun m hm => hlt m (List.mem_cons_of_mem _ hm))
        refine ⟨ρ2, hs1.trans hs2, fun y hy => (hk2 y (Nat.lt_of_lt_of_le hy hg1.fresh)).trans
          (hk1 y hy), ?_, ?_⟩
        · have he1' : la.eval ρ2 = la.eval ρ1 := arg_eval_agree hk2 hrd1
          simp only [Lir.evalArgs] at he2 ⊢
          simp [List.mapM_cons, he1', he1, he2]
        · intro la' hla'
          rcases List.mem_cons.mp hla' with rfl | hla'
          · intro y hy; exact Nat.lt_of_lt_of_le (hrd1 y hy) hg2.fresh
          · exact hrd2 la' hla'

/-- `instrRaw` of a `Nat` primitive into a raw `x` lowered on raw words. -/
theorem instrRaw_natRaw64_eq {f : Fir.FunId} {R : Rt.NatCells.CellTables} {x : VReg}
    {op : Lam.Prim} {as : List Fir.Arg} (h64 : R.rawNat64 f x op as = true) :
    Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op as))) =
      Rt.NatCells.withCoercedArgs f R (List.replicate as.length (some .w64)) as
        (LowerRaw.natRaw64 f x (R.checkedVar f x) op) := by
  have h64' : LowerRaw.isNatRaw64 op as = true := by
    simp only [Rt.NatCells.CellTables.rawNat64, Bool.and_eq_true] at h64
    exact h64.1.2
  cases op <;> first
    | (simp [LowerRaw.isNatRaw64] at h64'; done)
    | (simp only [Rt.NatCells.instrRaw, compareOf]
       simp only [h64, ↓reduceIte])

/-- No operand of a primitive lowered on raw 64-bit words is wide. -/
theorem rawNat64_not_wide {f : Fir.FunId} {R : Rt.NatCells.CellTables} {x : VReg}
    {op : Lam.Prim} {as : List Fir.Arg} (h64 : R.rawNat64 f x op as = true) :
    ∀ a ∈ as, R.wideOperand f a = false := by
  intro a ha
  simp only [Rt.NatCells.CellTables.rawNat64, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_false] at h64
  simpa using h64.2 a ha

/-- **(D): a `Nat` primitive into a raw register on raw 64-bit words** (`rawNat64`, so no operand
is wide). With a tagged operand certified below `2^64` holding a natural below `2^64` (`hb64`) and
the model's natural below the width's bound and below `2^63` (`hfit`), the run reaches its end
with the memory and the model's heap unchanged, the register relation with `x` bound, and every
register below `st.fresh` other than `x` kept. -/
theorem instrRaw_natRaw64_sim {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs} {fd : Cfg.Fun}
    {P : Cfg.Program} {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk P lay L W f fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    {blk : Cfg.Block} (hb : blk ∈ fd.blocks) {x : VReg} {op : Lam.Prim} {as : List Fir.Arg}
    (hi : Cfg.Instr.bind x (.fir (.prim op as)) ∈ blk.body)
    (hop : Rt.NatCells.isNatPrim op = true) (hcmp : compareOf op = none)
    {w : Src.Width} (hxw : R.varWidth f x = some w) (h64 : R.rawNat64 f x op as = true)
    {st st' : St}
    (hrun : (Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op as)))).run st = .ok (true, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) {bound : Nat} (hsup : bound ≤ st.fresh)
    (hx : x < bound) {ok : Own.Body → Prop}
    {addresses : AddressMap} {S : StaticSet} {fr : Cfg.Frame} {ρl : Lir.Env}
    {H H' : Own.Heap true} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (hfn : fr.fn = f) (rel : CellsEnvRel R W fd addresses S bound fr ρl)
    (himmT : ∀ y, R.immVar f y = (Rt.NatCells.immVarsOf (R.varWidth f) fd).contains y)
    (hlive : ∀ a ∈ as, LiveArg (Rt.Proof.Fused R.base fd) a)
    {v : Own.RVal}
    (heval : Own.Plain.evalRhs (ownTables R.base) fr.env H (.prim op as) = .ok (v, H'))
    (hb64 : ∀ y u k, .var y ∈ as → R.below64 f y = true → fr.env.get? y = some u →
      u.natIn H = some k → k < 2 ^ 64)
    (hfit : ∀ k, v.natIn H' = some k → k < w.size ∧ k < 2 ^ 63)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S)
    (rest : List Lir.Frame) :
    ∃ ρl' c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      SlowStep ok H addresses mem S H' addresses mem (fun k => ext k + Own.Rc.refsIn k [v])
        ctx base bump limit regionBytes slots lists S ∧
      (∀ rs, CellsEnvRel R W fd addresses S bound
        { fr with rest := rs, env := fr.env.insert x v } ρl') ∧
      (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]?) := by
  subst hfn
  rw [instrRaw_natRaw64_eq h64] at hrun
  obtain ⟨las, s1, hco, hk⟩ := withCoercedArgsCells_true hrun
  obtain ⟨vs, ns, res, hvs, hns, hsem, hep⟩ := evalRhs_natPrim_args hop heval
  obtain ⟨n, rfl⟩ := sem_nat_of_compareOf_none hop hcmp hsem
  have hpl : Own.Plain.placeNat H n = (v, H') :=
    evalPrim_nat hep hns hsem (scalarImm_of_compareOf_none hop hcmp)
  obtain ⟨hnw, hn63⟩ := hfit n (by have h := placeNat_natIn H n; rw [hpl] at h; exact h)
  have hpl0 : Own.Plain.placeNat H n = (.lit (.nat n), H) := by
    simp [Own.Plain.placeNat, Own.natCellMin, hn63]
  rw [hpl0] at hpl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpl
  have hn64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le hnw (width_size_le_u64 w)
  obtain ⟨hrel, hlt⟩ := rawOperands_below rel.words rel.raws rel.imm himmT inv hlive
    (rawNat64_not_wide h64) hb64 hvs hns
  obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs_cells fr.fn R _ as hco hl ho
  have hC1 : Ext C s1 := (mono_natRaw64Cells fr.fn x _ op las hk hl1 ho1).1.ext hC
  have hreads0 : ∀ a ∈ as, ∀ y, a = .var y → y < st.fresh := by
    intro a ha y hy
    obtain ⟨u, hu⟩ := evalArg_of_mem hvs a ha
    rw [hy] at hu
    exact Nat.lt_of_lt_of_le (rel.words.dom hu) hsup
  obtain ⟨ρ1, hs1, hk1, he1, hrd1⟩ := coerceRawArgs_star (ctx := ctx) (rest := rest) hF hH hco
    hC1 hl ho hreads0 hrel hlt
  rcases natRaw64_core (sup := st.fresh) (ctx := ctx) (mem := mem) (rest := rest) hF hH hk
      hC hl1 ho1 hg1.fresh he1 hrd1
      (listRel_ofNat hlt) hsem (fun _ => hn64) with
    ⟨ρl', r, hs2, hr, hxr, hkeep2⟩ | ⟨hge, -⟩
  · have hkeep : ∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]? := fun y hy hyx => by
      rw [hkeep2 y hy hyx, hk1 y hy]
    have himm' : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth fr.fn) fd)
        (fr.env.insert x (.lit (.nat n))) :=
      immVarsOf_bind (T := ownTables R.base) hdefs rel.raws rel.imm hb hi
        (fun _ => ⟨vs, _, hvs, hep⟩)
    have hwl : W.mem fr.fn x = true → NatCells.WordLits.IsWord (.lit (.nat n)) := fun hm => by
      rcases NatCells.WordLits.wordRhs_prim (hfun.bind blk hb x _ hi hm) with
        ⟨w', wop, rfl, -⟩ | ⟨aop, rfl⟩ <;> simp [Rt.NatCells.isNatPrim] at hop
    have hext : (fun k => ext k + Own.Rc.refsIn k [.lit (.nat n)]) = ext :=
      funext fun k => by simp [Own.Rc.refsIn]
    have hrv : RawValW w (.lit (.nat n)) r := ⟨hnw, by rw [← hr, UInt64.ofNat_toNat]⟩
    exact ⟨ρl', _, hs1.trans hs2, by rw [hext]; exact SlowStep.refl inv,
      fun rs => rel.insertRawDst (v := .lit (.nat n)) hx hxw hxr hrv
        (fun y hy hyx => hkeep y (Nat.lt_of_lt_of_le hy hsup) hyx) (fun _ _ _ => rfl)
        (fun _ _ h => h) himm' hwl rs,
      hkeep⟩
  · exact absurd hge (Nat.not_le.mpr hn64)

end IxCC.Cfg.Rc.Proof.Array.Cells
