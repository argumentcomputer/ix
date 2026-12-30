import IxCC.Cfg.Rc.Proof.Array.CellsLowered
import IxCC.Cfg.Rc.Proof.Array.CellsRawDst
import IxCC.Cfg.Rc.Proof.Array.CellsConsumed
import IxCC.Cfg.Rc.Proof.Array.CellsCtlCoerce

/-! # A call under the cell lowering (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`Rt.NatCells.instrRaw` lowers `x := g as` as
`withCoercedArgsSat (R.paramWidths g 0) (R.satParams g)`, then the call, then, on a raw-width
mismatch of the result, `untagW` (tagged result into a raw `x`) or `LowerRaw.deliverRaw` (raw
result into a tagged `x`). `CellsCursor.step_callSat` runs the code up to the call statement and
gives, for any word the callee returns, the run from the return point to the next instruction's
cursor; `CellsCursor.step_call` is its corollary under `ArgsFit`.

The coercion of the operands is `CoerceCallSpec` (`coerceCallSpec_of`). The stops of the code
are excluded by the operands' and the result's ranges: `ArgsFitSat` / `ArgsFit` (a saturating raw
64-bit parameter takes any natural in the heap; a non-saturating raw parameter's natural is below
its width's bound, so `untagW` reaches its join; a raw 64-bit register passed tagged is below
`2^63`, so `checked64` does not fail) and `RetFit` (likewise for the result). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-- What the delivery of a call's result `v` into `x` needs (`wx`: `x`'s width, `wg`: the callee's
result width): a raw `x` receives a natural literal below its width's bound; a tagged `x` receiving
a raw 64-bit result receives a natural below `2^63`. -/
def RetFit : Option Src.Width → Option Src.Width → Own.RVal → Prop
  | some wx, _, v => ∃ n, v = .lit (.nat n) ∧ n < wx.size
  | none, some .w64, v => ∃ n, v = .lit (.nat n) ∧ n < 2 ^ 63
  | none, _, _ => True

/-- **The coercion of call operands**: a run of `Rt.NatCells.coerceArgs` on operands that fit
returns operands, and its code either reaches its end with their words at the positions' widths
and the registers below the starting `fresh` kept, or stops with heap exhaustion. -/
def CoerceCallSpec (lp : Lir.Program) (ok : Own.Body → Prop) (R : Rt.NatCells.CellTables) :
    Prop :=
  ∀ {f : Fir.FunId} {ctx : Word} {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat}
    {C : List PBlock}, lp.funcs[fn]? = some F → Holds f F off starts C →
  ∀ {ws : List (Option Src.Width)} {as : List Fir.Arg} {o : Option (List Lir.Arg)} {st st' : St}
    {bound : Nat} {addresses : AddressMap} {Fp : Nat → Prop} {ρ : Own.Env}
    {ρl : Lir.Env} {vs : List Own.RVal} {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    {rest : List Lir.Frame},
  (Rt.NatCells.coerceArgs f R ws as).run st = .ok (o, st') → Ext C st' → Labels st → Open st →
  bound ≤ st.fresh → CellWords addresses (OmitW (R.varWidth f) Fp) bound ρ ρl →
  RawWordsW (R.varWidth f) ρ ρl → (∀ y v, R.immVar f y = true → ρ.get? y = some v → ImmVal v) →
  (∀ a ∈ as, LiveArg Fp a) → Own.evalArgs ρ as = some vs → ArgsFit R f ws as vs →
  SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists →
  ∃ las, o = some las ∧
    ((∃ mem' bump' slots' lists' ρl' words c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧ Lir.evalArgs ρl' las = some words ∧
      CellSlots addresses ws vs words ∧
      SlowStep ok H addresses mem H addresses mem' ext ctx base bump' limit regionBytes slots'
        lists') ∨
     FailsHeap lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest))

/-- **`CoerceCallSpec` holds**: the coercion of operands that fit gives them (`coerceCtl_some`) and
runs as `coerceCtl_star`. -/
theorem coerceCallSpec_of {lp : Lir.Program} {ok : Own.Body → Prop}
    {R : Rt.NatCells.CellTables} : CoerceCallSpec lp ok R := by
  intro f ctx fn F off starts C hF hH ws as o st st' bound addresses Fp ρ ρl vs H mem ext base
    bump limit regionBytes slots lists rest hrun hC hl ho hsup words raws himm hlive hvs hfit inv
  have hsome := coerceCtl_some (ρ := ρ) hrun hvs hfit
  obtain ⟨las, rfl⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨las, rfl, ?_⟩
  rcases coerceCtl_star (rest := rest) hF hH himm hrun hC hl ho hsup words raws hlive
      hvs hfit inv with
    ⟨c, ρl', mem', bump', slots', lists', wds, hstar, hkeep, heval, hslots, -, hstep⟩ | hfail
  · exact .inl ⟨mem', bump', slots', lists', ρl', wds, c, hstar, hkeep, heval, hslots, hstep⟩
  · exact .inr hfail

/-! ## Values and the register relation -/

/-- The word of a natural literal in the cell layout, in the form code reads. -/
theorem natRep_of_lit {addresses : AddressMap} {mem : Memory} {n : Nat}
    {w : Word} (h : CellWord addresses (.lit (.nat n)) w) :
    NatRep mem n w := by
  have h' : natWord n = some w := h
  have hlt : n < 2 ^ 63 := natWord_lt h'
  rw [natWord_of_lt hlt, Option.some.injEq] at h'
  exact .inl ⟨hlt, h'.symm⟩

/-- **Binding `x`** keeps the register relation, given `x`'s word at its width, the other
registers below the bound, `ImmEnv` and the word clause of the new environment. -/
private theorem envRel_bind {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs} {fd : Cfg.Fun}
    {addresses : AddressMap} {bound : Nat} {fr : Cfg.Frame} {ρl ρl' : Lir.Env}
    (h : CellsEnvRel R W fd addresses bound fr ρl) {x : Nat} {v : Own.RVal} (hx : x < bound)
    (hword : R.varWidth fr.fn x = none → ∃ w, ρl'[x]? = some w ∧ CellWord addresses v w)
    (hraw : ∀ sw, R.varWidth fr.fn x = some sw → ∃ w, ρl'[x]? = some w ∧ RawValW sw v w)
    (hkeep : ∀ y, y < bound → y ≠ x → ρl'[y]? = ρl[y]?)
    (himm : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth fr.fn) fd R.wrapSizeId) (fr.env.insert x v))
    (hwl : W.mem fr.fn x = true → NatCells.WordLits.IsWord v) (rest : List Cfg.Instr) :
    CellsEnvRel R W fd addresses bound { fr with rest, env := fr.env.insert x v } ρl' where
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
        cases hy
        cases hw : R.varWidth fr.fn y with
        | none =>
          obtain ⟨w, hρ, hc⟩ := hword hw
          exact ⟨w, hc, hρ⟩
        | some sw => exact absurd (.inr (by simp [hw])) hD
      · rename_i ne
        obtain ⟨w, hw, hρ⟩ := h.words.word hy hD
        exact ⟨w, hw, (hkeep y (h.words.dom hy) ne).trans hρ⟩ }
  raws := ⟨fun {y u sw} hy hw => by
    rw [Src.NatMap.get?_insert] at hy
    split at hy
    · rename_i e
      subst e
      cases hy
      exact hraw sw hw
    · rename_i ne
      obtain ⟨w, hρ, hv⟩ := h.raws.word hy hw
      exact ⟨w, (hkeep y (h.words.dom hy) ne).trans hρ, hv⟩⟩
  imm := himm
  wl := NatCells.WordLits.frameWL_insert h.wl hwl rest

/-- The statement emitted at the open block's end is at the block's position `st.acc.length`. -/
private theorem stmtAt {f off : Nat} {F : Lir.Func} {starts : NatMap Nat} {C : List PBlock}
    (hH : Holds f F off starts C) {st : St} (s : Lir.Stmt) (f' : Nat)
    (hC : Ext C { st with acc := [s].reverse ++ st.acc, fresh := f' }) (ho : Open st) :
    ∃ (blk : Lir.Block) (hpos : st.acc.length < blk.body.size),
      F.blocks[off + st.cur]? = some blk ∧ blk.body[st.acc.length] = s := by
  obtain ⟨output, suffix, hblk, _, hstmts⟩ := holds_open hH [s] f' hC ho
  have hpos : st.acc.length < output.body.size := by
    rw [← Array.length_toList, hstmts]; simp
  refine ⟨output, hpos, hblk, ?_⟩
  rw [← Array.getElem_toList (h := hpos)]; simp only [hstmts]
  rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp

/-! ## The call -/

/-- **`CellsCursor.step_callSat`**: `x := g as` under the cell lowering with saturating raw-64
parameters (`R.satParams g`). The code coerces the operands to `g`'s parameter widths (saturating
flagged `.w64` naturals to `2^64 - 1`) and reaches the call statement with the saturated values'
words (`CellSlots`), or stops with heap exhaustion. For any word `retW` the callee returns
(`CellSlot` at its result width), the run from the return point reaches, with no clock step, the
cursor of the next instruction with `x` bound to the result. -/
theorem CellsCursor.step_callSat {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {P : Cfg.Program} {lp : Lir.Program} {ok : Own.Body → Prop}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor R P lp source target)
    {addresses : AddressMap} {bound : Nat}
    (rel : CellsEnvRel R W fd addresses bound source target.env)
    (supply : bound ≤ supOf fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId).contains y)
    {x g : Nat} {as : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.call g as)) :: tail)
    (hnoElide : Rt.NatCells.isElidedRcCall R source.fn g as = false)
    (real : x < bound)
    {vs : List Own.RVal} (hvs : Own.evalArgs source.env as = some vs)
    {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat} {context base bump limit : Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (fits : ArgsFitSat H R source.fn (R.paramWidths g 0) (R.satParams g) as vs)
    (inv : SlowHeap ok H addresses mem ext context base bump limit regionBytes slots lists)
    (callers : List Lir.Frame) :
    (∃ (mem₁ : Memory) (bump₁ : Word) (slots₁ : List Slot) (lists₁ : Nat → List Word)
        (c lbl pos dst : Nat) (las : List Lir.Arg) (words : List Word)
        (ρl₁ : Lir.Env) (function : Lir.Func) (blk : Lir.Block) (hpos : pos < blk.body.size),
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) c
        (Lir.atState mem₁ context target.fn lbl pos ρl₁ callers) ∧
      SlowStep ok H addresses mem H addresses mem₁ ext context base bump₁ limit regionBytes
        slots₁ lists₁ ∧
      lp.funcs[target.fn]? = some function ∧ function.blocks[lbl]? = some blk ∧
      blk.body[pos] = .call [dst] g las ∧ Lir.evalArgs ρl₁ las = some words ∧
      CellSlots addresses (R.paramWidths g 0)
        (satVals H (R.paramWidths g 0) (R.satParams g) vs) words ∧
      (∀ y, y < bound → ρl₁[y]? = target.env[y]?) ∧
      ∀ {addresses' : AddressMap} {mem' : Memory} {callers' : List Lir.Frame}
        {res : Own.RVal} {retW : Word},
        CellSlot addresses' (R.retWidth g) res retW →
        RetFit (R.varWidth source.fn x) (R.retWidth g) res →
        CellsEnvRel R W fd addresses' bound source ρl₁ →
        (W.mem source.fn x = true → NatCells.WordLits.IsWord res) →
        (R.wrapSizeId = some g → ImmVal res) →
        ∃ after : Lir.Frame, after.dsts = [] ∧
          Sem.Star (Lir.semStep lp)
            (Lir.atState mem' context target.fn lbl (pos + 1) (ρl₁.insert dst retW) callers') 0
            (Lir.atState mem' context after.fn after.label after.pos after.env callers') ∧
          CellsCursor R P lp { source with rest := tail, env := source.env.insert x res } after ∧
          CellsEnvRel R W fd addresses' bound
            { source with rest := tail, env := source.env.insert x res } after.env) ∨
    FailsHeap lp
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  obtain ⟨otherFd, block, function, starts, off, chunk, state, final, sourceLookup, blockLookup,
    targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    ⟨pre, body⟩, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [head] at lowering body
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hlive : ∀ a ∈ as, LiveArg (Fused R.base fd) a :=
    liveArgs_of (instr_live (T := R.base) blockLookup body)
  have himm : ∀ y v, R.immVar source.fn y = true → source.env.get? y = some v → ImmVal v :=
    fun y v hy hv => rel.imm y v (by rw [← himmT]; exact hy) hv
  have hblockMem : block ∈ fd.blocks := List.mem_of_getElem? blockLookup
  have hinstrMem : Cfg.Instr.bind x (.fir (.call g as)) ∈ block.body := by
    rw [← body]; simp
  have unfused : (fusable R.base (useCounts fd) block).isSome = true → tail ≠ [] := by
    intro someFused empty; subst tail
    obtain ⟨⟨init, cond, left, right⟩, fused⟩ := Option.isSome_iff_exists.1 someFused
    obtain ⟨_, _, _, _, equal, _⟩ := fused_last fused body
    simp only [Cfg.Instr.bind.injEq] at equal
    cases equal.2
  obtain ⟨b₁, next, lowered, ⟨rfl, rest⟩ | ⟨rfl, rfl⟩⟩ := restCells_cons lowering unfused
  · obtain ⟨grows, labeled', opened'⟩ := mono_instrCells lowered labeled opened
    have nextExt : Ext chunk next := (restCells_grows rest labeled' opened').ext extension
    have lowered' := lowered
    simp only [Rt.NatCells.instrRaw, hnoElide, Bool.false_eq_true, ↓reduceIte] at lowered'
    rcases withCoercedArgsSat_runCells lowered' with ⟨las, st₁, hco, _, hk⟩ | ⟨_, _, hf, _⟩
    · obtain ⟨hg1, hl1, ho1⟩ :=
        mono_coerceArgsSatCells source.fn R (R.paramWidths g 0) (R.satParams g) as hco
          labeled opened
      have hsup1 : bound ≤ st₁.fresh := Nat.le_trans hsup hg1.fresh
      have hkm : Mono (match R.varWidth source.fn x, R.retWidth g with
          | some _, some _ | none, none => emit (.call [x] g las)
          | some w, none => do
              let t ← freshReg
              emit (.call [t] g las)
              assign x (.arg (← Rt.NatCells.untagW w t Rt.NatCells.failHere))
          | none, some w => do
              let t ← freshReg
              emit (.call [t] g las)
              LowerRaw.deliverRaw x none w (.v t)) := by
        split
        · exact Mono.emit' _
        · exact Mono.emit' _
        · exact Mono.bind' Mono.freshReg' fun t =>
            Mono.bind' (Mono.emit' _) fun _ =>
              Mono.bind' (mono_untagWCells _ t) fun _ => by unfold assign; exact Mono.emit' _
        · exact Mono.bind' Mono.freshReg' fun t =>
            Mono.bind' (Mono.emit' _) fun _ => mono_deliverRaw x none _ (.v t)
      have hC1 : Ext chunk st₁ := (hkm hk hl1 ho1).1.ext nextExt
      rcases coerceCtlSat_star (rest := callers) targetLookup held himm hco hC1 labeled opened
          hsup rel.words rel.raws hlive hvs fits inv with
        ⟨c, ρl₁, mem₁, bump₁, slots₁, lists₁, words, hstarCo, hkeepCo, hlas, hslots, -, hstep⟩ |
          hfail
      rotate_left
      · exact .inr (by rw [fn, label, pos]; exact hfail)
      have hkeep1 : ∀ y, y < bound → ρl₁[y]? = target.env[y]? :=
        fun y hy => hkeepCo y (Nat.lt_of_lt_of_le hy hsup)
      have hstar1 : Sem.Star (Lir.semStep lp)
          (Lir.atState mem context target.fn target.label target.pos target.env callers) c
          (Lir.atState mem₁ context target.fn (off + st₁.cur) st₁.acc.length ρl₁ callers) := by
        rw [fn, label, pos]; exact hstarCo
      have hbodyNext : ∃ pre', pre' ++ tail = block.body :=
        ⟨pre ++ [.bind x (.fir (.call g as))], by simpa using body⟩
      have himmBind : ∀ (res : Own.RVal) (ρ' : Lir.Env),
          RawWordsW (R.varWidth source.fn) source.env ρ' →
          ImmEnv (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId) source.env →
          (R.wrapSizeId = some g → ImmVal res) →
          ImmEnv (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId) (source.env.insert x res) :=
        fun res ρ' hr hi himmR => immVarsOf_bind (T := ownTables R.base) (H := ({} : Own.Heap true))
          hdefs hr hi hblockMem hinstrMem (v := res) himmR
      cases hwx : R.varWidth source.fn x with
      | none =>
        cases hrg : R.retWidth g with
        | none =>
          simp only [hwx, hrg, emit_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hk
          subst hk
          obtain ⟨blk, hpos, hblk, hstmt⟩ := stmtAt held (.call [x] g las) st₁.fresh nextExt ho1
          refine .inl ⟨mem₁, bump₁, slots₁, lists₁, c, off + st₁.cur, st₁.acc.length, x, las,
            words, ρl₁, function, blk, hpos, hstar1, hstep, by rw [fn]; exact targetLookup, hblk,
            hstmt, hlas, hslots, hkeep1, ?_⟩
          intro addresses' mem' callers' res retW hslot _ rel' hwl himmR
          try rw [hrg] at hslot
          let afterFrame : Lir.Frame :=
            { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length + 1,
              env := ρl₁.insert x retW }
          refine ⟨afterFrame, rfl, by rw [fn]; exact .refl _, ?_, ?_⟩
          · exact ⟨fd, block, function, starts, off, chunk,
              { st₁ with acc := Lir.Stmt.call [x] g las :: st₁.acc }, final,
              lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
              labeled', opened', Nat.le_trans fresh grows.fresh, hbodyNext, rfl, rfl,
              by simp [afterFrame]⟩
          · exact envRel_bind rel' real (fun _ => ⟨retW, Lir.env_insert_self .., hslot⟩)
              (fun sw hsw => by rw [hwx] at hsw; cases hsw)
              (fun y _ hne => Lir.env_insert_ne _ _ (Ne.symm hne))
              (himmBind res _ rel'.raws rel'.imm himmR) hwl tail
        | some wg =>
          simp only [hwx, hrg] at hk
          obtain ⟨t, stA, htA, hrestA⟩ := run_bind hk
          rw [freshReg_run] at htA; simp only [Except.ok.injEq, Prod.mk.injEq] at htA
          obtain ⟨rfl, rfl⟩ := htA
          obtain ⟨_, stB, hemB, hdeliv⟩ := run_bind hrestA
          rw [emit_run] at hemB; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hemB
          subst hemB
          let stB : St := { st₁ with
            acc := Lir.Stmt.call [st₁.fresh] g las :: st₁.acc,
            fresh := st₁.fresh + 1 }
          have hlB : Labels stB := labels_acc [_] _ hl1
          have hoB : Open stB := open_acc [_] _ ho1
          obtain ⟨hgD, _, _⟩ := mono_deliverRaw x none wg (.v st₁.fresh) hdeliv hlB hoB
          have hCB := hgD.ext nextExt
          obtain ⟨blk, hpos, hblk, hstmt⟩ :=
            stmtAt held (.call [st₁.fresh] g las) (st₁.fresh + 1) hCB ho1
          refine .inl ⟨mem₁, bump₁, slots₁, lists₁, c, off + st₁.cur, st₁.acc.length,
            st₁.fresh, las, words, ρl₁, function, blk, hpos, hstar1, hstep,
            by rw [fn]; exact targetLookup, hblk, hstmt, hlas, hslots, hkeep1, ?_⟩
          intro addresses' mem' callers' res retW hslot hfit rel' hwl himmR
          try rw [hrg] at hslot
          obtain ⟨nRes, rfl, hltWg, hretEq⟩ := RawValW.lit hslot
          rcases deliverRaw_run (addresses := addresses') (ρl := ρl₁.insert st₁.fresh retW)
              (mem := mem') (ctx := context) (rest := callers') (u := retW)
              targetLookup held hdeliv nextExt hlB hoB
              (by simp [Lir.Arg.eval]) (RawValW.toNat hslot) hltWg
              (fun _ h => by cases h) with
            ⟨ρl', wOut, hstarD, hρx, hslotOut, hkeepD⟩ | ⟨_, hw64, hge, _⟩
          · let afterFrame : Lir.Frame :=
              { fn := source.fn, label := off + next.cur, pos := next.acc.length, env := ρl' }
            refine ⟨afterFrame, rfl, by rw [fn]; simpa using hstarD, ?_, ?_⟩
            · exact ⟨fd, block, function, starts, off, chunk, next, final,
                lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
                labeled', opened', Nat.le_trans fresh grows.fresh, hbodyNext, rfl, rfl, rfl⟩
            · refine envRel_bind rel' real (fun _ => ⟨wOut, hρx, hslotOut⟩)
                (fun sw hsw => by rw [hwx] at hsw; cases hsw) (fun y hy hne => ?_)
                (himmBind _ _ rel'.raws rel'.imm himmR) hwl tail
              have hy1 : y < st₁.fresh := Nat.lt_of_lt_of_le hy hsup1
              show ρl'[y]? = ρl₁[y]?
              rw [hkeepD y hne, Lir.env_insert_ne _ _ (by omega)]
          · subst hw64
            try rw [hwx, hrg] at hfit
            obtain ⟨n, hn, hlt⟩ := hfit
            cases hn
            omega
      | some wx =>
        cases hrg : R.retWidth g with
        | some wg =>
          simp only [hwx, hrg, emit_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hk
          subst hk
          obtain ⟨blk, hpos, hblk, hstmt⟩ := stmtAt held (.call [x] g las) st₁.fresh nextExt ho1
          refine .inl ⟨mem₁, bump₁, slots₁, lists₁, c, off + st₁.cur, st₁.acc.length, x, las,
            words, ρl₁, function, blk, hpos, hstar1, hstep, by rw [fn]; exact targetLookup, hblk,
            hstmt, hlas, hslots, hkeep1, ?_⟩
          intro addresses' mem' callers' res retW hslot hfit rel' hwl himmR
          try rw [hrg] at hslot
          try rw [hwx] at hfit
          obtain ⟨n, rfl, hlt⟩ := hfit
          have hraw : RawValW wx (.lit (.nat n)) retW :=
            RawValW.of_toNat (RawValW.toNat hslot) hlt
          let afterFrame : Lir.Frame :=
            { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length + 1,
              env := ρl₁.insert x retW }
          refine ⟨afterFrame, rfl, by rw [fn]; exact .refl _, ?_, ?_⟩
          · exact ⟨fd, block, function, starts, off, chunk,
              { st₁ with acc := Lir.Stmt.call [x] g las :: st₁.acc }, final,
              lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
              labeled', opened', Nat.le_trans fresh grows.fresh, hbodyNext, rfl, rfl,
              by simp [afterFrame]⟩
          · exact envRel_bind rel' real (fun h => by rw [hwx] at h; cases h)
              (fun sw hsw => by
                rw [hwx] at hsw; cases hsw; exact ⟨retW, Lir.env_insert_self .., hraw⟩)
              (fun y _ hne => Lir.env_insert_ne _ _ (Ne.symm hne))
              (himmBind _ _ rel'.raws rel'.imm himmR) hwl tail
        | none =>
          simp only [hwx, hrg] at hk
          obtain ⟨t, stA, htA, hrestA⟩ := run_bind hk
          rw [freshReg_run] at htA; simp only [Except.ok.injEq, Prod.mk.injEq] at htA
          obtain ⟨rfl, rfl⟩ := htA
          obtain ⟨_, stB, hemB, hdeliv⟩ := run_bind hrestA
          rw [emit_run] at hemB; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hemB
          subst hemB
          let stB : St := { st₁ with
            acc := Lir.Stmt.call [st₁.fresh] g las :: st₁.acc,
            fresh := st₁.fresh + 1 }
          have hlB : Labels stB := labels_acc [_] _ hl1
          have hoB : Open stB := open_acc [_] _ ho1
          have htail : (rawDstTail wx x st₁.fresh).run stB = .ok ((), next) := hdeliv
          have hmT : Mono (rawDstTail wx x st₁.fresh) :=
            Mono.bind' (mono_untagWCells _ _) fun _ => by unfold assign; exact Mono.emit' _
          have hCB := (hmT htail hlB hoB).1.ext nextExt
          obtain ⟨blk, hpos, hblk, hstmt⟩ :=
            stmtAt held (.call [st₁.fresh] g las) (st₁.fresh + 1) hCB ho1
          refine .inl ⟨mem₁, bump₁, slots₁, lists₁, c, off + st₁.cur, st₁.acc.length,
            st₁.fresh, las, words, ρl₁, function, blk, hpos, hstar1, hstep,
            by rw [fn]; exact targetLookup, hblk, hstmt, hlas, hslots, hkeep1, ?_⟩
          intro addresses' mem' callers' res retW hslot hfit rel' hwl himmR
          try rw [hrg] at hslot
          try rw [hwx] at hfit
          obtain ⟨n, rfl, hlt⟩ := hfit
          have hrep : NatRep mem' n retW := natRep_of_lit hslot
          obtain ⟨ρl', hstarT, hρx, hkeepT⟩ := rawDst_tail_star (ctx := context) (rest := callers')
            (ρl := ρl₁.insert st₁.fresh retW) targetLookup held htail nextExt hlB hoB
            (Nat.lt_succ_self _) (Lir.env_insert_self ..) hrep hlt
          let afterFrame : Lir.Frame :=
            { fn := source.fn, label := off + next.cur, pos := next.acc.length, env := ρl' }
          refine ⟨afterFrame, rfl, by rw [fn]; simpa [stB] using hstarT, ?_, ?_⟩
          · exact ⟨fd, block, function, starts, off, chunk, next, final,
              lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
              labeled', opened', Nat.le_trans fresh grows.fresh, hbodyNext, rfl, rfl, rfl⟩
          · refine envRel_bind rel' real (fun h => by rw [hwx] at h; cases h)
              (fun sw hsw => by
                rw [hwx] at hsw; cases hsw
                exact ⟨_, hρx, hlt, rfl⟩) (fun y hy hne => ?_)
              (himmBind _ _ rel'.raws rel'.imm himmR) hwl tail
            have hy1 : y < st₁.fresh := Nat.lt_of_lt_of_le hy hsup1
            show ρl'[y]? = ρl₁[y]?
            rw [hkeepT y (by show y < st₁.fresh + 1; omega) hne, Lir.env_insert_ne _ _ (by omega)]
    · cases hf
  · simp only [Rt.NatCells.instrRaw, hnoElide, Bool.false_eq_true, ↓reduceIte] at lowered
    rcases withCoercedArgsSat_runCells lowered with ⟨_, _, _, hf, _⟩ | ⟨_, hco, _, _⟩
    · cases hf
    · exact absurd (coerceCtlSat_some (ρ := source.env) hco hvs fits) (by simp)

/-- **`CellsCursor.step_call`**: `x := g as` under the cell lowering. The code coerces the
operands to `g`'s parameter widths and reaches the call statement with their words (`CellSlots`), or
stops with heap exhaustion. For any word
`retW` the callee returns (`CellSlot` at its result width), the run from the return point reaches,
with no clock step, the cursor of the next instruction with `x` bound to the result. -/
theorem CellsCursor.step_call {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {P : Cfg.Program} {lp : Lir.Program} {ok : Own.Body → Prop}
    (coerce : CoerceCallSpec lp ok R)
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor R P lp source target)
    {addresses : AddressMap} {bound : Nat}
    (rel : CellsEnvRel R W fd addresses bound source target.env)
    (supply : bound ≤ supOf fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId).contains y)
    {x g : Nat} {as : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.call g as)) :: tail)
    (hnoElide : Rt.NatCells.isElidedRcCall R source.fn g as = false)
    (real : x < bound)
    {vs : List Own.RVal} (hvs : Own.evalArgs source.env as = some vs)
    (fits : ArgsFit R source.fn (R.paramWidths g 0) as vs)
    {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat} {context base bump limit : Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (inv : SlowHeap ok H addresses mem ext context base bump limit regionBytes slots lists)
    (callers : List Lir.Frame) :
    (∃ (mem₁ : Memory) (bump₁ : Word) (slots₁ : List Slot) (lists₁ : Nat → List Word)
        (c lbl pos dst : Nat) (las : List Lir.Arg) (words : List Word)
        (ρl₁ : Lir.Env) (function : Lir.Func) (blk : Lir.Block) (hpos : pos < blk.body.size),
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) c
        (Lir.atState mem₁ context target.fn lbl pos ρl₁ callers) ∧
      SlowStep ok H addresses mem H addresses mem₁ ext context base bump₁ limit regionBytes
        slots₁ lists₁ ∧
      lp.funcs[target.fn]? = some function ∧ function.blocks[lbl]? = some blk ∧
      blk.body[pos] = .call [dst] g las ∧ Lir.evalArgs ρl₁ las = some words ∧
      CellSlots addresses (R.paramWidths g 0) vs words ∧
      (∀ y, y < bound → ρl₁[y]? = target.env[y]?) ∧
      ∀ {addresses' : AddressMap} {mem' : Memory} {callers' : List Lir.Frame}
        {res : Own.RVal} {retW : Word},
        CellSlot addresses' (R.retWidth g) res retW →
        RetFit (R.varWidth source.fn x) (R.retWidth g) res →
        CellsEnvRel R W fd addresses' bound source ρl₁ →
        (W.mem source.fn x = true → NatCells.WordLits.IsWord res) →
        (R.wrapSizeId = some g → ImmVal res) →
        ∃ after : Lir.Frame, after.dsts = [] ∧
          Sem.Star (Lir.semStep lp)
            (Lir.atState mem' context target.fn lbl (pos + 1) (ρl₁.insert dst retW) callers') 0
            (Lir.atState mem' context after.fn after.label after.pos after.env callers') ∧
          CellsCursor R P lp { source with rest := tail, env := source.env.insert x res } after ∧
          CellsEnvRel R W fd addresses' bound
            { source with rest := tail, env := source.env.insert x res } after.env) ∨
    FailsHeap lp
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  have _ : CoerceCallSpec lp ok R := coerce
  have hsat := satVals_of_argsFit (H := H) fits (R.satParams g)
  have hres := CellsCursor.step_callSat lookup cursor rel supply hdefs himmT head hnoElide real hvs
    (argsFitSat_of_argsFit fits (R.satParams g)) inv callers
  rw [hsat] at hres
  exact hres

/-! ## The callee of a user function -/

/-- **A user function calls no library function directly.** A function of the program's side
(`userSet`, closed under calls) calls only functions of the program's side, which the library
shares none of (`LibraryOk.sharing`, from `librarySharing`). The callee is a source function:
`ConsumedFromFir` reads a consumed call of an id below `F.size` from the Fir body. -/
theorem callee_user {F : Fir.Program} {slow : Rt.NatCells.NatSlow} {consumed : Cfg.Program}
    (hcons : ConsumedFromFir F consumed)
    (sharing : ∀ f, (NatCells.userSet F slow).contains f = true →
      (NatCells.libSet F slow).contains f = false)
    (closed : NatCells.Closed F (NatCells.userSet F slow))
    {f : Fir.FunId} {cfd : Cfg.Fun} {ffd : Fir.Fun} {b : Cfg.Block} {x g : Nat}
    {as : List Fir.Arg} (hf : (NatCells.userSet F slow).contains f = true)
    (hc : consumed.fun? f = some cfd) (hF : F.fun? f = some ffd) (hb : b ∈ cfd.blocks)
    (hi : Cfg.Instr.bind x (.fir (.call g as)) ∈ b.body) (hg : g < F.size) :
    (NatCells.userSet F slow).contains g = true ∧ (NatCells.libSet F slow).contains g = false :=
  have hu := closed f ffd g hf hF ((hcons f cfd ffd hc hF b hb).1 x g as hi hg)
  ⟨hu, sharing g hu⟩

/-- The callee of a user function is lowered as a user function (`funTables … g = …`). -/
theorem callee_tables {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {g : Nat}
    (hg : (NatCells.libSet F slow).contains g = false) :
    (cellsTablesOf F P pairs slow).slow.library g = false ∧
      funTables (cellsTablesOf F P pairs slow) g = cellsTablesOf F P pairs slow := by
  have hl : (cellsTablesOf F P pairs slow).slow.library g = false := hg
  exact ⟨hl, by simp [funTables, hl]⟩

/-! ## The call and the return -/

/-- **A call statement and the callee's return**: from the call statement, the call enters the
callee (one clock step); a run of the callee to its `ret` (`RetAt`) returns its word into the
call's destination, at the statement after the call. -/
theorem call_return_star {lp : Lir.Program} {mem mem' : Memory} {ctx : Word}
    {fn lbl pos dst g : Nat} {function : Lir.Func} {blk : Lir.Block}
    (hpos : pos < blk.body.size) {las : List Lir.Arg} {ws : List Word} {ρ : Lir.Env}
    {callers : List Lir.Frame} {callee frame : Lir.Frame} {c : Nat} {word : Word}
    (hf : lp.funcs[fn]? = some function) (hb : function.blocks[lbl]? = some blk)
    (hstmt : blk.body[pos] = .call [dst] g las) (hargs : Lir.evalArgs ρ las = some ws)
    (he : Lir.enter lp g ws = some callee)
    (run : Sem.Star (Lir.semStep lp)
      { mem, ctx, stack := callee ::
        { fn, label := lbl, pos := pos + 1, env := ρ, dsts := [dst] } :: callers } c
      { mem := mem', ctx, stack := frame ::
        { fn, label := lbl, pos := pos + 1, env := ρ, dsts := [dst] } :: callers })
    (ret : Rt.Proof.RetAt lp frame word) :
    Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn lbl pos ρ callers) (1 + c)
      (Lir.atState mem' ctx fn lbl (pos + 1) (ρ.insert dst word) callers) := by
  obtain ⟨_, F', lb, la, hF', hlb, hp, ht, hla⟩ := ret
  have h1 := Lir.star_of_step (Lir.step_call (p := lp)
    (fr := { fn, label := lbl, pos, env := ρ }) (mem := mem) (ctx := ctx) (rest := callers)
    hf hb hpos hstmt hargs he)
  have h3 := Lir.star_of_step (Lir.step_ret_caller (p := lp) (fr := frame) (mem := mem')
    (ctx := ctx) (rest' := callers)
    (caller := { fn, label := lbl, pos := pos + 1, env := ρ, dsts := [dst] })
    (ρ := ρ.insert dst word) hF' hlb hp ht (vals := [word]) (by simp [Lir.evalArgs, hla]) rfl)
  simpa [Lir.atState] using (h1.trans run).trans h3

/-! ## A word-defined call destination -/

/-- **A word-defined destination of a source call is the result of a word-returning function**:
`FunOk.bind` allows a call into a member only of a function in `W.rets` or of a packed element
read's wrapper, and the wrappers are numbered after the source functions. -/
theorem call_wordRet {P : Cfg.Program} {l : Native.Layout} {L : Raw.ArrLayout}
    {W : WordDefs.WordDefs} {f : Fir.FunId} {fd : Cfg.Fun}
    (h : NatCells.WordLits.FunOk P l L W f fd) {b : Cfg.Block} (hb : b ∈ fd.blocks)
    {x g : Nat} {as : List Fir.Arg} (hi : Cfg.Instr.bind x (.fir (.call g as)) ∈ b.body)
    (hg : g < l.sourceCount) (hx : W.mem f x = true) : W.ret g = true := by
  have h1 := h.bind b hb x _ hi hx
  simp only [WordDefs.wordRhs, Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exact h1
  · exfalso
    simp only [WordDefs.isPackedGet, List.any_eq_true] at h1
    obtain ⟨pw, -, hpw⟩ := h1
    have := sourceCount_le_arrStaticOpId l (beq_iff_eq.mp hpw)
    omega

end IxCC.Cfg.Rc.Proof.Array.Cells
