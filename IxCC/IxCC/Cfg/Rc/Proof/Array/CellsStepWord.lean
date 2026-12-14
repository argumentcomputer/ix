import IxCC.Cfg.Rc.Proof.Array.CellsStepWordArgs
import IxCC.Cfg.Rc.Proof.Array.CellsValue
import IxCC.Cfg.Rc.Proof.NatCells.BoxGate

/-! # A word primitive under the cell lowering (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`Rt.NatCells.instrRaw` lowers `x := word w op as` in three parts:

* the operands as raw words: `ofNat`'s through `toRawLowArgs` (a tagged operand's low limb, the
  operand modulo `2^64`), every other operation's through `coerceArgs` at width `w` (`toRaw`,
  whose `untagW` reads a one-limb cell);
* the operation `LowerRaw.wordRawW`;
* the result: into a raw `x` directly; into a tagged `x` through `deliverCells` (`toNat`, whose
  64-bit result from `2^63` on is placed in a counted leaf cell, `checked64Cells`) or
  `LowerRaw.deliverRaw` (a word result, retagged).

`instrRaw_word_sim` is the instruction from a `SlowHeap` state, `CellsCursor.step_word` the same at
a cell-lowering position. The run never takes a `natOverflow` edge: the model's step makes every
operand a natural, below the width's size except `ofNat`'s (`wordSem`), so the operands' code
returns operands (`instrRaw_word_true`) and `untagW` reads a one-limb cell; a 64-bit word result
bound tagged is below `2^63` (`hbox`, the word clause of `NatCells.BoxInstrOk` read on the value).
The only stop is the heap's, when `toNat` allocates a leaf cell. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array (FnsOk)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## The instruction -/

/-- The code of `x := word w op as` after its operands `las`: the operation into a raw `x`;
otherwise into a fresh register, then delivered tagged. -/
def wordInstrBody (f : Fir.FunId) (R : Rt.NatCells.CellTables) (x : VReg) (w : Src.Width)
    (op : Src.WordOp) (las : List Lir.Arg) : M Unit :=
  if (R.varWidth f x).isSome then LowerRaw.wordRawW f x w op las
  else do
    let r ← freshReg
    LowerRaw.wordRawW f r w op las
    if op == .toNat then Rt.NatCells.deliverCells R.leafAlloc x none (op.resultWidth w) (.v r)
    else LowerRaw.deliverRaw x none (op.resultWidth w) (.v r)

theorem mono_wordInstrBody (f : Fir.FunId) (R : Rt.NatCells.CellTables) (x : VReg)
    (w : Src.Width) (op : Src.WordOp) (las : List Lir.Arg) :
    Mono (wordInstrBody f R x w op las) := by
  unfold wordInstrBody
  split
  · exact mono_wordRawW f x w op las
  · exact Mono.bind' Mono.freshReg' fun r =>
      Mono.bind' (mono_wordRawW f r w op las) fun _ => by
        split
        · exact mono_deliverCells _ x none _ (.v r)
        · exact mono_deliverRaw x none _ (.v r)

/-- **The cell lowering of a word primitive**: the operands' code, then `false` when it gives no
operands, otherwise `wordInstrBody` and `true`. -/
theorem instrRaw_word_split {f : Fir.FunId} {R : Rt.NatCells.CellTables} {x : VReg}
    {w : Src.Width} {op : Src.WordOp} {as : List Fir.Arg} {st st' : St} {b : Bool}
    (hrun : (Rt.NatCells.instrRaw f R (.bind x (.fir (.prim (.word w op) as)))).run st =
      .ok (b, st')) :
    ∃ o st₁, (if op == .ofNat then Rt.NatCells.toRawLowArgs f R as
        else Rt.NatCells.coerceArgs f R (List.replicate as.length (some w)) as).run st =
        .ok (o, st₁) ∧
      ((o = none ∧ b = false) ∨
        ∃ las, o = some las ∧ b = true ∧
          (wordInstrBody f R x w op las).run st₁ = .ok ((), st')) := by
  simp only [Rt.NatCells.instrRaw] at hrun
  by_cases hof : (op == Src.WordOp.ofNat) = true
  all_goals
    simp only [hof, ↓reduceIte, Bool.false_eq_true] at hrun ⊢
    obtain ⟨o, st₁, h1, h2⟩ := run_bind hrun
    refine ⟨o, st₁, h1, ?_⟩
    cases o with
    | none =>
      obtain ⟨_, _, _, hp⟩ := run_bind h2
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hp
      exact .inl ⟨rfl, hp.1.symm⟩
    | some las =>
      refine .inr ⟨las, rfl, ?_⟩
      unfold wordInstrBody
      by_cases hw : (R.varWidth f x).isSome = true
      · simp only [hw, ↓reduceIte] at h2 ⊢
        obtain ⟨_, s2, hm, hp⟩ := run_bind h2
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact ⟨rfl, hm⟩
      · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
        obtain ⟨r, s1, hr, h3⟩ := run_bind h2
        obtain ⟨_, s2, hwr, h4⟩ := run_bind h3
        by_cases hc : (op == Src.WordOp.toNat) = true
        · simp only [hc, ↓reduceIte] at h4 ⊢
          obtain ⟨_, s3, hd, hp⟩ := run_bind h4
          simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          exact ⟨rfl, run_bind_of hr (run_bind_of hwr hd)⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h4 ⊢
          obtain ⟨_, s3, hd, hp⟩ := run_bind h4
          simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          exact ⟨rfl, run_bind_of hr (run_bind_of hwr hd)⟩

/-- Every operand of a primitive the model evaluates denotes a natural of `ns`. -/
theorem natArgs_mem {ρ : Own.Env} {H : Own.Heap true} :
    ∀ {as : List Fir.Arg} {vs : List Own.RVal} {ns : List Nat},
      Own.evalArgs ρ as = some vs → Own.Plain.natArgsIn H vs = some ns →
      ∀ a ∈ as, ∃ v n, Own.evalArg ρ a = some v ∧ v.natIn H = some n ∧ n ∈ ns
  | [], _, _, _, _ => fun _ h => by cases h
  | a :: as, vs, ns, hvs, hns => by
    simp only [Own.evalArgs] at hvs
    cases hva : Own.evalArg ρ a with
    | none => simp [hva] at hvs
    | some v =>
      cases hvas : Own.evalArgs ρ as with
      | none => simp [hva, hvas] at hvs
      | some vs' =>
        simp only [hva, hvas, Option.some.injEq] at hvs
        subst hvs
        cases hn : v.natIn H with
        | none => simp [Own.Plain.natArgsIn, hn] at hns
        | some n =>
          cases hns' : Own.Plain.natArgsIn H vs' with
          | none => simp [Own.Plain.natArgsIn, hn, hns'] at hns
          | some ns' =>
            simp only [Own.Plain.natArgsIn, hn, hns', Option.some.injEq] at hns
            subst hns
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · exact ⟨v, n, hva, hn, List.mem_cons_self⟩
            · obtain ⟨u, m, h1, h2, h3⟩ := natArgs_mem hvas hns' b hb
              exact ⟨u, m, h1, h2, List.mem_cons_of_mem _ h3⟩

/-- **The operands' code of a word primitive returns operands** whenever the model evaluates the
primitive: the cell lowering's `false` (`fail natOverflow`) never happens for it. -/
theorem instrRaw_word_true {f : Fir.FunId} {R : Rt.NatCells.CellTables} {x : VReg}
    {w : Src.Width} {op : Src.WordOp} {as : List Fir.Arg} {st st' : St} {b : Bool}
    (hrun : (Rt.NatCells.instrRaw f R (.bind x (.fir (.prim (.word w op) as)))).run st =
      .ok (b, st'))
    {T : Own.Tables} {ρ : Own.Env} {H H' : Own.Heap true} {v : Own.RVal}
    (heval : Own.Plain.evalRhs T ρ H (.prim (.word w op) as) = .ok (v, H')) : b = true := by
  obtain ⟨vs, ns, n, hvs, hns, hsem, -, -, -⟩ := evalRhs_word heval
  have hne : ∀ a ∈ as, a ≠ .erased := fun a ha h => by
    subst h
    obtain ⟨u, m, hu, hm, -⟩ := natArgs_mem hvs hns _ ha
    simp only [Own.evalArg, Option.some.injEq] at hu
    subst hu
    simp [Own.RVal.natIn] at hm
  obtain ⟨o, st₁, hco, hcase⟩ := instrRaw_word_split hrun
  have hsome : o.isSome = true := by
    by_cases hof : op = .ofNat
    · subst hof
      simp only [beq_self_eq_true, ↓reduceIte] at hco
      exact toRawLowArgs_isSome hco hne
    · have hb' : (op == Src.WordOp.ofNat) = false := by simpa using hof
      simp only [hb', Bool.false_eq_true, ↓reduceIte] at hco
      refine coerceWordArgs_isSome hco hne fun a ha m hm => ?_
      subst hm
      obtain ⟨u, k, hu, hk, hkn⟩ := natArgs_mem hvs hns _ ha
      simp only [Own.evalArg, Option.some.injEq] at hu
      subst hu
      simp only [Own.RVal.natIn, Option.some.injEq] at hk
      subst hk
      exact Nat.lt_of_lt_of_le (wordSem_args_lt hsem hof _ hkn) (width_size_le_u64 w)
  rcases hcase with ⟨rfl, -⟩ | ⟨_, _, hb, _⟩
  · simp at hsome
  · exact hb

/-- **A word primitive into `x` under the cell lowering**, from the register relation and a
`SlowHeap` state. The run of the instruction's code reaches its end with a `SlowStep` from `H` to
the model's heap after the binding, the register relation with `x` bound to the model's value `v`,
every register below the starting `fresh` other than `x` kept, and `x` holding `v`'s word at its
width (`CellSlot`); or, when `toNat` places a 64-bit natural from `2^63` on in a counted leaf
cell, it may stop with `.heap`.

Outside premises: the leaf allocator (`halloc`, `hfns`); a raw `x` receives a literal
(`hfit`); a 64-bit word result bound tagged is below `2^63` (`hbox`, the word clause of
`NatCells.BoxInstrOk` on the value; `wordBox_of_shapes` gives it). -/
theorem instrRaw_word_sim {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs} {fd : Cfg.Fun}
    {Q : Cfg.Program} {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk Q lay L W f fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    {blk : Cfg.Block} (hb : blk ∈ fd.blocks) {x : VReg} {w : Src.Width} {op : Src.WordOp}
    {as : List Fir.Arg} (hi : Cfg.Instr.bind x (.fir (.prim (.word w op) as)) ∈ blk.body)
    {st st' : St}
    (hrun : (Rt.NatCells.instrRaw f R (.bind x (.fir (.prim (.word w op) as)))).run st =
      .ok (true, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) {bound : Nat} (hsup : bound ≤ st.fresh)
    (hx : x < bound)
    {t : Rt.Rc.Array.Ops.Fns} (halloc : R.leafAlloc = some t.alloc)
    (hfns : FnsOk lp t (.packed .w64))
    {ok : Own.Body → Prop} (hnat : ∀ m, ok (Own.natBody m))
    {addresses : AddressMap} {S : StaticSet} {fr : Cfg.Frame} {ρl : Lir.Env}
    {H H' : Own.Heap true} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (hfn : fr.fn = f) (rel : CellsEnvRel R W fd addresses S bound fr ρl)
    (himmT : ∀ y, R.immVar f y = (Rt.NatCells.immVarsOf (R.varWidth f) fd).contains y)
    (hlive : ∀ a ∈ as, LiveArg (Fused R.base fd) a)
    {v : Own.RVal}
    (heval : Own.Plain.evalRhs (ownTables R.base) fr.env H (.prim (.word w op) as) =
      .ok (v, H'))
    (hlocs : ∀ y l, fr.env.get? y = some (.loc l) → ∃ rc m b, H.cell? l = some (.live rc m b))
    (hfit : WantFit (R.varWidth f x) v)
    (hbox : WordDefs.wordResult op = true → op.resultWidth w = .w64 → R.varWidth f x = none →
      ∀ n, v = .lit (.nat n) → n < 2 ^ 63)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S)
    (rest : List Lir.Frame) :
    (∃ mem' addresses' bump' slots' lists' S' ρl' c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      SlowStep ok H addresses mem S H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [v])
        ctx base bump' limit regionBytes slots' lists' S' ∧
      (∀ rs, CellsEnvRel R W fd addresses' S' bound
        { fr with rest := rs, env := fr.env.insert x v } ρl') ∧
      (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]?) ∧
      ∃ u, ρl'[x]? = some u ∧ CellSlot addresses' S' (R.varWidth f x) v u) ∨
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) (clock + c)
      (.resource .heap) := by
  subst hfn
  obtain ⟨vs, ns, n, hvs, hns, hsem, hep, htoNat, hnotNat⟩ := evalRhs_word heval
  have hargs := wordArgs_of (mem := mem) rel.words rel.raws rel.imm himmT inv hlive hvs hns
  have hnlt : n < (op.resultWidth w).size := wordSem_lt_resultWidth hsem
  have hn64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le hnlt (width_size_le_u64 _)
  have hsemM : (Lam.Prim.word w op).sem (ns.map (· % 2 ^ 64)) = some (.nat n) :=
    wordSem_mod hsem
  have hval : BindsVal (ownTables R.base) fr.env H (.fir (.prim (.word w op) as)) v :=
    fun _ => ⟨vs, H', hvs, hep⟩
  have hwl := FunOk.isWord_of_plainPrim hfun hb hi rfl heval
  obtain ⟨o, st₁, hco, hcase⟩ := instrRaw_word_split hrun
  rcases hcase with ⟨_, hfalse⟩ | ⟨las, rfl, -, hbody⟩
  · cases hfalse
  have hdomF : ∀ a ∈ as, ∀ y, a = .var y → y < st.fresh := fun a ha y hy => by
    obtain ⟨m, -, hw⟩ := wordArgs_mem hargs a ha
    exact Nat.lt_of_lt_of_le (hw.dom y hy) hsup
  have hops : Grows st st₁ ∧ Labels st₁ ∧ Open st₁ ∧ ∃ ρl₁,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st₁.cur) st₁.acc.length ρl₁ rest) ∧
      (∀ y, y < st.fresh → ρl₁[y]? = ρl[y]?) ∧
      Lir.evalArgs ρl₁ las = some (ns.map UInt64.ofNat) ∧ ∀ la ∈ las, ArgReads st₁.fresh la := by
    by_cases hof : op = .ofNat
    · subst hof
      simp only [beq_self_eq_true, ↓reduceIte] at hco
      obtain ⟨hg1, hl1, ho1⟩ := mono_toRawLowArgs fr.fn R as hco hl ho
      have hC1 : Ext C st₁ := (mono_wordInstrBody _ R x w _ las hbody hl1 ho1).1.ext hC
      exact ⟨hg1, hl1, ho1, toRawLowArgs_star hF hH hco hC1 hl ho hdomF (wordArgs_ops hargs)⟩
    · have hb' : (op == Src.WordOp.ofNat) = false := by simpa using hof
      simp only [hb', Bool.false_eq_true, ↓reduceIte] at hco
      obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgsCells fr.fn R _ as hco hl ho
      have hC1 : Ext C st₁ := (mono_wordInstrBody _ R x w op las hbody hl1 ho1).1.ext hC
      exact ⟨hg1, hl1, ho1, coerceWordArgs_star hF hH hco hC1 hl ho hdomF (wordArgs_ops hargs)
        fun m hm => Nat.lt_of_lt_of_le (wordSem_args_lt hsem hof m hm) (width_size_le_u64 w)⟩
  obtain ⟨hg1, hl1, ho1, ρl₁, hstar1, hkeep1, hargs1, hreads1⟩ := hops
  have hsup1 : bound ≤ st₁.fresh := Nat.le_trans hsup hg1.fresh
  have hfresh1 : st.fresh ≤ st₁.fresh := hg1.fresh
  unfold wordInstrBody at hbody
  cases hwx : R.varWidth fr.fn x with
  | some sw =>
    simp only [hwx, Option.isSome_some, ↓reduceIte] at hbody
    rw [hwx] at hfit
    obtain ⟨m, hvm, hm⟩ := hfit
    have hlitv : v = .lit (.nat n) ∧ H' = H := by
      by_cases hop : op = .toNat
      · have h := htoNat hop
        rw [hvm] at h
        obtain ⟨hmn, hH'⟩ := placeNat_lit_eq h
        subst hmn
        exact ⟨hvm, hH'⟩
      · exact hnotNat hop
    obtain ⟨rfl, rfl⟩ := hlitv
    have hmn : m = n := by
      simp only [Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at hvm
      exact hvm.symm
    subst hmn
    have hnsw : m < sw.size := by
      by_cases h64 : sw = .w64
      · subst h64
        exact hn64
      · exact hm h64
    obtain ⟨c, ρl', u, hstar2, hun, hxu, hkeep2⟩ :=
      wordRawW_core (sup := st₁.fresh) hF hH hbody hC hl1 ho1 (Nat.le_refl _)
        (Nat.lt_of_lt_of_le hx hsup1) ρl₁ mem rest (ns.map (· % 2 ^ 64))
        (ns.map UInt64.ofNat) m hargs1 (listRel_ofNat_mod ns) hreads1 hsemM
    have hraw : RawValW sw (.lit (.nat m)) u := RawValW.of_toNat hun hnsw
    have hkeepAll : ∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]? := fun y hy hyx =>
      (hkeep2 y (Nat.lt_of_lt_of_le hy hfresh1) hyx).trans (hkeep1 y hy)
    have hext : (fun k => ext k + Own.Rc.refsIn k [Own.RVal.lit (.nat m)]) = ext :=
      funext fun k => by simp [Own.Rc.refsIn]
    refine .inl ⟨mem, addresses, bump, slots, lists, S, ρl', 0 + c, hstar1.trans hstar2,
      hext ▸ SlowStep.refl inv, fun rs => ?_, hkeepAll, u, hxu, ?_⟩
    · exact rel.bind_of hdefs hb hi hval hx (fun hD => (hD (omitW_of_raw hwx)).elim)
        (fun w' hw' => by rw [hwx] at hw'; cases hw'; exact ⟨u, hxu, hraw⟩)
        (fun y hy hyx => hkeepAll y (Nat.lt_of_lt_of_le hy hsup) hyx) (fun _ _ _ => rfl)
        (fun _ _ h => h) hwl rs
    · exact hraw
  | none =>
    simp only [hwx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hbody
    obtain ⟨r, stA, hrA, hrestA⟩ := run_bind hbody
    have hfrA : freshReg.run st₁ = .ok (st₁.fresh, { st₁ with fresh := st₁.fresh + 1 }) := rfl
    rw [hfrA] at hrA
    simp only [Except.ok.injEq, Prod.mk.injEq] at hrA
    obtain ⟨rfl, rfl⟩ := hrA
    obtain ⟨_, stB, hwordB, hdeliv⟩ := run_bind hrestA
    have hlA : Labels { st₁ with fresh := st₁.fresh + 1 } := labels_acc [] _ hl1
    have hoA : Open { st₁ with fresh := st₁.fresh + 1 } := open_acc [] _ ho1
    obtain ⟨hgB, hlB, hoB⟩ := mono_wordRawW fr.fn st₁.fresh w op las hwordB hlA hoA
    have hfreshB : st₁.fresh + 1 ≤ stB.fresh := hgB.fresh
    have hgD : Grows stB st' := by
      split at hdeliv
      · exact (mono_deliverCells _ x none _ (.v st₁.fresh) hdeliv hlB hoB).1
      · exact (mono_deliverRaw x none _ (.v st₁.fresh) hdeliv hlB hoB).1
    have hCB : Ext C stB := hgD.ext hC
    obtain ⟨c, ρlB, u, hstarW, hun, hρr, hkeepW⟩ :=
      wordRawW_core (ctx := ctx) (sup := st₁.fresh + 1) hF hH hwordB hCB hlA hoA
        (Nat.le_refl _) (Nat.lt_succ_self _) ρl₁ mem rest (ns.map (· % 2 ^ 64))
        (ns.map UInt64.ofNat) n hargs1 (listRel_ofNat_mod ns)
        (fun la hla y hy => Nat.lt_succ_of_lt (hreads1 la hla y hy)) hsemM
    have hkeepB : ∀ y, y < st.fresh → ρlB[y]? = ρl[y]? := fun y hy =>
      (hkeepW y (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hy hfresh1))
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le hy hfresh1))).trans (hkeep1 y hy)
    by_cases halloc64 : op = .toNat ∧ w = .w64
    · obtain ⟨rfl, rfl⟩ := halloc64
      simp only [beq_self_eq_true, ↓reduceIte] at hdeliv
      rw [show Src.WordOp.resultWidth Src.Width.w64 Src.WordOp.toNat = .w64 from rfl,
        deliverCells_checked, halloc] at hdeliv
      have hrd : ArgReads stB.fresh (.v st₁.fresh) := fun y hy => by
        cases hy
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hfreshB
      rcases checked64Cells_counted_star hF hH hfns hdeliv hC hlB hrd hρr hnat inv rest with
        ⟨uw, mem'', v', H'', a'', b'', sl'', li'', S'', ρl', c2, hstar2, hxuw, hkeep2, hpl, hss,
          hvw, -, -⟩ | ⟨c2, hheap⟩
      · rw [hun, htoNat rfl] at hpl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpl
        have haddr : ∀ y l, fr.env.get? y = some (.loc l) → a'' l = addresses l := fun y l hy =>
          let ⟨rc, m, b', hc⟩ := hlocs y l hy
          hss.addrs l rc m b' hc
        have hkeepAll : ∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]? := fun y hy hyx =>
          (hkeep2 y (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy hfresh1)
            (Nat.le_trans (Nat.le_succ _) hfreshB)) hyx).trans (hkeepB y hy)
        refine .inl ⟨mem'', a'', b'', sl'', li'', S'', ρl', 0 + c + c2,
          (hstar1.trans hstarW).trans hstar2, hss, fun rs => ?_, hkeepAll, uw, hxuw, ?_⟩
        · exact rel.bind_of hdefs hb hi hval hx (fun _ => ⟨uw, .inl hvw, hxuw⟩)
            (fun w' hw' => by rw [hwx] at hw'; cases hw')
            (fun y hy hyx => hkeepAll y (Nat.lt_of_lt_of_le hy hsup) hyx) haddr hss.statics
            hwl rs
        · exact .inl hvw
      · refine .inr ⟨c2 + (0 + c), fun clock => ?_⟩
        rw [← Nat.add_assoc]
        exact Sem.Reaches.star (hstar1.trans hstarW) (hheap clock)
    · obtain ⟨ρl', wd, hstar2, hxwd, hvw, hk2, hv, hH'⟩ : ∃ (ρl' : Lir.Env) (wd : Word),
          Sem.Star (Lir.semStep lp)
            (Lir.atState mem ctx fn (off + stB.cur) stB.acc.length ρlB rest) 0
            (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
          ρl'[x]? = some wd ∧ valueWord addresses (.lit (.nat n)) = some wd ∧
          (∀ y, y ≠ x → ρl'[y]? = ρlB[y]?) ∧ v = .lit (.nat n) ∧ H' = H := by
        by_cases hop : op = .toNat
        · subst hop
          have hw : w ≠ .w64 := fun h => halloc64 ⟨rfl, h⟩
          simp only [beq_self_eq_true, ↓reduceIte] at hdeliv
          have hnw : n < w.size := hnlt
          obtain ⟨ρl', wd, hs, hx', hslot, hk⟩ := deliverCells_raw_star
            (ctx := ctx) (addresses := addresses)
            (mem := mem) (rest := rest) hF hH hdeliv (fun h => hw h.2) hC hlB hoB hρr hun hnw
            (fun _ h => by cases h)
          have hsmall : n < 2 ^ 63 := Nat.lt_of_lt_of_le hnw (by
            cases w with
            | w64 => exact absurd rfl hw
            | _ => decide)
          have hpl := htoNat rfl
          rw [placeNat_small H hsmall] at hpl
          simp only [Prod.mk.injEq] at hpl
          exact ⟨ρl', wd, hs, hx', hslot, hk, hpl.1.symm, hpl.2.symm⟩
        · have hb' : (op == Src.WordOp.toNat) = false := by simpa using hop
          simp only [hb', Bool.false_eq_true, ↓reduceIte] at hdeliv
          rcases deliverRaw_run (ctx := ctx) (addresses := addresses) (mem := mem) (rest := rest)
              hF hH hdeliv
              hC hlB hoB hρr hun hnlt (fun _ h => by cases h) with
            ⟨ρl', wd, hs, hx', hslot, hk⟩ | ⟨-, hw64, hge, -⟩
          · obtain ⟨hv, hH'⟩ := hnotNat hop
            exact ⟨ρl', wd, hs, hx', hslot, hk, hv, hH'⟩
          · exfalso
            have hres : WordDefs.wordResult op = true := by
              simp [WordDefs.wordResult, wordSem_notDecision hsem, hop]
            have := hbox hres hw64 hwx n (hnotNat hop).1
            omega
      subst hv
      subst hH'
      have hext : (fun k => ext k + Own.Rc.refsIn k [Own.RVal.lit (.nat n)]) = ext :=
        funext fun k => by simp [Own.Rc.refsIn]
      have hkeepAll : ∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]? :=
        fun y hy hyx => (hk2 y hyx).trans (hkeepB y hy)
      refine .inl ⟨mem, addresses, bump, slots, lists, S, ρl', 0 + c + 0,
        (hstar1.trans hstarW).trans hstar2, hext ▸ SlowStep.refl inv, fun rs => ?_, hkeepAll,
        wd, hxwd, ?_⟩
      · exact rel.bind_of hdefs hb hi hval hx (fun _ => ⟨wd, .inl hvw, hxwd⟩)
          (fun w' hw' => by rw [hwx] at hw'; cases hw')
          (fun y hy hyx => hkeepAll y (Nat.lt_of_lt_of_le hy hsup) hyx) (fun _ _ _ => rfl)
          (fun _ _ h => h) hwl rs
      · exact .inl hvw

/-- **`hbox` from the boxing gate and the shape state.** When `NatCells.wordBoxingRefusal`
refuses nothing, a word primitive whose 64-bit word result is bound tagged has a register shape
below `natLt (2^63)` (`NatCells.wordBoxingRefusal_sound`, the word clause of
`NatCells.BoxInstrOk`); a value related to that shape is then below `2^63`
(`ValOk_of_den_natLt_cells`). -/
theorem wordBox_of_shapes {F : Fir.Program} {P : Cfg.Program} {R : Rt.LowerRaw.RawTables}
    {L : Raw.ArrLayout} {W : WordDefs.WordDefs} {nf : Nat}
    (hgate : NatCells.wordBoxingRefusal F R L W P nf = none)
    {f : Fir.FunId} {fd : Cfg.Fun} {ffd : Fir.Fun} (hf : f < nf) (hP : P.fun? f = some fd)
    (hF : F.fun? f = some ffd) {blk : Cfg.Block} (hb : blk ∈ fd.blocks)
    {x : VReg} {w : Src.Width} {op : Src.WordOp} {as : List Fir.Arg}
    (hi : Cfg.Instr.bind x (.fir (.prim (.word w op) as)) ∈ blk.body)
    {cert : Fir.Shape.ShapeCert} {H : Own.Heap true} {v : Own.RVal} {fv : Fir.Val}
    (hden : Own.Proof.Den H v fv)
    (hv : Fir.Shape.ValOk cert Fir.Shape.arrEnc
      ((NatCells.regShapes L f ffd).getD x .any) fv) :
    WordDefs.wordResult op = true → op.resultWidth w = .w64 → R.varWidth f x = none →
      ∀ n, v = .lit (.nat n) → n < 2 ^ 63 := by
  intro hres hw64 hraw n hvn
  have hbox : NatCells.BoxInstrOk R L (NatCells.regShapes L f ffd) W f
      (.bind x (.fir (.prim (.word w op) as))) :=
    (NatCells.wordBoxingRefusal_sound hgate f hf fd ffd hP hF blk hb).1 _ hi
  have hle : ((NatCells.regShapes L f ffd).getD x .any).le (.natLt (2 ^ 63)) = true :=
    hbox hres hw64 hraw
  obtain ⟨m, hm, hin, -⟩ := ValOk_of_den_natLt_cells hden hv hle
  subst hvn
  simp only [Own.RVal.natIn, Option.some.injEq] at hin
  omega

/-! ## At a cell-lowering position -/

/-- **`CellsCursor.step_word`**: `x := word w op as` at a cell-lowering position. The run reaches
the cursor of the next instruction with `x` bound to the model's value, a `SlowStep` of the heap
and the register relation, or stops with heap exhaustion. The premises are
`instrRaw_word_sim`'s; the code's `false` return is excluded by the model's step
(`instrRaw_word_true`). -/
theorem CellsCursor.step_word {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {P : Cfg.Program} {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    {fd : Cfg.Fun} (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor R P lp source target)
    {Q : Cfg.Program} {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk Q lay L W source.fn fd)
    {addresses : AddressMap} {S : StaticSet} {bound : Nat}
    (rel : CellsEnvRel R W fd addresses S bound source target.env)
    (supply : bound ≤ supOf fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd).contains y)
    {x : VReg} {w : Src.Width} {op : Src.WordOp} {as : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.prim (.word w op) as)) :: tail)
    (real : x < bound)
    {t : Rt.Rc.Array.Ops.Fns} (halloc : R.leafAlloc = some t.alloc)
    (hfns : FnsOk lp t (.packed .w64))
    {ok : Own.Body → Prop} (hnat : ∀ m, ok (Own.natBody m))
    {H H' : Own.Heap true} {v : Own.RVal}
    (heval : Own.Plain.evalRhs (ownTables R.base) source.env H (.prim (.word w op) as) =
      .ok (v, H'))
    (hlocs : ∀ y l, source.env.get? y = some (.loc l) →
      ∃ rc m b, H.cell? l = some (.live rc m b))
    (hfit : WantFit (R.varWidth source.fn x) v)
    (hbox : WordDefs.wordResult op = true → op.resultWidth w = .w64 →
      R.varWidth source.fn x = none → ∀ n, v = .lit (.nat n) → n < 2 ^ 63)
    {mem : Memory} {ext : Nat → Nat} {context base bump limit : Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Word}
    (inv : SlowHeap ok H addresses mem ext context base bump limit regionBytes slots lists S)
    (callers : List Lir.Frame) :
    (∃ mem' addresses' bump' slots' lists' S', ∃ after : Lir.Frame, ∃ c,
      after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) c
        (Lir.atState mem' context after.fn after.label after.pos after.env callers) ∧
      CellsCursor R P lp { source with rest := tail, env := source.env.insert x v } after ∧
      SlowStep ok H addresses mem S H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [v])
        context base bump' limit regionBytes slots' lists' S' ∧
      CellsEnvRel R W fd addresses' S' bound
        { source with rest := tail, env := source.env.insert x v } after.env ∧
      ∃ u, after.env[x]? = some u ∧ CellSlot addresses' S' (R.varWidth source.fn x) v u) ∨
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
  have hblockMem : block ∈ fd.blocks := List.mem_of_getElem? blockLookup
  have hinstrMem : Cfg.Instr.bind x (.fir (.prim (.word w op) as)) ∈ block.body := by
    rw [← body]; simp
  have unfused : (fusable R.base (useCounts fd) block).isSome = true → tail ≠ [] := by
    intro someFused empty; subst tail
    obtain ⟨⟨init, cond, left, right⟩, fused⟩ := Option.isSome_iff_exists.1 someFused
    obtain ⟨_, op', _, _, equal, _, hcmp, _⟩ := fused_last fused body
    simp only [Cfg.Instr.bind.injEq, Own.Rhs.fir.injEq, Fir.Rhs.prim.injEq] at equal
    obtain ⟨_, rfl, _⟩ := equal
    simp [compareOf] at hcmp
  obtain ⟨b₁, next, lowered, hk⟩ := restCells_cons lowering unfused
  have hb₁ : b₁ = true := instrRaw_word_true lowered heval
  subst hb₁
  obtain ⟨_, rest⟩ := hk.resolve_right fun ⟨h, _⟩ => Bool.noConfusion h
  obtain ⟨grows, labeled', opened'⟩ := mono_instrCells lowered labeled opened
  have nextExt : Ext chunk next := (restCells_grows rest labeled' opened').ext extension
  rcases instrRaw_word_sim targetLookup held hfun hdefs hblockMem hinstrMem lowered nextExt
      labeled opened hsup real halloc hfns hnat rfl rel himmT hlive heval hlocs hfit hbox inv
      callers with
    ⟨mem', a', b', sl', li', S', ρl', c, hstar, hss, hrel, -, u, hxu, hslot⟩ | ⟨c, hheap⟩
  · refine .inl ⟨mem', a', b', sl', li', S',
      { fn := source.fn, label := off + next.cur, pos := next.acc.length, env := ρl' }, c, rfl,
      ?_, ?_, hss, hrel tail, u, hxu, hslot⟩
    · rw [fn, label, pos]
      exact hstar
    · exact ⟨fd, block, function, starts, off, chunk, next, final,
        lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
        labeled', opened', Nat.le_trans fresh grows.fresh,
        ⟨pre ++ [.bind x (.fir (.prim (.word w op) as))], by simpa using body⟩, rfl, rfl, rfl⟩
  · right
    rw [fn, label, pos]
    exact failsHeap_of_reaches (hheap 0)



/--
info: 'IxCC.Cfg.Rc.Proof.Array.Cells.wordBox_of_shapes' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Cfg.Rc.Proof.Array.Cells.wordBox_of_shapes

/--
info: 'IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_word_true' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_word_true

/--
info: 'IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_word_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_word_sim

/--
info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_word

end IxCC.Cfg.Rc.Proof.Array.Cells
