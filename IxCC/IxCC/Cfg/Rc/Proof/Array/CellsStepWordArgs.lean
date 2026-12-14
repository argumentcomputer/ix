import IxCC.Cfg.Rc.Proof.Array.CellsInstrTagged
import IxCC.Cfg.Rc.Proof.Array.CellsCoerceLow
import IxCC.Cfg.Rc.Proof.Array.CellsCtlCoerce
import IxCC.Cfg.Rc.Proof.Array.CellsEnvInsert
import IxCC.Cfg.Rc.Proof.Array.CellsRcIncDec

/-! # The operands of a word primitive under the cell lowering

The meaning of a word primitive at `Heap true` (`evalRhs_word`: operands read through `natIn`,
`toNat`'s result placed by `placeNat`, every other result a literal on the same heap), the
`W.mem` clause of a word-defined variable for `Own.Plain.evalRhs` (`FunOk.isWord_of_plainPrim`),
and the operands' code of `Rt.NatCells.instrRaw`'s word case: `toRawLowArgs` (`ofNat`) or
`coerceArgs` at the primitive's width returns operands whenever the model's step succeeds, and
runs to them as raw words (`coerceWordArgs_star`). `ofNat` reads its operand modulo `2^64`, which
`wordSem_mod` shows changes no result. -/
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

/-! ## The meaning of a word primitive -/

/-- A word primitive with a number has no decision. -/
theorem wordSem_notDecision {w : Src.Width} {op : Src.WordOp} {ns : List Nat} {n : Nat}
    (h : Lam.wordSem w op ns = some (.nat n)) : op.isDecision = false := by
  match ns, h with
  | [], h => simp [Lam.wordSem] at h
  | [_], h => exact (Lam.wordSem_one h).2.1
  | [_, _], h => exact (Lam.wordSem_two h).2.1
  | [_, _, _], h => exact (Lam.wordSem_three h).2.1
  | _ :: _ :: _ :: _ :: _, h => simp [Lam.wordSem] at h

/-- The operands of a word primitive other than `ofNat` are below the width's size. -/
theorem wordSem_args_lt {w : Src.Width} {op : Src.WordOp} {ns : List Nat} {n : Nat}
    (h : Lam.wordSem w op ns = some (.nat n)) (hop : op ≠ .ofNat) : ∀ a ∈ ns, a < w.size := by
  match ns, h with
  | [], h => simp [Lam.wordSem] at h
  | [_], h =>
    obtain ⟨-, -, ha, -⟩ := Lam.wordSem_one h
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact ha.resolve_left hop
  | [_, _], h =>
    obtain ⟨-, -, ha, hc, -⟩ := Lam.wordSem_two h
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> assumption
  | [_, _, _], h =>
    obtain ⟨-, -, ha, hc, hd, -⟩ := Lam.wordSem_three h
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> assumption
  | _ :: _ :: _ :: _ :: _, h => simp [Lam.wordSem] at h

theorem width_size_dvd (w : Src.Width) : w.size ∣ 2 ^ 64 := by
  cases w <;> decide

theorem wordSem_ofNat_one (w : Src.Width) (b : Nat) :
    Lam.wordSem w .ofNat [b] = some (.nat (b % w.size)) := by
  simp [Lam.wordSem, Src.WordOp.arity, Src.WordOp.isDecision, Src.WordOp.eval,
    Src.WordResult.val]

/-- **A word primitive reads its operands modulo `2^64`**: `ofNat` because its meaning is the
operand modulo the width's size, which divides `2^64`; every other operation because its operands
are below the width's size. -/
theorem wordSem_mod {w : Src.Width} {op : Src.WordOp} {ns : List Nat} {n : Nat}
    (h : Lam.wordSem w op ns = some (.nat n)) :
    Lam.wordSem w op (ns.map (· % 2 ^ 64)) = some (.nat n) := by
  by_cases hop : op = .ofNat
  · subst hop
    match ns, h with
    | [], h => simp [Lam.wordSem] at h
    | [b], h =>
      rw [wordSem_ofNat_one] at h
      simp only [List.map_cons, List.map_nil]
      rw [wordSem_ofNat_one, Nat.mod_mod_of_dvd _ (width_size_dvd w)]
      exact h
    | [_, _], h => simp [Lam.wordSem, Src.WordOp.arity] at h
    | [_, _, _], h => simp [Lam.wordSem, Src.WordOp.arity] at h
    | _ :: _ :: _ :: _ :: _, h => simp [Lam.wordSem] at h
  · have hid : ns.map (· % 2 ^ 64) = ns :=
      (List.map_congr_left fun a ha => Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
        (wordSem_args_lt h hop a ha) (width_size_le_u64 w))).trans (List.map_id ns)
    rw [hid]
    exact h

theorem listRel_ofNat_mod :
    ∀ ns : List Nat, ListRel (fun n (u : Word) => u.toNat = n) (ns.map (· % 2 ^ 64))
      (ns.map UInt64.ofNat)
  | [] => .nil
  | n :: ns => .cons (by
      first
      | exact UInt64.toNat_ofNat'
      | exact UInt64.toNat_ofNat
      | simp) (listRel_ofNat_mod ns)

/-- **The model's binding of a word primitive** (`Own.Plain.evalRhs` at `Heap true`): its
operands' values and naturals and the word meaning's number; `toNat`'s result is placed by
`placeNat`, every other operation's is the literal, the heap unchanged. -/
theorem evalRhs_word {T : Own.Tables} {ρ : Own.Env} {H H' : Own.Heap true} {w : Src.Width}
    {op : Src.WordOp} {as : List Fir.Arg} {v : Own.RVal}
    (h : Own.Plain.evalRhs T ρ H (.prim (.word w op) as) = .ok (v, H')) :
    ∃ vs ns n, Own.evalArgs ρ as = some vs ∧ Own.Plain.natArgsIn H vs = some ns ∧
      Lam.wordSem w op ns = some (.nat n) ∧
      Own.Plain.evalPrim T H (.word w op) vs = .ok (v, H') ∧
      (op = .toNat → Own.Plain.placeNat H n = (v, H')) ∧
      (op ≠ .toNat → v = .lit (.nat n) ∧ H' = H) := by
  rw [Own.Plain.evalRhs_prim_true T ρ H (op := .word w op) rfl as] at h
  cases hvs : Own.evalArgs ρ as with
  | none =>
    rw [hvs] at h
    cases h
  | some vs =>
    rw [hvs] at h
    have he : Own.Plain.evalPrim T H (.word w op) vs = .ok (v, H') := h
    have h2 := he
    unfold Own.Plain.evalPrim at h2
    cases hns : Own.Plain.natArgsIn H vs with
    | none =>
      simp only [hns] at h2
      cases h2
    | some ns =>
      cases hs : (Lam.Prim.word w op).sem ns with
      | none =>
        simp only [hns, hs] at h2
        cases h2
      | some r =>
        cases r with
        | bool b => exact absurd hs (Lam.wordSem_ne_bool w op ns b)
        | nat n =>
          refine ⟨vs, ns, n, rfl, hns, hs, he, fun hop => ?_, fun hop => ?_⟩
          · subst hop
            exact evalPrim_nat he hns hs rfl
          · have hsc : Own.Plain.scalarImmResult (.word w op) = true := by
              simp only [Own.Plain.scalarImmResult, Bool.not_eq_eq_eq_not, Bool.not_true]
              cases hv : Own.Plain.wordNatValued op with
              | false => rfl
              | true => exact absurd ((Own.Plain.wordNatValued_iff op).1 hv) hop
            simp only [hns, hs, hsc, ↓reduceIte, Sem.Result.ok.injEq, Prod.mk.injEq] at h2
            exact ⟨h2.1.symm, h2.2.symm⟩

/-- A natural placed as a literal is the literal itself, the heap unchanged. -/
theorem placeNat_lit_eq {H H' : Own.Heap true} {n m : Nat}
    (h : Own.Plain.placeNat H n = (.lit (.nat m), H')) : m = n ∧ H' = H := by
  unfold Own.Plain.placeNat at h
  split at h
  · simp only [Prod.mk.injEq, Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · simp [Own.Heap.alloc] at h

/-- **The word clause of a primitive's binding in the big-`Nat` model**: a register the
word-definition check admits (`W.mem`) bound by a primitive that is no array operation holds a
word. The check's `wordRhs` makes the primitive a word operation with a word result (not `toNat`,
no decision), whose value `Own.Plain.evalPrim` gives as a literal below its result width's size. -/
theorem FunOk.isWord_of_plainPrim {P : Cfg.Program} {l : Native.Layout} {L : Raw.ArrLayout}
    {W : WordDefs.WordDefs} {f : Fir.FunId} {fd : Cfg.Fun}
    (hfun : NatCells.WordLits.FunOk P l L W f fd) {b : Cfg.Block} (hb : b ∈ fd.blocks)
    {x : Nat} {op : Lam.Prim} {as : List Fir.Arg}
    (hi : Cfg.Instr.bind x (.fir (.prim op as)) ∈ b.body) (hnarr : op.isArr = false)
    {T : Own.Tables} {ρ : Own.Env} {H H' : Own.Heap true} {v : Own.RVal}
    (he : Own.Plain.evalRhs T ρ H (.prim op as) = .ok (v, H')) :
    W.mem f x = true → NatCells.WordLits.IsWord v := fun hm => by
  rcases NatCells.WordLits.wordRhs_prim (hfun.bind b hb x _ hi hm) with
    ⟨w, wop, rfl, hres⟩ | ⟨aop, rfl⟩
  · have hne : wop ≠ .toNat := by
      rintro rfl
      simp [WordDefs.wordResult] at hres
    obtain ⟨_, _, n, _, _, hsem, _, _, hlit⟩ := evalRhs_word he
    obtain ⟨rfl, -⟩ := hlit hne
    exact ⟨n, Nat.lt_of_lt_of_le (wordSem_lt_resultWidth hsem) (width_size_le_u64 _), rfl⟩
  · cases hnarr

/-! ## The operands -/

/-- A natural's cell word on a `SlowHeap` state is a word `NatRep` relates to the natural. -/
theorem cellWord_natIn_rep {ok : Own.Body → Prop} {H : Own.Heap true} {addresses : AddressMap}
    {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Word} {S : StaticSet}
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S)
    {v : Own.RVal} {n : Nat} {w : Word} (hn : v.natIn H = some n)
    (hcw : CellWord addresses S v w) : NatRep mem n w := by
  rcases hcw with hvw | ⟨k, rfl, hge, hs⟩
  · rcases Rt.Rc.Array.natIn_word inv.ready hvw hn with hsmall |
        ⟨l, refs, slot, cap, limbs, -, -, -, -, -, hwq, hleaf⟩
    · exact .inl hsmall
    · have hge := hleaf.ge
      unfold Own.natCellMin at hge
      exact .inr ⟨hge, limbs, hwq ▸ NatLeafCell.view hleaf⟩
  · simp only [Own.RVal.natIn, Option.some.injEq] at hn
    subst hn
    obtain ⟨limbs, hc⟩ := inv.statics w k hs
    unfold Own.natCellMin at hge
    exact .inr ⟨hge, limbs, hc.view⟩

/-- What an operand of a word primitive denoting `n` gives its coercion: it is not erased, the
layout's promise `RawOperand`, and its register is below `bound`. -/
structure WordArg (f : Fir.FunId) (R : Rt.NatCells.CellTables) (mem : Memory) (ρl : Lir.Env)
    (bound : Nat) (a : Fir.Arg) (n : Nat) : Prop where
  ne : a ≠ .erased
  op : RawOperand f R mem ρl a n
  dom : ∀ y, a = .var y → y < bound

theorem WordArg.agree {f : Fir.FunId} {R : Rt.NatCells.CellTables} {mem : Memory}
    {ρl ρ' : Lir.Env} {bound : Nat} {a : Fir.Arg} {n : Nat} (h : WordArg f R mem ρl bound a n)
    (hag : ∀ y, y < bound → ρ'[y]? = ρl[y]?) : WordArg f R mem ρ' bound a n :=
  ⟨h.ne, h.op.agree fun y hy => hag y (h.dom y hy), h.dom⟩

theorem wordArgs_agree {f : Fir.FunId} {R : Rt.NatCells.CellTables} {mem : Memory}
    {ρl ρ' : Lir.Env} {bound : Nat} (hag : ∀ y, y < bound → ρ'[y]? = ρl[y]?) :
    ∀ {as : List Fir.Arg} {ns : List Nat}, ListRel (WordArg f R mem ρl bound) as ns →
      ListRel (WordArg f R mem ρ' bound) as ns
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons (h.agree hag) (wordArgs_agree hag hs)

theorem wordArgs_ops {f : Fir.FunId} {R : Rt.NatCells.CellTables} {mem : Memory}
    {ρl : Lir.Env} {bound : Nat} :
    ∀ {as : List Fir.Arg} {ns : List Nat}, ListRel (WordArg f R mem ρl bound) as ns →
      ListRel (RawOperand f R mem ρl) as ns
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h.op (wordArgs_ops hs)

theorem wordArgs_mem {f : Fir.FunId} {R : Rt.NatCells.CellTables} {mem : Memory}
    {ρl : Lir.Env} {bound : Nat} :
    ∀ {as : List Fir.Arg} {ns : List Nat}, ListRel (WordArg f R mem ρl bound) as ns →
      ∀ a ∈ as, ∃ n ∈ ns, WordArg f R mem ρl bound a n
  | [], [], .nil => fun _ h => by cases h
  | _ :: _, n :: _, .cons h hs => fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨n, List.mem_cons_self, h⟩
    · obtain ⟨m, hm, hw⟩ := wordArgs_mem hs a ha
      exact ⟨m, List.mem_cons_of_mem _ hm, hw⟩

/-- **An operand's promise from the register relation**: a raw register holds its literal's raw
word, a tagged one its cell word (`NatRep` on a `SlowHeap` state), an immediate-known one an
immediate. -/
theorem wordArg_of {f : Fir.FunId} {R : Rt.NatCells.CellTables} {fd : Cfg.Fun}
    {addresses : AddressMap} {S : StaticSet} {bound : Nat} {ρ : Own.Env} {ρl : Lir.Env}
    (words : CellWords addresses S (OmitW (R.varWidth f) (Fused R.base fd)) bound ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl)
    (himm : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth f) fd) ρ)
    (himmT : ∀ y, R.immVar f y = (Rt.NatCells.immVarsOf (R.varWidth f) fd).contains y)
    {ok : Own.Body → Prop} {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat}
    {ctx base bump limit : Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Word}
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S)
    {a : Fir.Arg} {v : Own.RVal} {n : Nat} (hlive : LiveArg (Fused R.base fd) a)
    (heval : Own.evalArg ρ a = some v) (hn : v.natIn H = some n) :
    WordArg f R mem ρl bound a n where
  ne := by
    rintro rfl
    simp only [Own.evalArg, Option.some.injEq] at heval
    subst heval
    simp [Own.RVal.natIn] at hn
  op :=
    { raw := fun y sw hy hw => by
        subst hy
        obtain ⟨word, hreg, hraw⟩ := raws.word heval hw
        obtain ⟨m, rfl, hlt, rfl⟩ := hraw.lit
        simp only [Own.RVal.natIn, Option.some.injEq] at hn
        subst hn
        exact ⟨hlt, hreg⟩
      tagged := fun y hy hw => by
        subst hy
        have hnot : ¬ OmitW (R.varWidth f) (Fused R.base fd) y := by
          rintro (hf | hr)
          · exact hlive y rfl hf
          · simp [hw] at hr
        obtain ⟨w, hcw, hreg⟩ := words.word heval hnot
        exact ⟨w, hreg, cellWord_natIn_rep inv hn hcw⟩
      imm := fun y hy _ him => by
        subst hy
        have hc : (Rt.NatCells.immVarsOf (R.varWidth f) fd).contains y = true := by
          rw [← himmT]; exact him
        exact (ImmVal.nat (himm y v hc heval) hn).1
      lit := fun m hm => by
        subst hm
        simp only [Own.evalArg, Option.some.injEq] at heval
        subst heval
        simpa [Own.RVal.natIn] using hn }
  dom := fun y hy => by
    subst hy
    exact words.dom heval

theorem wordArgs_of {f : Fir.FunId} {R : Rt.NatCells.CellTables} {fd : Cfg.Fun}
    {addresses : AddressMap} {S : StaticSet} {bound : Nat} {ρ : Own.Env} {ρl : Lir.Env}
    (words : CellWords addresses S (OmitW (R.varWidth f) (Fused R.base fd)) bound ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl)
    (himm : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth f) fd) ρ)
    (himmT : ∀ y, R.immVar f y = (Rt.NatCells.immVarsOf (R.varWidth f) fd).contains y)
    {ok : Own.Body → Prop} {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat}
    {ctx base bump limit : Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Word}
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S) :
    ∀ {as : List Fir.Arg} {vs : List Own.RVal} {ns : List Nat},
      (∀ a ∈ as, LiveArg (Fused R.base fd) a) → Own.evalArgs ρ as = some vs →
      Own.Plain.natArgsIn H vs = some ns → ListRel (WordArg f R mem ρl bound) as ns
  | [], vs, ns, _, hvs, hns => by
    simp only [Own.evalArgs, Option.some.injEq] at hvs
    subst hvs
    simp only [Own.Plain.natArgsIn, Option.some.injEq] at hns
    subst hns
    exact .nil
  | a :: as, vs, ns, hlive, hvs, hns => by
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
            exact .cons (wordArg_of words raws himm himmT inv (hlive a List.mem_cons_self) hva hn)
              (wordArgs_of words raws himm himmT inv
                (fun b hb => hlive b (List.mem_cons_of_mem _ hb)) hvas hns')

/-! ## The operands' code returns operands -/

theorem toRawLow_isSome {f : Fir.FunId} {R : Rt.NatCells.CellTables} {a : Fir.Arg}
    {o : Option Lir.Arg} {st st' : St} (hrun : (Rt.NatCells.toRawLow f R a).run st = .ok (o, st'))
    (hne : a ≠ .erased) : o.isSome = true := by
  cases a with
  | var y =>
    simp only [Rt.NatCells.toRawLow] at hrun
    split at hrun
    · obtain ⟨_, _, _, h2⟩ := run_bind hrun
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      rfl
    · simp only [LowerRaw.toRaw] at hrun
      split at hrun
      · simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at hrun
        obtain ⟨rfl, -⟩ := hrun
        rfl
      · obtain ⟨_, _, _, h2⟩ := run_bind hrun
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h2
        obtain ⟨rfl, -⟩ := h2
        rfl
  | lit l =>
    cases l with
    | nat m =>
      simp only [Rt.NatCells.toRawLow, StateT.run, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, -⟩ := hrun
      rfl
    | str s =>
      simp [Rt.NatCells.toRawLow, LowerRaw.toRaw, StateT.run, throw, throwThe,
        MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at hrun
  | erased => exact absurd rfl hne

theorem toRaw_isSome {f : Fir.FunId} {R : Rt.NatCells.CellTables} {a : Fir.Arg}
    {o : Option Lir.Arg} {st st' : St} (hrun : (Rt.NatCells.toRaw f R a).run st = .ok (o, st'))
    (hne : a ≠ .erased) (hlit : ∀ m, a = .lit (.nat m) → m < 2 ^ 64) : o.isSome = true := by
  cases a with
  | var y =>
    simp only [Rt.NatCells.toRaw] at hrun
    split at hrun
    · obtain ⟨_, _, _, h2⟩ := run_bind hrun
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      rfl
    · simp only [LowerRaw.toRaw] at hrun
      split at hrun
      · simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at hrun
        obtain ⟨rfl, -⟩ := hrun
        rfl
      · obtain ⟨_, _, _, h2⟩ := run_bind hrun
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h2
        obtain ⟨rfl, -⟩ := h2
        rfl
  | lit l =>
    cases l with
    | nat m =>
      have h64 := hlit m rfl
      simp only [Rt.NatCells.toRaw, LowerRaw.toRaw, StateT.run, pure, StateT.pure,
        Except.pure, Except.ok.injEq, Prod.mk.injEq, h64, ↓reduceIte] at hrun
      obtain ⟨rfl, -⟩ := hrun
      rfl
    | str s =>
      simp [Rt.NatCells.toRaw, LowerRaw.toRaw, StateT.run, throw, throwThe,
        MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at hrun
  | erased => exact absurd rfl hne

theorem toRawLowArgs_isSome {f : Fir.FunId} {R : Rt.NatCells.CellTables} :
    ∀ {as : List Fir.Arg} {o : Option (List Lir.Arg)} {st st' : St},
      (Rt.NatCells.toRawLowArgs f R as).run st = .ok (o, st') → (∀ a ∈ as, a ≠ .erased) →
      o.isSome = true
  | [], o, st, st', hrun, _ => by
    simp only [Rt.NatCells.toRawLowArgs, StateT.run, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, -⟩ := hrun
    rfl
  | a :: as, o, st, st', hrun, hne => by
    simp only [Rt.NatCells.toRawLowArgs] at hrun
    obtain ⟨oa, s1, h1, h2⟩ := run_bind hrun
    have hs1 := toRawLow_isSome h1 (hne a List.mem_cons_self)
    cases oa with
    | none => simp at hs1
    | some la =>
      obtain ⟨ob, s2, h3, h4⟩ := run_bind h2
      have hs2 := toRawLowArgs_isSome h3 fun b hb => hne b (List.mem_cons_of_mem _ hb)
      cases ob with
      | none => simp at hs2
      | some las =>
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h4
        obtain ⟨rfl, -⟩ := h4
        rfl

theorem coerceWordArgs_isSome {f : Fir.FunId} {R : Rt.NatCells.CellTables} {w : Src.Width} :
    ∀ {as : List Fir.Arg} {o : Option (List Lir.Arg)} {st st' : St},
      (Rt.NatCells.coerceArgs f R (List.replicate as.length (some w)) as).run st = .ok (o, st') →
      (∀ a ∈ as, a ≠ .erased) → (∀ a ∈ as, ∀ m, a = .lit (.nat m) → m < 2 ^ 64) →
      o.isSome = true
  | [], o, st, st', hrun, _, _ => by
    simp only [Rt.NatCells.coerceArgs, StateT.run, pure,
      StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, -⟩ := hrun
    rfl
  | a :: as, o, st, st', hrun, hne, hlit => by
    simp only [List.length_cons, List.replicate_succ, Rt.NatCells.coerceArgs, List.headD_cons,
      List.tail_cons] at hrun
    obtain ⟨oa, s1, h1, h2⟩ := run_bind hrun
    have hs1 := toRaw_isSome (f := f) (R := R) h1 (hne a List.mem_cons_self)
      (hlit a List.mem_cons_self)
    cases oa with
    | none => simp at hs1
    | some la =>
      obtain ⟨ob, s2, h3, h4⟩ := run_bind h2
      have hs2 := coerceWordArgs_isSome h3 (fun b hb => hne b (List.mem_cons_of_mem _ hb))
        (fun b hb => hlit b (List.mem_cons_of_mem _ hb))
      cases ob with
      | none => simp at hs2
      | some las =>
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h4
        obtain ⟨rfl, -⟩ := h4
        rfl

/-! ## The operands' code -/

/-- **The operands of a word operation other than `ofNat`** (`coerceArgs` at width `w`): on
operands denoting naturals below `2^64` as `RawOperand` describes, the code reaches its end with
their raw words, with no clock step, the memory unchanged and the registers below `st.fresh`
kept. -/
theorem coerceWordArgs_star {f : Fir.FunId} {R : Rt.NatCells.CellTables} {lp : Lir.Program}
    {ctx : Word} {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C) {w : Src.Width}
    {mem : Memory} {rest : List Lir.Frame} :
    ∀ {as : List Fir.Arg} {ns : List Nat} {st st' : St} {las : List Lir.Arg} {ρl : Lir.Env},
    (Rt.NatCells.coerceArgs f R (List.replicate as.length (some w)) as).run st =
      .ok (some las, st') →
    Ext C st' → Labels st → Open st → (∀ a ∈ as, ∀ y, a = .var y → y < st.fresh) →
    ListRel (RawOperand f R mem ρl) as ns → (∀ n ∈ ns, n < 2 ^ 64) →
    ∃ ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧
      Lir.evalArgs ρl' las = some (ns.map UInt64.ofNat) ∧ ∀ la ∈ las, ArgReads st'.fresh la
  | [], ns, st, st', las, ρl, hrun, _, _, _, _, hrel, _ => by
    cases hrel
    simp only [Rt.NatCells.coerceArgs, StateT.run, pure,
      StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨ρl, Sem.Star.refl _, fun _ _ => rfl, rfl, by simp⟩
  | a :: as, ns, st, st', las, ρl, hrun, hC, hl, ho, hr, hrel, h64 => by
    cases hrel with
    | cons hop hrel =>
    simp only [List.length_cons, List.replicate_succ, Rt.NatCells.coerceArgs, List.headD_cons,
      List.tail_cons] at hrun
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
        have h1' : (Rt.NatCells.toRaw f R a).run st = .ok (some la, s₁) := h1
        obtain ⟨hg1, hl1, ho1⟩ := mono_toRaw_cells f R a h1' hl ho
        obtain ⟨hg2, -, -⟩ := mono_coerceArgsCells f R _ as h3 hl1 ho1
        obtain ⟨ρ1, hs1, hk1, he1, hrd1⟩ := (toRaw_star_cells (ctx := ctx) (rest := rest) hF hH
          h1' (hg2.ext hC) hl ho (hr a List.mem_cons_self) hop).1 (h64 _ List.mem_cons_self)
        have hrel' := rawOperands_agree hk1 hrel fun a' ha' => hr a' (List.mem_cons_of_mem _ ha')
        obtain ⟨ρ2, hs2, hk2, he2, hrd2⟩ := coerceWordArgs_star hF hH h3 hC hl1 ho1
          (fun a' ha' y hy => Nat.lt_of_lt_of_le (hr a' (List.mem_cons_of_mem _ ha') y hy)
            hg1.fresh) hrel' fun n hn => h64 n (List.mem_cons_of_mem _ hn)
        refine ⟨ρ2, hs1.trans hs2, fun y hy => (hk2 y (Nat.lt_of_lt_of_le hy hg1.fresh)).trans
          (hk1 y hy), ?_, ?_⟩
        · have he1' : la.eval ρ2 = la.eval ρ1 := arg_eval_agree hk2 hrd1
          simp only [Lir.evalArgs] at he2 ⊢
          simp [List.mapM_cons, he1', he1, he2]
        · intro la' hla'
          rcases List.mem_cons.mp hla' with rfl | hla'
          · intro y hy; exact Nat.lt_of_lt_of_le (hrd1 y hy) hg2.fresh
          · exact hrd2 la' hla'

/--
info: 'IxCC.Cfg.Rc.Proof.Array.Cells.FunOk.isWord_of_plainPrim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Cfg.Rc.Proof.Array.Cells.FunOk.isWord_of_plainPrim

end IxCC.Cfg.Rc.Proof.Array.Cells
