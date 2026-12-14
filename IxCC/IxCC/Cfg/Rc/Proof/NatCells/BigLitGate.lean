import IxCC.Cfg.Rc.Proof.NatCells.LibraryGate
import IxCC.Rt.Proof.Block

/-! # The big-literal check as a proposition

`NatCells.bigLitRefusal` read positively (`NoTaggedBigLit`): on every block of every checked
function, no operand the lowering coerces tagged (`instrSites`, `termSites`) is a literal from
`2^63` on. Then `Rt.NatCells.natLitCells` coerces each such literal to its immediate
(`natLitCells_small_of_gate`); a coercion that succeeds is one by itself (`natLitCells_ok`). Each
coercion site meets the premise its simulation takes:
the operands of a primitive lowered tagged and not folded (`InstrLitOk.prim`), of a comparison
read tagged, fused or not (`InstrLitOk.compare`, `NoTaggedBigLit.fused`), of a constructor
(`InstrLitOk.alloc`), a copy (`InstrLitOk.arg`), and the arguments of calls, edges, returns and
tail calls by position (`small_of_bigLitTagged`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.NatCells

/-- The clause `bigLitRefusedInstr` checks at instruction `i` of `f`. -/
def InstrLitOk (R : Rt.NatCells.CellTables) (f : Fir.FunId) (i : Cfg.Instr) : Prop :=
  Rt.NatCells.bigLitTagged (instrSites R f i).1 (instrSites R f i).2 = false

/-- The clause `bigLitRefusedTerm` checks at the terminator `t` of a block of `f`. -/
def TermLitOk (R : Rt.NatCells.CellTables) (f : Fir.FunId) (t : Cfg.Term) : Prop :=
  ∀ s ∈ termSites R f t, Rt.NatCells.bigLitTagged s.1 s.2 = false

/-- **No literal from `2^63` on at a tagged position** of the functions of `P` below `n`, under
the cell tables `R`. -/
def NoTaggedBigLit (R : Rt.NatCells.CellTables) (P : Cfg.Program) (n : Nat) : Prop :=
  ∀ f < n, ∀ fd, P.fun? f = some fd → ∀ b ∈ fd.blocks,
    (∀ i ∈ b.body, InstrLitOk R f i) ∧ TermLitOk R f b.term

section
variable {R : Rt.NatCells.CellTables} {f : Fir.FunId}

theorem bigLitRefusedInstr_sound {i : Cfg.Instr} (h : bigLitRefusedInstr R f i = none) :
    InstrLitOk R f i := by
  unfold bigLitRefusedInstr at h
  unfold InstrLitOk
  cases hb : Rt.NatCells.bigLitTagged (instrSites R f i).1 (instrSites R f i).2
  · rfl
  · rw [hb] at h
    obtain ⟨x, r⟩ := i
    simp at h

theorem bigLitRefusedTerm_sound {t : Cfg.Term} (h : bigLitRefusedTerm R f t = none) :
    TermLitOk R f t := by
  unfold bigLitRefusedTerm at h
  intro s hs
  cases hb : Rt.NatCells.bigLitTagged s.1 s.2
  · rfl
  · split at h
    · cases h
    · next hn => exact absurd (List.any_eq_true.mpr ⟨s, hs, hb⟩) hn

/-- **The big-literal check is sound.** -/
theorem bigLitRefusal_sound {F : Fir.Program} {P : Cfg.Program} {n : Nat}
    (h : bigLitRefusal F R P n = none) : NoTaggedBigLit R P n := by
  intro f hf fd hP b hb
  simp only [bigLitRefusal, List.findSome?_eq_none_iff] at h
  have := h f (List.mem_range.mpr hf)
  rw [hP] at this
  simp only [Option.map_eq_none_iff, List.findSome?_eq_none_iff] at this
  have hb' := this b hb
  cases hi : b.body.findSome? (bigLitRefusedInstr R f) with
  | some _ => rw [hi] at hb'; simp [Option.orElse] at hb'
  | none =>
    rw [hi] at hb'
    simp only [Option.orElse] at hb'
    rw [List.findSome?_eq_none_iff] at hi
    exact ⟨fun i hi' => bigLitRefusedInstr_sound (hi i hi'), bigLitRefusedTerm_sound hb'⟩

/-! ## Literals at tagged positions are small -/

/-- A literal at a position `bigLitTagged` passes and whose width is tagged (`none`, also past
the end of `ws`, as `Rt.NatCells.coerceArgs` reads it) is below `2^63`. -/
theorem small_of_bigLitTagged : ∀ {ws : List (Option Src.Width)} {as : List Fir.Arg},
    Rt.NatCells.bigLitTagged ws as = false →
    ∀ i k, as[i]? = some (.lit (.nat k)) → ws.getD i none = none → k < 2 ^ 63
  | _, [], _, i, k, hi, _ => by simp at hi
  | ws, a :: as, h, i, k, hi, hw => by
    simp only [Rt.NatCells.bigLitTagged, Bool.or_eq_false_iff] at h
    obtain ⟨h1, h2⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have hw0 : ws.headD none = none := by
        cases ws with
        | nil => rfl
        | cons w ws => simpa using hw
      rw [hw0] at h1
      rcases Nat.lt_or_ge k (2 ^ 63) with hk | hk
      · exact hk
      · have hk' : ¬ k < 2 ^ 63 := Nat.not_lt.mpr hk
        simp [Rt.natWord, Rt.natLimit, hk'] at h1
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      refine small_of_bigLitTagged h2 i k hi ?_
      cases ws with
      | nil => rfl
      | cons w ws => simpa using hw

/-- With every width tagged, every literal operand is below `2^63`. -/
theorem small_of_bigLitTagged_tagged {ws : List (Option Src.Width)} {as : List Fir.Arg}
    (hws : ∀ w ∈ ws, w = none) (h : Rt.NatCells.bigLitTagged ws as = false) :
    ∀ k, Fir.Arg.lit (.nat k) ∈ as → k < 2 ^ 63 := by
  intro k hk
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hk
  refine small_of_bigLitTagged h i k hi ?_
  rw [List.getD_eq_getElem?_getD]
  cases hw : ws[i]? with
  | none => rfl
  | some w => simp [hws w (List.mem_of_getElem? hw)]

theorem small_of_bigLitTagged_replicate {as : List Fir.Arg} {m : Nat}
    (h : Rt.NatCells.bigLitTagged (List.replicate m none) as = false) :
    ∀ k, Fir.Arg.lit (.nat k) ∈ as → k < 2 ^ 63 :=
  small_of_bigLitTagged_tagged (fun _ hw => List.eq_of_mem_replicate hw) h

/-- A literal below `2^63` coerced tagged is its immediate: `natLitCells` emits nothing. -/
theorem natLitCells_small {f : Fir.FunId} {k : Nat} (hk : k < 2 ^ 63)
    (st : Rt.Lower.St) :
    (Rt.NatCells.natLitCells f k).run st = .ok (some (.imm (UInt64.ofNat (2 * k + 1))), st) := by
  have hw : Rt.natWord k = some (UInt64.ofNat (2 * k + 1)) := by
    simp [Rt.natWord, Rt.natLimit, hk]
  simp only [Rt.NatCells.natLitCells, hw]
  rfl

/-- **A literal coerced tagged is below `2^63`**: `natLitCells` ends `.ok` only on a literal with
an immediate, and then on that immediate, the state unchanged. -/
theorem natLitCells_ok {f : Fir.FunId} {k : Nat} {o : Option Lir.Arg} {st st' : Rt.Lower.St}
    (h : (Rt.NatCells.natLitCells f k).run st = .ok (o, st')) :
    k < 2 ^ 63 ∧ o = some (.imm (UInt64.ofNat (2 * k + 1))) ∧ st' = st := by
  unfold Rt.NatCells.natLitCells at h
  by_cases hk : k < 2 ^ 63
  · rw [show Rt.natWord k = some (UInt64.ofNat (2 * k + 1)) from ite_eq_left hk] at h
    cases h
    exact ⟨hk, rfl, rfl⟩
  · rw [show Rt.natWord k = none from ite_eq_right hk] at h
    cases h

/-- **A literal at an accepted site is its immediate**: a literal at a tagged position of a
coercion list `bigLitTagged` passes is coerced to its immediate. -/
theorem natLitCells_small_of_gate {ws : List (Option Src.Width)} {as : List Fir.Arg}
    (h : Rt.NatCells.bigLitTagged ws as = false) {i k : Nat}
    (ha : as[i]? = some (.lit (.nat k))) (hw : ws.getD i none = none)
    (f : Fir.FunId) (st : Rt.Lower.St) :
    (Rt.NatCells.natLitCells f k).run st = .ok (some (.imm (UInt64.ofNat (2 * k + 1))), st) :=
  natLitCells_small (small_of_bigLitTagged h i k ha hw) st

/-! ## The sites -/

theorem instrSites_prim {x : Fir.Var} {op : Lam.Prim} {as : List Fir.Arg}
    (hword : ∀ w o, op ≠ .word w o) :
    instrSites R f (.bind x (.fir (.prim op as))) =
      (List.replicate (primTagged R f x op as).length none, primTagged R f x op as) := by
  cases op with
  | word w o => exact absurd rfl (hword w o)
  | _ => rfl

/-- **A primitive lowered tagged**: not a comparison, not lowered raw (`rawNat64`), not folded
(`litFold`): its literal operands are below `2^63`. -/
theorem InstrLitOk.prim {x : Fir.Var} {op : Lam.Prim} {as : List Fir.Arg}
    (h : InstrLitOk R f (.bind x (.fir (.prim op as)))) (hword : ∀ w o, op ≠ .word w o)
    (hcmp : Rt.Lower.compareOf op = none) (hraw : R.rawNat64 f x op as = false) :
    Rt.NatCells.litFold op as = none → ∀ k, Fir.Arg.lit (.nat k) ∈ as → k < 2 ^ 63 := by
  intro hfold
  have hts : primTagged R f x op as = as := by
    unfold primTagged
    rw [hcmp]
    simp [hraw, hfold]
  unfold InstrLitOk at h
  rw [instrSites_prim hword, hts] at h
  exact small_of_bigLitTagged_replicate h

/-- **A comparison read tagged** (`rawCompare` fails): its literal operands are below `2^63`. -/
theorem InstrLitOk.compare {x : Fir.Var} {op : Lam.Prim} {a b : Fir.Arg} {c : Lir.Cond}
    (h : InstrLitOk R f (.bind x (.fir (.prim op [a, b]))))
    (hc : Rt.Lower.compareOf op = some c) :
    R.rawCompare f a b = false → ∀ k, Fir.Arg.lit (.nat k) ∈ [a, b] → k < 2 ^ 63 := by
  intro hraw
  have hword : ∀ w o, op ≠ .word w o := by
    rintro w o rfl
    simp [Rt.Lower.compareOf] at hc
  have hts : primTagged R f x op [a, b] = [a, b] := by
    unfold primTagged
    rw [hc]
    simp [hraw]
  unfold InstrLitOk at h
  rw [instrSites_prim hword, hts] at h
  exact small_of_bigLitTagged_replicate h

/-- **A constructor**: its literal arguments are below `2^63`. -/
theorem InstrLitOk.alloc {x : Fir.Var} {c : Fir.CtorInfo} {as : List Fir.Arg} {κ : Own.Kind}
    (h : InstrLitOk R f (.bind x (.alloc c as κ))) :
    ∀ k, Fir.Arg.lit (.nat k) ∈ as → k < 2 ^ 63 :=
  small_of_bigLitTagged_replicate h

/-- **A copy into a tagged register**: a literal copied is below `2^63`. -/
theorem InstrLitOk.arg {x : Fir.Var} {a : Fir.Arg}
    (h : InstrLitOk R f (.bind x (.fir (.arg a)))) :
    R.varWidth f x = none → ∀ k, a = .lit (.nat k) → k < 2 ^ 63 := by
  rintro hw k rfl
  exact small_of_bigLitTagged h 0 k rfl (by simp [instrSites, hw])

/-- **A call**: the call's arguments at the callee's parameter widths pass `bigLitTagged`. -/
theorem InstrLitOk.call {x : Fir.Var} {g : Fir.FunId} {as : List Fir.Arg}
    (h : InstrLitOk R f (.bind x (.fir (.call g as)))) :
    Rt.NatCells.bigLitTagged (R.paramWidths g 0) as = false := h

theorem TermLitOk.edge {t : Cfg.Term} (h : TermLitOk R f t) {e : Cfg.Edge} (he : e ∈ t.edges) :
    Rt.NatCells.bigLitTagged (R.paramWidths f e.target) e.args = false :=
  h _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))

theorem TermLitOk.ret {a : Fir.Arg} (h : TermLitOk R f (.ret a)) :
    R.retWidth f = none → ∀ k, a = .lit (.nat k) → k < 2 ^ 63 := by
  rintro hw k rfl
  have := h _ (List.mem_append_right _ (List.mem_singleton_self _))
  exact small_of_bigLitTagged this 0 k rfl (by simp [hw])

theorem TermLitOk.tcall {g : Fir.FunId} {as : List Fir.Arg} (h : TermLitOk R f (.tcall g as)) :
    Rt.NatCells.bigLitTagged (R.paramWidths g 0) as = false :=
  h _ (List.mem_append_right _ (List.mem_singleton_self _))

theorem NoTaggedBigLit.instr {P : Cfg.Program} {n : Nat} (gate : NoTaggedBigLit R P n)
    (hf : f < n) {fd : Cfg.Fun} (hP : P.fun? f = some fd) {b : Cfg.Block} (hb : b ∈ fd.blocks)
    {i : Cfg.Instr} (hi : i ∈ b.body) : InstrLitOk R f i :=
  (gate f hf fd hP b hb).1 i hi

theorem NoTaggedBigLit.term {P : Cfg.Program} {n : Nat} (gate : NoTaggedBigLit R P n)
    (hf : f < n) {fd : Cfg.Fun} (hP : P.fun? f = some fd) {b : Cfg.Block} (hb : b ∈ fd.blocks) :
    TermLitOk R f b.term :=
  (gate f hf fd hP b hb).2

/-- **The fused end of a block**: the comparison `fusable` takes off the end of a block of an
accepted function, read tagged, has its literal operands below `2^63` (`fusedEndRaw` coerces
them with the widths of the comparison's own instruction). -/
theorem NoTaggedBigLit.fused {P : Cfg.Program} {n : Nat} (gate : NoTaggedBigLit R P n)
    (hf : f < n) {fd : Cfg.Fun} (hP : P.fun? f = some fd) {b : Cfg.Block} (hb : b ∈ fd.blocks)
    {T : Rt.Lower.Tables} {uses : Src.NatMap Nat} {init : List Cfg.Instr} {c : Lir.Cond}
    {a a' : Fir.Arg} (hfu : Rt.Lower.fusable T uses b = some (init, c, a, a')) :
    R.rawCompare f a a' = false → ∀ k, Fir.Arg.lit (.nat k) ∈ [a, a'] → k < 2 ^ 63 := by
  obtain ⟨x, op, _, _, hbody, hc, _⟩ := Rt.Proof.fusable_some hfu
  have hi : Cfg.Instr.bind x (.fir (.prim op [a, a'])) ∈ b.body := by
    rw [hbody]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  exact (gate.instr hf hP hb hi).compare hc

end

/-- **The literal premise of the primitive simulation**: at a primitive of an accepted function
that is not folded, not lowered raw, and (for a comparison of two operands) not read raw, every
literal operand is below `2^63`. -/
theorem InstrLitOk.hlit {R : Rt.NatCells.CellTables} {f : Fir.FunId} {x : Fir.Var} {op : Lam.Prim}
    {as : List Fir.Arg}
    (h : InstrLitOk R f (.bind x (.fir (.prim op as)))) (hword : ∀ w o, op ≠ .word w o) :
    Rt.NatCells.litFold op as = none → R.rawNat64 f x op as = false →
      (∀ a b, as = [a, b] → (Rt.Lower.compareOf op).isSome = true →
        R.rawCompare f a b = false) →
      ∀ k, Fir.Arg.lit (.nat k) ∈ as → k < 2 ^ 63 := by
  intro hfold hraw hcmp
  have hts : primTagged R f x op as = as := by
    unfold primTagged
    split
    · rename_i c a b hc
      simp [hcmp a b rfl (by simp [hc])]
    · simp [hraw, hfold]
  unfold InstrLitOk at h
  rw [instrSites_prim hword, hts] at h
  exact small_of_bigLitTagged_replicate h

/-- **A cells compile passed the big-literal check** under the tables it lowers with. -/
theorem lowerFunctions_bigLit {F : Fir.Program} {l : Native.Layout} {arrL : Raw.ArrLayout}
    {W : WordDefs.WordDefs} {consumed : Cfg.Program} {slow : Rt.NatCells.NatSlow} {n : Nat}
    {fs : List Lir.Func} (h : lowerFunctions F l arrL W consumed slow n = .ok fs) :
    NoTaggedBigLit (lowerTables F l arrL W consumed slow) consumed n := by
  apply bigLitRefusal_sound (F := F)
  unfold lowerFunctions at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hr : bigLitRefusal F (lowerTables F l arrL W consumed slow) consumed n with
  | none => rfl
  | some why =>
    exfalso
    simp only [lowerTables] at hr
    simp only [hr, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals simp_all

end IxCC.Cfg.Rc.NatCells
