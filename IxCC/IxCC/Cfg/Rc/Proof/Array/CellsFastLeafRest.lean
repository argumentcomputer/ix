import IxCC.Cfg.Rc.Proof.Array.CellsFastLeafArith

/-! # Fast leaves of the bitwise, shift and predecessor primitives (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`FastLeaf` instances for the leaves `Rt.NatCells.primCells` hands to `guarded` for `natLand`,
`natLor`, `natXor`, `natPred`, `natShr` and `natShl`: `Lower.primitive` under `overflowTo`.

* `natLand`, `natLor`, `natXor`, `natPred`, `natShr` are straight-line code in the open block;
  `overflowTo` places no block around them and changes nothing (`overflowTo_run_same`).
  `fastLeaf_straight` gives `FastLeaf` from the statements' effect on immediates.
* `natShl` ends the open block with one `check .natOverflow` (`fastLeaf_checkToBr`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## Straight-line leaves -/

/-- **A straight-line fast leaf**: the leaf emits `ss` into the open block and takes the
temporaries below `f' n`. If, on immediate operands, the statements keep memory and the registers
below the supply other than `r`, and leave in `r` the word of the model's result, the leaf
satisfies `FastLeaf` (and never reaches the slow block). -/
theorem fastLeaf_straight {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {op : Lam.Prim} {as : List Lir.Arg} {pre : List Nat → Prop}
    {fast : Option Nat → VReg → M Unit} {ss : VReg → Nat → List Lir.Stmt} {f' : Nat → Nat}
    (hrun : ∀ slow r s, (fast (some slow) r).run s =
      .ok ((), { s with acc := (ss r s.fresh).reverse ++ s.acc, fresh := f' s.fresh }))
    (hf : ∀ n, n ≤ f' n) (hnc : ∀ r n, ∀ x ∈ ss r n, x.isCall = false)
    (hsem : ∀ (r n : Nat) (ρl : Lir.Env) (mem : Memory) (ns : List Nat), r < n →
      (∀ a ∈ as, ArgReads n a) → ImmArgs ρl as ns → pre ns →
      ∃ ρl' m w, Lir.execList ρl mem ctx (ss r n) = some (ρl', mem) ∧
        (∀ y, y < n → y ≠ r → ρl'[y]? = ρl[y]?) ∧ op.sem ns = some (.nat m) ∧
        natWord m = some w ∧ ρl'[r]? = some w) :
    FastLeaf lp ctx fn off C op as pre fast := by
  intro slow r
  refine ⟨fun s u s' h hl ho => ?_, fun s u s' h hl => ?_,
    fun s s' h hC _ ho hr _ hreads ρl mem rest ns hargs hpre => ?_⟩
  · rw [hrun] at h
    cases h
    exact ⟨grows_acc _ _ (hf _), labels_acc _ _ hl, open_acc _ _ ho⟩
  · rw [hrun] at h
    cases h
    exact ⟨⟨hl.cur, hl.done⟩, Nat.le_refl _, hf _, .inl rfl, fun _ _ _ => rfl⟩
  · rw [hrun] at h
    cases h
    obtain ⟨ρl', m, w, hx, hag, hsem', hw, hrw⟩ := hsem r s.fresh ρl mem ns hr hreads hargs hpre
    obtain ⟨hm, hwm⟩ := natWord_some hw
    exact ⟨ρl', 0, hag, .inl ⟨m, hsem', hm, by rw [hrw, hwm],
      straight_star (ss := ss r s.fresh) (f' := f' s.fresh) hF hH hC ho (hnc _ _) hx⟩⟩

/-- `fastLeaf_straight` for a binary primitive whose model result is `g p q`, with the
statements' effect stated on the operands' words. -/
theorem fastLeaf_straight2 {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {op : Lam.Prim} {la lb : Lir.Arg} {pre : List Nat → Prop}
    {fast : Option Nat → VReg → M Unit} {ss : VReg → Nat → List Lir.Stmt} {f' : Nat → Nat}
    (hrun : ∀ slow r s, (fast (some slow) r).run s =
      .ok ((), { s with acc := (ss r s.fresh).reverse ++ s.acc, fresh := f' s.fresh }))
    (hf : ∀ n, n ≤ f' n) (hnc : ∀ r n, ∀ x ∈ ss r n, x.isCall = false)
    (g : Nat → Nat → Nat) (hg : ∀ p q, op.sem [p, q] = some (.nat (g p q)))
    (hexec : ∀ (r n : Nat) (ρl : Lir.Env) (mem : Memory) (p q : Nat) (wa wb : Word), r < n →
      la.eval ρl = some wa → lb.eval ρl = some wb → natWord p = some wa → natWord q = some wb →
      ArgReads n la → ArgReads n lb →
      ∃ ρl' w, Lir.execList ρl mem ctx (ss r n) = some (ρl', mem) ∧ natWord (g p q) = some w ∧
        ρl'[r]? = some w ∧ ∀ y, y < n → y ≠ r → ρl'[y]? = ρl[y]?) :
    FastLeaf lp ctx fn off C op [la, lb] pre fast := by
  refine fastLeaf_straight hF hH hrun hf hnc ?_
  intro r n ρl mem ns hr hreads hargs _
  match ns, hargs with
  | [p, q], .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
    obtain ⟨ρl', w, hx, hw, hrw, hag⟩ := hexec r n ρl mem p q _ _ hr ha hb (natWord_of_lt hp)
      (natWord_of_lt hq) (hreads la (by simp)) (hreads lb (by simp))
    exact ⟨ρl', g p q, w, hx, hag, hg p q, hw, hrw⟩

/-- The run of a straight-line `primitive` under `overflowTo`, which places no block. -/
theorem overflowTo_straight {slow : Nat} {m : M Unit} {s : St} {ss : List Lir.Stmt} {f' : Nat}
    (h : m.run s = .ok ((), { s with acc := ss.reverse ++ s.acc, fresh := f' })) :
    (Rt.NatCells.overflowTo slow m).run s =
      .ok ((), { s with acc := ss.reverse ++ s.acc, fresh := f' }) :=
  overflowTo_run_same h rfl

/-- **`natLand`'s fast leaf**: one `and` of the two immediates. -/
theorem fastLeaf_natLand {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} {a b : Lir.Arg} {fast : Option Nat → VReg → M Unit}
    (hfast : ∀ slow r, fast (some slow) r =
      Rt.NatCells.overflowTo slow (primitive f T r .natLand [a, b])) :
    FastLeaf lp ctx fn off C .natLand [a, b] (fun _ => True) fast := by
  refine fastLeaf_straight2 hF hH (ss := fun r _ => [.assign r (.bin .and .w64 a b)]) (f' := id)
    (fun slow r s => by rw [hfast]; exact overflowTo_straight rfl) (fun _ => Nat.le_refl _)
    (by simp [Lir.Stmt.isCall]) (· &&& ·) (sem_nat2 _ (by decide)) ?_
  intro r n ρl mem p q wa wb _ ha hb hwa hwb _ _
  exact ⟨ρl.insert r (wa &&& wb), wa &&& wb, by simp only [lir_eval, ha, hb],
    natLand_word hwa hwb, by simp, fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩

/-- **`natLor`'s fast leaf**: one `or` of the two immediates. -/
theorem fastLeaf_natLor {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} {a b : Lir.Arg} {fast : Option Nat → VReg → M Unit}
    (hfast : ∀ slow r, fast (some slow) r =
      Rt.NatCells.overflowTo slow (primitive f T r .natLor [a, b])) :
    FastLeaf lp ctx fn off C .natLor [a, b] (fun _ => True) fast := by
  refine fastLeaf_straight2 hF hH (ss := fun r _ => [.assign r (.bin .or .w64 a b)]) (f' := id)
    (fun slow r s => by rw [hfast]; exact overflowTo_straight rfl) (fun _ => Nat.le_refl _)
    (by simp [Lir.Stmt.isCall]) (· ||| ·) (sem_nat2 _ (by decide)) ?_
  intro r n ρl mem p q wa wb _ ha hb hwa hwb _ _
  exact ⟨ρl.insert r (wa ||| wb), wa ||| wb, by simp only [lir_eval, ha, hb],
    natLor_word hwa hwb, by simp, fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩

/-- **`natXor`'s fast leaf**: the `xor` of the immediates, retagged. -/
theorem fastLeaf_natXor {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} {a b : Lir.Arg} {fast : Option Nat → VReg → M Unit}
    (hfast : ∀ slow r, fast (some slow) r =
      Rt.NatCells.overflowTo slow (primitive f T r .natXor [a, b])) :
    FastLeaf lp ctx fn off C .natXor [a, b] (fun _ => True) fast := by
  refine fastLeaf_straight2 hF hH
    (ss := fun r n => [.assign n (.bin .xor .w64 a b), .assign r (.bin .or .w64 (.v n) (.imm 1))])
    (f' := fun n => n + 1)
    (fun slow r s => by rw [hfast]; exact overflowTo_straight rfl) (fun _ => Nat.le_succ _)
    (by simp [Lir.Stmt.isCall]) (· ^^^ ·) (sem_nat2 _ (by decide)) ?_
  intro r n ρl mem p q wa wb hr ha hb hwa hwb _ _
  exact ⟨(ρl.insert n (wa ^^^ wb)).insert r ((wa ^^^ wb) ||| 1), (wa ^^^ wb) ||| 1,
    by simp only [lir_eval, ha, hb, ↓reduceIte], natXor_word hwa hwb, by simp,
    fun y hy hyx => by rw [Lir.env_insert_ne _ _ (Ne.symm hyx),
      Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)]⟩

/-- **`natPred`'s fast leaf**: the immediate less two, or `1` for the immediate of zero. -/
theorem fastLeaf_natPred {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} {a : Lir.Arg} {fast : Option Nat → VReg → M Unit}
    (hfast : ∀ slow r, fast (some slow) r =
      Rt.NatCells.overflowTo slow (primitive f T r .natPred [a])) :
    FastLeaf lp ctx fn off C .natPred [a] (fun _ => True) fast := by
  refine fastLeaf_straight hF hH
    (ss := fun r n => [.assign n (.bin .sub .w64 a (.imm 2)),
      .assign r (.select .eq .w64 a (.imm 1) (.imm 1) (.v n))]) (f' := fun n => n + 1)
    (fun slow r s => by rw [hfast]; exact overflowTo_straight rfl) (fun _ => Nat.le_succ _)
    (by simp [Lir.Stmt.isCall]) ?_
  intro r n ρl mem ns _ hreads hargs _
  match ns, hargs with
  | [p], .cons ⟨hp, ha⟩ .nil =>
    have hra : ArgReads n a := hreads a (by simp)
    have hw := natPred_word (natWord_of_lt hp)
    refine ⟨(ρl.insert n (UInt64.ofNat (2 * p + 1) - 2)).insert r
        (if UInt64.ofNat (2 * p + 1) = 1 then 1 else UInt64.ofNat (2 * p + 1) - 2), p - 1, _,
      by simp only [lir_eval, ha, arg_eval_temp hra (t := n) (Nat.le_refl _), ↓reduceIte],
      fun y hy hyx => by rw [Lir.env_insert_ne _ _ (Ne.symm hyx),
        Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)],
      by simp [Lam.Prim.sem, Src.PrimOp.eval2], hw, by simp⟩

/-- **`natShr`'s fast leaf**: the immediate shifted right by the untagged count, retagged, or the
immediate of zero for a count above 63. -/
theorem fastLeaf_natShr {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} {a b : Lir.Arg} {fast : Option Nat → VReg → M Unit}
    (hfast : ∀ slow r, fast (some slow) r =
      Rt.NatCells.overflowTo slow (primitive f T r .natShr [a, b])) :
    FastLeaf lp ctx fn off C .natShr [a, b] (fun _ => True) fast := by
  cases b with
  | v yb =>
    refine fastLeaf_straight2 hF hH
      (ss := fun r n => [.assign n (.bin .shr .w64 (.v yb) (.imm 1)),
        .assign (n + 1) (.bin .shr .w64 a (.v n)),
        .assign (n + 1 + 1) (.bin .or .w64 (.v (n + 1)) (.imm 1)),
        .assign r (.select .ugt .w64 (.v n) (.imm 63) (.imm 1) (.v (n + 1 + 1)))])
      (f' := fun n => n + 1 + 1 + 1)
      (fun slow r s => by rw [hfast]; exact overflowTo_straight rfl) (fun n => by omega)
      (by simp [Lir.Stmt.isCall]) (fun p q => p / 2 ^ q) (sem_nat2 _ (by decide)) ?_
    intro r n ρl mem p q wa wb hr ha hb hwa hwb hra _
    have hb' : ρl[yb]? = some wb := hb
    refine ⟨(((ρl.insert n (wb >>> 1)).insert (n + 1) (wa >>> ((wb >>> 1) &&& 63))).insert
        (n + 1 + 1) ((wa >>> ((wb >>> 1) &&& 63)) ||| 1)).insert r
        (if (63 : Word) < wb >>> 1 then (1 : Word) else (wa >>> ((wb >>> 1) &&& 63)) ||| 1),
      (if (63 : Word) < wb >>> 1 then (1 : Word) else (wa >>> ((wb >>> 1) &&& 63)) ||| 1), ?_,
      natShr_word hwa hwb, by simp, fun y hy hyx => ?_⟩
    · simp (disch := omega) only [lir_eval, hb', ha, arg_eval_temp hra (t := n) (Nat.le_refl _),
        ↓reduceIte, ite_eq_right]
    · rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (by omega),
        Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)]
  | imm wbi =>
    refine fastLeaf_straight2 hF hH
      (ss := fun r n => [.assign n (.bin .shr .w64 a (.imm (wbi >>> 1))),
        .assign (n + 1) (.bin .or .w64 (.v n) (.imm 1)),
        .assign r (.select .ugt .w64 (.imm (wbi >>> 1)) (.imm 63) (.imm 1) (.v (n + 1)))])
      (f' := fun n => n + 1 + 1)
      (fun slow r s => by rw [hfast]; exact overflowTo_straight rfl) (fun n => by omega)
      (by simp [Lir.Stmt.isCall]) (fun p q => p / 2 ^ q) (sem_nat2 _ (by decide)) ?_
    intro r n ρl mem p q wa wb hr ha hb hwa hwb _ _
    simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
    subst hb
    refine ⟨((ρl.insert n (wa >>> ((wbi >>> 1) &&& 63))).insert
        (n + 1) ((wa >>> ((wbi >>> 1) &&& 63)) ||| 1)).insert r
        (if (63 : Word) < wbi >>> 1 then (1 : Word) else (wa >>> ((wbi >>> 1) &&& 63)) ||| 1),
      (if (63 : Word) < wbi >>> 1 then (1 : Word) else (wa >>> ((wbi >>> 1) &&& 63)) ||| 1), ?_,
      natShr_word hwa hwb, by simp, fun y hy hyx => ?_⟩
    · simp (disch := omega) only [lir_eval, ha, ↓reduceIte]
    · rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (by omega),
        Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)]

/-! ## `natShl` -/

/-- **`natShl`'s fast leaf** (`Lower.primitive`'s `natShl` under `overflowTo`): `(a - 1) <<< y`
checked by shifting back; a lost bit or a count above 63 on a nonzero `a` takes the check's
cold block, which `overflowTo` sends to the slow block. -/
theorem fastLeaf_natShl {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} {a b : Lir.Arg} {fast : Option Nat → VReg → M Unit}
    (hfast : ∀ slow r, fast (some slow) r =
      Rt.NatCells.overflowTo slow (primitive f T r .natShl [a, b])) :
    FastLeaf lp ctx fn off C .natShl [a, b] (fun _ => True) fast := by
  have hsem : ∀ p q, Lam.Prim.sem .natShl [p, q] = some (.nat (p * 2 ^ q)) :=
    sem_nat2 .natShl (by decide)
  cases b with
  | v yb =>
    refine fastLeaf_checkToBr hF hH (c := .ne)
      (ss1 := fun n => [.assign n (.bin .shr .w64 (.v yb) (.imm 1)),
        .assign (n + 1) (.bin .sub .w64 a (.imm 1)),
        .assign (n + 1 + 1) (.bin .shl .w64 (.v (n + 1)) (.v n)),
        .assign (n + 1 + 1 + 1) (.bin .shr .w64 (.v (n + 1 + 1)) (.v n)),
        .assign (n + 1 + 1 + 1 + 1) (.test .ne .w64 (.v (n + 1 + 1 + 1)) (.v (n + 1))),
        .assign (n + 1 + 1 + 1 + 1 + 1) (.test .ugt .w64 (.v n) (.imm 63)),
        .assign (n + 1 + 1 + 1 + 1 + 1 + 1)
          (.bin .or .w64 (.v (n + 1 + 1 + 1 + 1)) (.v (n + 1 + 1 + 1 + 1 + 1))),
        .assign (n + 1 + 1 + 1 + 1 + 1 + 1 + 1) (.test .ne .w64 (.v (n + 1)) (.imm 0)),
        .assign (n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
          (.bin .and .w64 (.v (n + 1 + 1 + 1 + 1 + 1 + 1)) (.v (n + 1 + 1 + 1 + 1 + 1 + 1 + 1)))])
      (ss2 := fun r n => [.assign r (.bin .or .w64 (.v (n + 1 + 1)) (.imm 1))])
      (ca := fun n => .v (n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) (cb := fun _ => .imm 0)
      (f' := fun n => n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
      (fun slow r s hl => by rw [hfast]; exact overflowTo_check rfl hl) (fun n => by omega)
      (by simp [Lir.Stmt.isCall]) (by simp [Lir.Stmt.isCall]) ?_
    intro r n ρl mem ns hr hreads hargs _
    match ns, hargs with
    | [p, q], .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
      have hra : ArgReads n a := hreads a (by simp)
      have hb' : ρl[yb]? = some (UInt64.ofNat (2 * q + 1)) := hb
      refine ⟨?ρ1, ?w1, 0, ?ex, ?ev, rfl, ?ag, fun hfl => ?k⟩
      case ex =>
        simp (disch := omega) only [lir_eval, hb', arg_eval_temp hra (t := n) (Nat.le_refl _), ha,
          ↓reduceIte, ite_eq_right]
        try rfl
      case ev =>
        simp (disch := omega) only [lir_eval, ↓reduceIte]
        try rfl
      case ag =>
        intro y hy
        simp (disch := omega) only [Lir.env_insert_get, ite_eq_right]
      case k =>
        simp only [Lir.holds_ne, decide_eq_false_iff_not, Decidable.not_not] at hfl
        have hw := natShl_word (natWord_of_lt hp) (natWord_of_lt hq) (shl_flag.1 hfl)
        refine ⟨?ρ2, p * 2 ^ q, ?w2, ?ex2, ?ag2, hsem p q, ?nw, ?rg⟩
        case ex2 =>
          simp (disch := omega) only [lir_eval, ↓reduceIte, ite_eq_right]
          try rfl
        case ag2 =>
          intro y hy hyr
          rw [Lir.env_insert_ne _ _ (Ne.symm hyr)]
          simp (disch := omega) only [Lir.env_insert_get, ite_eq_right]
        case rg => exact Lir.env_insert_self _ _ _
        case nw => simpa using hw
  | imm wbi =>
    refine fastLeaf_checkToBr hF hH (c := .ne)
      (ss1 := fun n => [.assign n (.bin .sub .w64 a (.imm 1)),
        .assign (n + 1) (.bin .shl .w64 (.v n) (.imm (wbi >>> 1))),
        .assign (n + 1 + 1) (.bin .shr .w64 (.v (n + 1)) (.imm (wbi >>> 1))),
        .assign (n + 1 + 1 + 1) (.test .ne .w64 (.v (n + 1 + 1)) (.v n)),
        .assign (n + 1 + 1 + 1 + 1) (.test .ugt .w64 (.imm (wbi >>> 1)) (.imm 63)),
        .assign (n + 1 + 1 + 1 + 1 + 1)
          (.bin .or .w64 (.v (n + 1 + 1 + 1)) (.v (n + 1 + 1 + 1 + 1))),
        .assign (n + 1 + 1 + 1 + 1 + 1 + 1) (.test .ne .w64 (.v n) (.imm 0)),
        .assign (n + 1 + 1 + 1 + 1 + 1 + 1 + 1)
          (.bin .and .w64 (.v (n + 1 + 1 + 1 + 1 + 1)) (.v (n + 1 + 1 + 1 + 1 + 1 + 1)))])
      (ss2 := fun r n => [.assign r (.bin .or .w64 (.v (n + 1)) (.imm 1))])
      (ca := fun n => .v (n + 1 + 1 + 1 + 1 + 1 + 1 + 1)) (cb := fun _ => .imm 0)
      (f' := fun n => n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
      (fun slow r s hl => by rw [hfast]; exact overflowTo_check rfl hl) (fun n => by omega)
      (by simp [Lir.Stmt.isCall]) (by simp [Lir.Stmt.isCall]) ?_
    intro r n ρl mem ns hr _ hargs _
    match ns, hargs with
    | [p, q], .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
      simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
      subst hb
      refine ⟨?ρ3, ?w3, 0, ?ex3, ?ev3, rfl, ?ag3, fun hfl => ?k3⟩
      case ex3 =>
        simp (disch := omega) only [lir_eval, ha, ↓reduceIte, ite_eq_right]
        try rfl
      case ev3 =>
        simp (disch := omega) only [lir_eval, ↓reduceIte]
        try rfl
      case ag3 =>
        intro y hy
        simp (disch := omega) only [Lir.env_insert_get, ite_eq_right]
      case k3 =>
        simp only [Lir.holds_ne, decide_eq_false_iff_not, Decidable.not_not] at hfl
        have hw := natShl_word (natWord_of_lt hp) (natWord_of_lt hq) (shl_flag.1 hfl)
        refine ⟨?ρ4, p * 2 ^ q, ?w4, ?ex4, ?ag4, hsem p q, ?nw4, ?rg4⟩
        case ex4 =>
          simp (disch := omega) only [lir_eval, ↓reduceIte, ite_eq_right]
          try rfl
        case ag4 =>
          intro y hy hyr
          rw [Lir.env_insert_ne _ _ (Ne.symm hyr)]
          simp (disch := omega) only [Lir.env_insert_get, ite_eq_right]
        case rg4 => exact Lir.env_insert_self _ _ _
        case nw4 => simpa using hw

end IxCC.Cfg.Rc.Proof.Array.Cells
