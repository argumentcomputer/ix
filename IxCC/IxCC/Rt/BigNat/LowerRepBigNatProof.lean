import IxCC.Rt.BigNat.LowerRepBigOpProof

/-! # Phase 4 Safe Arbitrary-Precision `Nat` Primitive Simulations (`IxCC.Rt.BigNat.LowerRepBigNatProof`)

Lifts all 16 `Dispatch.primitiveBig` arbitrary-precision `Nat` primitives and `natSuccPeelBig`
to the `lowerRepBig` memory/arena invariants (`BumpAt`, `BigHeapExt`, `SafeNatVal`, `BoolVal`,
`BigNatRuntimeEnv`, and `FailsNoOvf` — ZERO `.natOverflow`!), reusing the exact `BinFastSlowSt` /
`UnFastSlowSt` / `BinOvfSlowSt` / `BinDivModSlowSt` chunk shapes and `Rt.Proof.OpsNat` arithmetic. -/

set_option autoImplicit false

namespace IxCC.Rt.BigNat

open IxCC
open IxCC.Fir (FunId)
open IxCC.Lir (VReg Word)
open IxCC.Rt
open IxCC.Rt.Lower
open IxCC.Rt.LowerRep
open IxCC.Rt.Proof
open IxCC.Src (NatMap)
open IxCC.X86 (Memory)

/-! ## Local Helpers for `Dispatch` Chunk Extraction -/

private theorem safenv_one {ctx b lim : Word} {mem : Memory} {ρl : Lir.Env} {la : Lir.Arg}
    {ns : List Nat} {ws : List Word}
    (hws : Lir.evalArgs ρl [la] = some ws) (hrel : ListRel (SafeNatVal ctx b lim mem) ns ws) :
    ∃ p wa, ns = [p] ∧ la.eval ρl = some wa ∧ SafeNatVal ctx b lim mem p wa := by
  simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hws
  cases ha : la.eval ρl with
  | none => simp [ha] at hws
  | some wa =>
    simp [ha] at hws; subst hws
    cases hrel with
    | @cons p _ _ _ hpa hnil => cases hnil; exact ⟨p, wa, rfl, rfl, hpa⟩

private theorem safenv_two {ctx b lim : Word} {mem : Memory} {ρl : Lir.Env} {la lb : Lir.Arg}
    {ns : List Nat} {ws : List Word}
    (hws : Lir.evalArgs ρl [la, lb] = some ws) (hrel : ListRel (SafeNatVal ctx b lim mem) ns ws) :
    ∃ p q wa wb, ns = [p, q] ∧ la.eval ρl = some wa ∧ lb.eval ρl = some wb ∧
      SafeNatVal ctx b lim mem p wa ∧ SafeNatVal ctx b lim mem q wb := by
  simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hws
  cases ha : la.eval ρl with
  | none => simp [ha] at hws
  | some wa =>
    cases hb : lb.eval ρl with
    | none => simp [ha, hb] at hws
    | some wb =>
      simp [ha, hb] at hws; subst hws
      cases hrel with
      | @cons p _ _ _ hpa h1 =>
        cases h1 with
        | @cons q _ _ _ hqb hnil => cases hnil; exact ⟨p, q, wa, wb, rfl, rfl, rfl, hpa, hqb⟩

private theorem evalArgs_one_s {ρl : Lir.Env} {la : Lir.Arg} {wa : Word}
    (ha : la.eval ρl = some wa) : Lir.evalArgs ρl [la] = some [wa] := by
  simp [Lir.evalArgs, ha]

private theorem evalArgs_two_s {ρl : Lir.Env} {la lb : Lir.Arg} {wa wb : Word}
    (ha : la.eval ρl = some wa) (hb : lb.eval ρl = some wb) :
    Lir.evalArgs ρl [la, lb] = some [wa, wb] := by
  simp [Lir.evalArgs, ha, hb]

private theorem env_frame_s {ρl : Lir.Env} {sup t : Nat} (ht : sup ≤ t) (v : Word) :
    ∀ y, y < sup → (ρl.insert t v)[y]? = ρl[y]? := fun _ hy =>
  Lir.env_insert_ne _ _ (by omega)

private theorem arg_eval_s {ρ ρ' : Lir.Env} {sup : Nat} {a : Lir.Arg} {w : Word}
    (hr : ArgReads sup a) (hfr : ∀ y, y < sup → ρ'[y]? = ρ[y]?) (ha : a.eval ρ = some w) :
    a.eval ρ' = some w := arg_eval_agree hr hfr ha

local macro "sbig_run" " at " h:ident : tactic =>
  `(tactic| simp only [primitiveBig, natAddBig, natSubBig, natPredBig, natSuccPeelBig,
      natMulBig, natDivBig, natModBig, natDivModBig, natCmpBig, natBeqBig, natBleBig, natBltBig,
      natLandBig, natLorBig, natXorBig, natShrBig, natShlBig, natPowBig, natGcdBig, binFastSlow,
      bin, temp, freshReg, assign, emit, newLabel, close, openAt, put, retag, loc,
      StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure,
      Except.ok.injEq, Prod.mk.injEq, true_and, throw, throwThe, MonadExceptOf.throw,
      StateT.lift] at $h:ident)

/-! ## Safe Core Predicates (`SafePrimCoreBig` & `SafePrimCoreBigBool`) -/

/-- Arbitrary-precision `Nat`-valued primitive core under `BumpAt`, `BigHeapExt`, `SafeNatVal`,
and `FailsNoOvf` (ZERO `.natOverflow`). -/
def SafePrimCoreBig (lp : Lir.Program) (ctx : Word) (sup fn L p L' p' x : Nat)
    (op : Lam.Prim) (las : List Lir.Arg) : Prop :=
  ∀ (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame) (b lim : Word)
    (ns : List Nat) (ws : List Word) (n : Nat),
    BumpAt ctx mem b lim →
    Lir.evalArgs ρl las = some ws →
    ListRel (SafeNatVal ctx b lim mem) ns ws →
    (∀ la ∈ las, ArgReads sup la) →
    op.sem ns = some (.nat n) →
    (∃ c ρl' mem' b' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn L p ρl rest) c
          (Lir.atState mem' ctx fn L' p' ρl' rest) ∧
        BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
        SafeNatVal ctx b' lim mem' n w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn L p ρl rest)

/-- Arbitrary-precision `Bool`-valued `Nat` comparison core under `BumpAt`, `BigHeapExt`,
`SafeNatVal`, `BoolVal`, and `FailsNoOvf` (ZERO `.natOverflow`). -/
def SafePrimCoreBigBool (lp : Lir.Program) (ctx tWord fWord : Word) (sup fn L p L' p' x : Nat)
    (op : Lam.Prim) (las : List Lir.Arg) : Prop :=
  ∀ (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame) (b lim : Word)
    (ns : List Nat) (ws : List Word) (bv : Bool),
    BumpAt ctx mem b lim →
    Lir.evalArgs ρl las = some ws →
    ListRel (SafeNatVal ctx b lim mem) ns ws →
    (∀ la ∈ las, ArgReads sup la) →
    op.sem ns = some (.bool bv) →
    (∃ c ρl' mem' b' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn L p ρl rest) c
          (Lir.atState mem' ctx fn L' p' ρl' rest) ∧
        BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
        BoolVal tWord fWord bv w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn L p ρl rest)

/-! ## Schema Helpers (Mirroring `Rt.BigNat.Proof` for `SafeNatVal` + `BigHeapExt`) -/

private theorem exec_slow_safe {lp : Lir.Program} {ctx : Word} {mem : Memory}
    {sup fn L J : Nat} {F : Lir.Func} {sb jb : Lir.Block} {ρl ρ_in : Lir.Env}
    {rest : List Lir.Frame} {rSlow x : Nat} {slowFn : Lir.FunId} {la lb : Lir.Arg}
    {wa wb : Word} {Post : Memory → Word → Prop}
    (hF : lp.funcs[fn]? = some F)
    (hsb : F.blocks[L]? = some sb)
    (hsbody : sb.body.toList = [.call [rSlow] slowFn [la, lb]])
    (hsterm : sb.term = .jump ⟨J, [.v rSlow]⟩)
    (hjb : F.blocks[J]? = some jb) (hjp : jb.params = [x])
    (hrS : sup ≤ rSlow) (hfr : ∀ y, y < sup → ρ_in[y]? = ρl[y]?)
    (ha : la.eval ρ_in = some wa) (hb : lb.eval ρ_in = some wb)
    (hslow : ProcSpec lp slowFn ctx [wa, wb] mem (fun mem' w => BigHeapExt ctx mem mem' ∧ Post mem' w)) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn L 0 ρ_in rest) c
          (Lir.atState mem' ctx fn J 0 ρl' rest) ∧
        BigHeapExt ctx mem mem' ∧ Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn L 0 ρ_in rest) := by
  have hpos : 0 < sb.body.size := by rw [← Array.length_toList, hsbody]; simp
  have hcall : sb.body[0] = .call [rSlow] slowFn [la, lb] := by
    rw [← Array.getElem_toList (h := hpos)]; simp [hsbody]
  rcases call_procSpec (rest := rest) hF hsb hpos hcall (evalArgs_two_s ha hb) hslow with
    ⟨c, mem', w, hstar, hext, hpost⟩ | hfail
  · have hpos1 : 1 = sb.body.size := by rw [← Array.length_toList, hsbody]; simp
    have hjmp := Lir.jump_at (p := lp) (mem := mem') (ctx := ctx) (rest := rest) (pos := 1)
      (ρ := ρ_in.insert rSlow w) (e := ⟨J, [.v rSlow]⟩) (vals := [w])
      (ρ' := (ρ_in.insert rSlow w).insert x w)
      hF hsb hpos1 hsterm (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb (by simp [hjp, Lir.bindParams])
    left
    refine ⟨_, (ρ_in.insert rSlow w).insert x w, mem', w,
      hstar.trans (Lir.star_of_step hjmp), hext, hpost, by simp, ?_⟩
    intro y hy hyx
    rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (by omega)]
    exact hfr y hy
  · exact Or.inr hfail

private theorem binFastSlow_code_s {f : FunId} {F : Lir.Func} {off : Nat} {starts : NatMap Nat}
    {C : List PBlock} (hH : Holds f F off starts C) {st : St} {k : Nat} {slowFn : Lir.FunId}
    {x : Nat} {a b : Lir.Arg} {fastBody : List Lir.Stmt} {fastRes : Lir.Arg}
    (hC : Ext C (BinFastSlowSt st k slowFn x a b fastBody fastRes)) (hl : Labels st) :
    let tagReg := st.fresh + k
    let rSlow := tagReg + 1
    let n := st.next
    (∃ lb, F.blocks[off + st.cur]? = some lb ∧
      lb.body.toList = st.acc.reverse ++ [.assign tagReg (.bin .and .w64 a b)] ∧
      lb.term = .br .tz .w64 (.v tagReg) (.imm 1) ⟨off + (n + 1), []⟩ ⟨off + n, []⟩) ∧
    (∃ fb, F.blocks[off + n]? = some fb ∧ fb.params = [] ∧ fb.body.toList = fastBody ∧
      fb.term = .jump ⟨off + (n + 2), [fastRes]⟩) ∧
    (∃ sb, F.blocks[off + (n + 1)]? = some sb ∧ sb.params = [] ∧
      sb.body.toList = [.call [rSlow] slowFn [a, b]] ∧
      sb.term = .jump ⟨off + (n + 2), [.v rSlow]⟩) ∧
    (∃ jb, F.blocks[off + (n + 2)]? = some jb ∧ jb.params = [x]) := by
  have hcur := hl.cur
  let tagReg := st.fresh + k
  let rSlow := tagReg + 1
  let n := st.next
  refine ⟨?_, ?_, ?_, ?_⟩
  · let curBlk : PBlock :=
      { params := st.params, body := (.assign tagReg (.bin .and .w64 a b) :: st.acc).reverse,
        term := .br .tz (.v tagReg) (.imm 1) (loc (n + 1)) (loc n) }
    obtain ⟨lb, hres, hlb⟩ := hH (hC.done (j := st.cur) (b := curBlk) (by
      simp only [BinFastSlowSt, NatMap.get?_insert]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [↓reduceIte, curBlk, tagReg, n]))
    obtain ⟨-, hbody, hterm⟩ := resolveBlock_ok hres
    simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq, curBlk] at hterm
    exact ⟨lb, hlb, by rw [hbody]; simp [curBlk, tagReg], hterm.symm⟩
  · obtain ⟨fb, hres, hfb⟩ := hH (hC.done (j := n)
      (b := { body := fastBody, term := .jump ⟨.loc (n + 2), [fastRes]⟩ }) (by
        simp only [BinFastSlowSt, NatMap.get?_insert]
        rw [ite_eq_right (by omega)]; simp only [↓reduceIte, n]))
    obtain ⟨hp, hbody, hterm⟩ := resolveBlock_ok hres
    simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hterm
    exact ⟨fb, hfb, hp, hbody, hterm.symm⟩
  · obtain ⟨sb, hres, hsb⟩ := hH (hC.done (j := n + 1)
      (b := { body := [.call [rSlow] slowFn [a, b]], term := .jump ⟨.loc (n + 2), [.v rSlow]⟩, cold := true }) (by
        simp only [BinFastSlowSt, NatMap.get?_insert, ↓reduceIte, n, rSlow, tagReg]))
    obtain ⟨hp, hbody, hterm⟩ := resolveBlock_ok hres
    simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hterm
    exact ⟨sb, hsb, hp, hbody, hterm.symm⟩
  · have hopen : Open (BinFastSlowSt st k slowFn x a b fastBody fastRes) := by
      simp only [Open, BinFastSlowSt, NatMap.get?_insert]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      cases hq : st.done.get? (n + 2) with
      | none => rfl
      | some _ => have := hl.done hq; omega
    obtain ⟨jb0, hjb0, hjp0, -⟩ := hC.cur hopen
    obtain ⟨jb, hres, hjb⟩ := hH hjb0
    obtain ⟨hjp, -, -⟩ := resolveBlock_ok hres
    exact ⟨jb, hjb, hjp.trans hjp0⟩

private theorem binFastSlow_safe_run {f : FunId} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st : St} {k : Nat} {slowFn : Lir.FunId} {x : Nat} {la lb : Lir.Arg}
    {fastBody : List Lir.Stmt} {fastRes : Lir.Arg}
    (hC : Ext C (BinFastSlowSt st k slowFn x la lb fastBody fastRes))
    (hl : Labels st) (hsup : sup ≤ st.fresh)
    (hnc : ∀ s ∈ fastBody, s.isCall = false)
    {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {b lim : Word}
    {p q : Nat} {wa wb : Word} {Post : Word → Memory → Word → Prop}
    (hb : BumpAt ctx mem b lim)
    (ha : la.eval ρl = some wa) (hbl : lb.eval ρl = some wb)
    (hra : ArgReads sup la) (hrb : ArgReads sup lb)
    (hpa : SafeNatVal ctx b lim mem p wa) (hqb : SafeNatVal ctx b lim mem q wb)
    (hfast : Rt.natWord p = some wa → Rt.natWord q = some wb →
      ∃ ρf w,
        Lir.execList (ρl.insert (st.fresh + k) (wa &&& wb)) mem ctx fastBody = some (ρf, mem) ∧
        fastRes.eval ρf = some w ∧ Post b mem w ∧
        ∀ y, y < sup → ρf[y]? = ρl[y]?)
    (hslow : ProcSpec lp slowFn ctx [wa, wb] mem (fun mem' w =>
      BigHeapExt ctx mem mem' ∧ ∀ b', BumpAt ctx mem' b' lim → Post b' mem' w)) :
    (∃ c ρl' mem' b' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + (st.next + 2)) 0 ρl' rest) ∧
        BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
        Post b' mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  obtain ⟨⟨lbk, hlb, hlbody, hlterm⟩, ⟨fb, hfb, hfp, hfbody, hfterm⟩,
    ⟨sb, hsb, hsp, hsbody, hsterm⟩, ⟨jb, hjb, hjp⟩⟩ := binFastSlow_code_s hH hC hl
  let tagReg := st.fresh + k
  let rSlow := tagReg + 1
  let ρ₁ := ρl.insert tagReg (wa &&& wb)
  have hx1 : Lir.execList ρl mem ctx [.assign tagReg (.bin .and .w64 la lb)] = some (ρ₁, mem) := by
    simp [lir_eval, ha, hbl, ρ₁]
  have hstar1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := [])
    hF hlb (by simpa using hlbody) (by simp [Lir.Stmt.isCall]) hx1
  simp only [List.length_reverse] at hstar1
  have hlpos : st.acc.length + 1 = lbk.body.size := by rw [← Array.length_toList, hlbody]; simp
  cases htz : Lir.Cond.holds .tz .w64 (wa &&& wb) 1 with
  | false =>
    obtain ⟨hwa, hwb⟩ := (NatVal.and_tz_one_false_iff hpa.toNatVal hqb.toNatVal).mp htz
    obtain ⟨ρf, w, hxf, hres, hpost, hframe⟩ := hfast hwa hwb
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ₁) (ρ' := ρ₁)
      (e := ⟨off + st.next, []⟩) (vals := []) (va := wa &&& wb) (vb := 1)
      hF hlb hlpos hlterm (by simp [Lir.Arg.eval, ρ₁, tagReg]) rfl (by simp [htz]) rfl
      hfb (by simp [hfp, Lir.bindParams])
    have hstarf := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hfb (by simpa using hfbody) hnc hxf
    simp only [List.length_nil, Nat.zero_add] at hstarf
    have hfpos : fastBody.length = fb.body.size := by rw [← Array.length_toList, hfbody]
    have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest)
      (pos := fastBody.length) (ρ := ρf) (e := ⟨off + (st.next + 2), [fastRes]⟩)
      (vals := [w]) (ρ' := ρf.insert x w) hF hfb hfpos hfterm (evalArgs_one_s hres)
      hjb (by simp [hjp, Lir.bindParams])
    left
    refine ⟨_, ρf.insert x w, mem, b, w,
      hstar1.trans ((Lir.star_of_step hbr).trans (hstarf.trans (Lir.star_of_step hjmp))),
      .refl ctx mem, hb, Nat.le_refl _, hpost, by simp, ?_⟩
    intro y hy hyx; rw [Lir.env_insert_ne _ _ (Ne.symm hyx)]; exact hframe y hy
  | true =>
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ₁) (ρ' := ρ₁)
      (e := ⟨off + (st.next + 1), []⟩) (vals := []) (va := wa &&& wb) (vb := 1)
      hF hlb hlpos hlterm (by simp [Lir.Arg.eval, ρ₁, tagReg]) rfl (by simp [htz]) rfl
      hsb (by simp [hsp, Lir.bindParams])
    have hpre := hstar1.trans (Lir.star_of_step hbr)
    have ha1 : la.eval ρ₁ = some wa := arg_eval_s hra (env_frame_s (by omega) _) ha
    have hb1 : lb.eval ρ₁ = some wb := arg_eval_s hrb (env_frame_s (by omega) _) hbl
    rcases exec_slow_safe (sup := sup) hF hsb hsbody hsterm hjb hjp (by omega)
        (env_frame_s (by omega) _) ha1 hb1 hslow with
      ⟨c, ρl', mem', w, hrunS, hext, hpost, hrx, hfr⟩ | hfail
    · obtain ⟨b', hb', hble'⟩ := hext.bump hb
      exact Or.inl ⟨_, ρl', mem', b', w, hpre.trans hrunS, hext, hb', hble', hpost b' hb', hrx, hfr⟩
    · exact Or.inr (hfail.prepend hpre)

private theorem binOvfSlow_code_s {f : FunId} {F : Lir.Func} {off : Nat} {starts : NatMap Nat}
    {C : List PBlock} (hH : Holds f F off starts C) {st : St} {slowFn : Lir.FunId} {x : Nat}
    {a b : Lir.Arg} {fastBody : List Lir.Stmt} {fastTerm : PTerm}
    {okBody : List Lir.Stmt} {okRes : Lir.Arg} {rSlow1 rSlow2 f' : Nat}
    (hC : Ext C (BinOvfSlowSt st slowFn x a b fastBody fastTerm okBody okRes rSlow1 rSlow2 f'))
    (hl : Labels st) :
    let tagReg := st.fresh
    let n := st.next
    (∃ lb, F.blocks[off + st.cur]? = some lb ∧
      lb.body.toList = st.acc.reverse ++ [.assign tagReg (.bin .and .w64 a b)] ∧
      lb.term = .br .tz .w64 (.v tagReg) (.imm 1) ⟨off + (n + 2), []⟩ ⟨off + n, []⟩) ∧
    (∃ fb, F.blocks[off + n]? = some fb ∧ fb.params = [] ∧ fb.body.toList = fastBody ∧
      resolveTerm f off starts fastTerm = .ok fb.term) ∧
    (∃ okb, F.blocks[off + (n + 1)]? = some okb ∧ okb.params = [] ∧ okb.body.toList = okBody ∧
      okb.term = .jump ⟨off + (n + 4), [okRes]⟩) ∧
    (∃ st1, F.blocks[off + (n + 2)]? = some st1 ∧ st1.params = [] ∧
      st1.body.toList = [.call [rSlow1] slowFn [a, b]] ∧
      st1.term = .jump ⟨off + (n + 4), [.v rSlow1]⟩) ∧
    (∃ st2, F.blocks[off + (n + 3)]? = some st2 ∧ st2.params = [] ∧
      st2.body.toList = [.call [rSlow2] slowFn [a, b]] ∧
      st2.term = .jump ⟨off + (n + 4), [.v rSlow2]⟩) ∧
    (∃ jb, F.blocks[off + (n + 4)]? = some jb ∧ jb.params = [x]) := by
  have hcur := hl.cur
  let tagReg := st.fresh
  let n := st.next
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · let curBlk : PBlock :=
      { params := st.params, body := (.assign tagReg (.bin .and .w64 a b) :: st.acc).reverse,
        term := .br .tz (.v tagReg) (.imm 1) (loc (n + 2)) (loc n) }
    obtain ⟨lb, hres, hlb⟩ := hH (hC.done (j := st.cur) (b := curBlk) (by
      simp only [BinOvfSlowSt, NatMap.get?_insert]
      repeat (rw [ite_eq_right (by omega)])
      simp only [↓reduceIte, curBlk, tagReg, n]))
    obtain ⟨-, hbody, hterm⟩ := resolveBlock_ok hres
    simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq, curBlk] at hterm
    exact ⟨lb, hlb, by rw [hbody]; simp [curBlk, tagReg], hterm.symm⟩
  · obtain ⟨fb, hres, hfb⟩ := hH (hC.done (j := n) (b := { body := fastBody, term := fastTerm }) (by
      simp only [BinOvfSlowSt, NatMap.get?_insert]
      repeat (rw [ite_eq_right (by omega)])
      simp only [↓reduceIte, n]))
    obtain ⟨hp, hbody, hterm⟩ := resolveBlock_ok hres
    exact ⟨fb, hfb, hp, hbody, hterm⟩
  · obtain ⟨okb, hres, hokb⟩ := hH (hC.done (j := n + 1)
      (b := { body := okBody, term := .jump ⟨.loc (n + 4), [okRes]⟩ }) (by
        simp only [BinOvfSlowSt, NatMap.get?_insert]
        repeat (rw [ite_eq_right (by omega)])
        simp only [↓reduceIte, n]))
    obtain ⟨hp, hbody, hterm⟩ := resolveBlock_ok hres
    simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hterm
    exact ⟨okb, hokb, hp, hbody, hterm.symm⟩
  · obtain ⟨st1, hres, hst1⟩ := hH (hC.done (j := n + 2)
      (b := { body := [.call [rSlow1] slowFn [a, b]], term := .jump ⟨.loc (n + 4), [.v rSlow1]⟩, cold := true }) (by
        simp only [BinOvfSlowSt, NatMap.get?_insert]
        rw [ite_eq_right (by omega)]; simp only [↓reduceIte, n]))
    obtain ⟨hp, hbody, hterm⟩ := resolveBlock_ok hres
    simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hterm
    exact ⟨st1, hst1, hp, hbody, hterm.symm⟩
  · obtain ⟨st2, hres, hst2⟩ := hH (hC.done (j := n + 3)
      (b := { body := [.call [rSlow2] slowFn [a, b]], term := .jump ⟨.loc (n + 4), [.v rSlow2]⟩, cold := true }) (by
        simp only [BinOvfSlowSt, NatMap.get?_insert, ↓reduceIte, n]))
    obtain ⟨hp, hbody, hterm⟩ := resolveBlock_ok hres
    simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hterm
    exact ⟨st2, hst2, hp, hbody, hterm.symm⟩
  · have hopen : Open (BinOvfSlowSt st slowFn x a b fastBody fastTerm okBody okRes rSlow1 rSlow2 f') := by
      simp only [Open, BinOvfSlowSt, NatMap.get?_insert]
      repeat (rw [ite_eq_right (by omega)])
      cases hq : st.done.get? (n + 4) with
      | none => rfl
      | some _ => have := hl.done hq; omega
    obtain ⟨jb0, hjb0, hjp0, -⟩ := hC.cur hopen
    obtain ⟨jb, hres, hjb⟩ := hH hjb0
    obtain ⟨hjp, -, -⟩ := resolveBlock_ok hres
    exact ⟨jb, hjb, hjp.trans hjp0⟩

/-! ## All 16 Safe `Nat` Primitives & `natSuccPeelBig_safe_sim` -/

theorem natAddBig_safe_sim {f : FunId} {lp : Lir.Program} {ctx : Word} {procs : BigNatProcs}
    (hslow : SafeSlowNatBinSpec lp ctx procs.add (· + ·))
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {la lb : Lir.Arg}
    (hrun : (natAddBig procs x la lb).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    SafePrimCoreBig lp ctx sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natAdd [la, lb] := by
  sbig_run at hrun; subst hrun
  let f0 : Nat := st.fresh
  have hstEq : Ext C (BinOvfSlowSt st procs.add x la lb
      [.assign (f0 + 1) (.bin .sub .w64 lb (.imm 1))]
      (.brOvf .addC (f0 + 2) la (.v (f0 + 1)) (loc (st.next + 1)) (loc (st.next + 3)))
      [] (.v (f0 + 2)) (f0 + 3) (f0 + 4) (f0 + 5)) := hC
  obtain ⟨⟨lbk, hlb, hlbody, hlterm⟩, ⟨fb, hfb, hfp, hfbody, hfterm⟩,
    ⟨okb, hokb, hokp, hokbody, hokterm⟩, ⟨st1, hst1, hst1p, hst1body, hst1term⟩,
    ⟨st2, hst2, hst2p, hst2body, hst2term⟩, ⟨jb, hjb, hjp⟩⟩ := binOvfSlow_code_s hH hstEq hl
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hfterm
  intro ρl mem rest b lim ns ws n hb hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hbl, hpa, hqb⟩ := safenv_two hws hrel
  have hra := hreads la (by simp); have hrb := hreads lb (by simp)
  have hns : n = p + q := by have := sem_nat2 .natAdd (by decide) p q; rw [this] at hsem; cases hsem; rfl
  subst hns
  let ρ₁ := ρl.insert f0 (wa &&& wb)
  have hx1 : Lir.execList ρl mem ctx [.assign f0 (.bin .and .w64 la lb)] = some (ρ₁, mem) := by
    simp [lir_eval, ha, hbl, ρ₁]
  have hstar1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := [])
    hF hlb (by simpa using hlbody) (by simp [Lir.Stmt.isCall]) hx1
  simp only [List.length_reverse] at hstar1
  have hlpos : st.acc.length + 1 = lbk.body.size := by rw [← Array.length_toList, hlbody]; simp
  have ha1 : la.eval ρ₁ = some wa := arg_eval_s hra (env_frame_s hsup _) ha
  have hb1 : lb.eval ρ₁ = some wb := arg_eval_s hrb (env_frame_s hsup _) hbl
  cases htz : Lir.Cond.holds .tz .w64 (wa &&& wb) 1 with
  | true =>
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ₁) (ρ' := ρ₁)
      (e := ⟨off + (st.next + 2), []⟩) (vals := []) (va := wa &&& wb) (vb := 1)
      hF hlb hlpos hlterm (by simp [Lir.Arg.eval, ρ₁, f0]) rfl (by simp [htz]) rfl
      hst1 (by simp [hst1p, Lir.bindParams])
    have hpre := hstar1.trans (Lir.star_of_step hbr)
    rcases exec_slow_safe hF hst1 hst1body hst1term hjb hjp (by omega)
        (env_frame_s hsup _) ha1 hb1 (hslow mem b lim p q wa wb hb hpa hqb) with
      ⟨c, ρl', mem', w, hrunS, hext, hnv, hrx, hfr⟩ | hfail
    · obtain ⟨b', hb', hble'⟩ := hext.bump hb
      exact Or.inl ⟨_, ρl', mem', b', w, hpre.trans hrunS, hext, hb', hble', hnv b' hb', hrx, hfr⟩
    · exact Or.inr (hfail.prepend hpre)
  | false =>
    obtain ⟨hwa, hwb⟩ := (NatVal.and_tz_one_false_iff hpa.toNatVal hqb.toNatVal).mp htz
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ₁) (ρ' := ρ₁)
      (e := ⟨off + st.next, []⟩) (vals := []) (va := wa &&& wb) (vb := 1)
      hF hlb hlpos hlterm (by simp [Lir.Arg.eval, ρ₁, f0]) rfl (by simp [htz]) rfl
      hfb (by simp [hfp, Lir.bindParams])
    let ρ₂ := ρ₁.insert (f0 + 1) (wb - 1)
    have hx2 : Lir.execList ρ₁ mem ctx [.assign (f0 + 1) (.bin .sub .w64 lb (.imm 1))] = some (ρ₂, mem) := by
      simp [lir_eval, hb1, ρ₂]
    have hstar2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hfb (by simpa using hfbody) (by simp [Lir.Stmt.isCall]) hx2
    simp only [List.length_nil, Nat.zero_add, List.length_singleton] at hstar2
    have hfpos : 1 = fb.body.size := by rw [← Array.length_toList, hfbody]; simp
    have ha2 : la.eval ρ₂ = some wa := arg_eval_s hra (env_frame_s (by omega) _) ha1
    have hb2 : lb.eval ρ₂ = some wb := arg_eval_s hrb (env_frame_s (by omega) _) hb1
    let ρ₃ := ρ₂.insert (f0 + 2) (wa + (wb - 1))
    by_cases hcar : wa + (wb - 1) < wa
    · have hovf := Lir.brOvf_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
        (ρ := ρ₂) (ρ' := ρ₃) (e := ⟨off + (st.next + 3), []⟩) (vals := [])
        (va := wa) (vb := wb - 1) hF hfb hfpos hfterm.symm ha2 (by simp [Lir.Arg.eval, ρ₂])
        (by simp [Lir.Ovf.eval, hcar]) rfl hst2 (by simp [Lir.Ovf.eval, hst2p, Lir.bindParams, ρ₃])
      have hpre := hstar1.trans ((Lir.star_of_step hbr).trans (hstar2.trans (Lir.star_of_step hovf)))
      have ha3 : la.eval ρ₃ = some wa := arg_eval_s hra (env_frame_s (by omega) _) ha2
      have hb3 : lb.eval ρ₃ = some wb := arg_eval_s hrb (env_frame_s (by omega) _) hb2
      have hfr3 : ∀ y, y < sup → ρ₃[y]? = ρl[y]? := fun y hy => by
        rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]
      rcases exec_slow_safe hF hst2 hst2body hst2term hjb hjp (by omega)
          hfr3 ha3 hb3 (hslow mem b lim p q wa wb hb hpa hqb) with
        ⟨c, ρl', mem', w, hrunS, hext, hnv, hrx, hfr⟩ | hfail
      · obtain ⟨b', hb', hble'⟩ := hext.bump hb
        exact Or.inl ⟨_, ρl', mem', b', w, hpre.trans hrunS, hext, hb', hble', hnv b' hb', hrx, hfr⟩
      · exact Or.inr (hfail.prepend hpre)
    · have hok := Lir.brOvf_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
        (ρ := ρ₂) (ρ' := ρ₃) (e := ⟨off + (st.next + 1), []⟩) (vals := [])
        (va := wa) (vb := wb - 1) hF hfb hfpos hfterm.symm ha2 (by simp [Lir.Arg.eval, ρ₂])
        (by simp [Lir.Ovf.eval, hcar]) rfl hokb (by simp [Lir.Ovf.eval, hokp, Lir.bindParams, ρ₃])
      have hokpos : 0 = okb.body.size := by rw [← Array.length_toList, hokbody]; rfl
      have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 0)
        (ρ := ρ₃) (e := ⟨off + (st.next + 4), [.v (f0 + 2)]⟩)
        (vals := [wa + (wb - 1)]) (ρ' := ρ₃.insert x (wa + (wb - 1))) hF hokb hokpos hokterm
        (by simp [Lir.evalArgs, Lir.Arg.eval, ρ₃]) hjb (by simp [hjp, Lir.bindParams])
      left
      refine ⟨_, ρ₃.insert x (wa + (wb - 1)), mem, b, wa + (wb - 1),
        hstar1.trans ((Lir.star_of_step hbr).trans (hstar2.trans
          ((Lir.star_of_step hok).trans (Lir.star_of_step hjmp)))),
        .refl ctx mem, hb, Nat.le_refl _, .small (natAdd_word (natAdd_operands hwa hwb).2 hcar), by simp, ?_⟩
      intro y hy hyx
      rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (by omega),
        Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]

theorem natSubBig_safe_sim {f : FunId} {lp : Lir.Program} {ctx : Word} {procs : BigNatProcs}
    (hslow : SafeSlowNatBinSpec lp ctx procs.sub (· - ·))
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {la lb : Lir.Arg}
    (hrun : (natSubBig procs x la lb).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    SafePrimCoreBig lp ctx sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natSub [la, lb] := by
  sbig_run at hrun; subst hrun
  let f0 : Nat := st.fresh
  have hstEq : Ext C (BinFastSlowSt st 3 procs.sub x la lb
      [ .assign f0 (.bin .sub .w64 la lb)
      , .assign (f0 + 1) (.bin .or .w64 (.v f0) (.imm 1))
      , .assign (f0 + 2) (.select .ult .w64 la lb (.imm 1) (.v (f0 + 1))) ]
      (.v (f0 + 2))) := hC
  intro ρl mem rest b lim ns ws n hb hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hbl, hpa, hqb⟩ := safenv_two hws hrel
  have hra := hreads la (by simp); have hrb := hreads lb (by simp)
  have hns : n = p - q := by have := sem_nat2 .natSub (by decide) p q; rw [this] at hsem; cases hsem; rfl
  subst hns
  refine binFastSlow_safe_run (Post := fun b' m' w => SafeNatVal ctx b' lim m' (p - q) w)
    hF hH hstEq hl hsup (by simp [Lir.Stmt.isCall]) hb ha hbl hra hrb hpa hqb ?_
    (hslow mem b lim p q wa wb hb hpa hqb)
  intro hwa hwb
  let ρ₁ := ρl.insert (f0 + 3) (wa &&& wb)
  let d := wa - wb; let r := d ||| 1; let w := if wa < wb then (1 : Word) else r
  let ρf := ((ρ₁.insert f0 d).insert (f0 + 1) r).insert (f0 + 2) w
  have ha1 : la.eval ρ₁ = some wa := arg_eval_s hra (env_frame_s (by omega) _) ha
  have hb1 : lb.eval ρ₁ = some wb := arg_eval_s hrb (env_frame_s (by omega) _) hbl
  have ha2 : la.eval ((ρ₁.insert f0 d).insert (f0 + 1) r) = some wa :=
    arg_eval_s hra (fun y hy => by rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]) ha1
  have hb2 : lb.eval ((ρ₁.insert f0 d).insert (f0 + 1) r) = some wb :=
    arg_eval_s hrb (fun y hy => by rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]) hb1
  refine ⟨ρf, w, ?_, by simp [Lir.Arg.eval, ρf], .small (natSub_word hwa hwb), ?_⟩
  · change Lir.execList ρ₁ mem ctx _ = _
    simp [lir_eval, ha1, hb1, ha2, hb2, ρf, w, r, d]
  · intro y hy
    rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega),
      Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]

theorem natPredBig_safe_sim {f : FunId} {lp : Lir.Program} {ctx : Word} {procs : BigNatProcs}
    (hslow : SafeSlowNatUnSpec lp ctx procs.pred (· - 1))
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {la : Lir.Arg}
    (hrun : (natPredBig procs x la).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    SafePrimCoreBig lp ctx sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natPred [la] := by
  sbig_run at hrun; subst hrun
  have hcur := hl.cur
  let f0 : Nat := st.fresh
  let n0 : Nat := st.next
  let bCur : PBlock := {
    params := st.params, body := st.acc.reverse,
    term := .br .tz la (.imm 1) (loc (n0 + 1)) (loc n0) }
  let bFast : PBlock :=
    { body := [.assign f0 (.bin .sub .w64 la (.imm 2)),
               .assign (f0 + 1) (.select .eq .w64 la (.imm 1) (.imm 1) (.v f0))],
      term := .jump ⟨.loc (n0 + 2), [.v (f0 + 1)]⟩ }
  let bSlow : PBlock :=
    { body := [.call [f0 + 2] procs.pred [la]],
      term := .jump ⟨.loc (n0 + 2), [.v (f0 + 2)]⟩, cold := true }
  have hC' : Ext C (UnFastSlowSt st procs.pred x la bFast.body (.v (f0 + 1)) (f0 + 2) (f0 + 3)) := hC
  obtain ⟨lbk, hresCur, hlb⟩ := hH (hC'.done (j := st.cur) (b := bCur) (by
    simp only [UnFastSlowSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp [bCur, n0]))
  obtain ⟨-, hlbody, hlterm⟩ := resolveBlock_ok hresCur
  simp only [bCur, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hlterm
  obtain ⟨fb, hresF, hfb⟩ := hH (hC'.done (j := n0) (b := bFast) (by
    simp only [UnFastSlowSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega)]; simp [bFast, n0]))
  obtain ⟨hfp, hfbody, hfterm⟩ := resolveBlock_ok hresF
  simp only [bFast, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hfterm
  obtain ⟨sb, hresS, hsb⟩ := hH (hC'.done (j := n0 + 1) (b := bSlow) (by
    simp only [UnFastSlowSt, NatMap.get?_insert, ↓reduceIte, bSlow, n0, f0]))
  obtain ⟨hsp, hsbody, hsterm⟩ := resolveBlock_ok hresS
  simp only [bSlow, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hsterm
  have hopen : Open (UnFastSlowSt st procs.pred x la bFast.body (.v (f0 + 1)) (f0 + 2) (f0 + 3)) := by
    simp only [Open, UnFastSlowSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    cases hq : st.done.get? (n0 + 2) with
    | none => rfl
    | some _ => have := hl.done hq; omega
  obtain ⟨jb0, hjb0, hjp0, -⟩ := hC'.cur hopen
  obtain ⟨jb, hresJ, hjb⟩ := hH hjb0
  obtain ⟨hjp, -, -⟩ := resolveBlock_ok hresJ
  have hjparams : jb.params = [x] := hjp.trans hjp0
  have hlpos : st.acc.length = lbk.body.size := by rw [← Array.length_toList, hlbody]; simp [bCur]
  intro ρl mem rest b lim ns ws n hb hws hrel hreads hsem
  obtain ⟨p, wa, rfl, ha, hpa⟩ := safenv_one hws hrel
  have hra := hreads la (by simp)
  have hns : n = p - 1 := by
    have h1 : Lam.Prim.natPred.sem [p] = some (.nat (p - 1)) := by
      simp [Lam.Prim.sem, Src.PrimOp.eval2]
    rw [h1] at hsem; cases hsem; rfl
  subst hns
  cases htz : Lir.Cond.holds .tz .w64 wa 1 with
  | false =>
    have hwa := (NatVal.tz_one_false_iff hpa.toNatVal).mp htz
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + n0, []⟩) (vals := []) (va := wa) (vb := 1)
      hF hlb hlpos hlterm.symm ha rfl (by simp [htz]) rfl hfb (by simp [hfp, bFast, Lir.bindParams])
    let d := wa - 2; let w := if wa = 1 then (1 : Word) else d
    let ρf := (ρl.insert f0 d).insert (f0 + 1) w
    have ha1 : la.eval (ρl.insert f0 (wa - 2)) = some wa := arg_eval_s hra (env_frame_s hsup _) ha
    have hxf : Lir.execList ρl mem ctx bFast.body = some (ρf, mem) := by
      simp [bFast, lir_eval, ha, ha1, ρf, w, d]
    have hstarf := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hfb (by simpa [bFast] using hfbody) (by simp [bFast, Lir.Stmt.isCall]) hxf
    simp only [List.length_nil, Nat.zero_add] at hstarf
    have hfpos : 2 = fb.body.size := by rw [← Array.length_toList, hfbody]; simp [bFast]
    have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 2)
      (ρ := ρf) (e := ⟨off + (n0 + 2), [.v (f0 + 1)]⟩) (vals := [w]) (ρ' := ρf.insert x w)
      hF hfb hfpos hfterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval, ρf]) hjb (by simp [hjparams, Lir.bindParams])
    left
    refine ⟨_, ρf.insert x w, mem, b, w,
      (Lir.star_of_step hbr).trans (hstarf.trans (Lir.star_of_step hjmp)),
      .refl ctx mem, hb, Nat.le_refl _, .small (natPred_word hwa), by simp, ?_⟩
    intro y hy hyx
    rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]
  | true =>
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + (n0 + 1), []⟩) (vals := []) (va := wa) (vb := 1)
      hF hlb hlpos hlterm.symm ha rfl (by simp [htz]) rfl hsb (by simp [hsp, bSlow, Lir.bindParams])
    have hspos0 : 0 < sb.body.size := by rw [← Array.length_toList, hsbody]; simp [bSlow]
    have hscall : sb.body[0] = .call [f0 + 2] procs.pred [la] := by
      rw [← Array.getElem_toList (h := hspos0)]; simp [hsbody, bSlow]
    rcases call_procSpec (rest := rest) hF hsb hspos0 hscall (evalArgs_one_s ha)
        (hslow mem b lim p wa hb hpa) with
      ⟨c, mem', w, hcall, hext, hnv⟩ | hfail
    · obtain ⟨b', hb', hble'⟩ := hext.bump hb
      have hspos1 : 1 = sb.body.size := by rw [← Array.length_toList, hsbody]; simp [bSlow]
      have hjmp := Lir.jump_at (p := lp) (mem := mem') (ctx := ctx) (rest := rest) (pos := 1)
        (ρ := ρl.insert (f0 + 2) w) (e := ⟨off + (n0 + 2), [.v (f0 + 2)]⟩)
        (vals := [w]) (ρ' := (ρl.insert (f0 + 2) w).insert x w)
        hF hsb hspos1 hsterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb (by simp [hjparams, Lir.bindParams])
      left
      refine ⟨_, (ρl.insert (f0 + 2) w).insert x w, mem', b', w,
        (Lir.star_of_step hbr).trans (hcall.trans (Lir.star_of_step hjmp)),
        hext, hb', hble', hnv b' hb', by simp, ?_⟩
      intro y hy hyx
      rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (by omega)]
    · exact Or.inr (hfail.prepend (Lir.star_of_step hbr))

theorem natSuccPeelBig_safe_sim {f : FunId} {lp : Lir.Program} {ctx : Word} {procs : BigNatProcs}
    (hslow : SafeSlowNatUnSpec lp ctx procs.pred (· - 1))
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x y : VReg}
    (hrun : (natSuccPeelBig procs x y).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) (hySup : y < sup)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {b lim : Word} {n : Nat} {wy : Word}
    (hb : BumpAt ctx mem b lim) (hry : ρl[y]? = some wy)
    (hnv : SafeNatVal ctx b lim mem (n + 1) wy) :
    (∃ c ρl' mem' b' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
        SafeNatVal ctx b' lim mem' n w ∧ ρl'[x]? = some w ∧
        ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  have hcore := natPredBig_safe_sim hslow hF hH hrun hC hl hsup
  exact hcore ρl mem rest b lim [n + 1] [wy] n hb (by simp [Lir.evalArgs, Lir.Arg.eval, hry])
    (.cons hnv .nil) (fun la hla => by simp at hla; subst hla; intro z hz; cases hz; exact hySup)
    (by simp [Lam.Prim.sem, Src.PrimOp.eval2])

theorem natMulBig_safe_sim {f : FunId} {lp : Lir.Program} {ctx : Word} {procs : BigNatProcs}
    (hslow : SafeSlowNatBinSpec lp ctx procs.mul (· * ·))
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {la lb : Lir.Arg}
    (hrun : (natMulBig procs x la lb).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    SafePrimCoreBig lp ctx sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natMul [la, lb] := by
  sbig_run at hrun; subst hrun
  let f0 : Nat := st.fresh
  have hstEq : Ext C (BinOvfSlowSt st procs.mul x la lb
      [.assign (f0 + 1) (.bin .shr .w64 la (.imm 1)), .assign (f0 + 2) (.bin .sub .w64 lb (.imm 1))]
      (.brOvf .mulOvf (f0 + 3) (.v (f0 + 1)) (.v (f0 + 2)) (loc (st.next + 1)) (loc (st.next + 3)))
      [.assign (f0 + 4) (.bin .or .w64 (.v (f0 + 3)) (.imm 1))] (.v (f0 + 4))
      (f0 + 5) (f0 + 6) (f0 + 7)) := hC
  obtain ⟨⟨lbk, hlb, hlbody, hlterm⟩, ⟨fb, hfb, hfp, hfbody, hfterm⟩,
    ⟨okb, hokb, hokp, hokbody, hokterm⟩, ⟨st1, hst1, hst1p, hst1body, hst1term⟩,
    ⟨st2, hst2, hst2p, hst2body, hst2term⟩, ⟨jb, hjb, hjp⟩⟩ := binOvfSlow_code_s hH hstEq hl
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hfterm
  intro ρl mem rest b lim ns ws n hb hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hbl, hpa, hqb⟩ := safenv_two hws hrel
  have hra := hreads la (by simp); have hrb := hreads lb (by simp)
  have hns : n = p * q := by have := sem_nat2 .natMul (by decide) p q; rw [this] at hsem; cases hsem; rfl
  subst hns
  let ρ₁ := ρl.insert f0 (wa &&& wb)
  have hx1 : Lir.execList ρl mem ctx [.assign f0 (.bin .and .w64 la lb)] = some (ρ₁, mem) := by
    simp [lir_eval, ha, hbl, ρ₁]
  have hstar1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := [])
    hF hlb (by simpa using hlbody) (by simp [Lir.Stmt.isCall]) hx1
  simp only [List.length_reverse] at hstar1
  have hlpos : st.acc.length + 1 = lbk.body.size := by rw [← Array.length_toList, hlbody]; simp
  have ha1 : la.eval ρ₁ = some wa := arg_eval_s hra (env_frame_s hsup _) ha
  have hb1 : lb.eval ρ₁ = some wb := arg_eval_s hrb (env_frame_s hsup _) hbl
  cases htz : Lir.Cond.holds .tz .w64 (wa &&& wb) 1 with
  | true =>
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ₁) (ρ' := ρ₁)
      (e := ⟨off + (st.next + 2), []⟩) (vals := []) (va := wa &&& wb) (vb := 1)
      hF hlb hlpos hlterm (by simp [Lir.Arg.eval, ρ₁, f0]) rfl (by simp [htz]) rfl
      hst1 (by simp [hst1p, Lir.bindParams])
    have hpre := hstar1.trans (Lir.star_of_step hbr)
    rcases exec_slow_safe hF hst1 hst1body hst1term hjb hjp (by omega)
        (env_frame_s hsup _) ha1 hb1 (hslow mem b lim p q wa wb hb hpa hqb) with
      ⟨c, ρl', mem', w, hrunS, hext, hnv, hrx, hfr⟩ | hfail
    · obtain ⟨b', hb', hble'⟩ := hext.bump hb
      exact Or.inl ⟨_, ρl', mem', b', w, hpre.trans hrunS, hext, hb', hble', hnv b' hb', hrx, hfr⟩
    · exact Or.inr (hfail.prepend hpre)
  | false =>
    obtain ⟨hwa, hwb⟩ := (NatVal.and_tz_one_false_iff hpa.toNatVal hqb.toNatVal).mp htz
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ₁) (ρ' := ρ₁)
      (e := ⟨off + st.next, []⟩) (vals := []) (va := wa &&& wb) (vb := 1)
      hF hlb hlpos hlterm (by simp [Lir.Arg.eval, ρ₁, f0]) rfl (by simp [htz]) rfl
      hfb (by simp [hfp, Lir.bindParams])
    let u := wa >>> (1 : Word); let t := wb - 1
    let ρ₂ := (ρ₁.insert (f0 + 1) u).insert (f0 + 2) t
    have hb_ins : lb.eval (ρ₁.insert (f0 + 1) u) = some wb := arg_eval_s hrb (env_frame_s (by omega) _) hb1
    have hx2 : Lir.execList ρ₁ mem ctx
        [.assign (f0 + 1) (.bin .shr .w64 la (.imm 1)),
         .assign (f0 + 2) (.bin .sub .w64 lb (.imm 1))] = some (ρ₂, mem) := by
      simp [lir_eval, ha1, hb_ins, ρ₂, u, t]
    have hstar2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hfb (by simpa using hfbody) (by simp [Lir.Stmt.isCall]) hx2
    simp only [List.length_nil, Nat.zero_add, List.length_cons, Nat.reduceAdd] at hstar2
    have hfpos : 2 = fb.body.size := by rw [← Array.length_toList, hfbody]; simp
    let prod := u * t; let ρ₃ := ρ₂.insert (f0 + 3) prod
    have hu2 : (Lir.Arg.v (f0 + 1)).eval ρ₂ = some u := by
      simp only [Lir.Arg.eval, ρ₂]; rw [Lir.env_insert_ne _ _ (by omega)]; simp
    have ht2 : (Lir.Arg.v (f0 + 2)).eval ρ₂ = some t := by simp [Lir.Arg.eval, ρ₂]
    by_cases hovf : u.toNat * t.toNat ≥ 2 ^ 64
    · have hbrOvf := Lir.brOvf_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 2)
        (ρ := ρ₂) (ρ' := ρ₃) (e := ⟨off + (st.next + 3), []⟩) (vals := []) (va := u) (vb := t)
        hF hfb hfpos hfterm.symm hu2 ht2 (by simp [Lir.Ovf.eval, hovf]) rfl
        hst2 (by simp [Lir.Ovf.eval, hst2p, Lir.bindParams, ρ₃, prod])
      have hpre := hstar1.trans ((Lir.star_of_step hbr).trans (hstar2.trans (Lir.star_of_step hbrOvf)))
      have hfr3 : ∀ y, y < sup → ρ₃[y]? = ρl[y]? := fun y hy => by
        rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega),
          Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]
      have ha3 := arg_eval_s hra hfr3 ha
      have hb3 := arg_eval_s hrb hfr3 hbl
      rcases exec_slow_safe hF hst2 hst2body hst2term hjb hjp (by omega)
          hfr3 ha3 hb3 (hslow mem b lim p q wa wb hb hpa hqb) with
        ⟨c, ρl', mem', w, hrunS, hext, hnv, hrx, hfr⟩ | hfail
      · obtain ⟨b', hb', hble'⟩ := hext.bump hb
        exact Or.inl ⟨_, ρl', mem', b', w, hpre.trans hrunS, hext, hb', hble', hnv b' hb', hrx, hfr⟩
      · exact Or.inr (hfail.prepend hpre)
    · have hbrOk := Lir.brOvf_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 2)
        (ρ := ρ₂) (ρ' := ρ₃) (e := ⟨off + (st.next + 1), []⟩) (vals := []) (va := u) (vb := t)
        hF hfb hfpos hfterm.symm hu2 ht2 (by simp [Lir.Ovf.eval, hovf]) rfl
        hokb (by simp [Lir.Ovf.eval, hokp, Lir.bindParams, ρ₃, prod])
      let rF := prod ||| 1; let ρ₄ := ρ₃.insert (f0 + 4) rF
      have hxok : Lir.execList ρ₃ mem ctx [.assign (f0 + 4) (.bin .or .w64 (.v (f0 + 3)) (.imm 1))] =
          some (ρ₄, mem) := by simp [lir_eval, ρ₃, ρ₄, rF]
      have hstarOk := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
        hF hokb (by simpa using hokbody) (by simp [Lir.Stmt.isCall]) hxok
      simp only [List.length_nil, Nat.zero_add, List.length_singleton] at hstarOk
      have hokpos : 1 = okb.body.size := by rw [← Array.length_toList, hokbody]; simp
      have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
        (ρ := ρ₄) (e := ⟨off + (st.next + 4), [.v (f0 + 4)]⟩) (vals := [rF]) (ρ' := ρ₄.insert x rF)
        hF hokb hokpos hokterm (by simp [Lir.evalArgs, Lir.Arg.eval, ρ₄]) hjb (by simp [hjp, Lir.bindParams])
      left
      refine ⟨_, ρ₄.insert x rF, mem, b, rF,
        hstar1.trans ((Lir.star_of_step hbr).trans (hstar2.trans
          ((Lir.star_of_step hbrOk).trans (hstarOk.trans (Lir.star_of_step hjmp))))),
        .refl ctx mem, hb, Nat.le_refl _, .small (natMul_ovf_word hwa hwb hovf), by simp, ?_⟩
      intro y hy hyx
      rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (by omega),
        Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega),
        Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]

private def divModWord (o : Lir.BinOp) (u y : Word) : Word :=
  if o = .udiv then u / y else u % y

private theorem natDivModBig_safe_aux {f : FunId} {lp : Lir.Program} {ctx : Word}
    {o : Lir.BinOp} {zero : Lir.Arg → Lir.Arg} {slowFn : Lir.FunId}
    {op : Lam.Prim} {evalF : Nat → Nat → Nat}
    (ho : o = .udiv ∨ o = .urem)
    (hsemEq : ∀ p q, op.sem [p, q] = some (.nat (evalF p q)))
    (hzero : ∀ {ρ : Lir.Env} {la : Lir.Arg} {p : Nat} {wa : Word},
      la.eval ρ = some wa → Rt.natWord p = some wa →
      ∃ wz, (zero la).eval ρ = some wz ∧ Rt.natWord (evalF p 0) = some wz)
    (hnz : ∀ {p q : Nat} {wa wb : Word},
      Rt.natWord p = some wa → Rt.natWord q = some wb → q ≠ 0 →
      let qv := divModWord o (wa >>> 1) (wb >>> 1)
      Rt.natWord (evalF p q) = some (qv + qv + 1))
    (hslow : SafeSlowNatBinSpec lp ctx slowFn evalF)
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {la lb : Lir.Arg}
    (hrun : (natDivModBig o zero slowFn x la lb).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    SafePrimCoreBig lp ctx sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x op [la, lb] := by
  sbig_run at hrun; subst hrun
  have hcur := hl.cur
  let f0 : Nat := st.fresh
  let n0 : Nat := st.next
  let bCur : PBlock := {
    params := st.params,
    body := (.assign f0 (.bin .and .w64 la lb) :: st.acc).reverse,
    term := .br .tz (.v f0) (.imm 1) (loc (n0 + 3)) (loc n0) }
  let bCheckZ : PBlock := { term := .br .eq lb (.imm 1) (loc (n0 + 1)) (loc (n0 + 2)) }
  let bFastZ : PBlock := { term := .jump ⟨.loc (n0 + 4), [zero la]⟩, cold := true }
  let bFastNz : PBlock :=
    { body := [.assign (f0 + 1) (.bin .shr .w64 la (.imm 1)),
               .assign (f0 + 2) (.bin .shr .w64 lb (.imm 1)),
               .assign (f0 + 3) (.bin o .w64 (.v (f0 + 1)) (.v (f0 + 2))),
               .assign (f0 + 4) (retag (.v (f0 + 3)))],
      term := .jump ⟨.loc (n0 + 4), [.v (f0 + 4)]⟩ }
  let bSlow : PBlock :=
    { body := [.call [f0 + 5] slowFn [la, lb]],
      term := .jump ⟨.loc (n0 + 4), [.v (f0 + 5)]⟩, cold := true }
  have hC' : Ext C (BinDivModSlowSt st o zero slowFn x la lb) := hC
  obtain ⟨lbk, hresCur, hlb⟩ := hH (hC'.done (j := st.cur) (b := bCur) (by
    simp only [BinDivModSlowSt, NatMap.get?_insert]; repeat (rw [ite_eq_right (by omega)])
    simp [bCur, n0, f0]))
  obtain ⟨-, hlbody, hlterm⟩ := resolveBlock_ok hresCur
  simp only [bCur, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hlterm
  obtain ⟨cz, hresCz, hcz⟩ := hH (hC'.done (j := n0) (b := bCheckZ) (by
    simp only [BinDivModSlowSt, NatMap.get?_insert]; repeat (rw [ite_eq_right (by omega)])
    simp [bCheckZ, n0]))
  obtain ⟨hczp, hczbody, hczterm⟩ := resolveBlock_ok hresCz
  simp only [bCheckZ, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hczterm
  obtain ⟨zb, hresZ, hzb⟩ := hH (hC'.done (j := n0 + 1) (b := bFastZ) (by
    simp only [BinDivModSlowSt, NatMap.get?_insert]; repeat (rw [ite_eq_right (by omega)])
    simp [bFastZ, n0]))
  obtain ⟨hzbp, hzbbody, hzbterm⟩ := resolveBlock_ok hresZ
  simp only [bFastZ, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hzbterm
  obtain ⟨nzb, hresNz, hnzb⟩ := hH (hC'.done (j := n0 + 2) (b := bFastNz) (by
    simp only [BinDivModSlowSt, NatMap.get?_insert]; rw [ite_eq_right (by omega)]
    simp [bFastNz, n0, f0]))
  obtain ⟨hnzbp, hnzbbody, hnzbterm⟩ := resolveBlock_ok hresNz
  simp only [bFastNz, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hnzbterm
  obtain ⟨sb, hresS, hsb⟩ := hH (hC'.done (j := n0 + 3) (b := bSlow) (by
    simp only [BinDivModSlowSt, NatMap.get?_insert, ↓reduceIte, bSlow, n0, f0]))
  obtain ⟨hsp, hsbody, hsterm⟩ := resolveBlock_ok hresS
  simp only [bSlow, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hsterm
  have hopen : Open (BinDivModSlowSt st o zero slowFn x la lb) := by
    simp only [Open, BinDivModSlowSt, NatMap.get?_insert]
    repeat (rw [ite_eq_right (by omega)])
    cases hq : st.done.get? (n0 + 4) with
    | none => rfl
    | some _ => have := hl.done hq; omega
  obtain ⟨jb0, hjb0, hjp0, -⟩ := hC'.cur hopen
  obtain ⟨jb, hresJ, hjb⟩ := hH hjb0
  obtain ⟨hjp, -, -⟩ := resolveBlock_ok hresJ
  have hjparams : jb.params = [x] := hjp.trans hjp0
  intro ρl mem rest b lim ns ws n hb hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hbl, hpa, hqb⟩ := safenv_two hws hrel
  have hra := hreads la (by simp); have hrb := hreads lb (by simp)
  rw [hsemEq] at hsem; cases hsem
  let ρ₁ := ρl.insert f0 (wa &&& wb)
  have hx1 : Lir.execList ρl mem ctx [.assign f0 (.bin .and .w64 la lb)] = some (ρ₁, mem) := by
    simp [lir_eval, ha, hbl, ρ₁]
  have hstar1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := [])
    hF hlb (by rw [hlbody]; simp [bCur]) (by simp [Lir.Stmt.isCall]) hx1
  simp only [List.length_reverse] at hstar1
  have hlpos : st.acc.length + 1 = lbk.body.size := by rw [← Array.length_toList, hlbody]; simp [bCur]
  have ha1 : la.eval ρ₁ = some wa := arg_eval_s hra (env_frame_s hsup _) ha
  have hb1 : lb.eval ρ₁ = some wb := arg_eval_s hrb (env_frame_s hsup _) hbl
  cases htz : Lir.Cond.holds .tz .w64 (wa &&& wb) 1 with
  | true =>
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ₁) (ρ' := ρ₁)
      (e := ⟨off + (n0 + 3), []⟩) (vals := []) (va := wa &&& wb) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, ρ₁, f0]) rfl (by simp [htz]) rfl
      hsb (by simp [hsp, bSlow, Lir.bindParams])
    have hpre := hstar1.trans (Lir.star_of_step hbr)
    rcases exec_slow_safe hF hsb (by simpa [bSlow] using hsbody) hsterm.symm hjb hjparams (by omega)
        (env_frame_s hsup _) ha1 hb1 (hslow mem b lim p q wa wb hb hpa hqb) with
      ⟨c, ρl', mem', w, hrunS, hext, hnv, hrx, hfr⟩ | hfail
    · obtain ⟨b', hb', hble'⟩ := hext.bump hb
      exact Or.inl ⟨_, ρl', mem', b', w, hpre.trans hrunS, hext, hb', hble', hnv b' hb', hrx, hfr⟩
    · exact Or.inr (hfail.prepend hpre)
  | false =>
    obtain ⟨hwa, hwb⟩ := (NatVal.and_tz_one_false_iff hpa.toNatVal hqb.toNatVal).mp htz
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ₁) (ρ' := ρ₁)
      (e := ⟨off + n0, []⟩) (vals := []) (va := wa &&& wb) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, ρ₁, f0]) rfl (by simp [htz]) rfl
      hcz (by simp [hczp, bCheckZ, Lir.bindParams])
    have hczpos : 0 = cz.body.size := by rw [← Array.length_toList, hczbody]; rfl
    by_cases hq0 : q = 0
    · subst hq0
      have hwb1 : wb = 1 := (natWord_eq_one hwb).2 rfl
      have hbrz := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 0)
        (ρ := ρ₁) (ρ' := ρ₁) (e := ⟨off + (n0 + 1), []⟩) (vals := []) (va := wb) (vb := 1)
        hF hcz hczpos hczterm.symm hb1 rfl (by simp [lir_eval, hwb1]) rfl
        hzb (by simp [hzbp, bFastZ, Lir.bindParams])
      obtain ⟨wz, hwz, hnwz⟩ := hzero ha1 hwa
      have hzbpos : 0 = zb.body.size := by rw [← Array.length_toList, hzbbody]; rfl
      have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 0)
        (ρ := ρ₁) (e := ⟨off + (n0 + 4), [zero la]⟩) (vals := [wz]) (ρ' := ρ₁.insert x wz)
        hF hzb hzbpos hzbterm.symm (evalArgs_one_s hwz) hjb (by simp [hjparams, Lir.bindParams])
      left
      refine ⟨_, ρ₁.insert x wz, mem, b, wz,
        hstar1.trans ((Lir.star_of_step hbr).trans ((Lir.star_of_step hbrz).trans (Lir.star_of_step hjmp))),
        .refl ctx mem, hb, Nat.le_refl _, .small hnwz, by simp, ?_⟩
      intro y hy hyx; rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (by omega)]
    · have hwbne : wb ≠ 1 := fun h => hq0 ((natWord_eq_one hwb).1 h)
      have hbrz := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 0)
        (ρ := ρ₁) (ρ' := ρ₁) (e := ⟨off + (n0 + 2), []⟩) (vals := []) (va := wb) (vb := 1)
        hF hcz hczpos hczterm.symm hb1 rfl (by simp [lir_eval, hwbne]) rfl
        hnzb (by simp [hnzbp, bFastNz, Lir.bindParams])
      have hy0 : wb >>> (1 : Word) ≠ 0 := untag_ne_zero hwb hq0
      let u := wa >>> (1 : Word); let yv := wb >>> (1 : Word)
      let qv : Word := divModWord o u yv; let rF := qv + qv + 1
      let ρ₂ := (((ρ₁.insert (f0 + 1) u).insert (f0 + 2) yv).insert (f0 + 3) qv).insert (f0 + 4) rF
      have hb_ins : lb.eval (ρ₁.insert (f0 + 1) u) = some wb := arg_eval_s hrb (env_frame_s (by omega) _) hb1
      have hxnz : Lir.execList ρ₁ mem ctx bFastNz.body = some (ρ₂, mem) := by
        have h12 : f0 + 2 ≠ f0 + 1 := by omega
        rcases ho with rfl | rfl <;>
        · simp only [bFastNz, divModWord, retag, lir_eval, ha1, hb_ins, hy0, h12, reduceCtorEq,
            ↓reduceIte, Option.bind_some, UInt64.mul_one, u, yv, qv, rF, ρ₂]
      have hstarnz := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
        hF hnzb (by simpa [bFastNz] using hnzbbody) (by simp [bFastNz, Lir.Stmt.isCall]) hxnz
      simp only [List.length_nil, Nat.zero_add] at hstarnz
      have hnzpos : 4 = nzb.body.size := by rw [← Array.length_toList, hnzbbody]; simp [bFastNz]
      have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 4)
        (ρ := ρ₂) (e := ⟨off + (n0 + 4), [.v (f0 + 4)]⟩) (vals := [rF]) (ρ' := ρ₂.insert x rF)
        hF hnzb hnzpos hnzbterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval, ρ₂]) hjb (by simp [hjparams, Lir.bindParams])
      left
      refine ⟨_, ρ₂.insert x rF, mem, b, rF,
        hstar1.trans ((Lir.star_of_step hbr).trans ((Lir.star_of_step hbrz).trans
          (hstarnz.trans (Lir.star_of_step hjmp)))),
        .refl ctx mem, hb, Nat.le_refl _, .small (hnz hwa hwb hq0), by simp, ?_⟩
      intro y hy hyx
      rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (by omega),
        Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega),
        Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]

private theorem natCmpBig_safe_aux {f : FunId} {lp : Lir.Program} {ctx tWord fWord : Word}
    {cond : Lir.Cond} {slowFn : Lir.FunId} {op : Lam.Prim} {cmpSpec : Nat → Nat → Bool}
    (hsemEq : ∀ p q, op.sem [p, q] = some (.bool (cmpSpec p q)))
    (hcond : ∀ {p q : Nat} {wa wb : Word},
      Rt.natWord p = some wa → Rt.natWord q = some wb →
      cond.holds .w64 wa wb = cmpSpec p q)
    (hslow : SafeSlowNatCmpSpec lp ctx tWord fWord slowFn cmpSpec)
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {la lb : Lir.Arg}
    (hrun : (natCmpBig cond slowFn tWord fWord x la lb).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    SafePrimCoreBigBool lp ctx tWord fWord sup fn (off + st.cur) st.acc.length
      (off + st'.cur) st'.acc.length x op [la, lb] := by
  sbig_run at hrun; subst hrun
  let f0 : Nat := st.fresh
  have hstEq : Ext C (BinFastSlowSt st 1 slowFn x la lb
      [.assign f0 (.select cond .w64 la lb (.imm tWord) (.imm fWord))] (.v f0)) := hC
  intro ρl mem rest b lim ns ws bv hb hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hbl, hpa, hqb⟩ := safenv_two hws hrel
  have hra := hreads la (by simp); have hrb := hreads lb (by simp)
  rw [hsemEq] at hsem; cases hsem
  refine binFastSlow_safe_run (Post := fun _ _ w => BoolVal tWord fWord (cmpSpec p q) w)
    hF hH hstEq hl hsup (by simp [Lir.Stmt.isCall]) hb ha hbl hra hrb hpa hqb ?_
    (by
      obtain ⟨callee, he, hsp⟩ := hslow mem b lim p q wa wb hb hpa hqb
      refine ⟨callee, he, fun y caller rest' hd => ?_⟩
      rcases hsp y caller rest' hd with ⟨c, m', w, hs, hext, hbv⟩ | hf
      · exact Or.inl ⟨c, m', w, hs, hext, fun _ _ => hbv⟩
      · exact Or.inr hf)
  intro hwa hwb
  let ρ₁ := ρl.insert (f0 + 1) (wa &&& wb)
  let w := if cmpSpec p q then tWord else fWord
  let ρf := ρ₁.insert f0 w
  have ha1 : la.eval ρ₁ = some wa := arg_eval_s hra (env_frame_s (by omega) _) ha
  have hb1 : lb.eval ρ₁ = some wb := arg_eval_s hrb (env_frame_s (by omega) _) hbl
  refine ⟨ρf, w, ?_, by simp [Lir.Arg.eval, ρf], rfl, ?_⟩
  · change Lir.execList ρ₁ mem ctx _ = _
    simp [lir_eval, ha1, hb1, hcond hwa hwb, ρf, w]
  · intro y hy; rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]

private theorem shl_check_zero_s {back t y : Word}
    (h : (((if back ≠ t then (1 : Word) else 0) ||| (if (63 : Word) < y then (1 : Word) else 0)) &&&
          (if t ≠ 0 then (1 : Word) else 0)) = 0) :
    (back = t ∧ ¬ (y > 63)) ∨ t = 0 := by
  by_cases ht : t = 0
  · exact Or.inr ht
  · left; by_cases h1 : back = t <;> by_cases h2 : (63 : Word) < y <;> simp [ht, h1, h2] at h ⊢

theorem natShlBig_safe_sim {f : FunId} {lp : Lir.Program} {ctx : Word} {procs : BigNatProcs}
    (hslow : SafeSlowNatBinSpec lp ctx procs.shl (fun a b => a * 2 ^ b))
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {la lb : Lir.Arg}
    (hrun : (natShlBig procs x la lb).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    SafePrimCoreBig lp ctx sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natShl [la, lb] := by
  sbig_run at hrun; subst hrun
  let f0 : Nat := st.fresh
  let fastBody : List Lir.Stmt :=
    [ .assign (f0 + 1) (.bin .shr .w64 lb (.imm 1))
    , .assign (f0 + 2) (.bin .sub .w64 la (.imm 1))
    , .assign (f0 + 3) (.bin .shl .w64 (.v (f0 + 2)) (.v (f0 + 1)))
    , .assign (f0 + 4) (.bin .shr .w64 (.v (f0 + 3)) (.v (f0 + 1)))
    , .assign (f0 + 5) (.test .ne .w64 (.v (f0 + 4)) (.v (f0 + 2)))
    , .assign (f0 + 6) (.test .ugt .w64 (.v (f0 + 1)) (.imm 63))
    , .assign (f0 + 7) (.bin .or .w64 (.v (f0 + 5)) (.v (f0 + 6)))
    , .assign (f0 + 8) (.test .ne .w64 (.v (f0 + 2)) (.imm 0))
    , .assign (f0 + 9) (.bin .and .w64 (.v (f0 + 7)) (.v (f0 + 8))) ]
  have hstEq : Ext C (BinOvfSlowSt st procs.shl x la lb
      fastBody (.br .ne (.v (f0 + 9)) (.imm 0) (loc (st.next + 3)) (loc (st.next + 1)))
      [.assign (f0 + 10) (.bin .or .w64 (.v (f0 + 3)) (.imm 1))]
      (.v (f0 + 10)) (f0 + 11) (f0 + 12) (f0 + 13)) := hC
  obtain ⟨⟨lbk, hlb, hlbody, hlterm⟩, ⟨fb, hfb, hfp, hfbody, hfterm⟩,
    ⟨okb, hokb, hokp, hokbody, hokterm⟩, ⟨st1, hst1, hst1p, hst1body, hst1term⟩,
    ⟨st2, hst2, hst2p, hst2body, hst2term⟩, ⟨jb, hjb, hjp⟩⟩ := binOvfSlow_code_s hH hstEq hl
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hfterm
  intro ρl mem rest b lim ns ws n hb hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hbl, hpa, hqb⟩ := safenv_two hws hrel
  have hra := hreads la (by simp); have hrb := hreads lb (by simp)
  have hns : n = p * 2 ^ q := by have := sem_nat2 .natShl (by decide) p q; rw [this] at hsem; cases hsem; rfl
  subst hns
  let ρ₁ := ρl.insert f0 (wa &&& wb)
  have hx1 : Lir.execList ρl mem ctx [.assign f0 (.bin .and .w64 la lb)] = some (ρ₁, mem) := by
    simp [lir_eval, ha, hbl, ρ₁]
  have hstar1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := [])
    hF hlb (by simpa using hlbody) (by simp [Lir.Stmt.isCall]) hx1
  simp only [List.length_reverse] at hstar1
  have hlpos : st.acc.length + 1 = lbk.body.size := by rw [← Array.length_toList, hlbody]; simp
  have ha1 : la.eval ρ₁ = some wa := arg_eval_s hra (env_frame_s hsup _) ha
  have hb1 : lb.eval ρ₁ = some wb := arg_eval_s hrb (env_frame_s hsup _) hbl
  cases htz : Lir.Cond.holds .tz .w64 (wa &&& wb) 1 with
  | true =>
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ₁) (ρ' := ρ₁)
      (e := ⟨off + (st.next + 2), []⟩) (vals := []) (va := wa &&& wb) (vb := 1)
      hF hlb hlpos hlterm (by simp [Lir.Arg.eval, ρ₁, f0]) rfl (by simp [htz]) rfl
      hst1 (by simp [hst1p, Lir.bindParams])
    have hpre := hstar1.trans (Lir.star_of_step hbr)
    rcases exec_slow_safe hF hst1 hst1body hst1term hjb hjp (by omega)
        (env_frame_s hsup _) ha1 hb1 (hslow mem b lim p q wa wb hb hpa hqb) with
      ⟨c, ρl', mem', w, hrunS, hext, hnv, hrx, hfr⟩ | hfail
    · obtain ⟨b', hb', hble'⟩ := hext.bump hb
      exact Or.inl ⟨_, ρl', mem', b', w, hpre.trans hrunS, hext, hb', hble', hnv b' hb', hrx, hfr⟩
    · exact Or.inr (hfail.prepend hpre)
  | false =>
    obtain ⟨hwa, hwb⟩ := (NatVal.and_tz_one_false_iff hpa.toNatVal hqb.toNatVal).mp htz
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ₁) (ρ' := ρ₁)
      (e := ⟨off + st.next, []⟩) (vals := []) (va := wa &&& wb) (vb := 1)
      hF hlb hlpos hlterm (by simp [Lir.Arg.eval, ρ₁, f0]) rfl (by simp [htz]) rfl
      hfb (by simp [hfp, Lir.bindParams])
    let y := wb >>> (1 : Word); let t := wa - 1
    let s := t <<< (y &&& 63); let back := s >>> (y &&& 63)
    let c1 : Word := if back ≠ t then 1 else 0
    let c2 : Word := if (63 : Word) < y then 1 else 0
    let c3 : Word := c1 ||| c2
    let nz : Word := if t ≠ 0 then 1 else 0
    let chk : Word := c3 &&& nz
    let ρ₂ := ((((((((ρ₁.insert (f0 + 1) y).insert (f0 + 2) t).insert (f0 + 3) s).insert (f0 + 4) back).insert
      (f0 + 5) c1).insert (f0 + 6) c2).insert (f0 + 7) c3).insert (f0 + 8) nz).insert (f0 + 9) chk
    have ha_ins : la.eval (ρ₁.insert (f0 + 1) y) = some wa := arg_eval_s hra (env_frame_s (by omega) _) ha1
    have hx2 : Lir.execList ρ₁ mem ctx fastBody = some (ρ₂, mem) := by
      have h21 : f0 + 2 ≠ f0 + 1 := by omega
      have h31 : f0 + 3 ≠ f0 + 1 := by omega
      have h32 : f0 + 3 ≠ f0 + 2 := by omega
      have h41 : f0 + 4 ≠ f0 + 1 := by omega
      have h42 : f0 + 4 ≠ f0 + 2 := by omega
      have h43 : f0 + 4 ≠ f0 + 3 := by omega
      have h51 : f0 + 5 ≠ f0 + 1 := by omega
      have h52 : f0 + 5 ≠ f0 + 2 := by omega
      have h61 : f0 + 6 ≠ f0 + 1 := by omega
      have h62 : f0 + 6 ≠ f0 + 2 := by omega
      have h65 : f0 + 6 ≠ f0 + 5 := by omega
      have h72 : f0 + 7 ≠ f0 + 2 := by omega
      have h76 : f0 + 7 ≠ f0 + 6 := by omega
      have h87 : f0 + 8 ≠ f0 + 7 := by omega
      simp only [fastBody, lir_eval, hb1, ha_ins, h21, h31, h32, h41, h42, h51,
        h52, h62, h65, h72, h87, ↓reduceIte, Option.bind_some, ρ₂, chk, nz, c3, c2, c1,
        back, s, t, y]
    have hstar2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hfb (by simpa using hfbody) (by simp [fastBody, Lir.Stmt.isCall]) hx2
    simp only [List.length_nil, Nat.zero_add, fastBody, List.length_cons, Nat.reduceAdd] at hstar2
    have hfpos : 9 = fb.body.size := by rw [← Array.length_toList, hfbody]; simp [fastBody]
    by_cases hchk : chk = 0
    · have hbrOk := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 9)
        (ρ := ρ₂) (ρ' := ρ₂) (e := ⟨off + (st.next + 1), []⟩) (vals := []) (va := chk) (vb := 0)
        hF hfb hfpos hfterm.symm (by simp [Lir.Arg.eval, ρ₂]) rfl (by simp [lir_eval, hchk]) rfl
        hokb (by simp [hokp, Lir.bindParams])
      have hs2 : (Lir.Arg.v (f0 + 3)).eval ρ₂ = some s := by
        simp only [Lir.Arg.eval, ρ₂]
        rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega),
          Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega),
          Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]; simp
      let rF := s ||| 1; let ρ₃ := ρ₂.insert (f0 + 10) rF
      have hxok : Lir.execList ρ₂ mem ctx [.assign (f0 + 10) (.bin .or .w64 (.v (f0 + 3)) (.imm 1))] =
          some (ρ₃, mem) := by simp [lir_eval, hs2, ρ₃, rF]
      have hstarOk := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
        hF hokb (by simpa using hokbody) (by simp [Lir.Stmt.isCall]) hxok
      simp only [List.length_nil, Nat.zero_add, List.length_singleton] at hstarOk
      have hokpos : 1 = okb.body.size := by rw [← Array.length_toList, hokbody]; simp
      have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
        (ρ := ρ₃) (e := ⟨off + (st.next + 4), [.v (f0 + 10)]⟩) (vals := [rF]) (ρ' := ρ₃.insert x rF)
        hF hokb hokpos hokterm (by simp [Lir.evalArgs, Lir.Arg.eval, ρ₃]) hjb (by simp [hjp, Lir.bindParams])
      have hok := shl_check_zero_s hchk
      left
      refine ⟨_, ρ₃.insert x rF, mem, b, rF,
        hstar1.trans ((Lir.star_of_step hbr).trans (hstar2.trans
          ((Lir.star_of_step hbrOk).trans (hstarOk.trans (Lir.star_of_step hjmp))))),
        .refl ctx mem, hb, Nat.le_refl _, .small (natShl_word hwa hwb hok), by simp, ?_⟩
      intro z hz hzx
      rw [Lir.env_insert_ne _ _ (Ne.symm hzx)]
      repeat (rw [Lir.env_insert_ne _ _ (by omega)])
    · have hbrOvf := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 9)
        (ρ := ρ₂) (ρ' := ρ₂) (e := ⟨off + (st.next + 3), []⟩) (vals := []) (va := chk) (vb := 0)
        hF hfb hfpos hfterm.symm (by simp [Lir.Arg.eval, ρ₂]) rfl (by simp [lir_eval, hchk]) rfl
        hst2 (by simp [hst2p, Lir.bindParams])
      have hpre := hstar1.trans ((Lir.star_of_step hbr).trans (hstar2.trans (Lir.star_of_step hbrOvf)))
      have hfr2 : ∀ z, z < sup → ρ₂[z]? = ρl[z]? := fun z hz => by
        repeat (rw [Lir.env_insert_ne _ _ (by omega)])
      have ha2 := arg_eval_s hra hfr2 ha
      have hb2 := arg_eval_s hrb hfr2 hbl
      rcases exec_slow_safe hF hst2 hst2body hst2term hjb hjp (by omega)
          hfr2 ha2 hb2 (hslow mem b lim p q wa wb hb hpa hqb) with
        ⟨c, ρl', mem', w, hrunS, hext, hnv, hrx, hfr⟩ | hfail
      · obtain ⟨b', hb', hble'⟩ := hext.bump hb
        exact Or.inl ⟨_, ρl', mem', b', w, hpre.trans hrunS, hext, hb', hble', hnv b' hb', hrx, hfr⟩
      · exact Or.inr (hfail.prepend hpre)

private theorem natProcCall_safe {f : FunId} {lp : Lir.Program} {ctx : Word}
    {slowFn : Lir.FunId} {op : Lam.Prim} {evalF : Nat → Nat → Nat}
    (hsemEq : ∀ p q, op.sem [p, q] = some (.nat (evalF p q)))
    (hspec : SafeSlowNatBinSpec lp ctx slowFn evalF)
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st : St} {x : Nat} {la lb : Lir.Arg}
    (hC : Ext C { st with acc := .call [x] slowFn [la, lb] :: st.acc }) (ho : Open st) :
    SafePrimCoreBig lp ctx sup fn (off + st.cur) st.acc.length
      (off + st.cur) (st.acc.length + 1) x op [la, lb] := by
  intro ρl mem rest b lim ns ws n hb hws hrel _ hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hbl, hpa, hqb⟩ := safenv_two hws hrel
  rw [hsemEq] at hsem; cases hsem
  obtain ⟨lbk, _, hlb, -, hbody⟩ := holds_open hH [.call [x] slowFn [la, lb]] st.fresh hC ho
  have hpos : st.acc.length < lbk.body.size := by rw [← Array.length_toList, hbody]; simp
  have hcall : lbk.body[st.acc.length] = .call [x] slowFn [la, lb] := by
    rw [← Array.getElem_toList (h := hpos)]; simp only [hbody]
    rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
  rcases call_procSpec (rest := rest) hF hlb hpos hcall (evalArgs_two_s ha hbl)
      (hspec mem b lim p q wa wb hb hpa hqb) with
    ⟨c, mem', w, hstar, hext, hnv⟩ | hfail
  · obtain ⟨b', hb', hble'⟩ := hext.bump hb
    left
    exact ⟨c, ρl.insert x w, mem', b', w, hstar, hext, hb', hble', hnv b' hb', by simp,
      fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
  · exact Or.inr hfail

/-- **Unified safe simulation for ALL 16 arbitrary-precision `Nat` primitives in `Dispatch.primitiveBig`**
under `BigNatRuntimeEnv` (`BumpAt`, `BigHeapExt`, `SafeNatVal`, `BoolVal`, `FailsNoOvf`). -/
theorem primitiveBig_safe_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {procs : BigNatProcs} {sc : StrCtx} {bc : BigNatLitCtx} {tWord fWord : Word}
    (henv : BigNatRuntimeEnv lp ctx procs sc bc tWord fWord)
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {op : Lam.Prim} {las : List Lir.Arg}
    (hrun : (primitiveBig f { bools := some (tWord, fWord), procs } x op las).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh) :
    SafePrimCoreBig lp ctx sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length x op las ∧
    SafePrimCoreBigBool lp ctx tWord fWord sup fn (off + st.cur) st.acc.length
      (off + st'.cur) st'.acc.length x op las := by
  have noBool : ∀ (hnb : ∀ ns bv, op.sem ns ≠ some (.bool bv)),
      SafePrimCoreBigBool lp ctx tWord fWord sup fn (off + st.cur) st.acc.length
        (off + st'.cur) st'.acc.length x op las := fun hnb _ _ _ _ _ ns _ bv _ _ _ _ hs =>
    absurd hs (hnb ns bv)
  have noNat : ∀ (hnn : ∀ ns n, op.sem ns ≠ some (.nat n)),
      SafePrimCoreBig lp ctx sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
        x op las := fun hnn _ _ _ _ _ ns _ n _ _ _ _ hs =>
    absurd hs (hnn ns n)
  cases op with
  | natAdd =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;>
      try (simp only [primitiveBig, throw, throwThe, MonadExceptOf.throw, StateT.run] at hrun; cases hrun; done)
    exact ⟨natAddBig_safe_sim henv.add hF hH hrun hC hl hsup, noBool (sem_not_bool .natAdd (by decide))⟩
  | natSub =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;>
      try (simp only [primitiveBig, throw, throwThe, MonadExceptOf.throw, StateT.run] at hrun; cases hrun; done)
    exact ⟨natSubBig_safe_sim henv.sub hF hH hrun hC hl hsup, noBool (sem_not_bool .natSub (by decide))⟩
  | natPred =>
    rcases las with _ | ⟨la, _ | ⟨_, _⟩⟩ <;>
      try (simp only [primitiveBig, throw, throwThe, MonadExceptOf.throw, StateT.run] at hrun; cases hrun; done)
    exact ⟨natPredBig_safe_sim henv.pred hF hH hrun hC hl hsup, noBool (sem_not_bool .natPred (by decide))⟩
  | natMul =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;>
      try (simp only [primitiveBig, throw, throwThe, MonadExceptOf.throw, StateT.run] at hrun; cases hrun; done)
    exact ⟨natMulBig_safe_sim henv.mul hF hH hrun hC hl hsup, noBool (sem_not_bool .natMul (by decide))⟩
  | natDiv =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;>
      try (simp only [primitiveBig, throw, throwThe, MonadExceptOf.throw, StateT.run] at hrun; cases hrun; done)
    simp only [primitiveBig, natDivBig] at hrun
    exact ⟨natDivModBig_safe_aux (Or.inl rfl) (sem_nat2 .natDiv (by decide))
        (fun _ _ => ⟨1, rfl, div_word0⟩)
        (fun hwa hwb hq => by simpa [divModWord] using div_word hwa hwb hq)
        henv.div hF hH hrun hC hl hsup,
      noBool (sem_not_bool .natDiv (by decide))⟩
  | natMod =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;>
      try (simp only [primitiveBig, throw, throwThe, MonadExceptOf.throw, StateT.run] at hrun; cases hrun; done)
    simp only [primitiveBig, natModBig] at hrun
    exact ⟨natDivModBig_safe_aux (Or.inr rfl) (sem_nat2 .natMod (by decide))
        (fun ha hwa => ⟨_, ha, mod_word0 hwa⟩)
        (fun hwa hwb hq => by simpa [divModWord] using mod_word hwa hwb hq)
        henv.mod hF hH hrun hC hl hsup,
      noBool (sem_not_bool .natMod (by decide))⟩
  | natPow =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;>
      try (simp only [primitiveBig, throw, throwThe, MonadExceptOf.throw, StateT.run] at hrun; cases hrun; done)
    sbig_run at hrun; subst hrun
    exact ⟨natProcCall_safe (sem_nat2 .natPow (by decide)) henv.pow hF hH hC ho,
      noBool (sem_not_bool .natPow (by decide))⟩
  | natGcd =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;>
      try (simp only [primitiveBig, throw, throwThe, MonadExceptOf.throw, StateT.run] at hrun; cases hrun; done)
    sbig_run at hrun; subst hrun
    exact ⟨natProcCall_safe (sem_nat2 .natGcd (by decide)) henv.gcd hF hH hC ho,
      noBool (sem_not_bool .natGcd (by decide))⟩
  | natBeq =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;>
      try (simp only [primitiveBig, throw, throwThe, MonadExceptOf.throw, StateT.run] at hrun; cases hrun; done)
    simp only [primitiveBig, natBeqBig] at hrun
    refine ⟨noNat (fun ns n h => by
        rcases ns with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at h),
      natCmpBig_safe_aux (fun p q => by simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2])
        (fun hwa hwb => by rw [Lir.holds_eq]; apply Bool.eq_iff_iff.mpr; simp [natWord_eq_iff hwa hwb])
        henv.beq hF hH hrun hC hl hsup⟩
  | natBle =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;>
      try (simp only [primitiveBig, throw, throwThe, MonadExceptOf.throw, StateT.run] at hrun; cases hrun; done)
    simp only [primitiveBig, natBleBig] at hrun
    refine ⟨noNat (fun ns n h => by
        rcases ns with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at h),
      natCmpBig_safe_aux (fun p q => by simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2])
        (fun hwa hwb => by rw [Lir.holds_ule]; simp [natWord_le_iff hwa hwb])
        henv.ble hF hH hrun hC hl hsup⟩
  | natBlt =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;>
      try (simp only [primitiveBig, throw, throwThe, MonadExceptOf.throw, StateT.run] at hrun; cases hrun; done)
    simp only [primitiveBig, natBltBig] at hrun
    refine ⟨noNat (fun ns n h => by
        rcases ns with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp [Lam.Prim.sem] at h),
      natCmpBig_safe_aux (fun p q => by simp [Lam.Prim.sem])
        (fun hwa hwb => by rw [Lir.holds_ult]; simp [natWord_lt_iff hwa hwb])
        henv.blt hF hH hrun hC hl hsup⟩
  | natLand =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;>
      try (simp only [primitiveBig, throw, throwThe, MonadExceptOf.throw, StateT.run] at hrun; cases hrun; done)
    refine ⟨?_, noBool (sem_not_bool .natLand (by decide))⟩
    sbig_run at hrun; subst hrun
    have hstEq : Ext C (BinFastSlowSt st 0 procs.land x la lb [] (.v st.fresh)) := hC
    intro ρl mem rest b lim ns ws n hb hws hrel hreads hsem
    obtain ⟨p, q, wa, wb, rfl, ha, hbl, hpa, hqb⟩ := safenv_two hws hrel
    have hra := hreads la (by simp); have hrb := hreads lb (by simp)
    have hns : n = p &&& q := by have := sem_nat2 .natLand (by decide) p q; rw [this] at hsem; cases hsem; rfl
    subst hns
    refine binFastSlow_safe_run (Post := fun b' m' w => SafeNatVal ctx b' lim m' (p &&& q) w)
      hF hH hstEq hl hsup (by simp) hb ha hbl hra hrb hpa hqb ?_ (henv.land mem b lim p q wa wb hb hpa hqb)
    intro hwa hwb
    exact ⟨ρl.insert st.fresh (wa &&& wb), wa &&& wb, rfl, by simp [Lir.Arg.eval],
      .small (natLand_word hwa hwb), env_frame_s hsup _⟩
  | natLor =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;>
      try (simp only [primitiveBig, throw, throwThe, MonadExceptOf.throw, StateT.run] at hrun; cases hrun; done)
    refine ⟨?_, noBool (sem_not_bool .natLor (by decide))⟩
    sbig_run at hrun; subst hrun
    let f0 : Nat := st.fresh
    have hstEq : Ext C (BinFastSlowSt st 1 procs.lor x la lb
        [.assign f0 (.bin .or .w64 la lb)] (.v f0)) := hC
    intro ρl mem rest b lim ns ws n hb hws hrel hreads hsem
    obtain ⟨p, q, wa, wb, rfl, ha, hbl, hpa, hqb⟩ := safenv_two hws hrel
    have hra := hreads la (by simp); have hrb := hreads lb (by simp)
    have hns : n = p ||| q := by have := sem_nat2 .natLor (by decide) p q; rw [this] at hsem; cases hsem; rfl
    subst hns
    refine binFastSlow_safe_run (Post := fun b' m' w => SafeNatVal ctx b' lim m' (p ||| q) w)
      hF hH hstEq hl hsup (by simp [Lir.Stmt.isCall]) hb ha hbl hra hrb hpa hqb ?_
      (henv.lor mem b lim p q wa wb hb hpa hqb)
    intro hwa hwb
    let ρ₁ := ρl.insert (f0 + 1) (wa &&& wb)
    have ha1 : la.eval ρ₁ = some wa := arg_eval_s hra (env_frame_s (by omega) _) ha
    have hb1 : lb.eval ρ₁ = some wb := arg_eval_s hrb (env_frame_s (by omega) _) hbl
    exact ⟨ρ₁.insert f0 (wa ||| wb), wa ||| wb,
      by change Lir.execList ρ₁ mem ctx _ = _; simp [lir_eval, ha1, hb1, ρ₁],
      by simp [Lir.Arg.eval], .small (natLor_word hwa hwb),
      fun y hy => by rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]⟩
  | natXor =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;>
      try (simp only [primitiveBig, throw, throwThe, MonadExceptOf.throw, StateT.run] at hrun; cases hrun; done)
    refine ⟨?_, noBool (sem_not_bool .natXor (by decide))⟩
    sbig_run at hrun; subst hrun
    let f0 : Nat := st.fresh
    have hstEq : Ext C (BinFastSlowSt st 2 procs.xor x la lb
        [.assign f0 (.bin .xor .w64 la lb), .assign (f0 + 1) (.bin .or .w64 (.v f0) (.imm 1))]
        (.v (f0 + 1))) := hC
    intro ρl mem rest b lim ns ws n hb hws hrel hreads hsem
    obtain ⟨p, q, wa, wb, rfl, ha, hbl, hpa, hqb⟩ := safenv_two hws hrel
    have hra := hreads la (by simp); have hrb := hreads lb (by simp)
    have hns : n = p ^^^ q := by have := sem_nat2 .natXor (by decide) p q; rw [this] at hsem; cases hsem; rfl
    subst hns
    refine binFastSlow_safe_run (Post := fun b' m' w => SafeNatVal ctx b' lim m' (p ^^^ q) w)
      hF hH hstEq hl hsup (by simp [Lir.Stmt.isCall]) hb ha hbl hra hrb hpa hqb ?_
      (henv.xor mem b lim p q wa wb hb hpa hqb)
    intro hwa hwb
    let ρ₁ := ρl.insert (f0 + 2) (wa &&& wb)
    let d := wa ^^^ wb; let w := d ||| 1; let ρf := (ρ₁.insert f0 d).insert (f0 + 1) w
    have ha1 : la.eval ρ₁ = some wa := arg_eval_s hra (env_frame_s (by omega) _) ha
    have hb1 : lb.eval ρ₁ = some wb := arg_eval_s hrb (env_frame_s (by omega) _) hbl
    refine ⟨ρf, w, ?_, by simp [Lir.Arg.eval, ρf], .small (natXor_word hwa hwb), ?_⟩
    · change Lir.execList ρ₁ mem ctx _ = _; simp [lir_eval, ha1, hb1, ρf, w, d]
    · intro y hy; rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]
  | natShl =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;>
      try (simp only [primitiveBig, throw, throwThe, MonadExceptOf.throw, StateT.run] at hrun; cases hrun; done)
    exact ⟨natShlBig_safe_sim henv.shl hF hH hrun hC hl hsup, noBool (sem_not_bool .natShl (by decide))⟩
  | natShr =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;>
      try (simp only [primitiveBig, throw, throwThe, MonadExceptOf.throw, StateT.run] at hrun; cases hrun; done)
    refine ⟨?_, noBool (sem_not_bool .natShr (by decide))⟩
    sbig_run at hrun; subst hrun
    let f0 : Nat := st.fresh
    have hstEq : Ext C (BinFastSlowSt st 4 procs.shr x la lb
        [ .assign f0 (.bin .shr .w64 lb (.imm 1))
        , .assign (f0 + 1) (.bin .shr .w64 la (.v f0))
        , .assign (f0 + 2) (.bin .or .w64 (.v (f0 + 1)) (.imm 1))
        , .assign (f0 + 3) (.select .ugt .w64 (.v f0) (.imm 63) (.imm 1) (.v (f0 + 2))) ]
        (.v (f0 + 3))) := hC
    intro ρl mem rest b lim ns ws n hb hws hrel hreads hsem
    obtain ⟨p, q, wa, wb, rfl, ha, hbl, hpa, hqb⟩ := safenv_two hws hrel
    have hra := hreads la (by simp); have hrb := hreads lb (by simp)
    have hns : n = p / 2 ^ q := by have := sem_nat2 .natShr (by decide) p q; rw [this] at hsem; cases hsem; rfl
    subst hns
    refine binFastSlow_safe_run (Post := fun b' m' w => SafeNatVal ctx b' lim m' (p / 2 ^ q) w)
      hF hH hstEq hl hsup (by simp [Lir.Stmt.isCall]) hb ha hbl hra hrb hpa hqb ?_
      (henv.shr mem b lim p q wa wb hb hpa hqb)
    intro hwa hwb
    let ρ₁ := ρl.insert (f0 + 4) (wa &&& wb)
    let y := wb >>> (1 : Word); let s := wa >>> (y &&& 63); let r := s ||| 1
    let w := if (63 : Word) < y then (1 : Word) else r
    let ρf := (((ρ₁.insert f0 y).insert (f0 + 1) s).insert (f0 + 2) r).insert (f0 + 3) w
    have ha1 : la.eval ρ₁ = some wa := arg_eval_s hra (env_frame_s (by omega) _) ha
    have hb1 : lb.eval ρ₁ = some wb := arg_eval_s hrb (env_frame_s (by omega) _) hbl
    have ha2 : la.eval (ρ₁.insert f0 y) = some wa := arg_eval_s hra (env_frame_s hsup _) ha1
    refine ⟨ρf, w, ?_, by simp [Lir.Arg.eval, ρf], .small (natShr_word hwa hwb), ?_⟩
    · change Lir.execList ρ₁ mem ctx _ = _
      have h1 : f0 + 2 ≠ f0 := by omega
      have h2 : f0 + 1 ≠ f0 := by omega
      simp only [lir_eval, hb1, ha2, h1, h2, ↓reduceIte, ρf, w, r, s, y]
    · intro z hz
      rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega),
        Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega),
        Lir.env_insert_ne _ _ (by omega)]
  | _ =>
    simp [primitiveBig, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun

end IxCC.Rt.BigNat
