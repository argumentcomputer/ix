import IxCC.Cfg.Rc.Proof.NatCells.BoxBind

/-! # Explicit word boxing: the rewritten bodies simulate the original ones

`eval_sim`: a body rewritten by `Box.boxCode` evaluates as the original one (`SoE`), when the
original program has a checked shape certificate whose shapes bound every word-defined register
and every function in `W.rets` below `2^64` (`SimEnv`). The simulation carries the certificate's
invariant (`EnvOk`, the join stack's `StackRel`, `CodeOk`) as `Fir.Proof.Shape.evalSound` does:
it is what makes every coerced operand a literal below `2^64` (`bnd_of`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.NatCells.Box

open IxCC.Fir (Var FunId JoinId Arg Rhs Code Alt Env Val JEntry evalRhs evalArgs eval evalCall
  evalAlts lookupJ jweight)
open IxCC.Fir.Shape (ShapeCert FunShapes ValOk ValsOk EnvOk CodeOk AltsOk AltsOkBound OptOk
  ParamsOk Checked argShape arrEnc)
open IxCC.Fir.Proof.Shape
open IxCC.Sem (Result later)
open IxCC.Own.Plain.NatDemand (maxArgVar maxArgsVar maxRhsVar maxCodeVar maxAltsVar maxOptVar)

/-! ## The counter of `boxCode` only grows -/

mutual
theorem boxCodeCore_le (c : Ctx) (jps : List (JoinId × List Var)) :
    ∀ (code : Code) (n : Nat), n ≤ (boxCodeCore c jps code n).2
  | .bind x rhs k, n => by
    simp only [boxCodeCore]
    have := boxBind_le c x rhs n
    have := boxCodeCore_le c jps k (boxBind c x rhs n).2
    omega
  | .jp j ps r b k, n => by
    simp only [boxCodeCore]
    have := boxCodeCore_le c ((j, ps) :: jps) b n
    have := boxCodeCore_le c ((j, ps) :: jps) k (boxCodeCore c ((j, ps) :: jps) b n).2
    omega
  | .jmp j as, n => by
    simp only [boxCodeCore]
    exact boxArgs_le c _ as n
  | .case x alts d, n => by
    simp only [boxCodeCore]
    have := boxAlts_le c jps alts n
    have := boxOpt_le c jps d (boxAlts c jps alts n).2
    omega
  | .ret a, n => by
    simp only [boxCodeCore]
    exact coerceIf_le _ _ a n
  | .tcall g as, n => by
    simp only [boxCodeCore]
    have := boxArgs_le c (c.paramsTagged g) as n
    split
    · exact Nat.le_trans this (Nat.le_add_right _ _)
    · exact this
  | .trap, n => by simp [boxCodeCore]
theorem boxAlts_le (c : Ctx) (jps : List (JoinId × List Var)) :
    ∀ (alts : List Alt) (n : Nat), n ≤ (boxAlts c jps alts n).2
  | [], n => by simp [boxAlts]
  | .mk key b :: rest, n => by
    simp only [boxAlts]
    have := boxCodeCore_le c jps b n
    have := boxAlts_le c jps rest (boxCodeCore c jps b n).2
    omega
theorem boxOpt_le (c : Ctx) (jps : List (JoinId × List Var)) :
    ∀ (d : Option Code) (n : Nat), n ≤ (boxOpt c jps d n).2
  | none, n => by simp [boxOpt]
  | some b, n => by
    simp only [boxOpt]
    exact boxCodeCore_le c jps b n
end

mutual
theorem unboxCode_le (c : Ctx) (jps : List (JoinId × List Var)) (hoisted : Src.NatMap Var) :
    ∀ (code : Code) (n : Nat), n ≤ (unboxCode c jps hoisted code n).2
  | .bind x (.call g as) k, n => by
    simp only [unboxCode]
    have h1 := unboxArgs_le c hoisted (c.paramsPromoted g) as n
    have h2 := unboxCode_le c jps (hoisted.erase x) k (unboxArgs c hoisted (c.paramsPromoted g) as n).2.2
    exact Nat.le_trans h1 h2
  | .bind x (.proj _ _ _) k, n => by
    simp only [unboxCode]
    split
    · exact Nat.le_trans (Nat.le_succ n) (unboxCode_le c jps (hoisted.insert x n) k (n + 1))
    · exact unboxCode_le c jps (hoisted.erase x) k n
  | .bind x (.arg _) k, n | .bind x (.ctor _ _) k, n | .bind x (.prim _ _) k, n => by
    simp only [unboxCode]
    exact unboxCode_le c jps (hoisted.erase x) k n
  | .jp j ps r b k, n => by
    simp only [unboxCode]
    have := unboxCode_le c ((j, ps) :: jps) .leaf b n
    have := unboxCode_le c ((j, ps) :: jps) hoisted k (unboxCode c ((j, ps) :: jps) .leaf b n).2
    omega
  | .jmp j as, n => by
    simp only [unboxCode]
    exact unboxArgs_le c hoisted _ as n
  | .case x alts d, n => by
    simp only [unboxCode]
    have := unboxAlts_le c jps hoisted alts n
    have := unboxOpt_le c jps hoisted d (unboxAlts c jps hoisted alts n).2
    omega
  | .ret _, n => by simp [unboxCode]
  | .tcall g as, n => by
    simp only [unboxCode]
    exact unboxArgs_le c hoisted (c.paramsPromoted g) as n
  | .trap, n => by simp [unboxCode]
theorem unboxAlts_le (c : Ctx) (jps : List (JoinId × List Var)) (hoisted : Src.NatMap Var) :
    ∀ (alts : List Alt) (n : Nat), n ≤ (unboxAlts c jps hoisted alts n).2
  | [], n => by simp [unboxAlts]
  | .mk key b :: rest, n => by
    simp only [unboxAlts]
    have := unboxCode_le c jps hoisted b n
    have := unboxAlts_le c jps hoisted rest (unboxCode c jps hoisted b n).2
    omega
theorem unboxOpt_le (c : Ctx) (jps : List (JoinId × List Var)) (hoisted : Src.NatMap Var) :
    ∀ (d : Option Code) (n : Nat), n ≤ (unboxOpt c jps hoisted d n).2
  | none, n => by simp [unboxOpt]
  | some b, n => by
    simp only [unboxOpt]
    exact unboxCode_le c jps hoisted b n
end

theorem boxCode_le (c : Ctx) (jps : List (JoinId × List Var)) (code : Code) (n : Nat) :
    n ≤ (boxCode c jps code n).2 := by
  unfold boxCode
  split
  · exact unboxCode_le c jps .leaf code n
  · exact boxCodeCore_le c jps code n

/-! ## The setting -/

/-- `fs` is at least as precise as the certified shapes of `f`: a value of `fs.var x` is one of
`(cert.fn f).var x`. -/
def Narrow (cert : ShapeCert) (fs : FunShapes) (f : FunId) : Prop :=
  ∀ x v, ValOk cert arrEnc (fs.var x) v → ValOk cert arrEnc ((cert.fn f).var x) v

theorem narrow_self (cert : ShapeCert) (f : FunId) : Narrow cert (cert.fn f) f := fun _ _ h => h

theorem Narrow.refineVar {cert : ShapeCert} {fs : FunShapes} {f : FunId} (h : Narrow cert fs f)
    (x : Var) (bound : Nat) : Narrow cert (fs.refineVar x bound) f :=
  fun z v hv => h z v (leSound arrEnc cert _ _ _ (refineVar_le fs x bound z) hv)

/-- What the simulation of `T` against `S` reads: `S` has a checked certificate `cert`; `T`
evaluates right-hand sides as `S` does; and each function of `S` has one in `T` with the same
parameters whose body is the rewrite (`boxCode`, context `ctx g`, fresh variables from at least
`base g`, above every variable of the original) of the original body, with every word-defined
register and every function in `W.rets` certified below `2^64`. -/
structure SimEnv (S T : Fir.Program) (cert : ShapeCert) where
  chk : Checked S cert
  hR : ∀ ρ r, evalRhs T ρ r = evalRhs S ρ r
  known : T.known = S.known
  ctx : FunId → Ctx
  base : FunId → Nat
  ctxF : ∀ g, (ctx g).f = g
  ctxCert : ∀ g, (ctx g).L.cert = cert
  wbound : ∀ g y, (ctx g).W.mem g y = true → ((cert.fn g).var y).le (.natLt (2 ^ 64)) = true
  rbound : ∀ g h, (ctx g).W.ret h = true → (cert.fn h).ret.le (.natLt (2 ^ 64)) = true
  funs : ∀ g fdS, S.fun? g = some fdS → ∃ fdT, T.fun? g = some fdT ∧ fdT.params = fdS.params ∧
    (∀ p ∈ fdS.params, p.1 < base g) ∧ maxCodeVar fdS.body < base g ∧
    ∃ n, base g ≤ n ∧ fdT.body = (boxCode (ctx g) [] fdS.body n).1

variable {S T : Fir.Program} {cert : ShapeCert}

theorem argShape_valOk {fs : FunShapes} {f : FunId} {ρ : Env} (hρ : EnvOk cert arrEnc fs ρ)
    (hn : Narrow cert fs f) {a : Arg} {v : Val} (hv : a.eval ρ = some v) :
    ValOk cert arrEnc (argShape (cert.fn f) a) v := by
  cases a with
  | var y => exact hn y v (hρ y v hv)
  | lit l => cases l <;> exact argSound hρ (argShape_ok fs _) hv
  | erased => exact argSound hρ (argShape_ok fs _) hv

/-- **The coerced operands are words** under the certificate's invariant. -/
theorem bnd_of (E : SimEnv S T cert) {f : FunId} {fs : FunShapes} {ρ : Env}
    (hρ : EnvOk cert arrEnc fs ρ) (hn : Narrow cert fs f) : Bnd (E.ctx f) ρ := by
  intro a ha v hv
  have hle : (argShape (cert.fn f) a).le (.natLt (2 ^ 64)) = true := by
    rcases ha with ha | ha | ha
    · cases a with
      | var y =>
        have h := E.wbound f y (by have := E.ctxF f; simp only [Ctx.isW] at ha; rwa [this] at ha)
        exact h
      | _ => simp [Ctx.isW] at ha
    · simp only [Ctx.needsUnbox, Bool.and_eq_true] at ha
      rw [E.ctxCert f, E.ctxF f] at ha
      exact ha.2
    · simp only [Ctx.needsParamUnbox, Bool.and_eq_true] at ha
      rw [E.ctxCert f, E.ctxF f] at ha
      exact ha.2
  exact valOk_le_natLt hle (argShape_valOk hρ hn hv)

/-! ## Join stacks -/

/-- A join-point entry of `S` and its rewrite in `T`, under the joins' shapes `joins`. -/
structure EntryRel (E : SimEnv S T cert) (f : FunId)
    (joins : Src.NatMap (List IxCC.Shape.Shape)) (es et : JEntry) : Prop where
  id : et.id = es.id
  charged : et.charged = es.charged
  isRec : et.isRec = es.isRec
  params : et.params = es.params
  env : Agree (E.base f) es.env et.env
  paramsLt : ∀ p ∈ es.params, p < E.base f
  bodyLt : maxCodeVar es.body < E.base f
  body : ∃ jps n, E.base f ≤ n ∧ et.body = (boxCode (E.ctx f) jps es.body n).1
  shapes : ∃ fs_e : FunShapes, fs_e.joins = joins ∧ EnvOk cert arrEnc fs_e es.env ∧
    Narrow cert fs_e f ∧ ParamsOk fs_e es.params (fs_e.join es.id) ∧ CodeOk S cert fs_e es.body

inductive StackRel (E : SimEnv S T cert) (f : FunId)
    (joins : Src.NatMap (List IxCC.Shape.Shape)) : List JEntry → List JEntry → Prop
  | nil : StackRel E f joins [] []
  | cons {es et : JEntry} {rs rt : List JEntry} :
      EntryRel E f joins es et → StackRel E f joins rs rt → StackRel E f joins (es :: rs) (et :: rt)

theorem StackRel.lookup {E : SimEnv S T cert} {f : FunId}
    {joins : Src.NatMap (List IxCC.Shape.Shape)} {j : JoinId} :
    ∀ {Js Jt : List JEntry} {es : JEntry} {rs : List JEntry}, StackRel E f joins Js Jt →
      lookupJ j Js = some (es, rs) →
      ∃ et rt, lookupJ j Jt = some (et, rt) ∧ es.id = j ∧ EntryRel E f joins es et ∧
        StackRel E f joins rs rt
  | [], _, _, _, _, h => by cases h
  | es' :: rs', _, es, rs, .cons (et := et') (rt := rt') he hr, h => by
    simp only [Fir.lookupJ] at h ⊢
    rw [he.id]
    split at h
    · next hid =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨et', rt', by simp [hid], hid, he, hr⟩
    · next hid =>
      simp only [hid, ↓reduceIte]
      exact StackRel.lookup hr h

theorem StackRel.after {E : SimEnv S T cert} {f : FunId}
    {joins : Src.NatMap (List IxCC.Shape.Shape)} {es et : JEntry} {rs rt : List JEntry}
    (he : EntryRel E f joins es et) (hr : StackRel E f joins rs rt) :
    StackRel E f joins (es.after rs) (et.after rt) := by
  unfold JEntry.after
  rw [he.isRec]
  split
  · exact .cons ⟨he.id, rfl, rfl, he.params, he.env, he.paramsLt, he.bodyLt, he.body,
      he.shapes⟩ hr
  · exact hr

/-! ## Sizes and variables of sub-terms -/

theorem altsSize_mem {key : Key.CtorKey} {b : Code} :
    ∀ {alts : List Alt}, Alt.mk key b ∈ alts → b.size ≤ Code.altsSize alts
  | [], h => by cases h
  | .mk _ b' :: rest, h => by
    simp only [Code.altsSize]
    rcases List.mem_cons.mp h with h | h
    · cases h; omega
    · have := altsSize_mem h; omega

theorem maxAltsVar_mem {key : Key.CtorKey} {b : Code} :
    ∀ {alts : List Alt}, Alt.mk key b ∈ alts → maxCodeVar b ≤ maxAltsVar alts
  | [], h => by cases h
  | .mk _ b' :: rest, h => by
    simp only [maxAltsVar]
    rcases List.mem_cons.mp h with h | h
    · cases h; exact Nat.le_max_left _ _
    · exact Nat.le_trans (maxAltsVar_mem h) (Nat.le_max_right _ _)

theorem foldl_max_ge_acc : ∀ (ps : List Var) (acc : Nat), acc ≤ ps.foldl Nat.max acc
  | [], _ => Nat.le_refl _
  | p :: ps, acc => Nat.le_trans (Nat.le_max_left acc p) (foldl_max_ge_acc ps _)

theorem foldl_max_ge_mem : ∀ {ps : List Var} {p : Var} (acc : Nat), p ∈ ps →
    p ≤ ps.foldl Nat.max acc
  | [], _, _, h => by cases h
  | q :: ps, p, acc, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right acc p) (foldl_max_ge_acc ps _)
    · exact foldl_max_ge_mem _ h

theorem altsOk_mem {fs : FunShapes} {key : Key.CtorKey} {b : Code} :
    ∀ {alts : List Alt}, AltsOk S cert fs alts → Alt.mk key b ∈ alts → CodeOk S cert fs b
  | [], _, h => by cases h
  | _ :: _, .cons hb hr, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact hb
    · exact altsOk_mem hr h

/-! ## Alternatives -/

theorem evalAlts_sim {k : Nat} {ρs ρt : Env} {Js Jt : List JEntry} {key : Key.CtorKey} (c : Ctx)
    (jps : List (JoinId × List Var)) {b : Nat} {d : Option Code}
    (hd : ∀ dc, d = some dc → ∀ n, b ≤ n →
      SoE (eval S k ρs Js dc) (eval T k ρt Jt (boxCodeCore c jps dc n).1)) :
    ∀ (alts : List Alt) (n m : Nat), b ≤ n → b ≤ m →
      (∀ body, Alt.mk key body ∈ alts → ∀ n, b ≤ n →
        SoE (eval S k ρs Js body) (eval T k ρt Jt (boxCodeCore c jps body n).1)) →
      SoE (evalAlts S k ρs Js key alts d)
        (evalAlts T k ρt Jt key (boxAlts c jps alts n).1 (boxOpt c jps d m).1)
  | [], _, m, _, hm, _ => by
    simp only [boxAlts]
    rw [Fir.evalAlts_nil, Fir.evalAlts_nil]
    cases d with
    | none => exact SoE.stuck _
    | some dc => exact hd dc rfl m hm
  | .mk key' body :: rest, n, m, hn, hm, harms => by
    simp only [boxAlts]
    rw [Fir.evalAlts_cons, Fir.evalAlts_cons]
    split
    · next h =>
      subst h
      exact harms body List.mem_cons_self n hn
    · exact evalAlts_sim c jps hd rest _ m (Nat.le_trans hn (boxCodeCore_le c jps body n)) hm
        fun body' hb n' hn' => harms body' (List.mem_cons_of_mem _ hb) n' hn'

theorem evalAlts_unbox_sim {k : Nat} {ρs ρt : Env} {Js Jt : List JEntry} {key : Key.CtorKey}
    (c : Ctx) (jps : List (JoinId × List Var)) (hoisted : Src.NatMap Var) {b : Nat} {d : Option Code}
    (hd : ∀ dc, d = some dc → ∀ n, b ≤ n →
      SoE (eval S k ρs Js dc) (eval T k ρt Jt (unboxCode c jps hoisted dc n).1)) :
    ∀ (alts : List Alt) (n m : Nat), b ≤ n → b ≤ m →
      (∀ body, Alt.mk key body ∈ alts → ∀ n, b ≤ n →
        SoE (eval S k ρs Js body) (eval T k ρt Jt (unboxCode c jps hoisted body n).1)) →
      SoE (evalAlts S k ρs Js key alts d)
        (evalAlts T k ρt Jt key (unboxAlts c jps hoisted alts n).1 (unboxOpt c jps hoisted d m).1)
  | [], _, m, _, hm, _ => by
    simp only [unboxAlts]
    rw [Fir.evalAlts_nil, Fir.evalAlts_nil]
    cases d with
    | none => exact SoE.stuck _
    | some dc => exact hd dc rfl m hm
  | .mk key' body :: rest, n, m, hn, hm, harms => by
    simp only [unboxAlts]
    rw [Fir.evalAlts_cons, Fir.evalAlts_cons]
    split
    · next h =>
      subst h
      exact harms body List.mem_cons_self n hn
    · exact evalAlts_unbox_sim c jps hoisted hd rest _ m
        (Nat.le_trans hn (unboxCode_le c jps hoisted body n)) hm
        fun body' hb n' hn' => harms body' (List.mem_cons_of_mem _ hb) n' hn'

end IxCC.Cfg.Rc.NatCells.Box
