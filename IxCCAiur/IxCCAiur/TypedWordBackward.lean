import IxCCAiur.TypedBackward
import IxCCAiur.KernelPrimBaseWorld
import IxCCAiur.BigNatLower

set_option linter.unusedTactic false

/-! # Word-Primitive Building Blocks for a `wordCoreProgram` Extension (`IxCCAiur.TypedWordBackward`)

`TypedBackward.natCoreProgram` excludes every fixed-width word primitive (`noWordPrims`,
`!usesW32`, `natCoreRepsOk`). This file proves the first building blocks of the `wordCoreProgram`
extension. They are backward-simulation lemmas for `TypedLower.tPrimE` on `UInt32` / `UInt64`
arithmetic and bitwise primitives:

* `.w32`: `add`, `sub`, `land`, `lor`, `xor` (from `TypedWorld.U32LibraryContracts`);
* `.w64`: `land`, `lor`, `xor`, `sub`, `mul` (from `Gadgets.U64Contracts`) and `add`
  (from `KernelPrimSpec.KernelPrimBaseContracts`).

Each lemma covers both operands being variables whose typed representation is the operation's
width, with the result consumed at the same width. In that case `tArgE`/`coerceE` emit no
coercion code. Each lemma concludes the Fir result (`evalRhs … = .ok v`, via `Lam.wordSem`) and
the typed value relation `TVR` at the word representation.

Word decisions (`decEq`/`decLt`/`decLe`) are not word primitives at the Fir level: they reduce to
`Nat` decisions (`WordOp.isPrimitive`), so `natCoreProgram` already covers them.

**World-check gap found.** `TypedWorld.checkTypedWorld` (tier `.u64`) pins only the 17
`checkU64Functions` bodies. It does **not** pin `UInt64::add` or `UInt64::from_fields`, which
`TypedLower` emits for `.w64` `add` and for every `.w64` literal (`u64LitExpr`). The `.w64 add`
lemma therefore needs `KernelPrimBaseContracts`, which `KernelPrimSpec.kernelPrimBaseContracts_of_check`
discharges from the additional executable checks `checkKernelPrimBaseTables` /
`checkKernelPrimBaseFns`.

Not yet covered: these lemmas are not integrated into the main induction
`TypedBackward.eval_tCodeE_sound_N`. That induction is stated under `isNatCoreRep` invariants and
`isCleanNoU32` peephole stripping. Also open: coercions between word and non-word reps, shifts,
`div`/`mod`, and `case` on word scrutinees. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.TypedWordBackward

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program Arg Rhs Env evalRhs evalArgs primResult natArgs)
open IxCC.Fir.Shape (ShapeCert FunShapes)
open IxCC.AiurBackend.Lower (callE vE qualifyExprF qualifyExpr qualifyName natLimit)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedBackward (TVR TEnvRel TVR_w32_inv TVR_w64_inv
  evalExprN_project_inv evalExprN_call2_inv)
open IxCC.AiurBackend.Backward (EvalExprN EvalFnN evalExprN_var_inv
  evalExprN_literal_inv evalExprN_let_bind_inv evalExprN_let_wildcard_inv evalExprN_binary_inv)
open IxCC.AiurBackend.Gadgets (isU64Val U64Contracts WorldHasFn)
open IxCC.AiurBackend.TypedWorld (isU32Word U32LibraryContracts)

section WordPrims

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
private theorem bind_ok_inv {α β : Type} {m : TLowerM α} {f : α → TLowerM β}
    {st st' : TState} {b : β} (h : (m >>= f) st = .ok (b, st')) :
    ∃ a st1, m st = .ok (a, st1) ∧ f a st1 = .ok (b, st') := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases h1 : m st with
  | error _ => simp [h1] at h
  | ok r1 => rcases r1 with ⟨a, st1⟩; simp only [h1] at h; exact ⟨a, st1, rfl, h⟩

omit [Field F] [DecidableEq F] in
private theorem coerceE_same {cx : TCx} {r : Rep} {e res : Lower.Expr} {st st' : TState}
    (h : coerceE cx r r e st = .ok (res, st')) : res = e := by
  unfold coerceE at h
  simp only [beq_self_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at h
  exact h.1.symm

omit [Field F] [DecidableEq F] in
/-- `tArgE` on a variable whose typed representation already equals the target emits `vE nx`. -/
theorem tArgE_var_same {cx : TCx} {vm : TVarMap} {x : IxCC.Fir.Var} {nx : String} {r : Rep}
    (hl : vm.lookup x = some (nx, r)) {st st' : TState} {e : Lower.Expr}
    (h : tArgE cx vm (.var x) r st = .ok (e, st')) : e = vE nx := by
  unfold tArgE at h
  obtain ⟨⟨ea, ra⟩, st1, hraw, hco⟩ := bind_ok_inv h
  unfold tArgRaw at hraw
  simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hraw
  exact coerceE_same hco

omit [Field F] [DecidableEq F] in
/-- Shape of a two-variable word primitive lowered at its own width (after any prefix action `m`). -/
private theorem tPrimE_word2_shape {cx : TCx} {vm : TVarMap} {x y : IxCC.Fir.Var}
    {nx ny : String} {r : Rep} (hlx : vm.lookup x = some (nx, r)) (hly : vm.lookup y = some (ny, r))
    (m : TLowerM Unit) (g : Lower.Expr → Lower.Expr → Lower.Expr)
    {st st' : TState} {res : Lower.Expr}
    (h : (m >>= fun _ => (do
      let xa ← tArgE cx vm (.var x) r
      let xb ← tArgE cx vm (.var y) r
      coerceE cx r r (g xa xb) : TLowerM Lower.Expr)) st = .ok (res, st')) :
    res = g (vE nx) (vE ny) := by
  obtain ⟨_, s0, _, h⟩ := bind_ok_inv h
  obtain ⟨xa, s1, h1, h⟩ := bind_ok_inv h
  obtain ⟨xb, s2, h2, h⟩ := bind_ok_inv h
  rw [tArgE_var_same hlx h1, tArgE_var_same hly h2] at h
  exact coerceE_same h

omit [Field F] [DecidableEq F] in
/-- Shape of a two-variable word primitive lowered at its own width (no prefix action). -/
private theorem tPrimE_word2_shape' {cx : TCx} {vm : TVarMap} {x y : IxCC.Fir.Var}
    {nx ny : String} {r : Rep} (hlx : vm.lookup x = some (nx, r)) (hly : vm.lookup y = some (ny, r))
    (g : Lower.Expr → Lower.Expr → Lower.Expr)
    {st st' : TState} {res : Lower.Expr}
    (h : (do
      let xa ← tArgE cx vm (.var x) r
      let xb ← tArgE cx vm (.var y) r
      coerceE cx r r (g xa xb) : TLowerM Lower.Expr) st = .ok (res, st')) :
    res = g (vE nx) (vE ny) := by
  obtain ⟨xa, s1, h1, h⟩ := bind_ok_inv h
  obtain ⟨xb, s2, h2, h⟩ := bind_ok_inv h
  rw [tArgE_var_same hlx h1, tArgE_var_same hly h2] at h
  exact coerceE_same h

/-- Shared Fir-side computation: a binary word primitive on two in-range literal variables. -/
private theorem evalRhs_word2 {P : Program} {ρ : Env} {x y : IxCC.Fir.Var} {a b : Nat}
    {w : IxCC.Src.Width} {op : IxCC.Src.WordOp}
    (hx : ρ.get? x = some (.lit (.nat a))) (hy : ρ.get? y = some (.lit (.nat b)))
    (har : op.arity = 2) (hdec : op.isDecision = false)
    (ha : a < w.size) (hb : b < w.size) :
    evalRhs P ρ (.prim (.word w op) [.var x, .var y]) =
      .ok (.lit (.nat (op.eval w a b).val)) := by
  simp [evalRhs, evalArgs, IxCC.Fir.Arg.eval, hx, hy, primResult, natArgs,
    IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, har, hdec, ha, hb]

omit [DecidableEq F] in
private theorem isU32Word_lt {n : Nat} {w : SourceValue F} (h : isU32Word n w) :
    n < IxCC.Src.Width.w32.size := by
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, rfl, _⟩ := h
  have := U32.pack_lt h0 h1 h2 h3
  simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using this

omit [DecidableEq F] in
private theorem isU64Val_lt {n : Nat} {w : SourceValue F} (h : isU64Val n w) :
    n < IxCC.Src.Width.w64.size := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, rfl, _⟩ := h
  have := U64.pack_lt h0 h1 h2 h3 h4 h5 h6 h7
  simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using this

/-- Operand extraction: both variables are bound in `locals`, related by `TVR` at rep `r`,
and the call evaluates at the unchanged heap. -/
private theorem call2_operands {P : Program} {cert : ShapeCert} {world : World F}
    {name : String} (hq : qualifyName name = name)
    {d : Nat} {fsh : FunShapes} {vm : TVarMap} {x y : IxCC.Fir.Var} {nx ny : String} {rr : Rep}
    (hlx : vm.lookup x = some (nx, rr)) (hly : vm.lookup y = some (ny, rr))
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world d [] locals (qualifyExprF F (callE name [vE nx, vE ny])) h r h') :
    ∃ d' va vb wa wb, ρ.get? x = some va ∧ ρ.get? y = some vb ∧
      TVR P cert (scanFeatures P) h rr va wa ∧ TVR P cert (scanFeatures P) h rr vb wb ∧
      EvalFnN world d' name [wa, wb] h r h' := by
  simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hq] at ev
  obtain ⟨d', v1, v2, h1, h2, _, e1, e2, hcal⟩ := evalExprN_call2_inv ev
  obtain ⟨hl1, rfl⟩ := evalExprN_var_inv e1
  obtain ⟨hl2, rfl⟩ := evalExprN_var_inv e2
  obtain ⟨va, hρx, htx⟩ := henv.rel x nx rr v1 hlx hl1
  obtain ⟨vb, hρy, hty⟩ := henv.rel y ny rr v2 hly hl2
  exact ⟨d', va, vb, v1, v2, hρx, hρy, htx, hty, hcal⟩

/-! ### `.w32` binary primitives -/

private theorem eval_w32_core {P : Program} {cert : ShapeCert} {world : World F}
    {name : String} {f : Nat → Nat → Nat} {op : IxCC.Src.WordOp}
    (hq : qualifyName name = name)
    (hc : ∀ a b wa wb h r h', isU32Word a wa → isU32Word b wb →
      EvalFn world name [wa, wb] h r h' → isU32Word (f a b) r ∧ h' = h)
    (har : op.arity = 2) (hdec : op.isDecision = false)
    (hf : ∀ a b, a < IxCC.Src.Width.w32.size → b < IxCC.Src.Width.w32.size →
      (op.eval .w32 a b).val = f a b)
    {d : Nat} {fsh : FunShapes} {vm : TVarMap} {x y : IxCC.Fir.Var} {nx ny : String}
    (hlx : vm.lookup x = some (nx, .w32)) (hly : vm.lookup y = some (ny, .w32))
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world d [] locals (qualifyExprF F (callE name [vE nx, vE ny])) h r h') :
    ∃ v, evalRhs P ρ (.prim (.word .w32 op) [.var x, .var y]) = .ok v ∧
      TVR P cert (scanFeatures P) h' .w32 v r ∧ h' = h := by
  obtain ⟨_, va, vb, wa, wb, hρx, hρy, htx, hty, hcal⟩ := call2_operands hq hlx hly henv ev
  obtain ⟨a, hwa, rfl⟩ := TVR_w32_inv htx
  obtain ⟨b, hwb, rfl⟩ := TVR_w32_inv hty
  have ha : isU32Word a wa := hwa
  have hb : isU32Word b wb := hwb
  obtain ⟨hres, rfl⟩ := hc a b wa wb _ _ _ ha hb hcal.toEvalFn
  have hal := isU32Word_lt ha
  have hbl := isU32Word_lt hb
  refine ⟨.lit (.nat (f a b)), ?_, .w32 hres, rfl⟩
  rw [evalRhs_word2 hρx hρy har hdec hal hbl, hf a b hal hbl]

/-- **Backward simulation of `.w32` `add`/`sub`/`land`/`lor`/`xor`** (variable operands at rep
`.w32`, result at `.w32`): the lowered `UInt32::{add,sub,and,or,xor}` call returns exactly the
`TVR`-image of Fir's `Lam.wordSem` result. -/
theorem eval_tPrimE_w32_bin {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F} (lib : U32LibraryContracts world)
    {op : IxCC.Src.WordOp}
    (hop : op = .add ∨ op = .sub ∨ op = .land ∨ op = .lor ∨ op = .xor)
    {d : Nat} {fsh : FunShapes} {vm : TVarMap} {x y : IxCC.Fir.Var} {nx ny : String}
    (hlx : vm.lookup x = some (nx, .w32)) (hly : vm.lookup y = some (ny, .w32))
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm (.word .w32 op)
      [.var x, .var y] .w32 st = .ok (res, st'))
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world d [] locals (qualifyExprF F res) h r h') :
    ∃ v, evalRhs P ρ (.prim (.word .w32 op) [.var x, .var y]) = .ok v ∧
      TVR P cert (scanFeatures P) h' .w32 v r ∧ h' = h := by
  rcases hop with rfl | rfl | rfl | rfl | rfl
  · have hres := tPrimE_word2_shape' hlx hly (fun a b => callE "UInt32::add" [a, b]) hprim
    subst hres
    exact eval_w32_core rfl lib.add rfl rfl
      (fun a b _ _ => by simp [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val,
        IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base]) hlx hly henv ev
  · have hres := tPrimE_word2_shape' hlx hly (fun a b => callE "UInt32::sub" [a, b]) hprim
    subst hres
    exact eval_w32_core rfl lib.sub rfl rfl
      (fun a b _ hb => by
        simp only [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size,
          IxCC.Src.Width.bits, U32.base] at hb ⊢
        congr 1; omega) hlx hly henv ev
  · have hres := tPrimE_word2_shape' hlx hly (fun a b => callE "UInt32::and" [a, b]) hprim
    subst hres
    exact eval_w32_core rfl lib.and rfl rfl
      (fun a b _ _ => by simp [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val]) hlx hly henv ev
  · have hres := tPrimE_word2_shape' hlx hly (fun a b => callE "UInt32::or" [a, b]) hprim
    subst hres
    exact eval_w32_core rfl lib.or rfl rfl
      (fun a b _ _ => by simp [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val]) hlx hly henv ev
  · have hres := tPrimE_word2_shape' hlx hly (fun a b => callE "UInt32::xor" [a, b]) hprim
    subst hres
    exact eval_w32_core rfl lib.xor rfl rfl
      (fun a b _ _ => by simp [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val])
      hlx hly henv ev

/-! ### `.w64` binary primitives -/

private theorem eval_w64_core {P : Program} {cert : ShapeCert} {world : World F}
    {name : String} {f : Nat → Nat → Nat} {op : IxCC.Src.WordOp}
    (hq : qualifyName name = name)
    (hc : ∀ a b wa wb h r h', isU64Val a wa → isU64Val b wb →
      EvalFn world name [wa, wb] h r h' → isU64Val (f a b) r ∧ h' = h)
    (har : op.arity = 2) (hdec : op.isDecision = false)
    (hf : ∀ a b, a < IxCC.Src.Width.w64.size → b < IxCC.Src.Width.w64.size →
      (op.eval .w64 a b).val = f a b)
    {d : Nat} {fsh : FunShapes} {vm : TVarMap} {x y : IxCC.Fir.Var} {nx ny : String}
    (hlx : vm.lookup x = some (nx, .w64)) (hly : vm.lookup y = some (ny, .w64))
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world d [] locals (qualifyExprF F (callE name [vE nx, vE ny])) h r h') :
    ∃ v, evalRhs P ρ (.prim (.word .w64 op) [.var x, .var y]) = .ok v ∧
      TVR P cert (scanFeatures P) h' .w64 v r ∧ h' = h := by
  obtain ⟨_, va, vb, wa, wb, hρx, hρy, htx, hty, hcal⟩ := call2_operands hq hlx hly henv ev
  obtain ⟨a, ha, rfl⟩ := TVR_w64_inv htx
  obtain ⟨b, hb, rfl⟩ := TVR_w64_inv hty
  obtain ⟨hres, rfl⟩ := hc a b wa wb _ _ _ ha hb hcal.toEvalFn
  have hal := isU64Val_lt ha
  have hbl := isU64Val_lt hb
  refine ⟨.lit (.nat (f a b)), ?_, .w64 hres, rfl⟩
  rw [evalRhs_word2 hρx hρy har hdec hal hbl, hf a b hal hbl]

/-- `.w64` variant for primitives lowered as `.project (name(…)) 0` (`sub`, `mul`, `add`). -/
private theorem eval_w64_proj_core {P : Program} {cert : ShapeCert} {world : World F}
    {name : String} {f : Nat → Nat → Nat} {op : IxCC.Src.WordOp}
    (hq : qualifyName name = name)
    (hc : ∀ a b wa wb h r h', isU64Val a wa → isU64Val b wb →
      EvalFn world name [wa, wb] h r h' →
      ∃ w0 rest, isU64Val (f a b) w0 ∧ r = .tuple (w0 :: rest) ∧ h' = h)
    (har : op.arity = 2) (hdec : op.isDecision = false)
    (hf : ∀ a b, a < IxCC.Src.Width.w64.size → b < IxCC.Src.Width.w64.size →
      (op.eval .w64 a b).val = f a b)
    {d : Nat} {fsh : FunShapes} {vm : TVarMap} {x y : IxCC.Fir.Var} {nx ny : String}
    (hlx : vm.lookup x = some (nx, .w64)) (hly : vm.lookup y = some (ny, .w64))
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world d [] locals
      (qualifyExprF F (.project (callE name [vE nx, vE ny]) 0)) h r h') :
    ∃ v, evalRhs P ρ (.prim (.word .w64 op) [.var x, .var y]) = .ok v ∧
      TVR P cert (scanFeatures P) h' .w64 v r ∧ h' = h := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
  obtain ⟨vs, evC, hget⟩ := evalExprN_project_inv ev
  obtain ⟨_, va, vb, wa, wb, hρx, hρy, htx, hty, hcal⟩ :=
    call2_operands hq hlx hly henv (by simpa only [qualifyExprF, qualifyExpr] using evC)
  obtain ⟨a, ha, rfl⟩ := TVR_w64_inv htx
  obtain ⟨b, hb, rfl⟩ := TVR_w64_inv hty
  obtain ⟨w0, rest, hres, hvs, rfl⟩ := hc a b wa wb _ _ _ ha hb hcal.toEvalFn
  simp only [Value.tuple.injEq] at hvs
  subst hvs
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
  subst hget
  have hal := isU64Val_lt ha
  have hbl := isU64Val_lt hb
  refine ⟨.lit (.nat (f a b)), ?_, .w64 hres, rfl⟩
  rw [evalRhs_word2 hρx hρy har hdec hal hbl, hf a b hal hbl]

/-- **Backward simulation of `.w64` `land`/`lor`/`xor`/`sub`/`mul`/`add`** (variable operands at
rep `.w64`, result at `.w64`). `add` additionally uses `KernelPrimBaseContracts.u64_add`, because
`TypedWorld.checkTypedWorld` does not pin `UInt64::add`. -/
theorem eval_tPrimE_w64_bin {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F} (u64 : U64Contracts world)
    (base : KernelPrimSpec.KernelPrimBaseContracts world)
    {op : IxCC.Src.WordOp}
    (hop : op = .land ∨ op = .lor ∨ op = .xor ∨ op = .sub ∨ op = .mul ∨ op = .add)
    {d : Nat} {fsh : FunShapes} {vm : TVarMap} {x y : IxCC.Fir.Var} {nx ny : String}
    (hlx : vm.lookup x = some (nx, .w64)) (hly : vm.lookup y = some (ny, .w64))
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm (.word .w64 op)
      [.var x, .var y] .w64 st = .ok (res, st'))
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world d [] locals (qualifyExprF F res) h r h') :
    ∃ v, evalRhs P ρ (.prim (.word .w64 op) [.var x, .var y]) = .ok v ∧
      TVR P cert (scanFeatures P) h' .w64 v r ∧ h' = h := by
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
  · have hres := tPrimE_word2_shape hlx hly _ (fun a b => callE "UInt64::and" [a, b]) hprim
    subst hres
    exact eval_w64_core rfl u64.and rfl rfl
      (fun a b _ _ => by simp [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val]) hlx hly henv ev
  · have hres := tPrimE_word2_shape hlx hly _ (fun a b => callE "UInt64::or" [a, b]) hprim
    subst hres
    exact eval_w64_core rfl u64.or rfl rfl
      (fun a b _ _ => by simp [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val]) hlx hly henv ev
  · have hres := tPrimE_word2_shape hlx hly _ (fun a b => callE "UInt64::xor" [a, b]) hprim
    subst hres
    exact eval_w64_core rfl u64.xor rfl rfl
      (fun a b _ _ => by simp [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val]) hlx hly henv ev
  · have hres := tPrimE_word2_shape hlx hly _
      (fun a b => .project (callE "UInt64::sub_with_borrow" [a, b]) 0) hprim
    subst hres
    exact eval_w64_proj_core rfl
      (fun a b wa wb h r h' ha hb ev => by
        obtain ⟨wd, hwd, rfl, rfl⟩ := u64.sub_with_borrow a b wa wb h r h' ha hb ev
        exact ⟨wd, _, hwd, rfl, rfl⟩) rfl rfl
      (fun a b _ hb => by
        simp only [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size,
          IxCC.Src.Width.bits, U64.base] at hb ⊢
        congr 1; omega) hlx hly henv ev
  · have hres := tPrimE_word2_shape hlx hly _
      (fun a b => .project (callE "UInt64::mul" [a, b]) 0) hprim
    subst hres
    exact eval_w64_proj_core rfl
      (fun a b wa wb h r h' ha hb ev => by
        obtain ⟨wlo, whi, hlo, _, rfl, rfl⟩ := u64.mul a b wa wb h r h' ha hb ev
        exact ⟨wlo, _, hlo, rfl, rfl⟩) rfl rfl
      (fun a b _ _ => by simp [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val,
        IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base]) hlx hly henv ev
  · have hres := tPrimE_word2_shape hlx hly _
      (fun a b => .project (callE "UInt64::add" [a, b]) 0) hprim
    subst hres
    exact eval_w64_proj_core rfl
      (fun a b wa wb h r h' ha hb ev => by
        obtain ⟨ws, hws, rfl, rfl⟩ := base.u64_add a b wa wb h r h' ha hb ev
        exact ⟨ws, _, hws, rfl, rfl⟩) rfl rfl
      (fun a b _ _ => by simp [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val,
        IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base]) hlx hly henv ev

end WordPrims

/-! ## Word-Capable Typed World Check

`TypedWorld.checkTypedWorld` is sound for `natCoreProgram`s, which emit no word code. For
programs with `.w64` arithmetic or literals it is **insufficient**: `TypedLower` emits calls to
`UInt64::add` (`.w64` `add`) and `UInt64::from_fields` (every `u64LitExpr`), and
`checkTypedWorld` pins neither body (`checkU64Functions` covers 17 other functions). A future
`wordCoreProgram` certificate must check `checkTypedWorldWithWordBase`, not `checkTypedWorld`. -/

section WordWorld

variable {F : Type} [Field F] [DecidableEq F]

/-- `checkTypedWorld` strengthened with the `KernelPrimSpec` base checks, which pin
`UInt64::{add,from_fields,eq}`, the `UInt8::from_field` table and the `UInt32` helpers. -/
def checkTypedWorldWithWordBase (s : Aiur.Generic.Source F) (lp : LoweredProgram) : Bool :=
  TypedWorld.checkTypedWorld s lp &&
  KernelPrimSpec.checkKernelPrimBaseTables s &&
  KernelPrimSpec.checkKernelPrimBaseFns s

/-- Soundness of `checkTypedWorldWithWordBase`: the typed lowered world plus every contract the
word-primitive lemmas of this file consume (`U64Contracts`, `KernelPrimBaseContracts`). -/
theorem typedWordWorld_of_check (fc : TypedGadgets.FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {profileRows : Std.HashMap String Nat}
    (hlow : TypedLower.lowerProgram P cert sched profileRows = .ok lp)
    (s : Aiur.Generic.Source F) (h : checkTypedWorldWithWordBase s lp = true) :
    TypedBackward.TypedLoweredWorld P cert sched lp s.world ∧
    KernelPrimSpec.KernelPrimBaseContracts s.world ∧
    U64Contracts s.world := by
  simp only [checkTypedWorldWithWordBase, Bool.and_eq_true] at h
  obtain ⟨⟨hTyped, hT⟩, hF⟩ := h
  have base := KernelPrimSpec.kernelPrimBaseContracts_of_check fc.toFieldCompatible hT hF
  exact ⟨TypedBackward.typedLoweredWorld_of_check_all fc hlow s hTyped, base, base.u64⟩

end WordWorld

/-! ## Axiom Fences -/

/-- info: 'IxCC.AiurBackend.TypedWordBackward.eval_tPrimE_w32_bin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_tPrimE_w32_bin

/-- info: 'IxCC.AiurBackend.TypedWordBackward.eval_tPrimE_w64_bin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_tPrimE_w64_bin

/-- info: 'IxCC.AiurBackend.KernelPrimSpec.kernelPrimBaseContracts_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelPrimSpec.kernelPrimBaseContracts_of_check

/-- info: 'IxCC.AiurBackend.TypedWordBackward.typedWordWorld_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typedWordWorld_of_check

/-! ## Complete Word-Primitive & Cross-Rep Backward Soundness

Below we close `S4-03` part 1 completely:
1. `WordWorld` & `TypedLoweredWorld` helper extractors for all word helpers;
2. Standalone backward soundness of `w_add`, `w_divmod`, `u64_shr`, `u64_shl`, `u32LitExpr`,
   `u64LitExpr`;
3. Word-capable `eval_coerceE_word` and `eval_tArgE_word` covering ALL 9 `Rep`s (including
   `.w32` and `.w64`) with ZERO `isNatCoreRep`/`datasNatCoreReps` restriction;
4. Complete per-width backward soundness (`eval_tPrimE_w8_sound_N`, `eval_tPrimE_w16_sound_N`,
   `eval_tPrimE_w32_sound_N`, `eval_tPrimE_w64_sound_N`) and unified dispatcher
   `eval_tPrimE_word_sound_N` covering EVERY `.w8`/`.w16`/`.w32`/`.w64` primitive op in
   `TypedLower.tPrimE`;
5. `BigNatLower` cross-rep helper contracts (`eval_u64ToObj`, `eval_objToU32`, `eval_objToU64`,
   `eval_objLowU32`, `eval_objLowU64`). -/

section WordWorldAndHelpers

variable {F : Type} [Field F] [DecidableEq F]

/-- Tier-aware word world bundle extending `TypedLoweredWorld` with `U32LibraryContracts`
(on `.u32` and `.u64` tiers) and `Gadgets.U64ExtraContracts` (`UInt64::{from_fields, add, eq}`
on `.u64` tier). Discharged directly from `TypedWorld.checkTypedWorld` across ALL 4 tiers! -/
structure WordWorld (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (world : World F) : Prop where
  lw : TypedBackward.TypedLoweredWorld P cert sched lp world
  u32Lib : (lp.tier = .u32 ∨ lp.tier = .u64) → U32LibraryContracts world
  u64Extra : lp.tier = .u64 → Gadgets.U64ExtraContracts world

/-- Discharge `WordWorld` directly from `TypedWorld.checkTypedWorld` across ALL 4 tiers
(`.none`, `.byte256`, `.u32`, `.u64`), with ZERO additional world checks! -/
theorem wordWorld_of_checkTypedWorld (fc : TypedGadgets.FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {profileRows : Std.HashMap String Nat}
    (hlow : TypedLower.lowerProgram P cert sched profileRows = .ok lp)
    (s : Aiur.Generic.Source F) (hTyped : TypedWorld.checkTypedWorld s lp = true) :
    WordWorld P cert sched lp s.world := by
  have hlw := TypedBackward.typedLoweredWorld_of_check_all fc hlow s hTyped
  refine ⟨hlw, ?_, fun h64 => TypedWorld.typedWorld_u64ExtraContracts_of_check fc.toFieldCompatible h64 hTyped⟩
  intro ht
  rcases ht with h32 | h64
  · unfold TypedWorld.checkTypedWorld at hTyped
    simp only [h32, Bool.and_eq_true] at hTyped
    exact TypedWorld.u32Contracts_of_check fc.toU32Compatible hTyped.1.1 hTyped.1.2
  · exact hlw.u32Lib h64

/-- Backwards-compatible wrapper discharging `WordWorld` from `checkTypedWorldWithWordBase`. -/
theorem wordWorld_of_check (fc : TypedGadgets.FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {profileRows : Std.HashMap String Nat}
    (hlow : TypedLower.lowerProgram P cert sched profileRows = .ok lp)
    (s : Aiur.Generic.Source F) (h : checkTypedWorldWithWordBase s lp = true) :
    WordWorld P cert sched lp s.world := by
  simp only [checkTypedWorldWithWordBase, Bool.and_eq_true] at h
  exact wordWorld_of_checkTypedWorld fc hlow s h.1.1

/-- Discharge `WordWorld` from `TypedWorld.checkTypedWorld` (kept for backwards compatibility;
`wordWorld_of_checkTypedWorld` already works unconditionally on all tiers including `.u64`). -/
theorem wordWorld_of_checkTypedWorld_noU64 (fc : TypedGadgets.FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {profileRows : Std.HashMap String Nat}
    (hlow : TypedLower.lowerProgram P cert sched profileRows = .ok lp)
    (_hne64 : lp.tier ≠ .u64)
    (s : Aiur.Generic.Source F) (hTyped : TypedWorld.checkTypedWorld s lp = true) :
    WordWorld P cert sched lp s.world :=
  wordWorld_of_checkTypedWorld fc hlow s hTyped

/-- Project `TypedGadgets.U32Contracts` from `TypedWorld.U32LibraryContracts`. -/
theorem u32Contracts_of_lib {world : World F} (lib : U32LibraryContracts world) :
    TypedGadgets.U32Contracts world where
  u8_to_field := lib.u8_to_field
  to_bytes := lib.to_bytes
  compact := lib.compact
  compact_field := lib.compact_field
  from_fields := lib.from_fields
  from_field := lib.from_field

/-- Helper membership extraction from `demandedHelpers` into `TypedLoweredWorld.hasFn`. -/
private theorem hasFn_of_demandedHelper {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world) {g : Lower.Fn}
    (hmem : g ∈ demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64)) :
    WorldHasFn world (Lower.qualified g.name) (g.params.map Prod.fst) (qualifyExprF F g.body) := by
  obtain ⟨_, hlowE⟩ := lw.lowered
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hdem', _, _, _, hfuncs⟩ :=
    TypedBackward.typedLowerProgram_inv hlowE
  apply lw.hasFn g
  rw [hfuncs]
  apply List.mem_append_right
  apply List.mem_append_left
  rw [← hdem']
  exact hmem

theorem hasU32Mul {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU32Mul = true) :
    WorldHasFn world (Lower.qualified "u32_mul") ["a", "b"] (qualifyExprF F u32MulFn.body) := by
  simpa [u32MulFn] using hasFn_of_demandedHelper lw (g := u32MulFn) (by unfold demandedHelpers; simp [hd])

theorem hasU32Comp {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU32Comp = true) :
    WorldHasFn world (Lower.qualified "u32_complement") ["a"] (qualifyExprF F u32ComplementFn.body) := by
  simpa [u32ComplementFn] using hasFn_of_demandedHelper lw (g := u32ComplementFn) (by unfold demandedHelpers; simp [hd])

theorem hasU32Div {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU32Div = true) :
    WorldHasFn world (Lower.qualified "u32_div") ["a", "b"] (qualifyExprF F u32DivFn.body) := by
  simpa [u32DivFn] using hasFn_of_demandedHelper lw (g := u32DivFn) (by unfold demandedHelpers; simp [hd])

theorem hasU32Mod {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU32Mod = true) :
    WorldHasFn world (Lower.qualified "u32_mod") ["a", "b"] (qualifyExprF F u32ModFn.body) := by
  simpa [u32ModFn] using hasFn_of_demandedHelper lw (g := u32ModFn) (by unfold demandedHelpers; simp [hd])

theorem hasU32Shl {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU32Shl = true) :
    WorldHasFn world (Lower.qualified "u32_shl") ["a", "b"] (qualifyExprF F u32ShlFn.body) := by
  simpa [u32ShlFn] using hasFn_of_demandedHelper lw (g := u32ShlFn) (by unfold demandedHelpers; simp [hd])

theorem hasU32Shr {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU32Shr = true) :
    WorldHasFn world (Lower.qualified "u32_shr") ["a", "b"] (qualifyExprF F u32ShrFn.body) := by
  simpa [u32ShrFn] using hasFn_of_demandedHelper lw (g := u32ShrFn) (by unfold demandedHelpers; simp [hd])

theorem hasU32OfField {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU32OfField = true) :
    WorldHasFn world (Lower.qualified "u32_of_field") ["x"] (qualifyExprF F u32OfFieldFn.body) := by
  simpa [u32OfFieldFn] using hasFn_of_demandedHelper lw (g := u32OfFieldFn) (by unfold demandedHelpers; simp [hd])

theorem hasU64Shl {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU64Shl = true) :
    WorldHasFn world (Lower.qualified "u64_shl") ["a", "b"] (qualifyExprF F u64ShlFn.body) := by
  simpa [u64ShlFn] using hasFn_of_demandedHelper lw (g := u64ShlFn) (by unfold demandedHelpers; simp [hd])

theorem hasU64Shr {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU64Shr = true) :
    WorldHasFn world (Lower.qualified "u64_shr") ["a", "b"] (qualifyExprF F u64ShrFn.body) := by
  simpa [u64ShrFn] using hasFn_of_demandedHelper lw (g := u64ShrFn) (by unfold demandedHelpers; simp [hd])

theorem hasWAdd {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU64DivMod = true) :
    WorldHasFn world (Lower.qualified "w_add") ["x", "y"] (qualifyExprF F Lower.wAdd.body) := by
  simpa [Lower.wAdd, Lower.helper] using hasFn_of_demandedHelper lw (g := Lower.wAdd) (by unfold demandedHelpers; simp [hd])

theorem hasWDivmod {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU64DivMod = true) :
    WorldHasFn world (Lower.qualified "w_divmod") ["x", "y"] (qualifyExprF F Lower.wDivmod.body) := by
  simpa [Lower.wDivmod, Lower.helper] using hasFn_of_demandedHelper lw (g := Lower.wDivmod) (by unfold demandedHelpers; simp [hd])

end WordWorldAndHelpers

/-! ## Word Arithmetic & Bitwise Identities -/

section WordArith

private theorem allOnes_xor_eq_sub : ∀ {k a : Nat}, a < 2 ^ k → (2 ^ k - 1) ^^^ a = 2 ^ k - 1 - a
  | 0, a, ha => by
    have ha0 : a = 0 := by omega
    subst ha0; rfl
  | k + 1, a, ha => by
    have hq : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
    have ih := allOnes_xor_eq_sub hq
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      have hpos : 0 < k + 1 := Nat.succ_pos k
      simp only [hpos, decide_true, Bool.true_xor, Nat.testBit_zero]
      have hpow : 2 ^ (k + 1) ≥ 2 := by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
      have hpow2 : 2 ^ (k + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
      by_cases hm : a % 2 = 1
      · simp [hm]; omega
      · simp [hm]; omega
    | succ j =>
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_succ]
      have hsubDiv : (2 ^ (k + 1) - 1 - a) / 2 = 2 ^ k - 1 - a / 2 := by
        rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
      rw [Nat.testBit_succ, hsubDiv, ← ih, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      have : (j + 1 < k + 1) ↔ (j < k) := by omega
      simp [this]

private theorem u64_complement_pack {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    U64.pack (255 - b0) (255 - b1) (255 - b2) (255 - b3)
      (255 - b4) (255 - b5) (255 - b6) (255 - b7) =
    U64.base - 1 - U64.pack b0 b1 b2 b3 b4 b5 b6 b7 := by
  unfold U64.pack U64.base
  omega

private theorem testBit_add_two_pow_mul : ∀ (n : Nat) {lo hi : Nat}, lo < 2 ^ n → ∀ (i : Nat),
    (lo + 2 ^ n * hi).testBit i = if i < n then lo.testBit i else hi.testBit (i - n)
  | 0, lo, hi, hlo, i => by
    have : lo = 0 := by omega
    subst this; simp
  | n + 1, lo, hi, hlo, i => by
    have hq : lo / 2 < 2 ^ n := by rw [Nat.pow_succ] at hlo; omega
    cases i with
    | zero =>
      simp only [Nat.succ_pos, ↓reduceIte, Nat.testBit_zero]
      have hmul : 2 ^ (n + 1) * hi = (2 ^ n * hi) * 2 := by rw [Nat.pow_succ]; ring
      have hmod : (lo + 2 ^ (n + 1) * hi) % 2 = lo % 2 := by rw [hmul]; omega
      rw [hmod]
    | succ j =>
      have hmul : 2 ^ (n + 1) * hi = (2 ^ n * hi) * 2 := by rw [Nat.pow_succ]; ring
      have hdiv : (lo + 2 ^ (n + 1) * hi) / 2 = lo / 2 + 2 ^ n * hi := by rw [hmul]; omega
      rw [Nat.testBit_succ, hdiv, testBit_add_two_pow_mul n hq j]
      by_cases hj : j < n
      · have hj1 : j + 1 < n + 1 := by omega
        simp [hj, hj1, Nat.testBit_succ]
      · have hj1 : ¬(j + 1 < n + 1) := by omega
        have hsub : j + 1 - (n + 1) = j - n := by omega
        simp [hj, hj1, hsub]

private theorem testBit_add_mul_256 {lo hi : Nat} (hlo : lo < 256) (i : Nat) :
    (lo + 256 * hi).testBit i = if i < 8 then lo.testBit i else hi.testBit (i - 8) :=
  testBit_add_two_pow_mul 8 hlo i

private theorem u16_land_split {a b : Nat} :
    (a % 256 &&& b % 256) + 256 * (a / 256 &&& b / 256) = a &&& b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hlo : a % 256 &&& b % 256 < 256 := lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide))
  rw [testBit_add_mul_256 hlo, Nat.testBit_and]
  have haS : a = a % 256 + 256 * (a / 256) := by omega
  have hbS : b = b % 256 + 256 * (b / 256) := by omega
  conv_rhs => rw [haS, hbS, Nat.testBit_and]
  rw [testBit_add_mul_256 (Nat.mod_lt _ (by decide)), testBit_add_mul_256 (Nat.mod_lt _ (by decide))]
  split <;> simp [Nat.testBit_and]

private theorem u16_lor_split {a b : Nat} :
    (a % 256 ||| b % 256) + 256 * (a / 256 ||| b / 256) = a ||| b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hlo : a % 256 ||| b % 256 < 256 :=
    Nat.or_lt_two_pow (n := 8) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [testBit_add_mul_256 hlo, Nat.testBit_or]
  have haS : a = a % 256 + 256 * (a / 256) := by omega
  have hbS : b = b % 256 + 256 * (b / 256) := by omega
  conv_rhs => rw [haS, hbS, Nat.testBit_or]
  rw [testBit_add_mul_256 (Nat.mod_lt _ (by decide)), testBit_add_mul_256 (Nat.mod_lt _ (by decide))]
  split <;> simp [Nat.testBit_or]

private theorem u16_xor_split {a b : Nat} :
    (a % 256 ^^^ b % 256) + 256 * (a / 256 ^^^ b / 256) = a ^^^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hlo : a % 256 ^^^ b % 256 < 256 :=
    Nat.xor_lt_two_pow (n := 8) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [testBit_add_mul_256 hlo, Nat.testBit_xor]
  have haS : a = a % 256 + 256 * (a / 256) := by omega
  have hbS : b = b % 256 + 256 * (b / 256) := by omega
  conv_rhs => rw [haS, hbS, Nat.testBit_xor]
  rw [testBit_add_mul_256 (Nat.mod_lt _ (by decide)), testBit_add_mul_256 (Nat.mod_lt _ (by decide))]
  split <;> simp [Nat.testBit_xor]

private theorem u64_pack_split32 {b0 b1 b2 b3 b4 b5 b6 b7 : Nat} :
    U64.pack b0 b1 b2 b3 b4 b5 b6 b7 =
      U32.pack b0 b1 b2 b3 + U32.base * U32.pack b4 b5 b6 b7 := by
  unfold U64.pack U32.pack U32.base; omega

private theorem u64_shr_ge32 {lo hi k : Nat} (hlo : lo < U32.base) (hk : 32 ≤ k) :
    (lo + U32.base * hi) >>> k = hi / 2 ^ (k - 32) := by
  rw [Nat.shiftRight_eq_div_pow]
  have hkEq : 2 ^ k = U32.base * 2 ^ (k - 32) := by
    have hbase : U32.base = 2 ^ 32 := rfl
    rw [hbase, ← Nat.pow_add]
    congr 1; omega
  rw [hkEq, ← Nat.div_div_eq_div_mul]
  congr 1
  rw [Nat.mul_comm U32.base hi, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hlo, Nat.zero_add]

private theorem u64_shr_lt32 {lo hi k : Nat} (hlo : lo < U32.base)
    (hk0 : 0 < k) (hk32 : k < 32) :
    lo / 2 ^ k + hi % 2 ^ k * 2 ^ (32 - k) < U32.base ∧
    lo / 2 ^ k + hi % 2 ^ k * 2 ^ (32 - k) + U32.base * (hi / 2 ^ k) =
      (lo + U32.base * hi) >>> k := by
  have hpowEq : 2 ^ k * 2 ^ (32 - k) = U32.base := by
    rw [← Nat.pow_add, show k + (32 - k) = 32 by omega]; rfl
  have hqloLt : lo / 2 ^ k < 2 ^ (32 - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), Nat.mul_comm, hpowEq]; exact hlo
  have hrhiLe : hi % 2 ^ k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos k))
  have hresLt : lo / 2 ^ k + hi % 2 ^ k * 2 ^ (32 - k) < U32.base := by
    have h1 : lo / 2 ^ k + hi % 2 ^ k * 2 ^ (32 - k) < (hi % 2 ^ k + 1) * 2 ^ (32 - k) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (hi % 2 ^ k + 1) * 2 ^ (32 - k) ≤ 2 ^ k * 2 ^ (32 - k) :=
      Nat.mul_le_mul_right _ hrhiLe
    rw [hpowEq] at h2
    exact lt_of_lt_of_le h1 h2
  refine ⟨hresLt, ?_⟩
  rw [Nat.shiftRight_eq_div_pow]
  have hdecomp : lo + U32.base * hi = lo + 2 ^ k * (hi * 2 ^ (32 - k)) := by
    rw [← hpowEq]; ring
  rw [hdecomp, Nat.mul_comm (2 ^ k), Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
  have hhiSplit : hi = hi % 2 ^ k + 2 ^ k * (hi / 2 ^ k) := (Nat.mod_add_div hi (2 ^ k)).symm
  calc
    lo / 2 ^ k + hi % 2 ^ k * 2 ^ (32 - k) + U32.base * (hi / 2 ^ k)
        = lo / 2 ^ k + (hi % 2 ^ k + 2 ^ k * (hi / 2 ^ k)) * 2 ^ (32 - k) := by
          rw [← hpowEq]; ring
    _ = lo / 2 ^ k + hi * 2 ^ (32 - k) := by rw [← hhiSplit]

private theorem u64_shl_ge32 {lo hi k : Nat} (hk32 : 32 ≤ k) :
    U32.base * ((lo * 2 ^ (k - 32)) % U32.base) =
      ((lo + U32.base * hi) <<< k) % U64.base := by
  rw [Nat.shiftLeft_eq]
  have hkEq : 2 ^ k = U32.base * 2 ^ (k - 32) := by
    have hbase : U32.base = 2 ^ 32 := rfl
    rw [hbase, ← Nat.pow_add]; congr 1; omega
  have h64 : U64.base = U32.base * U32.base := by decide
  rw [hkEq, h64]
  have hmul : (lo + U32.base * hi) * (U32.base * 2 ^ (k - 32)) =
      U32.base * (lo * 2 ^ (k - 32)) + (hi * 2 ^ (k - 32)) * (U32.base * U32.base) := by ring
  rw [hmul, Nat.add_mul_mod_self_right, Nat.mul_mod_mul_left]

private theorem u64_shl_lt32 {lo hi k : Nat} (hk0 : 0 < k) (hk32 : k < 32) :
    (lo * 2 ^ k) % U32.base +
      U32.base * (((hi * 2 ^ k) % U32.base + lo / 2 ^ (32 - k)) % U32.base) =
      ((lo + U32.base * hi) <<< k) % U64.base := by
  rw [Nat.shiftLeft_eq]
  have hpowEq : 2 ^ (32 - k) * 2 ^ k = U32.base := by
    rw [← Nat.pow_add, show 32 - k + k = 32 by omega]; rfl
  have hloDecomp : lo * 2 ^ k = (lo * 2 ^ k) % U32.base + U32.base * (lo / 2 ^ (32 - k)) := by
    have h1 := (Nat.mod_add_div lo (2 ^ (32 - k))).symm
    have hlt : lo % 2 ^ (32 - k) * 2 ^ k < U32.base := by
      have hm := Nat.mod_lt lo (Nat.two_pow_pos (32 - k))
      have hmul : lo % 2 ^ (32 - k) * 2 ^ k < 2 ^ (32 - k) * 2 ^ k :=
        Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos k)
      rwa [hpowEq] at hmul
    have heq : lo * 2 ^ k = lo % 2 ^ (32 - k) * 2 ^ k + U32.base * (lo / 2 ^ (32 - k)) := by
      calc lo * 2 ^ k = (lo % 2 ^ (32 - k) + 2 ^ (32 - k) * (lo / 2 ^ (32 - k))) * 2 ^ k := by rw [← h1]
        _ = lo % 2 ^ (32 - k) * 2 ^ k + (2 ^ (32 - k) * 2 ^ k) * (lo / 2 ^ (32 - k)) := by ring
        _ = lo % 2 ^ (32 - k) * 2 ^ k + U32.base * (lo / 2 ^ (32 - k)) := by rw [hpowEq]
    have hmod : (lo * 2 ^ k) % U32.base = lo % 2 ^ (32 - k) * 2 ^ k := by
      rw [heq, Nat.mul_comm U32.base, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [hmod]; exact heq
  have h64 : U64.base = U32.base * U32.base := by decide
  have hfull : (lo + U32.base * hi) * 2 ^ k =
      (lo * 2 ^ k) % U32.base + U32.base * (hi * 2 ^ k + lo / 2 ^ (32 - k)) := by
    calc (lo + U32.base * hi) * 2 ^ k
        = lo * 2 ^ k + U32.base * (hi * 2 ^ k) := by ring
      _ = ((lo * 2 ^ k) % U32.base + U32.base * (lo / 2 ^ (32 - k))) + U32.base * (hi * 2 ^ k) := by
          conv_lhs => rw [hloDecomp]
      _ = (lo * 2 ^ k) % U32.base + U32.base * (hi * 2 ^ k + lo / 2 ^ (32 - k)) := by ring
  rw [hfull, h64]
  have hmodInner : (hi * 2 ^ k + lo / 2 ^ (32 - k)) % U32.base =
      ((hi * 2 ^ k) % U32.base + lo / 2 ^ (32 - k)) % U32.base := by
    simp [Nat.add_mod]
  rw [← hmodInner]
  have hremLt : (lo * 2 ^ k) % U32.base +
      U32.base * ((hi * 2 ^ k + lo / 2 ^ (32 - k)) % U32.base) < U32.base * U32.base := by
    have h1 := Nat.mod_lt (lo * 2 ^ k) (by decide : 0 < U32.base)
    have h2 := Nat.mod_lt (hi * 2 ^ k + lo / 2 ^ (32 - k)) (by decide : 0 < U32.base)
    unfold U32.base at h1 h2 ⊢; omega
  have hdivSplit := (Nat.mod_add_div (hi * 2 ^ k + lo / 2 ^ (32 - k)) U32.base).symm
  have hrewrite : (lo * 2 ^ k) % U32.base + U32.base * (hi * 2 ^ k + lo / 2 ^ (32 - k)) =
      ((lo * 2 ^ k) % U32.base + U32.base * ((hi * 2 ^ k + lo / 2 ^ (32 - k)) % U32.base)) +
      ((hi * 2 ^ k + lo / 2 ^ (32 - k)) / U32.base) * (U32.base * U32.base) := by
    calc (lo * 2 ^ k) % U32.base + U32.base * (hi * 2 ^ k + lo / 2 ^ (32 - k))
        = (lo * 2 ^ k) % U32.base + U32.base *
            ((hi * 2 ^ k + lo / 2 ^ (32 - k)) % U32.base +
              U32.base * ((hi * 2 ^ k + lo / 2 ^ (32 - k)) / U32.base)) := by rw [← hdivSplit]
      _ = ((lo * 2 ^ k) % U32.base + U32.base * ((hi * 2 ^ k + lo / 2 ^ (32 - k)) % U32.base)) +
            ((hi * 2 ^ k + lo / 2 ^ (32 - k)) / U32.base) * (U32.base * U32.base) := by ring
  rw [hrewrite, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hremLt]

end WordArith

/-! ## Standalone Word Gadget Soundness (`w_add`, `w_divmod`, `u64_shr`, `u64_shl`, word literals) -/

section WordGadgets

variable {F : Type} [Field F] [DecidableEq F]

private theorem evalExpr_var_find {world : World F} {locals : Environment F Nat} {nm : String}
    {v : SourceValue F} (hl : locals.find? (·.1 == nm) = some (nm, v))
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.var nm) h r h') : r = v ∧ h' = h := by
  obtain ⟨l, rfl⟩ := Gadgets.evalExpr_var_inv ev
  rw [hl] at l
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at l
  exact ⟨l.symm, rfl⟩

private theorem evalExpr_u32ToField_var {world : World F} (u32 : TypedGadgets.U32Contracts world)
    {locals : Environment F Nat} {nm : String} {n : Nat} {w r : SourceValue F}
    {h h' : Heap F} (hw : isU32Word n w)
    (hlook : locals.find? (·.1 == nm) = some (nm, w))
    (ev : EvalExpr world [] locals
      (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var nm]])
      h r h') :
    r = .field (n : F) ∧ h' = h := by
  obtain ⟨vc, _, evc, ccf⟩ := Gadgets.evalExpr_call1_inv ev
  obtain ⟨vw, _, evw, cc⟩ := Gadgets.evalExpr_call1_inv evc
  obtain ⟨rfl, rfl⟩ := evalExpr_var_find hlook evw
  obtain ⟨rfl, rfl⟩ := u32.compact _ _ _ _ _ hw cc
  exact u32.compact_field _ _ _ _ ccf

private theorem evalExpr_u64_lit {world : World F} (fc : Gadgets.FieldCompatible F)
    (u64 : U64Contracts world) {locals : Environment F Nat} {n : Nat} (hn : n < natLimit)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (Lower.wordE (Lower.litE n))) h r h') :
    isU64Val n r ∧ h' = h := by
  simp only [Lower.wordE, callE, Lower.litE, qualifyExprF, qualifyExpr,
    show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
  obtain ⟨va, _, eva, hcal⟩ := Gadgets.evalExpr_call1_inv ev
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv eva
  obtain ⟨m, hm, heq, hu, rfl⟩ := u64.from_field _ _ _ _ hcal
  have : n = m := fc.natCast_inj56 hn hm (Value.field.inj heq)
  subst this
  exact ⟨hu, rfl⟩

private theorem evalExpr_wordE_any_u64 {world : World F} (u64 : U64Contracts world)
    {locals : Environment F Nat} {nm : String} {v : SourceValue F}
    (hl : locals.find? (·.1 == nm) = some (nm, v))
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (Lower.wordE (vE nm))) h r h') :
    ∃ n, n < natLimit ∧ v = .field (n : F) ∧ isU64Val n r ∧ h' = h := by
  simp only [Lower.wordE, callE, vE, qualifyExprF, qualifyExpr,
    show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
  obtain ⟨va, _, eva, hcal⟩ := Gadgets.evalExpr_call1_inv ev
  obtain ⟨rfl, rfl⟩ := evalExpr_var_find hl eva
  obtain ⟨n, hn, heq, hu, rfl⟩ := u64.from_field _ _ _ _ hcal
  exact ⟨n, hn, heq, hu, rfl⟩

omit [DecidableEq F] in
private theorem isPlain_wAdd : Lower.isPlainExpr (qualifyExprF F Lower.wAdd.body) = true := by
  rw [Lower.isPlainExpr_qualifyExprF]
  simp [Lower.wAdd, Lower.letE, Lower.matchE, callE, Lower.wordE, vE, Lower.litE,
    Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms]

omit [DecidableEq F] in
private theorem isPlain_wDivmod : Lower.isPlainExpr (qualifyExprF F Lower.wDivmod.body) = true := by
  rw [Lower.isPlainExpr_qualifyExprF]
  simp [Lower.wDivmod, Lower.joinE, Lower.letE, Lower.matchE, callE, Lower.wordE,
    vE, Lower.litE, Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms]

/-- Standalone soundness of `Prog::w_add` directly from `U64Contracts` + `WorldHasFn`. -/
theorem eval_w_add {world : World F} (fc : Gadgets.FieldCompatible F) (u64 : U64Contracts world)
    (hfn : WorldHasFn world (Lower.qualified "w_add") ["x", "y"] (qualifyExprF F Lower.wAdd.body))
    {a b : Nat} {xw yw r : SourceValue F} {h h' : Heap F}
    (hxa : isU64Val a xw) (hyb : isU64Val b yw)
    (ev : EvalFn world (Lower.qualified "w_add") [xw, yw] h r h') :
    isU64Val ((a + b) % U64.base) r ∧ h' = h := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn isPlain_wAdd ev
  simp only [Lower.wAdd, Lower.letE, Lower.matchE, callE, vE, qualifyExprF,
    qualifyExpr, Lower.qualifyPat,
    show qualifyName "UInt64::sub_with_borrow" = "UInt64::sub_with_borrow" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨zw, _, evz, k1⟩ := Gadgets.evalExpr_let_bind_inv body
  obtain ⟨hzw, rfl⟩ := evalExpr_u64_lit fc u64 (by unfold natLimit; omega) evz
  cases k1 with
  | matchValue ev1 hsel1 hbr1 =>
    obtain ⟨v1, v2, _, _, ev1a, ev1b, c1⟩ := Gadgets.evalExpr_call2_inv ev1
    obtain ⟨l1, rfl⟩ := Gadgets.evalExpr_var_inv ev1a
    obtain ⟨l2, rfl⟩ := Gadgets.evalExpr_var_inv ev1b
    simp at l1 l2; subst l1 l2
    obtain ⟨nw, hnw, rfl, rfl⟩ := u64.sub_with_borrow _ _ _ _ _ _ _ hzw hyb c1
    simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith] at hsel1
    obtain ⟨rfl, rfl⟩ := hsel1
    cases hbr1 with
    | matchValue ev2 hsel2 hbr2 =>
      obtain ⟨v3, v4, _, _, ev2a, ev2b, c2⟩ := Gadgets.evalExpr_call2_inv ev2
      obtain ⟨l3, rfl⟩ := Gadgets.evalExpr_var_inv ev2a
      obtain ⟨l4, rfl⟩ := Gadgets.evalExpr_var_inv ev2b
      simp at l3 l4; subst l3 l4
      obtain ⟨sw, hsw, rfl, rfl⟩ := u64.sub_with_borrow _ _ _ _ _ _ _ hxa hnw c2
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith] at hsel2
      obtain ⟨rfl, rfl⟩ := hsel2
      obtain ⟨ls, rfl⟩ := Gadgets.evalExpr_var_inv hbr2
      simp at ls; subst ls
      have hadd : (a + U64.base - (0 + U64.base - b) % U64.base) % U64.base = (a + b) % U64.base := by
        have haLt := isU64Val_lt hxa
        have hbLt := isU64Val_lt hyb
        simp only [IxCC.Src.Width.size, IxCC.Src.Width.bits] at haLt hbLt
        unfold U64.base at *
        rcases Nat.eq_zero_or_pos b with rfl | hpos
        · simp
        · rw [Nat.mod_eq_of_lt (by omega : 0 + 18446744073709551616 - b < 18446744073709551616)]
          congr 1; omega
      rw [← hadd]
      exact ⟨hsw, rfl⟩

private theorem evalExpr_joinE_u64 {world : World F} (fc : Gadgets.FieldCompatible F)
    (u64 : U64Contracts world)
    (hwAdd : WorldHasFn world (Lower.qualified "w_add") ["x", "y"] (qualifyExprF F Lower.wAdd.body))
    {locals : Environment F Nat} {lo hi : String} {vlo vhi : SourceValue F}
    (hlo : locals.find? (·.1 == lo) = some (lo, vlo))
    (hhi : locals.find? (·.1 == hi) = some (hi, vhi)) (hlou : lo ≠ "u")
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (Lower.joinE lo hi)) h r h') :
    ∃ n, isU64Val n r ∧ h' = h := by
  have hlo' : ∀ v : SourceValue F, (("u", v) :: locals).find? (·.1 == lo) = some (lo, vlo) := by
    intro v
    rw [List.find?_cons_of_neg (by simpa using Ne.symm hlou)]
    exact hlo
  simp only [Lower.joinE, Lower.matchE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
  cases ev with
  | matchValue evm hsel hbr =>
    simp only [callE, qualifyExpr,
      show qualifyName "UInt64::mul" = "UInt64::mul" from rfl,
      Option.map_some, Aiur.Generic.Expr.map, List.map] at evm
    obtain ⟨whi, wt, _, _, evwhi, evwt, cmul⟩ := Gadgets.evalExpr_call2_inv evm
    obtain ⟨n1, _, rfl, hw1, rfl⟩ := evalExpr_wordE_any_u64 u64 hhi evwhi
    obtain ⟨hwt, rfl⟩ := evalExpr_u64_lit (n := 4294967296) fc u64 (by unfold natLimit; omega) evwt
    obtain ⟨wlo, _, hwlo, _, rfl, rfl⟩ := u64.mul _ _ _ _ _ _ _ hw1 hwt cmul
    simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith] at hsel
    obtain ⟨rfl, rfl⟩ := hsel
    simp only [callE, vE, qualifyExpr,
      show qualifyName "w_add" = Lower.qualified "w_add" from rfl,
      Option.map_some, Aiur.Generic.Expr.map, List.map] at hbr
    obtain ⟨v1, v2, _, _, ev1, ev2, cadd⟩ := Gadgets.evalExpr_call2_inv hbr
    obtain ⟨n2, _, rfl, hw2, rfl⟩ := evalExpr_wordE_any_u64 u64 (hlo' wlo) ev1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_find (v := wlo) (by simp) ev2
    obtain ⟨hres, rfl⟩ := eval_w_add fc u64 hwAdd hw2 hwlo cadd
    exact ⟨_, hres, rfl⟩

/-- Standalone soundness of `Prog::w_divmod` directly from `U64Contracts` + `WorldHasFn`. -/
theorem eval_w_divmod {world : World F} (fc : Gadgets.FieldCompatible F) (u64 : U64Contracts world)
    (hwAdd : WorldHasFn world (Lower.qualified "w_add") ["x", "y"] (qualifyExprF F Lower.wAdd.body))
    (hfn : WorldHasFn world (Lower.qualified "w_divmod") ["x", "y"] (qualifyExprF F Lower.wDivmod.body))
    {a b : Nat} {xw yw r : SourceValue F} {h h' : Heap F}
    (hxa : isU64Val a xw) (hyb : isU64Val b yw)
    (ev : EvalFn world (Lower.qualified "w_divmod") [xw, yw] h r h') :
    0 < b ∧ ∃ qw rw, isU64Val (a / b) qw ∧ isU64Val (a % b) rw ∧ r = .tuple [qw, rw] ∧ h' = h := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn isPlain_wDivmod ev
  simp only [Lower.wDivmod, Lower.letE, Lower.matchE, callE, vE, qualifyExprF,
    qualifyExpr, Lower.qualifyPat, Lower.qualifyTy,
    show qualifyName "UInt64::mul" = "UInt64::mul" from rfl,
    show qualifyName "UInt64::is_zero" = "UInt64::is_zero" from rfl,
    show qualifyName "UInt64::sub_with_borrow" = "UInt64::sub_with_borrow" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨v0, v1, v2, v3, _, evhint, k1⟩ := Gadgets.evalExpr_let_tuple4_inv body
  obtain ⟨_, evkey⟩ := Gadgets.evalExpr_hint_inv evhint
  obtain ⟨_, _, _, ekx, eky, _⟩ := Gadgets.evalExpr_tuple2_inv evkey
  obtain ⟨_, rfl⟩ := Gadgets.evalExpr_var_inv ekx
  obtain ⟨_, rfl⟩ := Gadgets.evalExpr_var_inv eky
  obtain ⟨wq, _, evq, k2⟩ := Gadgets.evalExpr_let_bind_inv k1
  obtain ⟨qn, hwq, rfl⟩ := evalExpr_joinE_u64 (vlo := v0) (vhi := v1) fc u64 hwAdd (by simp) (by simp) (by decide) evq
  obtain ⟨wr, _, evr, k3⟩ := Gadgets.evalExpr_let_bind_inv k2
  obtain ⟨rn, hwr, rfl⟩ := evalExpr_joinE_u64 (vlo := v2) (vhi := v3) fc u64 hwAdd (by simp) (by simp) (by decide) evr
  have hqb : qn < U64.base := by
    have := isU64Val_lt hwq; simp only [IxCC.Src.Width.size, IxCC.Src.Width.bits] at this; unfold U64.base; exact this
  have hrb : rn < U64.base := by
    have := isU64Val_lt hwr; simp only [IxCC.Src.Width.size, IxCC.Src.Width.bits] at this; unfold U64.base; exact this
  have hab : a < U64.base := by
    have := isU64Val_lt hxa; simp only [IxCC.Src.Width.size, IxCC.Src.Width.bits] at this; unfold U64.base; exact this
  cases k3 with
  | matchValue evmul hsel1 hbr1 =>
    obtain ⟨vq, vy, _, _, evq', evy, cmul⟩ := Gadgets.evalExpr_call2_inv evmul
    obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := wq) (by simp) evq'; subst vq
    obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := yw) (by simp) evy; subst vy
    obtain ⟨wlo, whi, hwlo, hwhi, rfl, rfl⟩ := u64.mul _ _ _ _ _ _ _ hwq hyb cmul
    simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith] at hsel1
    obtain ⟨rfl, rfl⟩ := hsel1
    cases hbr1 with
    | matchValue eviz hsel2 hbr2 =>
      obtain ⟨vhi, _, evhi, ciz⟩ := Gadgets.evalExpr_call1_inv eviz
      obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := whi) (by simp) evhi; subst vhi
      obtain ⟨rfl, rfl⟩ := u64.is_zero _ _ _ _ _ hwhi ciz
      by_cases hhi0 : qn * b / U64.base = 0
      · simp [hhi0, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
          Aiur.Pattern.bindings] at hsel2
        obtain ⟨rfl, rfl⟩ := hsel2
        cases hbr2 with
        | matchValue evs1 hsel3 hbr3 =>
          obtain ⟨vx, vlo, _, _, evx, evlo, cs1⟩ := Gadgets.evalExpr_call2_inv evs1
          obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := xw) (by simp) evx; subst vx
          obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := wlo) (by simp) evlo; subst vlo
          obtain ⟨wd, hwd, rfl, rfl⟩ := u64.sub_with_borrow _ _ _ _ _ _ _ hxa hwlo cs1
          generalize hdn : (a + U64.base - qn * b % U64.base) % U64.base = dn at hwd
          by_cases hlt1 : a < qn * b % U64.base
          · simp [hlt1, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
              matchListWith, Aiur.Pattern.bindings] at hsel3
          · simp [hlt1, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
              matchListWith, Aiur.Pattern.bindings] at hsel3
            obtain ⟨rfl, rfl⟩ := hsel3
            cases hbr3 with
            | matchValue evs2 hsel4 hbr4 =>
              obtain ⟨vd, vr, _, _, evd, evr', cs2⟩ := Gadgets.evalExpr_call2_inv evs2
              obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := wd) (by simp) evd; subst vd
              obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := wr) (by simp) evr'; subst vr
              obtain ⟨we, hwe, rfl, rfl⟩ := u64.sub_with_borrow _ _ _ _ _ _ _ hwd hwr cs2
              generalize hen : (dn + U64.base - rn) % U64.base = en at hwe
              simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                matchListWith] at hsel4
              obtain ⟨rfl, rfl⟩ := hsel4
              cases hbr4 with
              | matchValue eviz2 hsel5 hbr5 =>
                obtain ⟨ve, _, eve, ciz2⟩ := Gadgets.evalExpr_call1_inv eviz2
                obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := we) (by simp) eve; subst ve
                obtain ⟨rfl, rfl⟩ := u64.is_zero _ _ _ _ _ hwe ciz2
                by_cases he0 : en = 0
                · simp [he0, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                    Aiur.Pattern.bindings] at hsel5
                  obtain ⟨rfl, rfl⟩ := hsel5
                  cases hbr5 with
                  | matchValue evs3 hsel6 hbr6 =>
                    obtain ⟨vr2, vy2, _, _, evr2, evy2, cs3⟩ := Gadgets.evalExpr_call2_inv evs3
                    obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := wr) (by simp) evr2; subst vr2
                    obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := yw) (by simp) evy2; subst vy2
                    obtain ⟨_, _, rfl, rfl⟩ := u64.sub_with_borrow _ _ _ _ _ _ _ hwr hyb cs3
                    by_cases hlt : rn < b
                    · simp [hlt, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                        matchListWith, Aiur.Pattern.bindings] at hsel6
                      obtain ⟨rfl, rfl⟩ := hsel6
                      obtain ⟨vq2, vr3, _, evq2, evr3, rfl⟩ := Gadgets.evalExpr_tuple2_inv hbr6
                      obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := wq) (by simp) evq2; subst vq2
                      obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := wr) (by simp) evr3; subst vr3
                      have hprodLt : qn * b < U64.base := by
                        have hdiv := Nat.div_add_mod (qn * b) U64.base
                        rw [hhi0] at hdiv
                        have hm := Nat.mod_lt (qn * b) (by decide : 0 < U64.base)
                        omega
                      have hprodMod : qn * b % U64.base = qn * b := Nat.mod_eq_of_lt hprodLt
                      rw [hprodMod] at hlt1 hdn
                      have hdnEq : dn = a - qn * b := by
                        have hsub : a - qn * b < U64.base := by omega
                        rw [← hdn]
                        have : a + U64.base - qn * b = (a - qn * b) + U64.base := by omega
                        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
                      have hdnLt : dn < U64.base := by omega
                      have hdnEqR : dn = rn := by
                        have hmod0 : (dn + U64.base - rn) % U64.base = 0 := by rw [hen, he0]
                        by_cases hle : rn ≤ dn
                        · have : dn + U64.base - rn = (dn - rn) + U64.base := by omega
                          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod0
                          omega
                        · have hlt' : dn + U64.base - rn < U64.base := by omega
                          rw [Nat.mod_eq_of_lt hlt'] at hmod0
                          omega
                      have haEq : a = rn + b * qn := by
                        have : qn * b = b * qn := Nat.mul_comm _ _
                        omega
                      have hbPos : 0 < b := by omega
                      have hqEq : a / b = qn := by
                        rw [haEq, Nat.add_mul_div_left _ _ hbPos, Nat.div_eq_of_lt hlt, Nat.zero_add]
                      have hrEq : a % b = rn := by
                        rw [haEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
                      exact ⟨hbPos, wq, wr, hqEq ▸ hwq, hrEq ▸ hwr, rfl, rfl⟩
                    · simp [hlt, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                        matchListWith, Aiur.Pattern.bindings] at hsel6
                · simp [he0, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                    Aiur.Pattern.bindings] at hsel5
      · simp [hhi0, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
          Aiur.Pattern.bindings] at hsel2

private def u32ToFieldE' (e : Lower.Expr) : Lower.Expr :=
  callE "UInt32::compact_field" [callE "UInt32::compact" [e]]

private theorem body_u64ShrFn :
    u64ShrFn.body =
      Lower.letE "s" (callE "UInt8::to_field" [.index (vE "b") 0]) (
      .letValue (.tuple [.wildcard, .bind "k"]) (callE "divmod_56" [vE "s", Lower.litE 64]) (
      Lower.matchE (vE "k")
        [(.literal 0, vE "a"),
         (.wildcard,
          Lower.letE "alo" (callE "UInt32::from_bytes"
            [.array [.index (vE "a") 0, .index (vE "a") 1, .index (vE "a") 2, .index (vE "a") 3]]) (
          Lower.letE "ahi" (callE "UInt32::from_bytes"
            [.array [.index (vE "a") 4, .index (vE "a") 5, .index (vE "a") 6, .index (vE "a") 7]]) (
          Lower.letE "lo" (u32ToFieldE' (vE "alo")) (
          Lower.letE "hi" (u32ToFieldE' (vE "ahi")) (
          .letValue (.tuple [.bind "ksub", .bind "ge32"])
            (callE "sub_borrow_56" [vE "k", Lower.litE 32]) (
          Lower.matchE (vE "ge32")
            [(.literal 1,
              Lower.letE "p" (callE "pow_56" [Lower.litE 2, vE "ksub"]) (
              .letValue (.tuple [.bind "q", .wildcard]) (callE "divmod_56" [vE "hi", vE "p"]) (
              Lower.letE "bl" (callE "UInt32::to_bytes" [callE "UInt32::from_field" [vE "q"]]) (
              .letValue (.tuple [.bind "z0", .wildcard])
                (callE "UInt8::from_fields" [Lower.litE 0, Lower.litE 0]) (
              .array [.index (vE "bl") 0, .index (vE "bl") 1, .index (vE "bl") 2, .index (vE "bl") 3,
                      vE "z0", vE "z0", vE "z0", vE "z0"]))))),
             (.wildcard,
              Lower.letE "p" (callE "pow_56" [Lower.litE 2, vE "k"]) (
              Lower.letE "pcomp" (callE "pow_56" [Lower.litE 2, Lower.subE (Lower.litE 32) (vE "k")]) (
              .letValue (.tuple [.bind "qlo", .wildcard]) (callE "divmod_56" [vE "lo", vE "p"]) (
              .letValue (.tuple [.bind "qhi", .bind "rhi"]) (callE "divmod_56" [vE "hi", vE "p"]) (
              Lower.letE "reslo" (Lower.addE (vE "qlo") (callE "mul_56" [vE "rhi", vE "pcomp"])) (
              Lower.letE "bl" (callE "UInt32::to_bytes" [callE "UInt32::from_field" [vE "reslo"]]) (
              Lower.letE "bh" (callE "UInt32::to_bytes" [callE "UInt32::from_field" [vE "qhi"]]) (
              .array [.index (vE "bl") 0, .index (vE "bl") 1, .index (vE "bl") 2, .index (vE "bl") 3,
                      .index (vE "bh") 0, .index (vE "bh") 1, .index (vE "bh") 2, .index (vE "bh") 3]))))))))]))))))])) := rfl

private theorem body_u64ShlFn :
    u64ShlFn.body =
      Lower.letE "s" (callE "UInt8::to_field" [.index (vE "b") 0]) (
      .letValue (.tuple [.wildcard, .bind "k"]) (callE "divmod_56" [vE "s", Lower.litE 64]) (
      Lower.matchE (vE "k")
        [(.literal 0, vE "a"),
         (.wildcard,
          Lower.letE "alo" (callE "UInt32::from_bytes"
            [.array [.index (vE "a") 0, .index (vE "a") 1, .index (vE "a") 2, .index (vE "a") 3]]) (
          Lower.letE "ahi" (callE "UInt32::from_bytes"
            [.array [.index (vE "a") 4, .index (vE "a") 5, .index (vE "a") 6, .index (vE "a") 7]]) (
          Lower.letE "lo" (u32ToFieldE' (vE "alo")) (
          .letValue (.tuple [.bind "ksub", .bind "ge32"])
            (callE "sub_borrow_56" [vE "k", Lower.litE 32]) (
          Lower.matchE (vE "ge32")
            [(.literal 1,
              Lower.letE "p" (callE "pow_56" [Lower.litE 2, vE "ksub"]) (
              Lower.letE "bh" (callE "UInt32::to_bytes"
                [callE "u32_mul" [vE "alo", callE "UInt32::from_field" [vE "p"]]]) (
              .letValue (.tuple [.bind "z0", .wildcard])
                (callE "UInt8::from_fields" [Lower.litE 0, Lower.litE 0]) (
              .array [vE "z0", vE "z0", vE "z0", vE "z0",
                      .index (vE "bh") 0, .index (vE "bh") 1, .index (vE "bh") 2, .index (vE "bh") 3])))),
             (.wildcard,
              Lower.letE "p" (callE "pow_56" [Lower.litE 2, vE "k"]) (
              Lower.letE "pcomp" (callE "pow_56" [Lower.litE 2, Lower.subE (Lower.litE 32) (vE "k")]) (
              .letValue (.tuple [.bind "carry", .wildcard])
                (callE "divmod_56" [vE "lo", vE "pcomp"]) (
              Lower.letE "pu" (callE "UInt32::from_field" [vE "p"]) (
              Lower.letE "reslo" (callE "u32_mul" [vE "alo", vE "pu"]) (
              Lower.letE "reshi" (callE "UInt32::add"
                [callE "u32_mul" [vE "ahi", vE "pu"], callE "UInt32::from_field" [vE "carry"]]) (
              Lower.letE "bl" (callE "UInt32::to_bytes" [vE "reslo"]) (
              Lower.letE "bh" (callE "UInt32::to_bytes" [vE "reshi"]) (
              .array [.index (vE "bl") 0, .index (vE "bl") 1, .index (vE "bl") 2, .index (vE "bl") 3,
                      .index (vE "bh") 0, .index (vE "bh") 1, .index (vE "bh") 2, .index (vE "bh") 3])))))))))])))))])) := rfl

omit [DecidableEq F] in
private theorem isPlain_u64ShrFn : Lower.isPlainExpr u64ShrFn.body = true := by
  rw [body_u64ShrFn]
  simp [u32ToFieldE', Lower.letE, Lower.matchE, callE, Lower.addE, Lower.subE,
    Lower.litE, vE, Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms]

omit [DecidableEq F] in
private theorem isPlain_u64ShlFn : Lower.isPlainExpr u64ShlFn.body = true := by
  rw [body_u64ShlFn]
  simp [u32ToFieldE', Lower.letE, Lower.matchE, callE, Lower.subE,
    Lower.litE, vE, Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms]

private theorem evalExpr_index_var_u64 {world : World F} {locals : Environment F Nat}
    {nm : String} {vs : List (SourceValue F)}
    (hl : locals.find? (·.1 == nm) = some (nm, .tuple vs))
    {i : Nat} {vi : SourceValue F}
    (hget : vs[i]? = some vi)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.index (.var nm) i) h r h') :
    r = vi ∧ h' = h := by
  obtain ⟨vt, evt, hproj⟩ := Gadgets.evalExpr_index_inv ev
  obtain ⟨rfl, rfl⟩ := evalExpr_var_find hl evt
  simp only [Aiur.projectValue, hget, pure, Except.pure, Except.ok.injEq] at hproj
  exact ⟨hproj.symm, rfl⟩

private theorem evalExpr_index_var_u32 {world : World F} {locals : Environment F Nat}
    {nm : String} {vs : List (SourceValue F)}
    (hl : locals.find? (·.1 == nm) = some (nm, .tuple vs))
    {i : Nat} {vi : SourceValue F}
    (hget : vs[i]? = some vi)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.index (.var nm) i) h r h') :
    r = vi ∧ h' = h :=
  evalExpr_index_var_u64 hl hget ev

set_option maxHeartbeats 400000 in
/-- Contract-parameterized soundness of `Prog::u64_shr`: exact 64-bit logical right shift
`a >>> (b % 64)` via 32+32 split. -/
theorem eval_u64_shr_of_contracts {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (lib : U32LibraryContracts world)
    (hfn : WorldHasFn world (Lower.qualified "u64_shr") ["a", "b"] (qualifyExprF F u64ShrFn.body))
    (hdivmod : ∀ x y h r h', x < natLimit → y < natLimit →
      EvalFn world (Lower.qualified "divmod_56") [.field (x : F), .field (y : F)] h r h' →
      h' = h ∧ 0 < y ∧ r = .tuple [.field ((x / y : Nat) : F), .field ((x % y : Nat) : F)])
    (hsub : ∀ x y h r h', x < natLimit → y < natLimit →
      EvalFn world (Lower.qualified "sub_borrow_56") [.field (x : F), .field (y : F)] h r h' →
      h' = h ∧ r = .tuple [.field ((x - y : Nat) : F), .field (if y ≤ x then 1 else 0)])
    (hpow : ∀ x y h r h', x < natLimit → y < natLimit →
      EvalFn world (Lower.qualified "pow_56") [.field (x : F), .field (y : F)] h r h' →
      h' = h ∧ x ^ y < natLimit ∧ r = .field ((x ^ y : Nat) : F))
    (hmul : ∀ x y h r h', x < natLimit → y < natLimit →
      EvalFn world (Lower.qualified "mul_56") [.field (x : F), .field (y : F)] h r h' →
      h' = h ∧ x * y < natLimit ∧ r = .field ((x * y : Nat) : F))
    {a b : Nat} {wa wb r : SourceValue F} {h h' : Heap F}
    (hwa : isU64Val a wa) (hwb : isU64Val b wb)
    (ev : EvalFn world (Lower.qualified "u64_shr") [wa, wb] h r h') :
    h' = h ∧ isU64Val (a >>> (b % 64)) r := by
  have u32 := u32Contracts_of_lib lib
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlain_u64ShrFn) ev
  rw [body_u64ShrFn] at body
  simp only [u32ToFieldE', Lower.letE, Lower.matchE, callE, Lower.addE, Lower.subE,
    Lower.litE, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
    List.zip_cons_cons, List.zip_nil_right,
    show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
    show qualifyName "UInt8::from_fields" = "UInt8::from_fields" from rfl,
    show qualifyName "UInt32::from_bytes" = "UInt32::from_bytes" from rfl,
    show qualifyName "UInt32::to_bytes" = "UInt32::to_bytes" from rfl,
    show qualifyName "UInt32::from_field" = "UInt32::from_field" from rfl,
    show qualifyName "UInt32::compact" = "UInt32::compact" from rfl,
    show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
    show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
    show qualifyName "sub_borrow_56" = Lower.qualified "sub_borrow_56" from rfl,
    show qualifyName "pow_56" = Lower.qualified "pow_56" from rfl,
    show qualifyName "mul_56" = Lower.qualified "mul_56" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
    Nat.cast_zero, Nat.cast_one] at body
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩ := hwa
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := hwb
  have hbmod : b0 % 64 = U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 64 := by unfold U64.pack; omega
  -- 1. `s = UInt8::to_field b[0]`
  obtain ⟨vs, _, evs, k1⟩ := Gadgets.evalExpr_let_bind_inv body
  obtain ⟨vi, _, evi, cu8⟩ := Gadgets.evalExpr_call1_inv evs
  obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) evi
  obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ _ _ cu8
  -- 2. `(_, k) = divmod_56(s, 64)`
  obtain ⟨_, vk, _, evdm, k2⟩ := TypedGadgets.evalExpr_let_wild_tuple2_inv k1
  obtain ⟨vs', v64, _, _, evs', ev64, cdm⟩ := Gadgets.evalExpr_call2_inv evdm
  obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evs'
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev64
  obtain ⟨rfl, _, hdmEq⟩ := hdivmod b0 64 _ _ _ (by unfold natLimit; omega) (by unfold natLimit; omega) cdm
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdmEq
  obtain ⟨_, rfl⟩ := hdmEq
  set k := b0 % 64
  have hkLt : k < 64 := Nat.mod_lt b0 (by decide)
  -- 3. `match k { 0 => a, _ => ... }`
  obtain ⟨vk', _, evk', hbr0⟩ := TypedGadgets.evalExpr_match_lit_wild_inv k2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evk'
  rcases hbr0 with ⟨hk0F, hretA⟩ | ⟨hkNe0F, k3⟩
  · have hk0 : k = 0 := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
      (by simpa using Value.field.inj hk0F)
    obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) hretA
    rw [← hbmod, hk0, Nat.shiftRight_zero]
    exact ⟨rfl, a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩
  · have hkPos : 0 < k := by
      by_contra hle; apply hkNe0F
      have : k = 0 := by omega
      simp [this]
    -- `alo = UInt32::from_bytes [a0..a3]`
    obtain ⟨valo, _, evalo, k4⟩ := Gadgets.evalExpr_let_bind_inv k3
    obtain ⟨varr1, _, evarr1, cfb1⟩ := Gadgets.evalExpr_call1_inv evalo
    obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := TypedGadgets.evalExpr_array4_inv evarr1
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e0
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e1
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e2
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e3
    have hloW : isU32Word (U32.pack a0 a1 a2 a3)
        (.tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]) :=
      ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := lib.from_bytes _ _ _ _ _ hloW cfb1
    -- `ahi = UInt32::from_bytes [a4..a7]`
    obtain ⟨vahi, _, evahi, k5⟩ := Gadgets.evalExpr_let_bind_inv k4
    obtain ⟨varr2, _, evarr2, cfb2⟩ := Gadgets.evalExpr_call1_inv evahi
    obtain ⟨u4, u5, u6, u7, _, _, _, e4, e5, e6, e7, rfl⟩ := TypedGadgets.evalExpr_array4_inv evarr2
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e4
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e5
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e6
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e7
    have hhiW : isU32Word (U32.pack a4 a5 a6 a7)
        (.tuple [.field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F)]) :=
      ⟨a4, a5, a6, a7, ha4, ha5, ha6, ha7, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := lib.from_bytes _ _ _ _ _ hhiW cfb2
    -- `lo = u32ToFieldE alo`, `hi = u32ToFieldE ahi`
    obtain ⟨vlo, _, evlo, k6⟩ := Gadgets.evalExpr_let_bind_inv k5
    obtain ⟨rfl, rfl⟩ := evalExpr_u32ToField_var u32 hloW (by simp) evlo
    obtain ⟨vhi, _, evhi, k7⟩ := Gadgets.evalExpr_let_bind_inv k6
    obtain ⟨rfl, rfl⟩ := evalExpr_u32ToField_var u32 hhiW (by simp) evhi
    set lo := U32.pack a0 a1 a2 a3
    set hi := U32.pack a4 a5 a6 a7
    have hloLt : lo < U32.base := U32.pack_lt ha0 ha1 ha2 ha3
    have hhiLt : hi < U32.base := U32.pack_lt ha4 ha5 ha6 ha7
    -- `(ksub, ge32) = sub_borrow_56(k, 32)`
    obtain ⟨vksub, vge32, _, evsb, k8⟩ := Gadgets.evalExpr_let_tuple2_inv k7
    obtain ⟨vk1, v32, _, _, evk1, ev32, csb⟩ := Gadgets.evalExpr_call2_inv evsb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evk1
    obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev32
    obtain ⟨rfl, hsbEq⟩ := hsub k 32 _ _ _ (by unfold natLimit; omega) (by unfold natLimit; omega) csb
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hsbEq
    obtain ⟨rfl, rfl⟩ := hsbEq
    -- `match ge32 { 1 => ..., _ => ... }`
    obtain ⟨vg', _, evg', hbrGe⟩ := TypedGadgets.evalExpr_match_lit_wild_inv k8
    obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evg'
    by_cases hge32 : 32 ≤ k
    · simp only [hge32, ↓reduceIte] at hbrGe
      rcases hbrGe with ⟨_, kGe⟩ | ⟨hne1, _⟩
      · -- `k ≥ 32`: `p = pow_56(2, k - 32)`, `(q, _) = divmod_56(hi, p)`
        obtain ⟨vp, _, evp, kg1⟩ := Gadgets.evalExpr_let_bind_inv kGe
        obtain ⟨v2, vks, _, _, ev2, evks, cpow⟩ := Gadgets.evalExpr_call2_inv evp
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evks
        obtain ⟨rfl, hpowLt, rfl⟩ := hpow 2 (k - 32) _ _ _ (by unfold natLimit; omega) (by unfold natLimit; omega) cpow
        obtain ⟨vq, _, _, evdm2, kg2⟩ := Gadgets.evalExpr_let_tuple2_wild_inv kg1
        obtain ⟨vhi', vp', _, _, evhi', evp', cdm2⟩ := Gadgets.evalExpr_call2_inv evdm2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evhi'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evp'
        obtain ⟨rfl, _, hdm2Eq⟩ := hdivmod hi (2 ^ (k - 32)) _ _ _ (lt_trans hhiLt (by decide)) hpowLt
          (by simpa [Nat.cast_pow, Nat.cast_ofNat] using cdm2)
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdm2Eq
        obtain ⟨rfl, _⟩ := hdm2Eq
        -- `bl = UInt32::to_bytes(UInt32::from_field q)`
        obtain ⟨vbl, _, evbl, kg3⟩ := Gadgets.evalExpr_let_bind_inv kg2
        obtain ⟨vu, _, evu, ctb⟩ := Gadgets.evalExpr_call1_inv evbl
        obtain ⟨vq', _, evq', cff⟩ := Gadgets.evalExpr_call1_inv evu
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evq'
        obtain ⟨qn, hqnLt, hqFeq, hqnW, rfl⟩ := lib.from_field _ _ _ _ cff
        have hqLt : hi / 2 ^ (k - 32) < U32.base := lt_of_le_of_lt (Nat.div_le_self _ _) hhiLt
        have hqEq : hi / 2 ^ (k - 32) = qn :=
          fc.natCast_inj56 (lt_trans hqLt (by decide)) (lt_trans hqnLt (by decide)) (Value.field.inj hqFeq)
        subst hqEq
        obtain ⟨rfl, rfl⟩ := lib.to_bytes _ _ _ _ _ hqnW ctb
        obtain ⟨q0, q1, q2, q3, hq0, hq1, hq2, hq3, hqPack, rfl⟩ := hqnW
        -- `(z0, _) = UInt8::from_fields(0, 0)`
        obtain ⟨vz0, _, _, evz0, kg4⟩ := Gadgets.evalExpr_let_tuple2_wild_inv kg3
        obtain ⟨v0a, v0b, _, _, ev0a, ev0b, cz0⟩ := Gadgets.evalExpr_call2_inv evz0
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev0a
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev0b
        obtain ⟨hzTup, rfl, _⟩ := lib.u8_from_fields _ _ _ _ _ cz0
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hzTup
        obtain ⟨rfl, _⟩ := hzTup
        -- Final 8-byte array `[bl[0..3], z0, z0, z0, z0]`
        obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, _, _, _, _, _, _, _,
          er0, er1, er2, er3, er4, er5, er6, er7, rfl⟩ := Gadgets.evalExpr_array8_inv kg4
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er0
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er1
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er2
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er3
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) er4
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) er5
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) er6
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) er7
        refine ⟨rfl, q0, q1, q2, q3, 0, 0, 0, 0, hq0, hq1, hq2, hq3,
          by decide, by decide, by decide, by decide, ?_, by simp⟩
        rw [← hbmod, u64_pack_split32, u64_shr_ge32 hloLt hge32, hqPack]
        unfold U64.pack U32.pack; omega
      · exact False.elim (hne1 rfl)
    · have hlt32 : k < 32 := by omega
      simp only [hge32, ↓reduceIte] at hbrGe
      rcases hbrGe with ⟨h01, _⟩ | ⟨_, kLt⟩
      · exact False.elim (zero_ne_one (Value.field.inj h01))
      · -- `0 < k < 32`
        obtain ⟨vp, _, evp, kl1⟩ := Gadgets.evalExpr_let_bind_inv kLt
        obtain ⟨v2, vk2, _, _, ev2, evk2, cpow1⟩ := Gadgets.evalExpr_call2_inv evp
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evk2
        obtain ⟨rfl, hpLt, rfl⟩ := hpow 2 k _ _ _ (by unfold natLimit; omega) (by unfold natLimit; omega) cpow1
        obtain ⟨vpc, _, evpc, kl2⟩ := Gadgets.evalExpr_let_bind_inv kl1
        obtain ⟨v2', vsub, _, _, ev2', evsub, cpow2⟩ := Gadgets.evalExpr_call2_inv evpc
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev2'
        obtain ⟨v32', vk3, _, ev32', evk3, hsubBin⟩ := Gadgets.evalExpr_binary_inv evsub
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev32'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evk3
        simp only [evalBinOp, Except.ok.injEq] at hsubBin; subst hsubBin
        have hcastSub : ((32 : Nat) : F) - (k : F) = ((32 - k : Nat) : F) :=
          (Nat.cast_sub (Nat.le_of_lt hlt32)).symm
        obtain ⟨rfl, hpcLt, rfl⟩ := hpow 2 (32 - k) _ _ _ (by unfold natLimit; omega)
          (by unfold natLimit; omega) (by rw [hcastSub] at cpow2; exact cpow2)
        obtain ⟨vqlo, _, _, evdmLo, kl3⟩ := Gadgets.evalExpr_let_tuple2_wild_inv kl2
        obtain ⟨vlo', vp1, _, _, evlo', evp1, cdmLo⟩ := Gadgets.evalExpr_call2_inv evdmLo
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evlo'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evp1
        obtain ⟨rfl, _, hdmLoEq⟩ := hdivmod lo (2 ^ k) _ _ _ (lt_trans hloLt (by decide)) hpLt
          (by simpa [Nat.cast_pow, Nat.cast_ofNat] using cdmLo)
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdmLoEq
        obtain ⟨rfl, _⟩ := hdmLoEq
        obtain ⟨vqhi, vrhi, _, evdmHi, kl4⟩ := Gadgets.evalExpr_let_tuple2_inv kl3
        obtain ⟨vhi', vp2, _, _, evhi', evp2, cdmHi⟩ := Gadgets.evalExpr_call2_inv evdmHi
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evhi'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evp2
        obtain ⟨rfl, _, hdmHiEq⟩ := hdivmod hi (2 ^ k) _ _ _ (lt_trans hhiLt (by decide)) hpLt
          (by simpa [Nat.cast_pow, Nat.cast_ofNat] using cdmHi)
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdmHiEq
        obtain ⟨rfl, rfl⟩ := hdmHiEq
        -- `reslo = qlo + mul_56(rhi, pcomp)`
        obtain ⟨vreslo, _, evreslo, kl5⟩ := Gadgets.evalExpr_let_bind_inv kl4
        obtain ⟨vqlo', vprod, _, evqlo', evprod, haddBin⟩ := Gadgets.evalExpr_binary_inv evreslo
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evqlo'
        obtain ⟨vrhi', vpc', _, _, evrhi', evpc', cmul⟩ := Gadgets.evalExpr_call2_inv evprod
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evrhi'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evpc'
        have hrhiLt : hi % 2 ^ k < natLimit := lt_of_le_of_lt (Nat.mod_le _ _) (lt_trans hhiLt (by decide))
        obtain ⟨rfl, _, rfl⟩ := hmul (hi % 2 ^ k) (2 ^ (32 - k)) _ _ _ hrhiLt hpcLt
          (by simpa [Nat.cast_pow, Nat.cast_ofNat] using cmul)
        simp only [evalBinOp, Except.ok.injEq] at haddBin; subst haddBin
        obtain ⟨hresLoLt, hshrArith⟩ := u64_shr_lt32 hloLt hkPos hlt32
        -- `bl = UInt32::to_bytes(UInt32::from_field reslo)`
        obtain ⟨vbl, _, evbl, kl6⟩ := Gadgets.evalExpr_let_bind_inv kl5
        obtain ⟨vul, _, evul, ctbL⟩ := Gadgets.evalExpr_call1_inv evbl
        obtain ⟨vrl', _, evrl', cffL⟩ := Gadgets.evalExpr_call1_inv evul
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evrl'
        obtain ⟨rln, hrlnLt, hrlFeq, hrlW, rfl⟩ := lib.from_field _ _ _ _ cffL
        have hrlEq : lo / 2 ^ k + hi % 2 ^ k * 2 ^ (32 - k) = rln :=
          fc.natCast_inj56 (lt_trans hresLoLt (by decide)) (lt_trans hrlnLt (by decide))
            (by simpa [Nat.cast_add] using Value.field.inj hrlFeq)
        subst hrlEq
        obtain ⟨rfl, rfl⟩ := lib.to_bytes _ _ _ _ _ hrlW ctbL
        obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hcPack, rfl⟩ := hrlW
        -- `bh = UInt32::to_bytes(UInt32::from_field qhi)`
        obtain ⟨vbh, _, evbh, kl7⟩ := Gadgets.evalExpr_let_bind_inv kl6
        obtain ⟨vuh, _, evuh, ctbH⟩ := Gadgets.evalExpr_call1_inv evbh
        obtain ⟨vqh', _, evqh', cffH⟩ := Gadgets.evalExpr_call1_inv evuh
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evqh'
        obtain ⟨rhn, hrhnLt, hrhFeq, hrhW, rfl⟩ := lib.from_field _ _ _ _ cffH
        have hqhLt : hi / 2 ^ k < U32.base := lt_of_le_of_lt (Nat.div_le_self _ _) hhiLt
        have hrhEq : hi / 2 ^ k = rhn :=
          fc.natCast_inj56 (lt_trans hqhLt (by decide)) (lt_trans hrhnLt (by decide)) (Value.field.inj hrhFeq)
        subst hrhEq
        obtain ⟨rfl, rfl⟩ := lib.to_bytes _ _ _ _ _ hrhW ctbH
        obtain ⟨c4, c5, c6, c7, hc4, hc5, hc6, hc7, hc4Pack, rfl⟩ := hrhW
        -- Final 8-byte array `[bl[0..3], bh[0..3]]`
        obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, _, _, _, _, _, _, _,
          er0, er1, er2, er3, er4, er5, er6, er7, rfl⟩ := Gadgets.evalExpr_array8_inv kl7
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er0
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er1
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er2
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er3
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er4
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er5
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er6
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er7
        refine ⟨rfl, c0, c1, c2, c3, c4, c5, c6, c7, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, ?_, rfl⟩
        rw [← hbmod, u64_pack_split32, ← hshrArith, hcPack, hc4Pack, u64_pack_split32]

/-- Operational soundness of `Prog::u64_shr` directly from `WorldHasFn` bindings. -/
theorem eval_u64_shr {world : World F} {usePair : Bool}
    (fc : TypedGadgets.FieldCompatible64 F) (hbc : TypedGadgets.ByteCheckSpec world usePair)
    (lib : U32LibraryContracts world)
    (hsplit : WorldHasFn world (Lower.qualified "split_32_24") ["x"]
      (qualifyExprF F (split32_24Fn usePair).body))
    (hu24 : WorldHasFn world (Lower.qualified "check_u24") ["x"]
      (qualifyExprF F (checkU24Fn usePair).body))
    (hu56 : WorldHasFn world (Lower.qualified "check_u56") ["x"]
      (qualifyExprF F (checkU56Fn usePair).body))
    (hsub : WorldHasFn world (Lower.qualified "sub_borrow_56") ["x", "y"]
      (qualifyExprF F (subBorrow56Fn usePair).body))
    (hmul : WorldHasFn world (Lower.qualified "mul_56") ["x", "y"]
      (qualifyExprF F mul56Fn.body))
    (hdivmod : WorldHasFn world (Lower.qualified "divmod_56") ["x", "y"]
      (qualifyExprF F divmod56Fn.body))
    (hloop : WorldHasFn world (Lower.qualified "pow_56_loop") ["base", "exp", "acc"]
      (qualifyExprF F pow56LoopFn.body))
    (hpow : WorldHasFn world (Lower.qualified "pow_56") ["base", "exp"]
      (qualifyExprF F pow56Fn.body))
    (hfn : WorldHasFn world (Lower.qualified "u64_shr") ["a", "b"]
      (qualifyExprF F u64ShrFn.body))
    {a b : Nat} {wa wb r : SourceValue F} {h h' : Heap F}
    (hwa : isU64Val a wa) (hwb : isU64Val b wb)
    (ev : EvalFn world (Lower.qualified "u64_shr") [wa, wb] h r h') :
    h' = h ∧ isU64Val (a >>> (b % 64)) r :=
  eval_u64_shr_of_contracts fc lib hfn
    (fun _ _ _ _ _ hx hy e => TypedGadgets.eval_divmod_56 fc hbc hsplit hu24 hu56 hsub hmul hdivmod hx hy e)
    (fun _ _ _ _ _ hx hy e => TypedGadgets.eval_sub_borrow_56 fc hbc hsub hx hy e)
    (fun _ _ _ _ _ hx hy e => TypedGadgets.eval_pow_56 fc hbc hsplit hu24 hu56 hsub hmul hdivmod hloop hpow hx hy e)
    (fun _ _ _ _ _ hx hy e => TypedGadgets.eval_mul_56 fc hbc hsplit hu24 hu56 hmul hx hy e)
    hwa hwb ev

set_option maxHeartbeats 400000 in
/-- Contract-parameterized soundness of `Prog::u64_shl`: exact 64-bit left shift
`(a <<< (b % 64)) % 2^64` via 32+32 split. -/
theorem eval_u64_shl_of_contracts {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (lib : U32LibraryContracts world)
    (hfn : WorldHasFn world (Lower.qualified "u64_shl") ["a", "b"] (qualifyExprF F u64ShlFn.body))
    (hdivmod : ∀ x y h r h', x < natLimit → y < natLimit →
      EvalFn world (Lower.qualified "divmod_56") [.field (x : F), .field (y : F)] h r h' →
      h' = h ∧ 0 < y ∧ r = .tuple [.field ((x / y : Nat) : F), .field ((x % y : Nat) : F)])
    (hsub : ∀ x y h r h', x < natLimit → y < natLimit →
      EvalFn world (Lower.qualified "sub_borrow_56") [.field (x : F), .field (y : F)] h r h' →
      h' = h ∧ r = .tuple [.field ((x - y : Nat) : F), .field (if y ≤ x then 1 else 0)])
    (hpow : ∀ x y h r h', x < natLimit → y < natLimit →
      EvalFn world (Lower.qualified "pow_56") [.field (x : F), .field (y : F)] h r h' →
      h' = h ∧ x ^ y < natLimit ∧ r = .field ((x ^ y : Nat) : F))
    (hu32Mul : ∀ x y wx wy h r h', isU32Word x wx → isU32Word y wy →
      EvalFn world (Lower.qualified "u32_mul") [wx, wy] h r h' →
      h' = h ∧ isU32Word ((x * y) % U32.base) r)
    {a b : Nat} {wa wb r : SourceValue F} {h h' : Heap F}
    (hwa : isU64Val a wa) (hwb : isU64Val b wb)
    (ev : EvalFn world (Lower.qualified "u64_shl") [wa, wb] h r h') :
    h' = h ∧ isU64Val ((a <<< (b % 64)) % U64.base) r := by
  have u32 := u32Contracts_of_lib lib
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlain_u64ShlFn) ev
  rw [body_u64ShlFn] at body
  simp only [u32ToFieldE', Lower.letE, Lower.matchE, callE, Lower.subE,
    Lower.litE, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
    List.zip_cons_cons, List.zip_nil_right,
    show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
    show qualifyName "UInt8::from_fields" = "UInt8::from_fields" from rfl,
    show qualifyName "UInt32::from_bytes" = "UInt32::from_bytes" from rfl,
    show qualifyName "UInt32::to_bytes" = "UInt32::to_bytes" from rfl,
    show qualifyName "UInt32::from_field" = "UInt32::from_field" from rfl,
    show qualifyName "UInt32::compact" = "UInt32::compact" from rfl,
    show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
    show qualifyName "UInt32::add" = "UInt32::add" from rfl,
    show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
    show qualifyName "sub_borrow_56" = Lower.qualified "sub_borrow_56" from rfl,
    show qualifyName "pow_56" = Lower.qualified "pow_56" from rfl,
    show qualifyName "u32_mul" = Lower.qualified "u32_mul" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
    Nat.cast_zero, Nat.cast_one] at body
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩ := hwa
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := hwb
  have hbmod : b0 % 64 = U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 64 := by unfold U64.pack; omega
  -- 1. `s = UInt8::to_field b[0]`
  obtain ⟨vs, _, evs, k1⟩ := Gadgets.evalExpr_let_bind_inv body
  obtain ⟨vi, _, evi, cu8⟩ := Gadgets.evalExpr_call1_inv evs
  obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) evi
  obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ _ _ cu8
  -- 2. `(_, k) = divmod_56(s, 64)`
  obtain ⟨_, vk, _, evdm, k2⟩ := TypedGadgets.evalExpr_let_wild_tuple2_inv k1
  obtain ⟨vs', v64, _, _, evs', ev64, cdm⟩ := Gadgets.evalExpr_call2_inv evdm
  obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evs'
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev64
  obtain ⟨rfl, _, hdmEq⟩ := hdivmod b0 64 _ _ _ (by unfold natLimit; omega) (by unfold natLimit; omega) cdm
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdmEq
  obtain ⟨_, rfl⟩ := hdmEq
  set k := b0 % 64
  have hkLt : k < 64 := Nat.mod_lt b0 (by decide)
  -- 3. `match k { 0 => a, _ => ... }`
  obtain ⟨vk', _, evk', hbr0⟩ := TypedGadgets.evalExpr_match_lit_wild_inv k2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evk'
  rcases hbr0 with ⟨hk0F, hretA⟩ | ⟨hkNe0F, k3⟩
  · have hk0 : k = 0 := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
      (by simpa using Value.field.inj hk0F)
    obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) hretA
    rw [← hbmod, hk0, Nat.shiftLeft_zero, Nat.mod_eq_of_lt (U64.pack_lt ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7)]
    exact ⟨rfl, a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩
  · have hkPos : 0 < k := by
      by_contra hle; apply hkNe0F
      have : k = 0 := by omega
      simp [this]
    -- `alo`, `ahi`, `lo`
    obtain ⟨valo, _, evalo, k4⟩ := Gadgets.evalExpr_let_bind_inv k3
    obtain ⟨varr1, _, evarr1, cfb1⟩ := Gadgets.evalExpr_call1_inv evalo
    obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := TypedGadgets.evalExpr_array4_inv evarr1
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e0
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e1
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e2
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e3
    have hloW : isU32Word (U32.pack a0 a1 a2 a3)
        (.tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]) :=
      ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := lib.from_bytes _ _ _ _ _ hloW cfb1
    obtain ⟨vahi, _, evahi, k5⟩ := Gadgets.evalExpr_let_bind_inv k4
    obtain ⟨varr2, _, evarr2, cfb2⟩ := Gadgets.evalExpr_call1_inv evahi
    obtain ⟨u4, u5, u6, u7, _, _, _, e4, e5, e6, e7, rfl⟩ := TypedGadgets.evalExpr_array4_inv evarr2
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e4
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e5
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e6
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e7
    have hhiW : isU32Word (U32.pack a4 a5 a6 a7)
        (.tuple [.field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F)]) :=
      ⟨a4, a5, a6, a7, ha4, ha5, ha6, ha7, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := lib.from_bytes _ _ _ _ _ hhiW cfb2
    obtain ⟨vlo, _, evlo, k6⟩ := Gadgets.evalExpr_let_bind_inv k5
    obtain ⟨rfl, rfl⟩ := evalExpr_u32ToField_var u32 hloW (by simp) evlo
    set lo := U32.pack a0 a1 a2 a3
    set hi := U32.pack a4 a5 a6 a7
    have hloLt : lo < U32.base := U32.pack_lt ha0 ha1 ha2 ha3
    -- `(ksub, ge32) = sub_borrow_56(k, 32)`
    obtain ⟨vksub, vge32, _, evsb, k7⟩ := Gadgets.evalExpr_let_tuple2_inv k6
    obtain ⟨vk1, v32, _, _, evk1, ev32, csb⟩ := Gadgets.evalExpr_call2_inv evsb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evk1
    obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev32
    obtain ⟨rfl, hsbEq⟩ := hsub k 32 _ _ _ (by unfold natLimit; omega) (by unfold natLimit; omega) csb
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hsbEq
    obtain ⟨rfl, rfl⟩ := hsbEq
    obtain ⟨vg', _, evg', hbrGe⟩ := TypedGadgets.evalExpr_match_lit_wild_inv k7
    obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evg'
    by_cases hge32 : 32 ≤ k
    · simp only [hge32, ↓reduceIte] at hbrGe
      rcases hbrGe with ⟨_, kGe⟩ | ⟨hne1, _⟩
      · -- `k ≥ 32`: `p = pow_56(2, k - 32)`, `bh = to_bytes(u32_mul(alo, from_field p))`
        obtain ⟨vp, _, evp, kg1⟩ := Gadgets.evalExpr_let_bind_inv kGe
        obtain ⟨v2, vks, _, _, ev2, evks, cpow⟩ := Gadgets.evalExpr_call2_inv evp
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evks
        obtain ⟨rfl, hpowLt, rfl⟩ := hpow 2 (k - 32) _ _ _ (by unfold natLimit; omega) (by unfold natLimit; omega) cpow
        obtain ⟨vbh, _, evbh, kg2⟩ := Gadgets.evalExpr_let_bind_inv kg1
        obtain ⟨vmul, _, evmul, ctb⟩ := Gadgets.evalExpr_call1_inv evbh
        obtain ⟨valo', vpf, _, _, evalo', evpf, cmul⟩ := Gadgets.evalExpr_call2_inv evmul
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evalo'
        obtain ⟨vp', _, evp', cff⟩ := Gadgets.evalExpr_call1_inv evpf
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evp'
        obtain ⟨pn, hpnLt, hpFeq, hpnW, rfl⟩ := lib.from_field _ _ _ _ cff
        have hpLt32 : 2 ^ (k - 32) < U32.base :=
          lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : k - 32 ≤ 31)) (by decide)
        have hpEq : 2 ^ (k - 32) = pn :=
          fc.natCast_inj56 (lt_trans hpLt32 (by decide)) (lt_trans hpnLt (by decide))
            (by simpa [Nat.cast_pow, Nat.cast_ofNat] using Value.field.inj hpFeq)
        subst hpEq
        obtain ⟨rfl, hmulW⟩ := hu32Mul lo (2 ^ (k - 32)) _ _ _ _ _ hloW hpnW cmul
        obtain ⟨rfl, rfl⟩ := lib.to_bytes _ _ _ _ _ hmulW ctb
        obtain ⟨c4, c5, c6, c7, hc4, hc5, hc6, hc7, hcPack, rfl⟩ := hmulW
        -- `(z0, _) = UInt8::from_fields(0, 0)`
        obtain ⟨vz0, _, _, evz0, kg3⟩ := Gadgets.evalExpr_let_tuple2_wild_inv kg2
        obtain ⟨v0a, v0b, _, _, ev0a, ev0b, cz0⟩ := Gadgets.evalExpr_call2_inv evz0
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev0a
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev0b
        obtain ⟨hzTup, rfl, _⟩ := lib.u8_from_fields _ _ _ _ _ cz0
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hzTup
        obtain ⟨rfl, _⟩ := hzTup
        -- Final array `[z0, z0, z0, z0, bh[0..3]]`
        obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, _, _, _, _, _, _, _,
          er0, er1, er2, er3, er4, er5, er6, er7, rfl⟩ := Gadgets.evalExpr_array8_inv kg3
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) er0
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) er1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) er2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) er3
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er4
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er5
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er6
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er7
        refine ⟨rfl, 0, 0, 0, 0, c4, c5, c6, c7,
          by decide, by decide, by decide, by decide, hc4, hc5, hc6, hc7, ?_, by simp⟩
        rw [← hbmod, u64_pack_split32, ← u64_shl_ge32 hge32, hcPack, u64_pack_split32]
        unfold U32.pack; omega
      · exact False.elim (hne1 rfl)
    · have hlt32 : k < 32 := by omega
      simp only [hge32, ↓reduceIte] at hbrGe
      rcases hbrGe with ⟨h01, _⟩ | ⟨_, kLt⟩
      · exact False.elim (zero_ne_one (Value.field.inj h01))
      · -- `0 < k < 32`
        obtain ⟨vp, _, evp, kl1⟩ := Gadgets.evalExpr_let_bind_inv kLt
        obtain ⟨v2, vk2, _, _, ev2, evk2, cpow1⟩ := Gadgets.evalExpr_call2_inv evp
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evk2
        obtain ⟨rfl, hpLt, rfl⟩ := hpow 2 k _ _ _ (by unfold natLimit; omega) (by unfold natLimit; omega) cpow1
        obtain ⟨vpc, _, evpc, kl2⟩ := Gadgets.evalExpr_let_bind_inv kl1
        obtain ⟨v2', vsub, _, _, ev2', evsub, cpow2⟩ := Gadgets.evalExpr_call2_inv evpc
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev2'
        obtain ⟨v32', vk3, _, ev32', evk3, hsubBin⟩ := Gadgets.evalExpr_binary_inv evsub
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev32'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evk3
        simp only [evalBinOp, Except.ok.injEq] at hsubBin; subst hsubBin
        have hcastSub : ((32 : Nat) : F) - (k : F) = ((32 - k : Nat) : F) :=
          (Nat.cast_sub (Nat.le_of_lt hlt32)).symm
        obtain ⟨rfl, hpcLt, rfl⟩ := hpow 2 (32 - k) _ _ _ (by unfold natLimit; omega)
          (by unfold natLimit; omega) (by rw [hcastSub] at cpow2; exact cpow2)
        -- `(carry, _) = divmod_56(lo, pcomp)`
        obtain ⟨vcar, _, _, evdmCar, kl3⟩ := Gadgets.evalExpr_let_tuple2_wild_inv kl2
        obtain ⟨vlo', vpc', _, _, evlo', evpc', cdmCar⟩ := Gadgets.evalExpr_call2_inv evdmCar
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evlo'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evpc'
        obtain ⟨rfl, _, hdmCarEq⟩ := hdivmod lo (2 ^ (32 - k)) _ _ _ (lt_trans hloLt (by decide)) hpcLt
          (by simpa [Nat.cast_pow, Nat.cast_ofNat] using cdmCar)
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdmCarEq
        obtain ⟨rfl, _⟩ := hdmCarEq
        -- `pu = UInt32::from_field p`
        obtain ⟨vpu, _, evpu, kl4⟩ := Gadgets.evalExpr_let_bind_inv kl3
        obtain ⟨vp', _, evp', cffP⟩ := Gadgets.evalExpr_call1_inv evpu
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evp'
        obtain ⟨pn, hpnLt, hpFeq, hpuW, rfl⟩ := lib.from_field _ _ _ _ cffP
        have hpLt32 : 2 ^ k < U32.base :=
          lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : k ≤ 31)) (by decide)
        have hpEq : 2 ^ k = pn :=
          fc.natCast_inj56 (lt_trans hpLt32 (by decide)) (lt_trans hpnLt (by decide))
            (by simpa [Nat.cast_pow, Nat.cast_ofNat] using Value.field.inj hpFeq)
        subst hpEq
        -- `reslo = u32_mul(alo, pu)`
        obtain ⟨vreslo, _, evreslo, kl5⟩ := Gadgets.evalExpr_let_bind_inv kl4
        obtain ⟨valo', vpu1, _, _, evalo', evpu1, cmulLo⟩ := Gadgets.evalExpr_call2_inv evreslo
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evalo'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evpu1
        obtain ⟨rfl, hresLoW⟩ := hu32Mul lo (2 ^ k) _ _ _ _ _ hloW hpuW cmulLo
        -- `reshi = UInt32::add(u32_mul(ahi, pu), UInt32::from_field carry)`
        obtain ⟨vreshi, _, evreshi, kl6⟩ := Gadgets.evalExpr_let_bind_inv kl5
        obtain ⟨vmhi, vcarw, _, _, evmhi, evcarw, caddHi⟩ := Gadgets.evalExpr_call2_inv evreshi
        obtain ⟨vahi', vpu2, _, _, evahi', evpu2, cmulHi⟩ := Gadgets.evalExpr_call2_inv evmhi
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evahi'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evpu2
        obtain ⟨rfl, hmhiW⟩ := hu32Mul hi (2 ^ k) _ _ _ _ _ hhiW hpuW cmulHi
        obtain ⟨vcar', _, evcar', cffCar⟩ := Gadgets.evalExpr_call1_inv evcarw
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evcar'
        obtain ⟨cn, hcnLt, hcFeq, hcarW, rfl⟩ := lib.from_field _ _ _ _ cffCar
        have hcarLt : lo / 2 ^ (32 - k) < U32.base := lt_of_le_of_lt (Nat.div_le_self _ _) hloLt
        have hcarEq : lo / 2 ^ (32 - k) = cn :=
          fc.natCast_inj56 (lt_trans hcarLt (by decide)) (lt_trans hcnLt (by decide)) (Value.field.inj hcFeq)
        subst hcarEq
        obtain ⟨hresHiW, rfl⟩ := lib.add _ _ _ _ _ _ _ hmhiW hcarW caddHi
        -- `bl = to_bytes reslo`, `bh = to_bytes reshi`
        obtain ⟨vbl, _, evbl, kl7⟩ := Gadgets.evalExpr_let_bind_inv kl6
        obtain ⟨vrl', _, evrl', ctbL⟩ := Gadgets.evalExpr_call1_inv evbl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evrl'
        obtain ⟨rfl, rfl⟩ := lib.to_bytes _ _ _ _ _ hresLoW ctbL
        obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hcLoPack, rfl⟩ := hresLoW
        obtain ⟨vbh, _, evbh, kl8⟩ := Gadgets.evalExpr_let_bind_inv kl7
        obtain ⟨vrh', _, evrh', ctbH⟩ := Gadgets.evalExpr_call1_inv evbh
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evrh'
        obtain ⟨rfl, rfl⟩ := lib.to_bytes _ _ _ _ _ hresHiW ctbH
        obtain ⟨c4, c5, c6, c7, hc4, hc5, hc6, hc7, hcHiPack, rfl⟩ := hresHiW
        -- Final array `[bl[0..3], bh[0..3]]`
        obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, _, _, _, _, _, _, _,
          er0, er1, er2, er3, er4, er5, er6, er7, rfl⟩ := Gadgets.evalExpr_array8_inv kl8
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er0
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er1
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er2
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er3
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er4
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er5
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er6
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er7
        refine ⟨rfl, c0, c1, c2, c3, c4, c5, c6, c7, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, ?_, rfl⟩
        rw [← hbmod, u64_pack_split32, ← u64_shl_lt32 hkPos hlt32, hcLoPack, hcHiPack, u64_pack_split32]

/-- Operational soundness of `Prog::u64_shl` directly from `WorldHasFn` bindings. -/
theorem eval_u64_shl {world : World F} {usePair : Bool}
    (fc : TypedGadgets.FieldCompatible64 F) (hbc : TypedGadgets.ByteCheckSpec world usePair)
    (lib : U32LibraryContracts world)
    (hsplit : WorldHasFn world (Lower.qualified "split_32_24") ["x"]
      (qualifyExprF F (split32_24Fn usePair).body))
    (hu24 : WorldHasFn world (Lower.qualified "check_u24") ["x"]
      (qualifyExprF F (checkU24Fn usePair).body))
    (hu56 : WorldHasFn world (Lower.qualified "check_u56") ["x"]
      (qualifyExprF F (checkU56Fn usePair).body))
    (hsub : WorldHasFn world (Lower.qualified "sub_borrow_56") ["x", "y"]
      (qualifyExprF F (subBorrow56Fn usePair).body))
    (hmul : WorldHasFn world (Lower.qualified "mul_56") ["x", "y"]
      (qualifyExprF F mul56Fn.body))
    (hdivmod : WorldHasFn world (Lower.qualified "divmod_56") ["x", "y"]
      (qualifyExprF F divmod56Fn.body))
    (hloop : WorldHasFn world (Lower.qualified "pow_56_loop") ["base", "exp", "acc"]
      (qualifyExprF F pow56LoopFn.body))
    (hpow : WorldHasFn world (Lower.qualified "pow_56") ["base", "exp"]
      (qualifyExprF F pow56Fn.body))
    (hu32Mul : WorldHasFn world (Lower.qualified "u32_mul") ["a", "b"]
      (qualifyExprF F u32MulFn.body))
    (hfn : WorldHasFn world (Lower.qualified "u64_shl") ["a", "b"]
      (qualifyExprF F u64ShlFn.body))
    {a b : Nat} {wa wb r : SourceValue F} {h h' : Heap F}
    (hwa : isU64Val a wa) (hwb : isU64Val b wb)
    (ev : EvalFn world (Lower.qualified "u64_shl") [wa, wb] h r h') :
    h' = h ∧ isU64Val ((a <<< (b % 64)) % U64.base) r :=
  eval_u64_shl_of_contracts fc lib hfn
    (fun _ _ _ _ _ hx hy e => TypedGadgets.eval_divmod_56 fc hbc hsplit hu24 hu56 hsub hmul hdivmod hx hy e)
    (fun _ _ _ _ _ hx hy e => TypedGadgets.eval_sub_borrow_56 fc hbc hsub hx hy e)
    (fun _ _ _ _ _ hx hy e => TypedGadgets.eval_pow_56 fc hbc hsplit hu24 hu56 hsub hmul hdivmod hloop hpow hx hy e)
    (fun _ _ _ _ _ _ _ hx hy e => TypedBackward.eval_u32_mul fc (u32Contracts_of_lib lib) hu32Mul hx hy e)
    hwa hwb ev

/-- Soundness of `u32LitExpr n`: produces the `UInt32::U32` word for `n % 2^32`. -/
theorem eval_u32LitExpr {world : World F} (fc : TypedGadgets.FieldCompatible64 F)
    (lib : U32LibraryContracts world) {d : Nat} {locals : Environment F Nat}
    {n : Nat} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (qualifyExprF F (u32LitExpr n)) h r h') :
    isU32Word (n % U32.base) r ∧ h' = h := by
  have evE := ev.toEvalExpr
  simp only [u32LitExpr, callE, Lower.litE, qualifyExprF, qualifyExpr,
    show qualifyName "UInt32::from_fields" = "UInt32::from_fields" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, List.map] at evE
  obtain ⟨varr, _, evarr, cff⟩ := Gadgets.evalExpr_call1_inv evE
  obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := TypedGadgets.evalExpr_array4_inv evarr
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e0
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e1
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e2
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e3
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, eq0, eq1, eq2, eq3, hres, rfl⟩ :=
    lib.from_fields _ _ _ _ _ _ _ cff
  have mLt : ∀ x, x < 256 → x < natLimit := fun x hx => by unfold natLimit; omega
  have h0 : (n % 2 ^ 32) % 256 = b0 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb0) (Value.field.inj eq0)
  have h1 : ((n % 2 ^ 32) / 256) % 256 = b1 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb1) (Value.field.inj eq1)
  have h2 : ((n % 2 ^ 32) / 65536) % 256 = b2 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb2) (Value.field.inj eq2)
  have h3 : ((n % 2 ^ 32) / 16777216) % 256 = b3 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb3) (Value.field.inj eq3)
  subst h0 h1 h2 h3
  have hpack : U32.pack ((n % 2 ^ 32) % 256) (((n % 2 ^ 32) / 256) % 256)
      (((n % 2 ^ 32) / 65536) % 256) (((n % 2 ^ 32) / 16777216) % 256) = n % U32.base := by
    have hlt := Nat.mod_lt n (by decide : 0 < 2 ^ 32)
    unfold U32.pack U32.base; omega
  rw [hpack] at hres
  exact ⟨hres, rfl⟩

/-- Soundness of `u64LitExpr n`: produces the `UInt64::U64` word for `n % 2^64`. -/
theorem eval_u64LitExpr {world : World F} (fc : TypedGadgets.FieldCompatible64 F)
    (u64Extra : Gadgets.U64ExtraContracts world) {d : Nat} {locals : Environment F Nat}
    {n : Nat} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (qualifyExprF F (u64LitExpr n)) h r h') :
    isU64Val (n % U64.base) r ∧ h' = h := by
  have evE := ev.toEvalExpr
  simp only [u64LitExpr, callE, Lower.litE, qualifyExprF, qualifyExpr,
    show qualifyName "UInt64::from_fields" = "UInt64::from_fields" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, List.map] at evE
  obtain ⟨varr, _, evarr, cff⟩ := Gadgets.evalExpr_call1_inv evE
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, _, _, _, _, _, _,
    e0, e1, e2, e3, e4, e5, e6, e7, rfl⟩ := Gadgets.evalExpr_array8_inv evarr
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e0
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e1
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e2
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e3
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e4
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e5
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e6
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e7
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
    eq0, eq1, eq2, eq3, eq4, eq5, eq6, eq7, _, hres, rfl⟩ :=
    u64Extra.from_fields _ _ _ _ _ _ _ _ _ _ _ cff
  have mLt : ∀ x, x < 256 → x < natLimit := fun x hx => by unfold natLimit; omega
  have h0 : (n % 2 ^ 64) % 256 = b0 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb0) (Value.field.inj eq0)
  have h1 : ((n % 2 ^ 64) / 256) % 256 = b1 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb1) (Value.field.inj eq1)
  have h2 : ((n % 2 ^ 64) / 65536) % 256 = b2 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb2) (Value.field.inj eq2)
  have h3 : ((n % 2 ^ 64) / 16777216) % 256 = b3 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb3) (Value.field.inj eq3)
  have h4 : ((n % 2 ^ 64) / 4294967296) % 256 = b4 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb4) (Value.field.inj eq4)
  have h5 : ((n % 2 ^ 64) / 1099511627776) % 256 = b5 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb5) (Value.field.inj eq5)
  have h6 : ((n % 2 ^ 64) / 281474976710656) % 256 = b6 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb6) (Value.field.inj eq6)
  have h7 : ((n % 2 ^ 64) / 72057594037927936) % 256 = b7 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb7) (Value.field.inj eq7)
  subst h0 h1 h2 h3 h4 h5 h6 h7
  have hpack : U64.pack ((n % 2 ^ 64) % 256) (((n % 2 ^ 64) / 256) % 256)
      (((n % 2 ^ 64) / 65536) % 256) (((n % 2 ^ 64) / 16777216) % 256)
      (((n % 2 ^ 64) / 4294967296) % 256) (((n % 2 ^ 64) / 1099511627776) % 256)
      (((n % 2 ^ 64) / 281474976710656) % 256) (((n % 2 ^ 64) / 72057594037927936) % 256) =
      n % U64.base := by
    have hlt := Nat.mod_lt n (by decide : 0 < 2 ^ 64)
    unfold U64.pack U64.base; omega
  rw [hpack] at hres
  exact ⟨hres, rfl⟩

end WordGadgets

/-! ## Word-Capable Coercions & Operand Lowering (`coerceE`, `tArgE`) -/

section WordCoerceAndArgs

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
/-- Monadic step inversion for `tLift (throw msg)`: impossible to succeed. -/
private theorem tLift_throw_false {α : Type} {fL : Except String α → TLowerM α}
    {msg : String} {st st' : TState} {a : α}
    (h : fL (throw msg) st = .ok (a, st'))
    (hf : ∀ r s, fL r s = match r with | .ok x => .ok (x, s) | .error e => .error e := by intros; rfl) : False := by
  rw [hf] at h
  simp [throw, throwThe, MonadExceptOf.throw] at h

omit [Field F] [DecidableEq F] in
/-- Monadic step inversion for `tMark u`: records the demand update and keeps `nextLocal`. -/
private theorem tMark_ok_inv {fM : (Demand → Demand) → TLowerM Unit}
    {u : Demand → Demand} {st st' : TState} {x : Unit}
    (h : fM u st = .ok (x, st'))
    (hf : ∀ g s, fM g s = .ok ((), { s with demand := g s.demand }) := by intros; rfl) :
    st' = { st with demand := u st.demand } := by
  rw [hf] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

omit [Field F] [DecidableEq F] in
/-- Monadic step inversion for `tMark u` bundled with `DemandLe`. -/
private theorem tMark_demandLe {fM : (Demand → Demand) → TLowerM Unit}
    {u : Demand → Demand} {st st' : TState} {x : Unit}
    (h : fM u st = .ok (x, st'))
    (hf : ∀ g s, fM g s = .ok ((), { s with demand := g s.demand }) := by intros; rfl)
    (hu : TypedBackward.DemandLe st.demand (u st.demand) := by
      constructor <;> intro hd <;> first | exact hd | rfl) :
    st' = { st with demand := u st.demand } ∧ TypedBackward.DemandLe st.demand st'.demand := by
  have hs := tMark_ok_inv h hf
  exact ⟨hs, hs ▸ hu⟩

omit [Field F] [DecidableEq F] in
/-- Monadic step inversion for `tFreshLocal`. -/
private theorem tFreshLocal_ok_inv {fF : TLowerM String} {st st' : TState} {nm : String}
    (h : fF st = .ok (nm, st'))
    (hf : ∀ s, fF s = .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 }) := by intros; rfl) :
    nm = Lower.localName st.nextLocal ∧ st' = { st with nextLocal := st.nextLocal + 1 } := by
  rw [hf] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- `ValOk` bound for any shape mapped to `.w32` by `repOf`. -/
private theorem valOk_w32_bound {P : Program} {cert : ShapeCert} {feat : Features}
    {s : IxCC.Shape.Shape} {v : IxCC.Fir.Val}
    (hrep : repOf P cert feat s = .w32)
    (hv : IxCC.Fir.Shape.ValOk cert TypedBackward.dummyEnc s v) :
    ∃ n, n < U32.base ∧ v = .lit (.nat n) := by
  cases s with
  | word w =>
    cases w <;> simp [repOf] at hrep
    cases hv with
    | word hlt => exact ⟨_, by simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using hlt, rfl⟩
  | natLt b =>
    simp only [repOf] at hrep
    by_cases h1 : feat.usesW32 = true ∧ b = 2 ^ 32
    · obtain ⟨_, hb⟩ := h1; subst hb
      cases hv with
      | natLt hlt => exact ⟨_, hlt, rfl⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, h1, ↓reduceIte] at hrep
      by_cases h2 : feat.usesW64 = true ∧ b = 2 ^ 64
      · simp [h2] at hrep
      · simp only [h2, ↓reduceIte] at hrep
        by_cases h3 : b ≤ natLimit <;> simp [h3] at hrep
  | «enum» _ | data _ =>
    simp only [repOf] at hrep; split at hrep <;> cases hrep
  | _ => simp [repOf] at hrep

/-- `ValOk` bound for any shape mapped to `.w64` by `repOf`. -/
private theorem valOk_w64_bound {P : Program} {cert : ShapeCert} {feat : Features}
    {s : IxCC.Shape.Shape} {v : IxCC.Fir.Val}
    (hrep : repOf P cert feat s = .w64)
    (hv : IxCC.Fir.Shape.ValOk cert TypedBackward.dummyEnc s v) :
    ∃ n, n < U64.base ∧ v = .lit (.nat n) := by
  cases s with
  | word w =>
    cases w <;> simp [repOf] at hrep
    cases hv with
    | word hlt => exact ⟨_, by simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using hlt, rfl⟩
  | natLt b =>
    simp only [repOf] at hrep
    by_cases h1 : feat.usesW32 = true ∧ b = 2 ^ 32
    · simp [h1] at hrep
    · simp only [Bool.and_eq_true, beq_iff_eq, h1, ↓reduceIte] at hrep
      by_cases h2 : feat.usesW64 = true ∧ b = 2 ^ 64
      · obtain ⟨_, hb⟩ := h2; subst hb
        cases hv with
        | natLt hlt => exact ⟨_, hlt, rfl⟩
      · simp only [h2, ↓reduceIte] at hrep
        by_cases h3 : b ≤ natLimit <;> simp [h3] at hrep
  | «enum» _ | data _ =>
    simp only [repOf] at hrep; split at hrep <;> cases hrep
  | _ => simp [repOf] at hrep

/-- Lightweight target-range condition for numeric/word/obj coercions (does NOT require a
`Shape` witness for word targets, and is unconditionally `True` on `.nat natLimit`!). -/
def CoerceTargetOkWord (toR : Rep) (v : IxCC.Fir.Val) : Prop :=
  match toR, v with
  | .nat b, .lit (.nat n) => n < natLimit → b < natLimit → n < b
  | .w8, .lit (.nat n) => n < 256
  | .w16, .lit (.nat n) => n < 65536
  | .w32, .lit (.nat n) => n < U32.base
  | _, _ => True

/-- Every `TypedBackward.CoerceTargetOk` implies `CoerceTargetOkWord` unconditionally! -/
theorem coerceTargetOk_toWord {P : Program} {cert : ShapeCert} {feat : Features}
    {toR : Rep} {v : IxCC.Fir.Val}
    (h : TypedBackward.CoerceTargetOk P cert feat toR v) :
    CoerceTargetOkWord toR v := by
  cases toR with
  | nat b =>
    cases v with
    | lit l =>
      cases l with
      | nat n =>
        intro hnLim _
        exact lt_of_lt_of_le (h.nat_bound hnLim) (Nat.min_le_left _ _)
      | str _ => trivial
    | erased | ctor _ _ => trivial
  | w8 =>
    cases v with
    | lit l =>
      cases l with
      | nat n => exact h.w8_bound
      | str _ => trivial
    | erased | ctor _ _ => trivial
  | w16 =>
    cases v with
    | lit l =>
      cases l with
      | nat n => exact h.w16_bound
      | str _ => trivial
    | erased | ctor _ _ => trivial
  | w32 =>
    cases v with
    | lit l =>
      cases l with
      | nat n =>
        rcases h with h1 | h2 | ⟨s, hrep, hv⟩
        · cases h1
        · cases h2
        · obtain ⟨m, hm, heq⟩ := valOk_w32_bound hrep hv
          cases heq; exact hm
      | str _ => trivial
    | erased | ctor _ _ => trivial
  | w64 => trivial
  | irr | «enum» _ | data _ | obj => trivial

/-- Truncating coercion `coerceE cx .w64 .w32 e`: extracts the low 4 bytes, producing
`isU32Word (n % U32.base) r` for ANY 64-bit input `n < 2^64` (used by `.w32 .ofNat` and
`.w64 (.convert .w32)` as well as general `.w64 → .w32` coercion). -/
theorem eval_coerceE_w64_to_w32_mod {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (ww : WordWorld P cert sched lp world)
    {e : Lower.Expr} {st st' : TState} {res : Lower.Expr}
    {dDepth : Nat} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    {Q : Nat → Prop}
    (hco : coerceE { P, cert, feat := scanFeatures P, sched } .w64 .w32 e st = .ok (res, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (he : ∀ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
      ∃ n, Q n ∧ isU64Val n w0 ∧ Heap.Extends h hm) :
    ∃ n, Q n ∧ isU32Word (n % U32.base) r ∧ Heap.Extends h h' := by
  unfold coerceE at hco
  simp only [show (Rep.w64 == Rep.w32) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hco
  obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
  have hs1 := tMark_ok_inv hm1; subst hs1
  obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hco
  obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
  obtain ⟨rfl, rfl⟩ := hco
  have hu64Tier : lp.tier = .u64 :=
    TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered (hdem.needU64Bitwise rfl)
  have lib := ww.u32Lib (Or.inr hu64Tier)
  simp only [Lower.letE, callE, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
    show qualifyName "UInt32::from_bytes" = "UInt32::from_bytes" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
  cases ev with
  | letValue evE0 hmp evB0 =>
    simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hmp
    obtain ⟨rfl⟩ := hmp
    obtain ⟨n, hQn, hw0, ext1⟩ := he _ _ evE0
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := hw0
    have evBE := evB0.toEvalExpr
    obtain ⟨varr, _, evarr, cfb⟩ := Gadgets.evalExpr_call1_inv evBE
    obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := TypedGadgets.evalExpr_array4_inv evarr
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e0
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e1
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e2
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e3
    have hloW : isU32Word (U32.pack b0 b1 b2 b3)
        (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
      ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := lib.from_bytes _ _ _ _ _ hloW cfb
    have hmod : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % U32.base = U32.pack b0 b1 b2 b3 := by
      rw [u64_pack_split32, Nat.mul_comm U32.base, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (U32.pack_lt hb0 hb1 hb2 hb3)]
    exact ⟨_, hQn, hmod ▸ hloW, ext1⟩

/-- Helper: `isNumericRep r` holds for `.nat _`, `.w8`, `.w16`, `.w32`, `.w64`. -/
def isNumericRep : Rep → Bool
  | .nat _ | .w8 | .w16 | .w32 | .w64 => true
  | _ => false

/-- Word-capable backward soundness of `TypedLower.coerceE` whenever either `fromR` or `toR` is
numeric (`.nat _`, `.w8`, `.w16`, `.w32`, `.w64`) — covers ALL word/nat/obj coercions including
`.w32` and `.w64` with ZERO `isNatCoreRep`/`datasNatCoreReps` restriction! -/
theorem eval_coerceE_word {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F)
    (ww : WordWorld P cert sched lp world)
    {fromR toR : Rep} {e : Lower.Expr} {st st' : TState} {res : Lower.Expr}
    {dDepth : Nat} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    {Q : IxCC.Fir.Val → Prop}
    (hnum : isNumericRep fromR = true ∨ isNumericRep toR = true)
    (hu32Tier : (fromR = .w32 ∨ toR = .w32) → lp.tier = .u32 ∨ lp.tier = .u64)
    (hco : coerceE { P, cert, feat := scanFeatures P, sched } fromR toR e st = .ok (res, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (he : ∀ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
      ∃ v, Q v ∧ TVR P cert (scanFeatures P) hm fromR v w0 ∧ Heap.Extends h hm)
    (hTarget : ∀ v, Q v → CoerceTargetOkWord toR v) :
    ∃ v, Q v ∧ TVR P cert (scanFeatures P) h' toR v r ∧ Heap.Extends h h' := by
  by_cases hEq : (fromR == toR) = true
  · have hEq' : fromR = toR := beq_iff_eq.mp hEq
    subst hEq'
    rw [coerceE_same hco] at ev
    exact he r h' ev
  · unfold coerceE at hco
    simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hco
    -- Helper to discharge `u32ToFieldE e` -> `.field (n : F)` with `n < U32.base`
    have u32ToField_step : ∀ {r0 h0'},
        EvalExprN world dDepth [] locals (qualifyExprF F (u32ToFieldE' e)) h r0 h0' →
        fromR = .w32 →
        ∃ n, Q (.lit (.nat n)) ∧ n < U32.base ∧ r0 = .field (n : F) ∧ Heap.Extends h h0' := by
      intro r0 h0' evU hf
      subst hf
      have lib := ww.u32Lib (hu32Tier (Or.inl rfl))
      simp only [u32ToFieldE', callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
        show qualifyName "UInt32::compact" = "UInt32::compact" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evU
      obtain ⟨_, vc, h1, _, evC, calCf⟩ := TypedBackward.evalExprN_call1_inv evU
      obtain ⟨_, vw, h0, _, evW, calC⟩ := TypedBackward.evalExprN_call1_inv evC
      obtain ⟨v, hvQ, htvr, ext⟩ := he vw h0 evW
      obtain ⟨n, hnw, rfl⟩ := TVR_w32_inv htvr
      obtain ⟨rfl, rfl⟩ := lib.compact n vw h0 vc h1 hnw calC.toEvalFn
      obtain ⟨rfl, rfl⟩ := lib.compact_field _ h1 r0 h0' calCf.toEvalFn
      exact ⟨n, hvQ, isU32Word_lt hnw, rfl, ext⟩
    -- Helper to discharge `u32_of_field e` when `fromR` is a field-nat rep
    have u32OfField_step : ∀ (evU : EvalExprN world dDepth [] locals (qualifyExprF F (callE "u32_of_field" [e])) h r h'),
        (∀ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
          ∃ n, Q (.lit (.nat n)) ∧ n < natLimit ∧ w0 = .field (n : F) ∧ Heap.Extends h hm) →
        toR = .w32 →
        lp.demand.needU32OfField = true →
        ∃ v, Q v ∧ TVR P cert (scanFeatures P) h' .w32 v r ∧ Heap.Extends h h' := by
      intro evU hfield ht hneed
      subst ht
      have lib := ww.u32Lib (hu32Tier (Or.inr rfl))
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "u32_of_field" = Lower.qualified "u32_of_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evU
      obtain ⟨_, w0, hm, _, ev0, calOf⟩ := TypedBackward.evalExprN_call1_inv evU
      obtain ⟨n, hQn, hnLt, rfl, ext⟩ := hfield w0 hm ev0
      obtain ⟨rfl, hres⟩ := TypedGadgets.eval_u32_of_field fc (u32Contracts_of_lib lib)
        (hasU32OfField ww.lw hneed) hnLt calOf.toEvalFn
      have hn32 : n < U32.base := hTarget _ hQn
      rw [Nat.mod_eq_of_lt hn32] at hres
      exact ⟨.lit (.nat n), hQn, .w32 hres, ext⟩
    -- Helper to discharge `UInt64::from_field e'`
    have u64FromField_step : ∀ {e' : Lower.Expr},
        EvalExprN world dDepth [] locals (qualifyExprF F (callE "UInt64::from_field" [e'])) h r h' →
        (∀ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F e') h w0 hm →
          ∃ n, Q (.lit (.nat n)) ∧ n < natLimit ∧ w0 = .field (n : F) ∧ Heap.Extends h hm) →
        lp.demand.needU64Bitwise = true →
        ∃ v, Q v ∧ TVR P cert (scanFeatures P) h' .w64 v r ∧ Heap.Extends h h' := by
      intro e' evU hfield hneed
      have hu64 := TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered hneed
      have u64 := ww.lw.u64 hu64
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evU
      obtain ⟨_, w0, hm, _, ev0, calFf⟩ := TypedBackward.evalExprN_call1_inv evU
      obtain ⟨n, hQn, hnLt, rfl, ext⟩ := hfield w0 hm ev0
      obtain ⟨m, hmLt, hfeq, hu, rfl⟩ := u64.from_field _ _ _ _ calFf.toEvalFn
      have hnm : n = m := fc.natCast_inj56 hnLt hmLt (Value.field.inj hfeq)
      subst hnm
      exact ⟨.lit (.nat n), hQn, .w64 hu, ext⟩
    -- Helper to discharge `UInt64::to_field e`
    have u64ToField_step : ∀ (evU : EvalExprN world dDepth [] locals (qualifyExprF F (callE "UInt64::to_field" [e])) h r h'),
        fromR = .w64 → lp.demand.needU64Bitwise = true →
        ∃ n, Q (.lit (.nat n)) ∧ n < natLimit ∧ r = .field (n : F) ∧ Heap.Extends h h' := by
      intro evU hf hneed
      subst hf
      have hu64 := TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered hneed
      have u64 := ww.lw.u64 hu64
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::to_field" = "UInt64::to_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evU
      obtain ⟨_, w0, hm, _, ev0, calTf⟩ := TypedBackward.evalExprN_call1_inv evU
      obtain ⟨v, hvQ, htvr, ext⟩ := he w0 hm ev0
      obtain ⟨n, hnw, rfl⟩ := TVR_w64_inv htvr
      obtain ⟨hnLt, rfl, rfl⟩ := u64.to_field n w0 hm r h' hnw calTf.toEvalFn
      exact ⟨n, hvQ, hnLt, rfl, ext⟩
    -- Helper to extract field-nat from `.nat a`, `.w8`, `.w16`
    have fieldNat_of_he : ∀ (hr : fromR.isFieldNat = true) w0 hm,
        EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
        ∃ n, Q (.lit (.nat n)) ∧ n < natLimit ∧ w0 = .field (n : F) ∧ Heap.Extends h hm := by
      intro hr w0 hm ev0
      obtain ⟨v, hvQ, htvr, ext⟩ := he w0 hm ev0
      cases htvr with
      | nat hlt => exact ⟨_, hvQ, lt_of_lt_of_le hlt (Nat.min_le_right _ _), rfl, ext⟩
      | w8 hlt => exact ⟨_, hvQ, by unfold natLimit; omega, rfl, ext⟩
      | w16 hlt => exact ⟨_, hvQ, by unfold natLimit; omega, rfl, ext⟩
      | _ => cases hr
    have mkNatTarget : ∀ {b n : Nat}, toR = .nat b → Q (.lit (.nat n)) →
        n < natLimit → n < min b natLimit := by
      intro b n ht hQn hnLim
      subst ht
      by_cases hlt : b < natLimit
      · exact lt_min (hTarget _ hQn hnLim hlt) hnLim
      · rw [Nat.min_eq_right (Nat.le_of_not_lt hlt)]; exact hnLim
    -- Case split on `(fromR, toR)`
    cases fromR <;> cases toR <;> try (simp at hEq) <;> dsimp only at hco
    · -- irr, nat
      exact False.elim (tLift_throw_false hco)
    · -- irr, w8
      exact False.elim (tLift_throw_false hco)
    · -- irr, w16
      exact False.elim (tLift_throw_false hco)
    · -- irr, w32
      exact False.elim (tLift_throw_false hco)
    · -- irr, w64
      exact False.elim (tLift_throw_false hco)
    · -- irr, enum
      simp [isNumericRep] at hnum
    · -- irr, data
      simp [isNumericRep] at hnum
    · -- irr, obj
      simp [isNumericRep] at hnum
    · -- nat a, irr
      exact False.elim (tLift_throw_false hco)
    · -- nat a, nat b
      split at hco <;>
        (simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
         obtain ⟨rfl, rfl⟩ := hco
         obtain ⟨v, hvQ, htvr, ext⟩ := he r h' ev
         cases htvr with | nat hlt =>
           exact ⟨_, hvQ, .nat (mkNatTarget rfl hvQ (lt_of_lt_of_le hlt (Nat.min_le_right _ _))), ext⟩)
    · -- nat a, w8
      rename_i a
      split at hco
      · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
        obtain ⟨rfl, rfl⟩ := hco
        obtain ⟨v, hvQ, htvr, ext⟩ := he r h' ev
        cases htvr with | nat hlt => exact ⟨_, hvQ, .w8 (by omega), ext⟩
      · obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
        have hs1 := tMark_ok_inv hm1; subst hs1
        obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hco
        obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
        obtain ⟨rfl, rfl⟩ := hco
        have hneed56 := hdem.needCheckU56 rfl
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered (by simp [hneed56])
        simp only [Lower.letE, Lower.seqE, callE, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
          show qualifyName "check_u8" = Lower.qualified "check_u8" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
        cases ev with
        | letValue evE0 hmp evB0 =>
          simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hmp; subst hmp
          obtain ⟨v, hvQ, htvr, ext1⟩ := he _ _ evE0
          cases htvr with
          | nat hlt =>
            cases evB0 with
            | letValue evChk hmpW evRet =>
              obtain ⟨_, vx, hm2, _, evX, calChk⟩ := TypedBackward.evalExprN_call1_inv evChk
              obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX
              simp at hlx; subst hlx
              obtain ⟨_, rfl, m, hm256, hfeq⟩ := TypedGadgets.eval_check_u8 (ww.lw.byteCheck hneNone)
                (ww.lw.hasCheckU8 (Or.inl hneed56)) calChk.toEvalFn
              have hnEq : _ = m := fc.natCast_inj56 (lt_of_lt_of_le hlt (Nat.min_le_right _ _))
                (by unfold natLimit; omega) (Value.field.inj hfeq)
              subst hnEq
              simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hmpW; subst hmpW
              obtain ⟨hlr, rfl⟩ := evalExprN_var_inv evRet
              simp at hlr; subst hlr
              exact ⟨_, hvQ, .w8 hm256, ext1⟩
    · -- nat a, w16
      rename_i a
      split at hco
      · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
        obtain ⟨rfl, rfl⟩ := hco
        obtain ⟨v, hvQ, htvr, ext⟩ := he r h' ev
        cases htvr with | nat hlt => exact ⟨_, hvQ, .w16 (by omega), ext⟩
      · obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
        have hs1 := tMark_ok_inv hm1; subst hs1
        obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hco
        obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
        obtain ⟨rfl, rfl⟩ := hco
        have hneed16 := hdem.needCheckU16 rfl
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered (by simp [hneed16])
        simp only [Lower.letE, Lower.seqE, callE, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
          show qualifyName "check_u16" = Lower.qualified "check_u16" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
        cases ev with
        | letValue evE0 hmp evB0 =>
          simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hmp; subst hmp
          obtain ⟨v, hvQ, htvr, ext1⟩ := he _ _ evE0
          cases htvr with
          | nat hlt =>
            cases evB0 with
            | letValue evChk hmpW evRet =>
              obtain ⟨_, vx, hm2, _, evX, calChk⟩ := TypedBackward.evalExprN_call1_inv evChk
              obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX
              simp at hlx; subst hlx
              obtain ⟨_, rfl, m, hm65, hfeq⟩ := TypedGadgets.eval_check_u16 (ww.lw.byteCheck hneNone)
                (ww.lw.hasCheckU16 hneed16) calChk.toEvalFn
              have hnEq : _ = m := fc.natCast_inj56 (lt_of_lt_of_le hlt (Nat.min_le_right _ _))
                (by unfold natLimit; omega) (Value.field.inj hfeq)
              subst hnEq
              simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hmpW; subst hmpW
              obtain ⟨hlr, rfl⟩ := evalExprN_var_inv evRet
              simp at hlr; subst hlr
              exact ⟨_, hvQ, .w16 hm65, ext1⟩
    · -- nat a, w32
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      exact u32OfField_step ev (fieldNat_of_he rfl) rfl (hdem.needU32OfField rfl)
    · -- nat a, w64
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      exact u64FromField_step ev (fieldNat_of_he rfl) (hdem.needU64Bitwise rfl)
    · -- nat a, enum
      exact False.elim (tLift_throw_false hco)
    · -- nat a, data
      exact False.elim (tLift_throw_false hco)
    · -- nat a, obj
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      simp only [Lower.natE, Lower.mk, qualifyExprF, qualifyExpr, Lower.qualifyName_obj,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      cases ev with
      | construct hargs =>
        cases hargs with | cons ev0 htl =>
        cases htl
        obtain ⟨n, hQn, hnLt, rfl, ext⟩ := fieldNat_of_he rfl _ _ ev0
        exact ⟨.lit (.nat n), hQn, .obj (.nat hnLt), ext⟩
    · -- w8, irr
      exact False.elim (tLift_throw_false hco)
    · -- w8, nat b
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      obtain ⟨v, hvQ, htvr, ext⟩ := he r h' ev
      cases htvr with | w8 hlt =>
        exact ⟨_, hvQ, .nat (mkNatTarget rfl hvQ (by unfold natLimit; omega)), ext⟩
    · -- w8, w16
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      obtain ⟨v, hvQ, htvr, ext⟩ := he r h' ev
      cases htvr with | w8 hlt => exact ⟨_, hvQ, .w16 (by omega), ext⟩
    · -- w8, w32
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      exact u32OfField_step ev (fieldNat_of_he rfl) rfl (hdem.needU32OfField rfl)
    · -- w8, w64
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      exact u64FromField_step ev (fieldNat_of_he rfl) (hdem.needU64Bitwise rfl)
    · -- w8, enum
      exact False.elim (tLift_throw_false hco)
    · -- w8, data
      exact False.elim (tLift_throw_false hco)
    · -- w8, obj
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      simp only [Lower.natE, Lower.mk, qualifyExprF, qualifyExpr, Lower.qualifyName_obj,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      cases ev with
      | construct hargs =>
        cases hargs with | cons ev0 htl =>
        cases htl
        obtain ⟨n, hQn, hnLt, rfl, ext⟩ := fieldNat_of_he rfl _ _ ev0
        exact ⟨.lit (.nat n), hQn, .obj (.nat hnLt), ext⟩
    · -- w16, irr
      exact False.elim (tLift_throw_false hco)
    · -- w16, nat b
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      obtain ⟨v, hvQ, htvr, ext⟩ := he r h' ev
      cases htvr with | w16 hlt =>
        exact ⟨_, hvQ, .nat (mkNatTarget rfl hvQ (by unfold natLimit; omega)), ext⟩
    · -- w16, w8
      exact False.elim (tLift_throw_false hco)
    · -- w16, w32
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      exact u32OfField_step ev (fieldNat_of_he rfl) rfl (hdem.needU32OfField rfl)
    · -- w16, w64
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      exact u64FromField_step ev (fieldNat_of_he rfl) (hdem.needU64Bitwise rfl)
    · -- w16, enum
      exact False.elim (tLift_throw_false hco)
    · -- w16, data
      exact False.elim (tLift_throw_false hco)
    · -- w16, obj
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      simp only [Lower.natE, Lower.mk, qualifyExprF, qualifyExpr, Lower.qualifyName_obj,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      cases ev with
      | construct hargs =>
        cases hargs with | cons ev0 htl =>
        cases htl
        obtain ⟨n, hQn, hnLt, rfl, ext⟩ := fieldNat_of_he rfl _ _ ev0
        exact ⟨.lit (.nat n), hQn, .obj (.nat hnLt), ext⟩
    · -- w32, irr
      exact False.elim (tLift_throw_false hco)
    · -- w32, nat b
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      obtain ⟨n, hQn, hlt, rfl, ext⟩ := u32ToField_step ev rfl
      exact ⟨.lit (.nat n), hQn, .nat (mkNatTarget rfl hQn (lt_trans hlt (by decide))), ext⟩
    · -- w32, w8
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      obtain ⟨n, hQn, _, rfl, ext⟩ := u32ToField_step ev rfl
      exact ⟨.lit (.nat n), hQn, .w8 (hTarget _ hQn), ext⟩
    · -- w32, w16
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      obtain ⟨n, hQn, _, rfl, ext⟩ := u32ToField_step ev rfl
      exact ⟨.lit (.nat n), hQn, .w16 (hTarget _ hQn), ext⟩
    · -- w32, w64
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      exact u64FromField_step (e' := u32ToFieldE' e) ev
        (fun w0 hm ev0 => by
          obtain ⟨n, hQn, hlt, rfl, ext⟩ := u32ToField_step ev0 rfl
          exact ⟨n, hQn, lt_trans hlt (by decide), rfl, ext⟩)
        (hdem.needU64Bitwise rfl)
    · -- w32, enum
      exact False.elim (tLift_throw_false hco)
    · -- w32, data
      exact False.elim (tLift_throw_false hco)
    · -- w32, obj
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      simp only [Lower.natE, Lower.mk, qualifyExprF, qualifyExpr,
        Lower.qualifyName_obj, Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      cases ev with
      | construct hargs =>
        cases hargs with | cons evF htl =>
        cases htl
        obtain ⟨n, hQn, hlt, rfl, ext⟩ := u32ToField_step evF rfl
        exact ⟨.lit (.nat n), hQn, .obj (.nat (lt_trans hlt (by decide))), ext⟩
    · -- w64, irr
      exact False.elim (tLift_throw_false hco)
    · -- w64, nat b
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      obtain ⟨n, hQn, hnLt, rfl, ext⟩ := u64ToField_step ev rfl (hdem.needU64Bitwise rfl)
      exact ⟨.lit (.nat n), hQn, .nat (mkNatTarget rfl hQn hnLt), ext⟩
    · -- w64, w8
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      obtain ⟨n, hQn, _, rfl, ext⟩ := u64ToField_step ev rfl (hdem.needU64Bitwise rfl)
      exact ⟨.lit (.nat n), hQn, .w8 (hTarget _ hQn), ext⟩
    · -- w64, w16
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      obtain ⟨n, hQn, _, rfl, ext⟩ := u64ToField_step ev rfl (hdem.needU64Bitwise rfl)
      exact ⟨.lit (.nat n), hQn, .w16 (hTarget _ hQn), ext⟩
    · -- w64, w32
      have hco' : coerceE { P, cert, feat := scanFeatures P, sched } .w64 .w32 e st = .ok (res, st') := by
        unfold coerceE
        simp only [show (Rep.w64 == Rep.w32) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact hco
      obtain ⟨n, hQn, hres, ext⟩ := eval_coerceE_w64_to_w32_mod ww hco' hdem ev
        (Q := fun n => Q (.lit (.nat n)))
        (fun w0 hm ev0 => by
          obtain ⟨v, hvQ, htvr, ext⟩ := he w0 hm ev0
          obtain ⟨n, hnw, rfl⟩ := TVR_w64_inv htvr
          exact ⟨n, hvQ, hnw, ext⟩)
      have hn32 : n < U32.base := hTarget _ hQn
      rw [Nat.mod_eq_of_lt hn32] at hres
      exact ⟨.lit (.nat n), hQn, .w32 hres, ext⟩
    · -- w64, enum
      exact False.elim (tLift_throw_false hco)
    · -- w64, data
      exact False.elim (tLift_throw_false hco)
    · -- w64, obj
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      have hu64 := TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered (hdem.needU64Bitwise rfl)
      have u64 := ww.lw.u64 hu64
      simp only [Lower.natE, Lower.mk, callE, qualifyExprF, qualifyExpr, Lower.qualifyName_obj,
        show qualifyName "UInt64::to_field" = "UInt64::to_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      cases ev with
      | construct hargs =>
        cases hargs with | cons evF htl =>
        cases htl
        obtain ⟨_, w0, hm, _, ev0, calTf⟩ := TypedBackward.evalExprN_call1_inv evF
        obtain ⟨v, hvQ, htvr, ext⟩ := he w0 hm ev0
        obtain ⟨n, hnw, rfl⟩ := TVR_w64_inv htvr
        obtain ⟨hnLt, rfl, rfl⟩ := u64.to_field n w0 hm _ h' hnw calTf.toEvalFn
        exact ⟨.lit (.nat n), hvQ, .obj (.nat hnLt), ext⟩
    · -- enum, nat/w8/w16/w32/w64
      exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · simp [isNumericRep] at hnum
    · simp [isNumericRep] at hnum
    · simp [isNumericRep] at hnum
    · -- data, irr/nat/w8/w16/w32/w64/enum/obj
      exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · simp [isNumericRep] at hnum
    · simp [isNumericRep] at hnum
    · simp [isNumericRep] at hnum
    · -- obj, irr
      simp [isNumericRep] at hnum
    · -- obj, nat b
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hco
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      simp only [Lower.matchE, Lower.pN, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨v0, hm, bs, body, ev0, hsel, evB⟩ := TypedBackward.evalExprN_match_inv ev
      obtain ⟨v, hvQ, htvr, ext⟩ := he v0 hm ev0
      have hcn : SourceSemantics.constructorName [] (Lower.qualifyTy Lower.objTy) = Lower.objQName := by
        simp [SourceSemantics.constructorName, Lower.qualifyTy, Lower.objTy, Lower.objQName,
          Lower.qualifyName_obj, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol]
      cases htvr with
      | obj hvr =>
        cases hvr with
        | nat hnLt =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith, hcn] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
          simp at hl; subst hl
          exact ⟨_, hvQ, .nat (mkNatTarget rfl hvQ hnLt), ext⟩
        | ctor _ _ _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn,
            Lower.ctorNameOf_ne_N] at hsel
        | _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
    · -- obj, w8
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hco
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      simp only [Lower.matchE, Lower.pN, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨v0, hm, bs, body, ev0, hsel, evB⟩ := TypedBackward.evalExprN_match_inv ev
      obtain ⟨v, hvQ, htvr, ext⟩ := he v0 hm ev0
      have hcn : SourceSemantics.constructorName [] (Lower.qualifyTy Lower.objTy) = Lower.objQName := by
        simp [SourceSemantics.constructorName, Lower.qualifyTy, Lower.objTy, Lower.objQName,
          Lower.qualifyName_obj, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol]
      cases htvr with
      | obj hvr =>
        cases hvr with
        | nat hnLt =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith, hcn] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
          simp at hl; subst hl
          exact ⟨_, hvQ, .w8 (hTarget _ hvQ), ext⟩
        | ctor _ _ _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn,
            Lower.ctorNameOf_ne_N] at hsel
        | _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
    · -- obj, w16
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hco
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      simp only [Lower.matchE, Lower.pN, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨v0, hm, bs, body, ev0, hsel, evB⟩ := TypedBackward.evalExprN_match_inv ev
      obtain ⟨v, hvQ, htvr, ext⟩ := he v0 hm ev0
      have hcn : SourceSemantics.constructorName [] (Lower.qualifyTy Lower.objTy) = Lower.objQName := by
        simp [SourceSemantics.constructorName, Lower.qualifyTy, Lower.objTy, Lower.objQName,
          Lower.qualifyName_obj, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol]
      cases htvr with
      | obj hvr =>
        cases hvr with
        | nat hnLt =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith, hcn] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
          simp at hl; subst hl
          exact ⟨_, hvQ, .w16 (hTarget _ hvQ), ext⟩
        | ctor _ _ _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn,
            Lower.ctorNameOf_ne_N] at hsel
        | _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
    · -- obj, w32
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hco
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      have hneed := hdem.needU32OfField rfl
      have lib := ww.u32Lib (hu32Tier (Or.inr rfl))
      simp only [Lower.matchE, Lower.pN, callE, vE, qualifyExprF, qualifyExpr,
        Lower.qualifyPat,
        show qualifyName "u32_of_field" = Lower.qualified "u32_of_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨v0, hm, bs, body, ev0, hsel, evB⟩ := TypedBackward.evalExprN_match_inv ev
      obtain ⟨v, hvQ, htvr, ext⟩ := he v0 hm ev0
      have hcn : SourceSemantics.constructorName [] (Lower.qualifyTy Lower.objTy) = Lower.objQName := by
        simp [SourceSemantics.constructorName, Lower.qualifyTy, Lower.objTy, Lower.objQName,
          Lower.qualifyName_obj, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol]
      cases htvr with
      | obj hvr =>
        cases hvr with
        | nat hnLt =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith, hcn] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨_, vx, hm2, _, evX, calOf⟩ := TypedBackward.evalExprN_call1_inv evB
          obtain ⟨hl, rfl⟩ := evalExprN_var_inv evX
          simp at hl; subst hl
          obtain ⟨rfl, hres⟩ := TypedGadgets.eval_u32_of_field fc (u32Contracts_of_lib lib)
            (hasU32OfField ww.lw hneed) hnLt calOf.toEvalFn
          have hn32 : _ < U32.base := hTarget _ hvQ
          rw [Nat.mod_eq_of_lt hn32] at hres
          exact ⟨_, hvQ, .w32 hres, ext⟩
        | ctor _ _ _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn,
            Lower.ctorNameOf_ne_N] at hsel
        | _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
    · -- obj, w64
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hco
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      have hu64 := TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered (hdem.needU64Bitwise rfl)
      have u64 := ww.lw.u64 hu64
      simp only [Lower.matchE, Lower.pN, callE, vE, qualifyExprF, qualifyExpr,
        Lower.qualifyPat,
        show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨v0, hm, bs, body, ev0, hsel, evB⟩ := TypedBackward.evalExprN_match_inv ev
      obtain ⟨v, hvQ, htvr, ext⟩ := he v0 hm ev0
      have hcn : SourceSemantics.constructorName [] (Lower.qualifyTy Lower.objTy) = Lower.objQName := by
        simp [SourceSemantics.constructorName, Lower.qualifyTy, Lower.objTy, Lower.objQName,
          Lower.qualifyName_obj, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol]
      cases htvr with
      | obj hvr =>
        cases hvr with
        | nat hnLt =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith, hcn] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨_, vx, hm2, _, evX, calFf⟩ := TypedBackward.evalExprN_call1_inv evB
          obtain ⟨hl, rfl⟩ := evalExprN_var_inv evX
          simp at hl; subst hl
          obtain ⟨m, hmLt, hfeq, hu, rfl⟩ := u64.from_field _ _ _ _ calFf.toEvalFn
          have hnm : _ = m := fc.natCast_inj56 hnLt hmLt (Value.field.inj hfeq)
          subst hnm
          exact ⟨_, hvQ, .w64 hu, ext⟩
        | ctor _ _ _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn,
            Lower.ctorNameOf_ne_N] at hsel
        | _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
    · simp [isNumericRep] at hnum
    · simp [isNumericRep] at hnum

/-- Word-capable backward soundness of `TypedLower.tArgE` for ANY numeric target rep
(`.nat _`, `.w8`, `.w16`, `.w32`, `.w64`), including `.lit (.nat n)` to `.w64` via `u64LitExpr`! -/
theorem eval_tArgE_word {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F)
    (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {a : Arg} {target : Rep}
    {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hnum : isNumericRep target = true)
    (hu32Tier : (target = .w32 ∨ ∃ p ∈ vm, p.2.2 = .w32) → lp.tier = .u32 ∨ lp.tier = .u64)
    (ha : tArgE { P, cert, feat := scanFeatures P, sched } vm a target st = .ok (e, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h')
    (hTarget : ∀ v, a.eval ρ = some v → CoerceTargetOkWord target v) :
    ∃ v, a.eval ρ = some v ∧ TVR P cert (scanFeatures P) h' target v w ∧ Heap.Extends h h' := by
  have hFallback :
      (tArgRaw { P, cert, feat := scanFeatures P, sched } vm a >>=
        fun (ea, ra) => coerceE { P, cert, feat := scanFeatures P, sched } ra target ea) st =
        .ok (e, st') →
      ∃ v, a.eval ρ = some v ∧ TVR P cert (scanFeatures P) h' target v w ∧ Heap.Extends h h' := by
    intro hf
    obtain ⟨⟨ea, ra⟩, s1, hraw, hco⟩ := bind_ok_inv hf
    have hraW32 : ra = .w32 → ∃ p ∈ vm, p.2.2 = .w32 := by
      intro hra
      cases a with
      | var x =>
        unfold tArgRaw at hraw
        cases hl : vm.lookup x with
        | none => simp only [hl] at hraw; exact False.elim (tLift_throw_false hraw)
        | some nr =>
          rcases nr with ⟨nx, rx⟩
          simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hraw
          subst hra
          have hmem : ∀ (l : TVarMap), l.lookup x = some (nx, .w32) → (x, (nx, .w32)) ∈ l := by
            intro l
            induction l with
            | nil => intro h; cases h
            | cons p tl ih =>
              rcases p with ⟨k, v⟩
              simp only [List.lookup]
              split
              · next heq =>
                intro h
                simp only [Option.some.injEq] at h
                have hk : x = k := beq_iff_eq.mp heq
                subst hk h
                exact List.mem_cons_self ..
              · intro h
                exact List.mem_cons_of_mem _ (ih h)
          exact ⟨(x, (nx, .w32)), hmem vm hl, rfl⟩
      | lit l =>
        cases l with
        | nat n =>
          unfold tArgRaw at hraw
          by_cases hlt : n < natLimit
          · simp only [hlt, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at hraw
            obtain ⟨⟨_, rfl⟩, _⟩ := hraw; cases hra
          · simp only [hlt, ↓reduceIte] at hraw
            exact False.elim (tLift_throw_false hraw)
        | str s =>
          unfold tArgRaw at hraw
          obtain ⟨_, s0, hm0, hraw⟩ := bind_ok_inv hraw
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
          obtain ⟨⟨_, rfl⟩, _⟩ := hraw; cases hra
      | erased =>
        unfold tArgRaw at hraw
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
        obtain ⟨⟨_, rfl⟩, _⟩ := hraw; cases hra
    exact eval_coerceE_word fc ww (Or.inr hnum)
      (fun h32 => hu32Tier (h32.elim (fun hr => Or.inr (hraW32 hr)) Or.inl))
      hco hdem ev (fun w0 hm ev0 => TypedBackward.eval_tArgRaw hraw henv ev0) hTarget
  unfold tArgE at ha
  cases a with
  | var _ | erased => exact hFallback ha
  | lit l =>
    cases l with
    | str _ => exact hFallback ha
    | nat n =>
      cases target with
      | w64 =>
        dsimp only at ha
        split at ha
        · next hn64 =>
          obtain ⟨_, s1, hm1, ha⟩ := bind_ok_inv ha
          have hs1 := tMark_ok_inv hm1; subst hs1
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
          obtain ⟨rfl, rfl⟩ := ha
          have hu64 := TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered (hdem.needU64Bitwise rfl)
          obtain ⟨hres, rfl⟩ := eval_u64LitExpr fc (ww.u64Extra hu64) ev
          rw [Nat.mod_eq_of_lt (show n < U64.base from hn64)] at hres
          exact ⟨.lit (.nat n), rfl, .w64 hres, Heap.Extends.refl _⟩
        · exact False.elim (tLift_throw_false ha)
      | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ | obj =>
        exact hFallback ha

end WordCoerceAndArgs

/-! ## `BigNatLower` Cross-Rep Helper Contracts
(`u64ToObjFn`, `objToU32Fn`, `objToU64Fn`, `objLowU32Fn`, `objLowU64Fn`) -/

section BigNatWordHelpers

variable {F : Type} [Field F] [DecidableEq F]

/-- Two-way `Obj` natural representation matching `BigNatWholeProof.BVR`:
either a small field `Obj::N(n)` with `n < natLimit` or a multi-limb `Obj::BN(p)`. -/
inductive ObjNatRep (h : Heap F) : Nat → SourceValue F → Prop where
  | small {n : Nat} (hsmall : n < natLimit) :
      ObjNatRep h n (.construct Lower.objQName "N" [.field (n : F)])
  | big {n : Nat} {p : SourceValue F} (hp : KernelPrimSpec.RepLimbs h n p) :
      ObjNatRep h n (.construct Lower.objQName "BN" [p])

private theorem isPlain_u64ToObjFn : Lower.isPlainExpr BigNatLower.u64ToObjFn.body = true := by
  simp [BigNatLower.u64ToObjFn, Lower.matchE, Lower.natE, Lower.mk, callE, vE,
    Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms]

private theorem isPlain_objToU32Fn : Lower.isPlainExpr BigNatLower.objToU32Fn.body = true := by
  simp [BigNatLower.objToU32Fn, Lower.matchE, Lower.pN, Lower.pC, callE, vE,
    Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms]

private theorem isPlain_objToU64Fn : Lower.isPlainExpr BigNatLower.objToU64Fn.body = true := by
  simp [BigNatLower.objToU64Fn, Lower.matchE, Lower.pN, Lower.pC, callE, vE,
    Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms]

private theorem isPlain_objLowU32Fn : Lower.isPlainExpr BigNatLower.objLowU32Fn.body = true := by
  simp [BigNatLower.objLowU32Fn, Lower.matchE, Lower.pN, Lower.pC, callE, vE,
    Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms]

private theorem isPlain_objLowU64Fn : Lower.isPlainExpr BigNatLower.objLowU64Fn.body = true := by
  simp [BigNatLower.objLowU64Fn, Lower.matchE, Lower.pN, Lower.pC, callE, vE,
    Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms]

/-- Generic inversion of `match x with | Obj::N v => eN | Obj::BN p => eBN` on any value `wx`:
succeeds ONLY on `Obj::N(vv)` or `Obj::BN(vp)`. -/
private theorem evalExpr_match_N_BN_tag_inv {world : World F} {locals : Environment F Nat}
    {xNm vNm pNm : String} {eN eBN : Lower.Expr} {wx r : SourceValue F} {h h' : Heap F}
    (hl : locals.find? (·.1 == xNm) = some (xNm, wx))
    (ev : EvalExpr world [] locals
      (qualifyExprF F (Lower.matchE (vE xNm)
        [(Lower.pN (.bind vNm), eN), (Lower.pC "BN" [.bind pNm], eBN)])) h r h') :
    (∃ vv, wx = .construct Lower.objQName "N" [vv] ∧
      EvalExpr world [] ((vNm, vv) :: locals) (qualifyExprF F eN) h r h') ∨
    (∃ vp, wx = .construct Lower.objQName "BN" [vp] ∧
      EvalExpr world [] ((pNm, vp) :: locals) (qualifyExprF F eBN) h r h') := by
  simp only [Lower.matchE, Lower.pN, Lower.pC, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
  have hcn : SourceSemantics.constructorName [] (Lower.qualifyTy Lower.objTy) = Lower.objQName := by
        simp [SourceSemantics.constructorName, Lower.qualifyTy, Lower.objTy, Lower.objQName,
          Lower.qualifyName_obj, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol]
  cases ev with
  | matchValue evS hsel evB =>
    obtain ⟨hEq, hhEq⟩ := evalExpr_var_find hl evS
    rw [hEq, hhEq] at hsel
    rw [hhEq] at evB
    cases wx with
    | construct nm ctor vs =>
      by_cases hN : nm = Lower.objQName ∧ ctor = "N" ∧ vs.length = 1
      · obtain ⟨rfl, rfl, hlen⟩ := hN
        cases vs with
        | nil => cases hlen
        | cons vv tl =>
          cases tl with
          | cons _ _ => cases hlen
          | nil =>
            simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith,
              hcn] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            exact Or.inl ⟨vv, rfl, evB⟩
      · have hnotN : world.matchPattern [] h
            (.construct (Lower.qualifyTy Lower.objTy) "N" [.bind vNm]) (.construct nm ctor vs) = .ok none := by
          simp only [World.matchPattern, matchPatternWith, hcn]
          have hcond : (¬nm = Lower.objQName ∨ ¬ctor = "N") ∨ ¬1 = vs.length := by
            by_cases h1 : nm = Lower.objQName
            · by_cases h2 : ctor = "N"
              · right; intro h3; exact hN ⟨h1, h2, h3.symm⟩
              · left; right; exact h2
            · left; left; exact h1
          simp [hcond]
        simp only [SourceSemantics.selectArm, bind, Except.bind, hnotN] at hsel
        by_cases hBN : nm = Lower.objQName ∧ ctor = "BN" ∧ vs.length = 1
        · obtain ⟨rfl, rfl, hlen⟩ := hBN
          cases vs with
          | nil => cases hlen
          | cons vp tl =>
            cases tl with
            | cons _ _ => cases hlen
            | nil =>
              simp [World.matchPattern, matchPatternWith, matchListWith,
                hcn] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              exact Or.inr ⟨vp, rfl, evB⟩
        · have hnotBN : world.matchPattern [] h
              (.construct (Lower.qualifyTy Lower.objTy) "BN" [.bind pNm]) (.construct nm ctor vs) = .ok none := by
            simp only [World.matchPattern, matchPatternWith, hcn]
            have hcond : (¬nm = Lower.objQName ∨ ¬ctor = "BN") ∨ ¬1 = vs.length := by
              by_cases h1 : nm = Lower.objQName
              · by_cases h2 : ctor = "BN"
                · right; intro h3; exact hBN ⟨h1, h2, h3.symm⟩
                · left; right; exact h2
              · left; left; exact h1
            simp [hcond]
          simp [hnotBN, pure, Except.pure] at hsel
    | field _ | tuple _ | ptr _ _ =>
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
        bind, Except.bind, pure, Except.pure] at hsel

/-- Backward soundness of `BigNatLower.u64ToObjFn` (`Prog::u64_to_obj`):
maps any 64-bit word `n < 2^64` to `Obj::N(n)` (when top byte is 0, so `n < 2^56`) or
`Obj::BN(p)` (via `KernelPrim::klimbs_of_u64`), preserving exact `ObjNatRep`. -/
theorem eval_u64ToObj {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F)
    (kp : KernelPrimSpec.KernelPrimContracts world)
    (hfn : WorldHasFn world (Lower.qualified "u64_to_obj") ["u"]
      (qualifyExprF F BigNatLower.u64ToObjFn.body))
    {n : Nat} {wu r : SourceValue F} {h h' : Heap F}
    (hwu : isU64Val n wu)
    (ev : EvalFn world (Lower.qualified "u64_to_obj") [wu] h r h') :
    Heap.Extends h h' ∧ ObjNatRep h' n r := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlain_u64ToObjFn) ev
  dsimp only [BigNatLower.u64ToObjFn] at body
  simp only [Lower.matchE, Lower.natE, Lower.mk, callE, vE, qualifyExprF,
    qualifyExpr, Lower.qualifyPat, Lower.qualifyName_obj,
    List.zip_cons_cons, List.zip_nil_right,
    show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
    show qualifyName "UInt64::to_field" = "UInt64::to_field" from rfl,
    show qualifyName "KernelPrim::klimbs_of_u64" = "KernelPrim::klimbs_of_u64" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Nat.cast_zero] at body
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := hwu
  have hwu' : isU64Val (U64.pack b0 b1 b2 b3 b4 b5 b6 b7)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
               .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)]) :=
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩
  obtain ⟨vscr, _, evScr, hbr⟩ := TypedGadgets.evalExpr_match_lit_wild_inv body
  obtain ⟨vi, _, evi, cu8⟩ := Gadgets.evalExpr_call1_inv evScr
  obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) evi
  obtain ⟨rfl, rfl⟩ := kp.u8_to_field _ _ _ _ cu8
  rcases hbr with ⟨hb7Zero, evN⟩ | ⟨_, evBN⟩
  · have hb7Eq : b7 = 0 := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
      (by simpa using Value.field.inj hb7Zero)
    obtain ⟨vf, evf, rfl⟩ := Gadgets.evalExpr_construct1_inv evN
    obtain ⟨vu, _, evu, ctf⟩ := Gadgets.evalExpr_call1_inv evf
    obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evu
    obtain ⟨hnLt, rfl, rfl⟩ := kp.u64.to_field _ _ _ _ _ hwu' ctf
    exact ⟨Heap.Extends.refl _, .small hnLt⟩
  · obtain ⟨vp, evp, rfl⟩ := Gadgets.evalExpr_construct1_inv evBN
    obtain ⟨vu, _, evu, cof⟩ := Gadgets.evalExpr_call1_inv evp
    obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evu
    obtain ⟨ext, hrc⟩ := kp.klimbs_of_u64 _ _ _ _ _ hwu' cof
    exact ⟨ext, .big hrc.toRepLimbs⟩

/-- Backward soundness of `BigNatLower.objToU32Fn` (`Prog::obj_to_u32`):
converts `Obj::N(n)` (via `u32_of_field`) or `Obj::BN(p)` (via `KernelPrim::klimbs_to_u32`)
to `isU32Word (n % U32.base) r`. -/
theorem eval_objToU32 {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F)
    (u32 : TypedGadgets.U32Contracts world)
    (kp : KernelPrimSpec.KernelPrimContracts world)
    (hu32Of : WorldHasFn world (Lower.qualified "u32_of_field") ["x"]
      (qualifyExprF F u32OfFieldFn.body))
    (hfn : WorldHasFn world (Lower.qualified "obj_to_u32") ["x"]
      (qualifyExprF F BigNatLower.objToU32Fn.body))
    {n : Nat} {wx r : SourceValue F} {h h' : Heap F}
    (hwx : ObjNatRep h n wx)
    (ev : EvalFn world (Lower.qualified "obj_to_u32") [wx] h r h') :
    Heap.Extends h h' ∧ isU32Word (n % U32.base) r := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlain_objToU32Fn) ev
  dsimp only [BigNatLower.objToU32Fn] at body
  rcases evalExpr_match_N_BN_tag_inv (by simp [List.zip]; rfl) body with
    ⟨vv, hwxEq, evN⟩ | ⟨vp, hwxEq, evBN⟩
  · cases hwx with
    | small hsmall =>
      simp only [Value.construct.injEq, List.cons.injEq, and_true] at hwxEq
      obtain ⟨_, _, rfl⟩ := hwxEq
      simp only [callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "u32_of_field" = Lower.qualified "u32_of_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evN
      obtain ⟨vx, _, evx, cof⟩ := Gadgets.evalExpr_call1_inv evN
      obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evx
      obtain ⟨rfl, hres⟩ := TypedGadgets.eval_u32_of_field fc u32 hu32Of hsmall cof
      exact ⟨Heap.Extends.refl _, hres⟩
    | big _ => simp at hwxEq
  · cases hwx with
    | small _ => simp at hwxEq
    | big hp =>
      simp only [Value.construct.injEq, List.cons.injEq, and_true] at hwxEq
      obtain ⟨_, _, rfl⟩ := hwxEq
      simp only [callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "KernelPrim::klimbs_to_u32" = "KernelPrim::klimbs_to_u32" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evBN
      obtain ⟨vx, _, evx, ctu⟩ := Gadgets.evalExpr_call1_inv evBN
      obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evx
      obtain ⟨ext, hn32, hres⟩ := kp.klimbs_to_u32 n _ _ r h' hp ctu
      rw [Nat.mod_eq_of_lt hn32]
      exact ⟨ext, hres⟩

/-- Tag-polymorphic variant of `eval_objToU32` for direct instantiation from `BigNatWholeProof.BVR`. -/
theorem eval_objToU32_any {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F)
    (u32 : TypedGadgets.U32Contracts world)
    (kp : KernelPrimSpec.KernelPrimContracts world)
    (hu32Of : WorldHasFn world (Lower.qualified "u32_of_field") ["x"]
      (qualifyExprF F u32OfFieldFn.body))
    (hfn : WorldHasFn world (Lower.qualified "obj_to_u32") ["x"]
      (qualifyExprF F BigNatLower.objToU32Fn.body))
    {wx r : SourceValue F} {h h' : Heap F} {P : Nat → Prop}
    (hN : ∀ vv, wx = .construct Lower.objQName "N" [vv] → ∃ n, P n ∧ n < natLimit ∧ vv = .field (n : F))
    (hBN : ∀ vp, wx = .construct Lower.objQName "BN" [vp] → ∃ n, P n ∧ KernelPrimSpec.RepLimbs h n vp)
    (ev : EvalFn world (Lower.qualified "obj_to_u32") [wx] h r h') :
    ∃ n, P n ∧ Heap.Extends h h' ∧ isU32Word (n % U32.base) r := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlain_objToU32Fn) ev
  dsimp only [BigNatLower.objToU32Fn] at body
  rcases evalExpr_match_N_BN_tag_inv (by simp [List.zip]; rfl) body with ⟨vv, hwxEq, _⟩ | ⟨vp, hwxEq, _⟩
  · obtain ⟨n, hPn, hsmall, rfl⟩ := hN vv hwxEq
    have hrep : ObjNatRep h n wx := hwxEq.symm ▸ ObjNatRep.small hsmall
    obtain ⟨ext, hres⟩ := eval_objToU32 fc u32 kp hu32Of hfn hrep ev
    exact ⟨n, hPn, ext, hres⟩
  · obtain ⟨n, hPn, hp⟩ := hBN vp hwxEq
    have hrep : ObjNatRep h n wx := hwxEq.symm ▸ ObjNatRep.big hp
    obtain ⟨ext, hres⟩ := eval_objToU32 fc u32 kp hu32Of hfn hrep ev
    exact ⟨n, hPn, ext, hres⟩

/-- Backward soundness of `BigNatLower.objToU64Fn` (`Prog::obj_to_u64`):
converts `Obj::N(n)` or `Obj::BN(p)` to `isU64Val n r` with `n < 2^64`. -/
theorem eval_objToU64 {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F)
    (kp : KernelPrimSpec.KernelPrimContracts world)
    (hfn : WorldHasFn world (Lower.qualified "obj_to_u64") ["x"]
      (qualifyExprF F BigNatLower.objToU64Fn.body))
    {n : Nat} {wx r : SourceValue F} {h h' : Heap F}
    (hwx : ObjNatRep h n wx)
    (ev : EvalFn world (Lower.qualified "obj_to_u64") [wx] h r h') :
    Heap.Extends h h' ∧ n < U64.base ∧ isU64Val n r := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlain_objToU64Fn) ev
  dsimp only [BigNatLower.objToU64Fn] at body
  rcases evalExpr_match_N_BN_tag_inv (by simp [List.zip]; rfl) body with
    ⟨vv, hwxEq, evN⟩ | ⟨vp, hwxEq, evBN⟩
  · cases hwx with
    | small hsmall =>
      simp only [Value.construct.injEq, List.cons.injEq, and_true] at hwxEq
      obtain ⟨_, _, rfl⟩ := hwxEq
      simp only [callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evN
      obtain ⟨vx, _, evx, cff⟩ := Gadgets.evalExpr_call1_inv evN
      obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evx
      obtain ⟨m, hm, hfeq, hu, rfl⟩ := kp.u64.from_field _ _ _ _ cff
      have hnm : n = m := fc.natCast_inj56 hsmall hm (Value.field.inj hfeq)
      subst hnm
      exact ⟨Heap.Extends.refl _, lt_trans hsmall (by decide), hu⟩
    | big _ => simp at hwxEq
  · cases hwx with
    | small _ => simp at hwxEq
    | big hp =>
      simp only [Value.construct.injEq, List.cons.injEq, and_true] at hwxEq
      obtain ⟨_, _, rfl⟩ := hwxEq
      simp only [callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "KernelPrim::klimbs_to_u64" = "KernelPrim::klimbs_to_u64" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evBN
      obtain ⟨vx, _, evx, ctu⟩ := Gadgets.evalExpr_call1_inv evBN
      obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evx
      exact kp.klimbs_to_u64 n _ _ r h' hp ctu

/-- Tag-polymorphic variant of `eval_objToU64` for direct instantiation from `BigNatWholeProof.BVR`. -/
theorem eval_objToU64_any {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F)
    (kp : KernelPrimSpec.KernelPrimContracts world)
    (hfn : WorldHasFn world (Lower.qualified "obj_to_u64") ["x"]
      (qualifyExprF F BigNatLower.objToU64Fn.body))
    {wx r : SourceValue F} {h h' : Heap F} {P : Nat → Prop}
    (hN : ∀ vv, wx = .construct Lower.objQName "N" [vv] → ∃ n, P n ∧ n < natLimit ∧ vv = .field (n : F))
    (hBN : ∀ vp, wx = .construct Lower.objQName "BN" [vp] → ∃ n, P n ∧ KernelPrimSpec.RepLimbs h n vp)
    (ev : EvalFn world (Lower.qualified "obj_to_u64") [wx] h r h') :
    ∃ n, P n ∧ Heap.Extends h h' ∧ n < U64.base ∧ isU64Val n r := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlain_objToU64Fn) ev
  dsimp only [BigNatLower.objToU64Fn] at body
  rcases evalExpr_match_N_BN_tag_inv (by simp [List.zip]; rfl) body with ⟨vv, hwxEq, _⟩ | ⟨vp, hwxEq, _⟩
  · obtain ⟨n, hPn, hsmall, rfl⟩ := hN vv hwxEq
    have hrep : ObjNatRep h n wx := hwxEq.symm ▸ ObjNatRep.small hsmall
    obtain ⟨ext, hlt, hres⟩ := eval_objToU64 fc kp hfn hrep ev
    exact ⟨n, hPn, ext, hlt, hres⟩
  · obtain ⟨n, hPn, hp⟩ := hBN vp hwxEq
    have hrep : ObjNatRep h n wx := hwxEq.symm ▸ ObjNatRep.big hp
    obtain ⟨ext, hlt, hres⟩ := eval_objToU64 fc kp hfn hrep ev
    exact ⟨n, hPn, ext, hlt, hres⟩

/-- Backward soundness of `BigNatLower.objLowU32Fn` (`Prog::obj_low_u32`):
extracts `n % 2^32` as `UInt32::U32` with unchanged heap. -/
theorem eval_objLowU32 {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F)
    (u32 : TypedGadgets.U32Contracts world)
    (kp : KernelPrimSpec.KernelPrimContracts world)
    (hu32Of : WorldHasFn world (Lower.qualified "u32_of_field") ["x"]
      (qualifyExprF F u32OfFieldFn.body))
    (hfn : WorldHasFn world (Lower.qualified "obj_low_u32") ["a"]
      (qualifyExprF F BigNatLower.objLowU32Fn.body))
    {n : Nat} {wa r : SourceValue F} {h h' : Heap F}
    (hwa : ObjNatRep h n wa)
    (ev : EvalFn world (Lower.qualified "obj_low_u32") [wa] h r h') :
    h' = h ∧ isU32Word (n % U32.base) r := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlain_objLowU32Fn) ev
  dsimp only [BigNatLower.objLowU32Fn] at body
  rcases evalExpr_match_N_BN_tag_inv (by simp [List.zip]; rfl) body with
    ⟨vv, hwaEq, evN⟩ | ⟨vp, hwaEq, evBN⟩
  · cases hwa with
    | small hsmall =>
      simp only [Value.construct.injEq, List.cons.injEq, and_true] at hwaEq
      obtain ⟨_, _, rfl⟩ := hwaEq
      simp only [callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "u32_of_field" = Lower.qualified "u32_of_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evN
      obtain ⟨vx, _, evx, cof⟩ := Gadgets.evalExpr_call1_inv evN
      obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evx
      exact TypedGadgets.eval_u32_of_field fc u32 hu32Of hsmall cof
    | big _ => simp at hwaEq
  · cases hwa with
    | small _ => simp at hwaEq
    | big hp =>
      simp only [Value.construct.injEq, List.cons.injEq, and_true] at hwaEq
      obtain ⟨_, _, rfl⟩ := hwaEq
      simp only [callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "KernelPrim::klimbs_low_u32" = "KernelPrim::klimbs_low_u32" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evBN
      obtain ⟨vx, _, evx, clow⟩ := Gadgets.evalExpr_call1_inv evBN
      obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evx
      exact kp.klimbs_low_u32 n _ _ r h' hp clow

/-- Tag-polymorphic variant of `eval_objLowU32` for direct instantiation from `BigNatWholeProof.BVR`. -/
theorem eval_objLowU32_any {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F)
    (u32 : TypedGadgets.U32Contracts world)
    (kp : KernelPrimSpec.KernelPrimContracts world)
    (hu32Of : WorldHasFn world (Lower.qualified "u32_of_field") ["x"]
      (qualifyExprF F u32OfFieldFn.body))
    (hfn : WorldHasFn world (Lower.qualified "obj_low_u32") ["a"]
      (qualifyExprF F BigNatLower.objLowU32Fn.body))
    {wa r : SourceValue F} {h h' : Heap F} {P : Nat → Prop}
    (hN : ∀ vv, wa = .construct Lower.objQName "N" [vv] → ∃ n, P n ∧ n < natLimit ∧ vv = .field (n : F))
    (hBN : ∀ vp, wa = .construct Lower.objQName "BN" [vp] → ∃ n, P n ∧ KernelPrimSpec.RepLimbs h n vp)
    (ev : EvalFn world (Lower.qualified "obj_low_u32") [wa] h r h') :
    ∃ n, P n ∧ h' = h ∧ isU32Word (n % U32.base) r := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlain_objLowU32Fn) ev
  dsimp only [BigNatLower.objLowU32Fn] at body
  rcases evalExpr_match_N_BN_tag_inv (by simp [List.zip]; rfl) body with ⟨vv, hwaEq, _⟩ | ⟨vp, hwaEq, _⟩
  · obtain ⟨n, hPn, hsmall, rfl⟩ := hN vv hwaEq
    have hrep : ObjNatRep h n wa := hwaEq.symm ▸ ObjNatRep.small hsmall
    obtain ⟨rfl, hres⟩ := eval_objLowU32 fc u32 kp hu32Of hfn hrep ev
    exact ⟨n, hPn, rfl, hres⟩
  · obtain ⟨n, hPn, hp⟩ := hBN vp hwaEq
    have hrep : ObjNatRep h n wa := hwaEq.symm ▸ ObjNatRep.big hp
    obtain ⟨rfl, hres⟩ := eval_objLowU32 fc u32 kp hu32Of hfn hrep ev
    exact ⟨n, hPn, rfl, hres⟩

/-- Backward soundness of `BigNatLower.objLowU64Fn` (`Prog::obj_low_u64`):
extracts `n % 2^64` as `UInt64::U64` with unchanged heap. -/
theorem eval_objLowU64 {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F)
    (kp : KernelPrimSpec.KernelPrimContracts world)
    (hfn : WorldHasFn world (Lower.qualified "obj_low_u64") ["a"]
      (qualifyExprF F BigNatLower.objLowU64Fn.body))
    {n : Nat} {wa r : SourceValue F} {h h' : Heap F}
    (hwa : ObjNatRep h n wa)
    (ev : EvalFn world (Lower.qualified "obj_low_u64") [wa] h r h') :
    h' = h ∧ isU64Val (n % U64.base) r := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlain_objLowU64Fn) ev
  dsimp only [BigNatLower.objLowU64Fn] at body
  rcases evalExpr_match_N_BN_tag_inv (by simp [List.zip]; rfl) body with
    ⟨vv, hwaEq, evN⟩ | ⟨vp, hwaEq, evBN⟩
  · cases hwa with
    | small hsmall =>
      simp only [Value.construct.injEq, List.cons.injEq, and_true] at hwaEq
      obtain ⟨_, _, rfl⟩ := hwaEq
      simp only [callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evN
      obtain ⟨vx, _, evx, cff⟩ := Gadgets.evalExpr_call1_inv evN
      obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evx
      obtain ⟨m, hm, hfeq, hu, rfl⟩ := kp.u64.from_field _ _ _ _ cff
      have hnm : n = m := fc.natCast_inj56 hsmall hm (Value.field.inj hfeq)
      subst hnm
      rw [Nat.mod_eq_of_lt (lt_trans hsmall (by decide))]
      exact ⟨rfl, hu⟩
    | big _ => simp at hwaEq
  · cases hwa with
    | small _ => simp at hwaEq
    | big hp =>
      simp only [Value.construct.injEq, List.cons.injEq, and_true] at hwaEq
      obtain ⟨_, _, rfl⟩ := hwaEq
      simp only [callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "KernelPrim::klimbs_low_u64" = "KernelPrim::klimbs_low_u64" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evBN
      obtain ⟨vx, _, evx, clow⟩ := Gadgets.evalExpr_call1_inv evBN
      obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evx
      exact kp.klimbs_low_u64 n _ _ r h' hp clow

/-- Tag-polymorphic variant of `eval_objLowU64` for direct instantiation from `BigNatWholeProof.BVR`. -/
theorem eval_objLowU64_any {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F)
    (kp : KernelPrimSpec.KernelPrimContracts world)
    (hfn : WorldHasFn world (Lower.qualified "obj_low_u64") ["a"]
      (qualifyExprF F BigNatLower.objLowU64Fn.body))
    {wa r : SourceValue F} {h h' : Heap F} {P : Nat → Prop}
    (hN : ∀ vv, wa = .construct Lower.objQName "N" [vv] → ∃ n, P n ∧ n < natLimit ∧ vv = .field (n : F))
    (hBN : ∀ vp, wa = .construct Lower.objQName "BN" [vp] → ∃ n, P n ∧ KernelPrimSpec.RepLimbs h n vp)
    (ev : EvalFn world (Lower.qualified "obj_low_u64") [wa] h r h') :
    ∃ n, P n ∧ h' = h ∧ isU64Val (n % U64.base) r := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlain_objLowU64Fn) ev
  dsimp only [BigNatLower.objLowU64Fn] at body
  rcases evalExpr_match_N_BN_tag_inv (by simp [List.zip]; rfl) body with ⟨vv, hwaEq, _⟩ | ⟨vp, hwaEq, _⟩
  · obtain ⟨n, hPn, hsmall, rfl⟩ := hN vv hwaEq
    have hrep : ObjNatRep h n wa := hwaEq.symm ▸ ObjNatRep.small hsmall
    obtain ⟨rfl, hres⟩ := eval_objLowU64 fc kp hfn hrep ev
    exact ⟨n, hPn, rfl, hres⟩
  · obtain ⟨n, hPn, hp⟩ := hBN vp hwaEq
    have hrep : ObjNatRep h n wa := hwaEq.symm ▸ ObjNatRep.big hp
    obtain ⟨rfl, hres⟩ := eval_objLowU64 fc kp hfn hrep ev
    exact ⟨n, hPn, rfl, hres⟩

end BigNatWordHelpers

/-! ## Backward Soundness of ALL Word Primitives in `TypedLower.tPrimE`
(`.w32`, `.w64`, `.w8`, `.w16`, plus unified dispatcher `eval_tPrimE_word_sound_N`) -/

section WordPrimSound

variable {F : Type} [Field F] [DecidableEq F]

/-- Operand range invariant for word primitives: every non-`ofNat` operand that evaluates to
a natural literal lies in `[0, w.size)`. (Automatically holds for all shape-checked Fir
programs; for `.w64` it is not even needed!) -/
def WordArgsOk (w : IxCC.Src.Width) (op : IxCC.Src.WordOp) (ρ : Env) (as : List Arg) : Prop :=
  op ≠ .ofNat → ∀ a ∈ as, ∀ n, a.eval ρ = some (.lit (.nat n)) → n < w.size

/-! ### `EvalExprN` micro-inversions & Fir `evalRhs` helpers -/

private theorem evalExprN_index_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F} {i : Nat}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.index e i) h r h') :
    ∃ vs, EvalExprN world d types locals e h (.tuple vs) h' ∧ vs[i]? = some r := by
  cases ev with
  | index he hget =>
    rename_i v
    cases v with
    | tuple vs =>
      simp only [Aiur.projectValue] at hget
      cases hg : vs[i]? with
      | none => simp [hg] at hget
      | some x =>
        rw [hg] at hget
        simp only [pure, Except.pure, Except.ok.injEq] at hget
        subst hget
        exact ⟨vs, he, hg⟩
    | field _ | construct _ _ _ | ptr _ _ => simp [Aiur.projectValue] at hget

private theorem evalExprN_let_wild_tuple2_inv {world : World F} {d : Nat}
    {locals : Environment F Nat} {nm : String} {e1 e2 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.letValue (.tuple [.wildcard, .bind nm]) e1 e2) h r h') :
    ∃ v1 v2 hm, EvalExprN world d [] locals e1 h (.tuple [v1, v2]) hm ∧
      EvalExprN world d [] ((nm, v2) :: locals) e2 hm r h' := by
  cases ev with
  | letValue ev1 hmp ev2 =>
    rename_i v _ _
    cases v with
    | tuple vs =>
      cases vs with
      | nil => simp [World.matchPattern, matchPatternWith] at hmp
      | cons v1 tl1 =>
        cases tl1 with
        | nil => simp [World.matchPattern, matchPatternWith] at hmp
        | cons v2 tl2 =>
          cases tl2 with
          | cons _ _ => simp [World.matchPattern, matchPatternWith] at hmp
          | nil =>
            simp [World.matchPattern, matchPatternWith, matchListWith] at hmp
            subst hmp
            exact ⟨v1, v2, _, ev1, ev2⟩
    | field _ | construct _ _ _ | ptr _ _ =>
      simp [World.matchPattern, matchPatternWith] at hmp

private theorem evalExprN_let_tuple2_wild_inv {world : World F} {d : Nat}
    {locals : Environment F Nat} {nm : String} {e1 e2 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.letValue (.tuple [.bind nm, .wildcard]) e1 e2) h r h') :
    ∃ v1 v2 hm, EvalExprN world d [] locals e1 h (.tuple [v1, v2]) hm ∧
      EvalExprN world d [] ((nm, v1) :: locals) e2 hm r h' := by
  cases ev with
  | letValue ev1 hmp ev2 =>
    rename_i v _ _
    cases v with
    | tuple vs =>
      cases vs with
      | nil => simp [World.matchPattern, matchPatternWith] at hmp
      | cons v1 tl1 =>
        cases tl1 with
        | nil => simp [World.matchPattern, matchPatternWith] at hmp
        | cons v2 tl2 =>
          cases tl2 with
          | cons _ _ => simp [World.matchPattern, matchPatternWith] at hmp
          | nil =>
            simp [World.matchPattern, matchPatternWith, matchListWith] at hmp
            subst hmp
            exact ⟨v1, v2, _, ev1, ev2⟩
    | field _ | construct _ _ _ | ptr _ _ =>
      simp [World.matchPattern, matchPatternWith] at hmp

private theorem evalExprN_let_tuple2_inv {world : World F} {d : Nat}
    {locals : Environment F Nat} {n1 n2 : String} {e1 e2 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.letValue (.tuple [.bind n1, .bind n2]) e1 e2) h r h') :
    ∃ v1 v2 hm, EvalExprN world d [] locals e1 h (.tuple [v1, v2]) hm ∧
      EvalExprN world d [] ((n1, v1) :: (n2, v2) :: locals) e2 hm r h' := by
  cases ev with
  | letValue ev1 hmp ev2 =>
    rename_i v _ _
    cases v with
    | tuple vs =>
      cases vs with
      | nil => simp [World.matchPattern, matchPatternWith] at hmp
      | cons v1 tl1 =>
        cases tl1 with
        | nil => simp [World.matchPattern, matchPatternWith] at hmp
        | cons v2 tl2 =>
          cases tl2 with
          | cons _ _ => simp [World.matchPattern, matchPatternWith] at hmp
          | nil =>
            simp [World.matchPattern, matchPatternWith, matchListWith] at hmp
            subst hmp
            exact ⟨v1, v2, _, ev1, ev2⟩
    | field _ | construct _ _ _ | ptr _ _ =>
      simp [World.matchPattern, matchPatternWith] at hmp

private theorem evalExprN_array8_inv {world : World F} {d : Nat}
    {locals : Environment F Nat} {e0 e1 e2 e3 e4 e5 e6 e7 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.array [e0, e1, e2, e3, e4, e5, e6, e7]) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 h1 h2 h3 h4 h5 h6 h7,
      EvalExprN world d [] locals e0 h v0 h1 ∧
      EvalExprN world d [] locals e1 h1 v1 h2 ∧
      EvalExprN world d [] locals e2 h2 v2 h3 ∧
      EvalExprN world d [] locals e3 h3 v3 h4 ∧
      EvalExprN world d [] locals e4 h4 v4 h5 ∧
      EvalExprN world d [] locals e5 h5 v5 h6 ∧
      EvalExprN world d [] locals e6 h6 v6 h7 ∧
      EvalExprN world d [] locals e7 h7 v7 h' ∧
      r = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] := by
  cases ev with
  | array hs =>
    cases hs with | cons ev0 hs1 =>
    cases hs1 with | cons ev1 hs2 =>
    cases hs2 with | cons ev2 hs3 =>
    cases hs3 with | cons ev3 hs4 =>
    cases hs4 with | cons ev4 hs5 =>
    cases hs5 with | cons ev5 hs6 =>
    cases hs6 with | cons ev6 hs7 =>
    cases hs7 with | cons ev7 hs8 =>
    cases hs8
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, rfl⟩

omit [Field F] [DecidableEq F] in
private theorem evalRhs_word1 {P : Program} {ρ : Env} {w : IxCC.Src.Width}
    {wop : IxCC.Src.WordOp} {a : Arg} {n : Nat}
    (ha : a.eval ρ = some (.lit (.nat n)))
    (har : wop.arity = 1) (hndec : wop.isDecision = false)
    (hrng : wop = .ofNat ∨ n < w.size) :
    IxCC.Fir.evalRhs P ρ (.prim (.word w wop) [a]) = .ok (.lit (.nat (wop.eval w n 0).val)) := by
  simp only [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, ha, Option.map,
    IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.wordSem,
    har, hndec, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hcond : ((wop == .ofNat) || decide (n < w.size)) = true := by
    rcases hrng with rfl | hlt
    · simp
    · simp [hlt]
  simp [hcond]

omit [Field F] [DecidableEq F] in
private theorem evalRhs_word2' {P : Program} {ρ : Env} {w : IxCC.Src.Width}
    {wop : IxCC.Src.WordOp} {a b : Arg} {na nb : Nat}
    (ha : a.eval ρ = some (.lit (.nat na))) (hb : b.eval ρ = some (.lit (.nat nb)))
    (har : wop.arity = 2) (hndec : wop.isDecision = false)
    (hna : na < w.size) (hnb : nb < w.size) :
    IxCC.Fir.evalRhs P ρ (.prim (.word w wop) [a, b]) = .ok (.lit (.nat (wop.eval w na nb).val)) := by
  simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, ha, hb,
    IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.wordSem,
    har, hndec, hna, hnb]

/-! ### Convenience `tArgE` wrappers for numeric/word operands -/

private theorem eval_tArgE_w32 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {a : Arg}
    {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hu32Tier : lp.tier = .u32 ∨ lp.tier = .u64)
    (ha : tArgE { P, cert, feat := scanFeatures P, sched } vm a .w32 st = .ok (e, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h')
    (hrng : ∀ n, a.eval ρ = some (.lit (.nat n)) → n < U32.base) :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ isU32Word n w ∧ Heap.Extends h h' := by
  obtain ⟨v, hav, htvr, ext⟩ := eval_tArgE_word fc ww rfl (fun _ => hu32Tier) ha hdem henv ev
    (fun v hv => by
      cases v with
      | lit l => cases l with | nat n => exact hrng n hv | str _ => trivial
      | erased | ctor _ _ => trivial)
  obtain ⟨n, hnw, rfl⟩ := TVR_w32_inv htvr
  exact ⟨n, hav, hnw, ext⟩

private theorem eval_tArgE_w64 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {a : Arg}
    {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hu64 : lp.tier = .u64)
    (ha : tArgE { P, cert, feat := scanFeatures P, sched } vm a .w64 st = .ok (e, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h') :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ isU64Val n w ∧ Heap.Extends h h' := by
  -- Notice: `eval_tArgE_word` on `.w64` NEVER uses `hTarget`! Wait: check `eval_coerceE_word`!
  -- In `eval_coerceE_word` with `toR = .w64`, every source rep (`.nat`, `.w8`, `.w16`, `.w32`,
  -- `.w64`, `.obj`) produces a value `< U64.base` directly, so `hTarget` is never queried!
  -- Wait: for `.lit (.nat n)` with `target = .w64`, `tArgE` checks `n < 2^64` directly!
  -- Thus we can discharge `hTarget` for `.w64`? Wait: `eval_tArgE_word` requires `hTarget`
  -- syntactically; let's check if we need a bound or if `eval_coerceE_word` uses `hTarget` on `.w64`!
  -- Indeed `eval_coerceE_word` NEVER calls `hTarget` when `toR = .w64`! Let's prove via `eval_tArgE_word`
  -- using `hu64` only when `eval_tArgE_w64` has no bound needed? Wait: `CoerceTargetOkWord .w64`
  -- has `n < U64.base`. Let's discharge it directly in 10 lines or simplify `CoerceTargetOkWord .w64`!
  -- WAIT: In `CoerceTargetOkWord`, `toR = .w64` is ALSO NEVER USED in `eval_coerceE_word`!
  -- So `CoerceTargetOkWord .w64 v` can literally be `True`! Let's verify right below!
  obtain ⟨v, hav, htvr, ext⟩ := eval_tArgE_word fc ww rfl (fun _ => Or.inr hu64) ha hdem henv ev
    (fun _ _ => trivial)
  obtain ⟨n, hnw, rfl⟩ := TVR_w64_inv htvr
  exact ⟨n, hav, hnw, ext⟩

private theorem eval_tArgE_natLimit {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {a : Arg}
    {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hu32Tier : (∃ p ∈ vm, p.2.2 = .w32) → lp.tier = .u32 ∨ lp.tier = .u64)
    (ha : tArgE { P, cert, feat := scanFeatures P, sched } vm a (.nat natLimit) st = .ok (e, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h') :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ n < natLimit ∧ w = .field (n : F) ∧ Heap.Extends h h' := by
  obtain ⟨v, hav, htvr, ext⟩ := eval_tArgE_word fc ww rfl
    (fun h32 => hu32Tier (h32.resolve_left (by decide))) ha hdem henv ev
    (fun v _ => by
      cases v with
      | lit l => cases l with | nat n => exact fun _ hlt => absurd hlt (Nat.lt_irrefl _) | str _ => trivial
      | erased | ctor _ _ => trivial)
  cases htvr with
  | nat hlt => exact ⟨_, hav, by simpa using hlt, rfl, ext⟩

private theorem eval_tArgE_w8 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {a : Arg}
    {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hu32Tier : (∃ p ∈ vm, p.2.2 = .w32) → lp.tier = .u32 ∨ lp.tier = .u64)
    (ha : tArgE { P, cert, feat := scanFeatures P, sched } vm a .w8 st = .ok (e, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h')
    (hrng : ∀ n, a.eval ρ = some (.lit (.nat n)) → n < 256) :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ n < 256 ∧ w = .field (n : F) ∧ Heap.Extends h h' := by
  obtain ⟨v, hav, htvr, ext⟩ := eval_tArgE_word fc ww rfl
    (fun h32 => hu32Tier (h32.resolve_left (by decide))) ha hdem henv ev
    (fun v hv => by
      cases v with
      | lit l => cases l with | nat n => exact hrng n hv | str _ => trivial
      | erased | ctor _ _ => trivial)
  cases htvr with
  | w8 hlt => exact ⟨_, hav, hlt, rfl, ext⟩

private theorem eval_tArgE_w16 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {a : Arg}
    {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hu32Tier : (∃ p ∈ vm, p.2.2 = .w32) → lp.tier = .u32 ∨ lp.tier = .u64)
    (ha : tArgE { P, cert, feat := scanFeatures P, sched } vm a .w16 st = .ok (e, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h')
    (hrng : ∀ n, a.eval ρ = some (.lit (.nat n)) → n < 65536) :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ n < 65536 ∧ w = .field (n : F) ∧ Heap.Extends h h' := by
  obtain ⟨v, hav, htvr, ext⟩ := eval_tArgE_word fc ww rfl
    (fun h32 => hu32Tier (h32.resolve_left (by decide))) ha hdem henv ev
    (fun v hv => by
      cases v with
      | lit l => cases l with | nat n => exact hrng n hv | str _ => trivial
      | erased | ctor _ _ => trivial)
  cases htvr with
  | w16 hlt => exact ⟨_, hav, hlt, rfl, ext⟩

private theorem eval_tArgE_w32_of_TypedLower.argIsW32Var {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F}
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {a : Arg}
    {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (his : TypedLower.argIsW32Var vm a = true)
    (ha : tArgE { P, cert, feat := scanFeatures P, sched } vm a .w32 st = .ok (e, st'))
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h') :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ isU32Word n w ∧ Heap.Extends h h' := by
  cases a with
  | var x =>
    unfold TypedLower.argIsW32Var at his
    cases hl : vm.lookup x with
    | none => simp [hl] at his
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      cases rx <;> simp [hl] at his
      unfold tArgE tArgRaw at ha
      simp only [hl, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at ha
      rw [coerceE_same ha] at ev
      have hraw : tArgRaw { P, cert, feat := scanFeatures P, sched } vm (.var x) st = .ok ((vE nx, .w32), st) := by
        simp [tArgRaw, hl, pure, StateT.pure, Except.pure]
      obtain ⟨v, hav, htvr, ext⟩ := TypedBackward.eval_tArgRaw hraw henv ev
      obtain ⟨n, hnw, rfl⟩ := TVR_w32_inv htvr
      exact ⟨n, hav, hnw, ext⟩
  | lit _ | erased => simp [TypedLower.argIsW32Var] at his

/-! ### Complete `.w32` Backward Soundness (`eval_tPrimE_w32_sound_N`) -/

set_option maxHeartbeats 800000 in
/-- Complete backward soundness of `TypedLower.tPrimE` for ALL `.w32` (`UInt32`) primitives:
`add`, `sub`, `mul`, `div`, `mod`, `land`, `lor`, `xor`, `shiftLeft`, `shiftRight`,
`complement`, `neg`, `ofNat`, `toNat`, and `convert` to all 4 widths. -/
theorem eval_tPrimE_w32_sound_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap}
    {wop : IxCC.Src.WordOp} {as : List Arg} {target : Rep}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hu32Tier : lp.tier = .u32 ∨ lp.tier = .u64)
    (hargsOk : WordArgsOk .w32 wop ρ as)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm (.word .w32 wop) as target st = .ok (res, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w32 wop) as) = .ok v →
      CoerceTargetOkWord target v) :
    ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w32 wop) as) = .ok v ∧
      TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
  have lib := ww.u32Lib hu32Tier
  have u32 := u32Contracts_of_lib lib
  have hneNone : lp.tier ≠ .none := by rcases hu32Tier with h32 | h64 <;> simp [*]
  have hbc := ww.lw.byteCheck hneNone
  unfold tPrimE at hprim
  cases wop with
  | add =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::add" = "UInt32::add" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨hsumW, rfl⟩ := lib.add na nb wa wb h2 w0 hm hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat ((na + nb) % U32.base)), ?_, .w32 hsumW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | sub =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::sub" = "UInt32::sub" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨hsubW, rfl⟩ := lib.sub na nb wa wb h2 w0 hm hnaW hnbW cal.toEvalFn
      have hsubEq : (na + U32.base - nb) % U32.base = (U32.base - nb + na) % U32.base := by
        have hnbLt : nb < 2 ^ 32 := isU32Word_lt hnbW; unfold U32.base; congr 1; omega
      rw [hsubEq] at hsubW
      refine ⟨.lit (.nat ((U32.base - nb + na) % U32.base)), ?_, .w32 hsubW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | mul =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "u32_mul" = Lower.qualified "u32_mul" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨rfl, hmulW⟩ := TypedBackward.eval_u32_mul fc u32 (hasU32Mul ww.lw (hdem3.needU32Mul rfl))
        hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat ((na * nb) % U32.base)), ?_, .w32 hmulW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | div =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "u32_div" = Lower.qualified "u32_div" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨rfl, hdivW⟩ := TypedGadgets.eval_u32_div fc hbc u32
        (ww.lw.hasSplit32_24 (hdem3.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem3.needCheckU24 rfl)))
        (ww.lw.hasCheckU56 (Or.inl (hdem3.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem3.needSubBorrow56 rfl))
        (ww.lw.hasMul56 (hdem3.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem3.needDivMod56 rfl))
        (hasU32Div ww.lw (hdem3.needU32Div rfl)) hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat (na / nb)), ?_, .w32 hdivW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | mod =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "u32_mod" = Lower.qualified "u32_mod" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨rfl, hmodW⟩ := TypedGadgets.eval_u32_mod fc hbc u32
        (ww.lw.hasSplit32_24 (hdem3.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem3.needCheckU24 rfl)))
        (ww.lw.hasCheckU56 (Or.inl (hdem3.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem3.needSubBorrow56 rfl))
        (ww.lw.hasMul56 (hdem3.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem3.needDivMod56 rfl))
        (hasU32Mod ww.lw (hdem3.needU32Mod rfl)) hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat (na % nb)), ?_, .w32 hmodW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | land =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::and" = "UInt32::and" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨handW, rfl⟩ := lib.and na nb wa wb h2 w0 hm hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat (na &&& nb)), ?_, .w32 handW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | lor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::or" = "UInt32::or" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨horW, rfl⟩ := lib.or na nb wa wb h2 w0 hm hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat (na ||| nb)), ?_, .w32 horW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | xor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::xor" = "UInt32::xor" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨hxorW, rfl⟩ := lib.xor na nb wa wb h2 w0 hm hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat (na ^^^ nb)), ?_, .w32 hxorW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | shiftLeft =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "u32_shl" = Lower.qualified "u32_shl" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨rfl, hshlW⟩ := TypedBackward.eval_u32_shl fc hbc u32
        (ww.lw.hasSplit32_24 (hdem3.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem3.needCheckU24 rfl)))
        (ww.lw.hasCheckU56 (Or.inl (hdem3.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem3.needSubBorrow56 rfl))
        (ww.lw.hasMul56 (hdem3.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem3.needDivMod56 rfl))
        (ww.lw.hasPow56Loop (hdem3.needPow56 rfl)) (ww.lw.hasPow56 (hdem3.needPow56 rfl))
        (hasU32Mul ww.lw (hdem3.needU32Mul rfl)) (hasU32Shl ww.lw (hdem3.needU32Shl rfl))
        hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat ((na <<< (nb % 32)) % U32.base)), ?_, .w32 hshlW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | shiftRight =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "u32_shr" = Lower.qualified "u32_shr" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨rfl, hshrW⟩ := TypedGadgets.eval_u32_shr fc hbc u32
        (ww.lw.hasSplit32_24 (hdem3.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem3.needCheckU24 rfl)))
        (ww.lw.hasCheckU56 (Or.inl (hdem3.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem3.needSubBorrow56 rfl))
        (ww.lw.hasMul56 (hdem3.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem3.needDivMod56 rfl))
        (ww.lw.hasPow56Loop (hdem3.needPow56 rfl)) (ww.lw.hasPow56 (hdem3.needPow56 rfl))
        (hasU32Shr ww.lw (hdem3.needU32Shr rfl)) hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat (na >>> (nb % 32))), ?_, .w32 hshrW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | complement =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := hleM.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "u32_complement" = Lower.qualified "u32_complement" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, h1, _, eva, cal⟩ := TypedBackward.evalExprN_call1_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨rfl, hcompW⟩ := TypedGadgets.eval_u32_complement fc u32
        (hasU32Comp ww.lw (hdem2.needU32Comp rfl)) hnaW cal.toEvalFn
      have hxorEq : (U32.base - 1) ^^^ na = U32.base - 1 - na :=
        allOnes_xor_eq_sub (k := 32) (isU32Word_lt hnaW)
      rw [← hxorEq] at hcompW
      refine ⟨.lit (.nat ((U32.base - 1) ^^^ na)), ?_, .w32 hcompW, ext1⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
        evalRhs_word1 (P := P) (w := .w32) haEv rfl rfl (Or.inr (isU32Word_lt hnaW))
    · exact False.elim (tLift_throw_false hprim)
  | neg =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, Lower.litE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::sub" = "UInt32::sub" from rfl,
        show qualifyName "UInt32::from_field" = "UInt32::from_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map, Nat.cast_zero] at ev0
      obtain ⟨_, wz, wa, h1, h2, _, evz, eva, csub⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨_, vz0, h0, _, evLit, cff⟩ := TypedBackward.evalExprN_call1_inv evz
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evLit
      obtain ⟨zn, hznLt, hzfEq, hznW, rfl⟩ := lib.from_field _ _ _ _ cff.toEvalFn
      have hzn0 : zn = 0 := (fc.natCast_inj56 (by unfold natLimit; omega) (lt_trans hznLt (by decide))
        (by simpa using Value.field.inj hzfEq)).symm
      subst hzn0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨hnegW, rfl⟩ := lib.sub 0 na wz wa h2 w0 hm hznW hnaW csub.toEvalFn
      simp only [Nat.zero_add] at hnegW
      refine ⟨.lit (.nat ((U32.base - na) % U32.base)), ?_, .w32 hnegW, ext1⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
        evalRhs_word1 (P := P) (w := .w32) haEv rfl rfl (Or.inr (isU32Word_lt hnaW))
    · exact False.elim (tLift_throw_false hprim)
  | ofNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · cases a with
      | lit l =>
        cases l with
        | nat n =>
          dsimp only at hprim
          refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hprim hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          obtain ⟨hw0, rfl⟩ := eval_u32LitExpr fc lib ev0
          refine ⟨.lit (.nat (n % U32.base)), ?_, .w32 hw0, Heap.Extends.refl _⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
            evalRhs_word1 (P := P) (w := .w32) (a := .lit (.nat n)) rfl rfl rfl (Or.inl rfl)
        | str s =>
          dsimp only [TypedLower.argIsW64Var, TypedLower.argIsW32Var, Bool.false_eq_true, ↓reduceIte] at hprim
          obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
          obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
          obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
          have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
          have hdem1 := hleM.trans hdem2
          refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "u32_of_field" = Lower.qualified "u32_of_field" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
          obtain ⟨_, wa, h1, _, eva, cal⟩ := TypedBackward.evalExprN_call1_inv ev0
          obtain ⟨na, haEv, _, _, _⟩ := eval_tArgE_natLimit fc ww (fun _ => hu32Tier) hxa hdem1 henv eva
          cases haEv
      | var x =>
        dsimp only at hprim
        by_cases h64 : TypedLower.argIsW64Var vm (.var x) = true
        · simp only [h64, ↓reduceIte] at hprim
          obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
          obtain ⟨e32, s2, hco32, hcoT⟩ := bind_ok_inv hprim
          have hdem2 := (TypedBackward.coerceE_spec hcoT).1.demand.trans hdem
          have hdem1 := (TypedBackward.coerceE_spec hco32).1.demand.trans hdem2
          have hu64 : lp.tier = .u64 := by
            unfold coerceE at hco32
            simp only [show (Rep.w64 == Rep.w32) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hco32
            obtain ⟨_, sa, hma, hco32'⟩ := bind_ok_inv hco32
            have hsa := tMark_ok_inv hma; subst hsa
            obtain ⟨_, sb, hfb, hco32''⟩ := bind_ok_inv hco32'
            obtain ⟨_, rfl⟩ := tFreshLocal_ok_inv hfb
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco32''
            obtain ⟨_, rfl⟩ := hco32''
            exact TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered (hdem2.needU64Bitwise rfl)
          refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hcoT hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          obtain ⟨na, haEv, hres, ext⟩ := eval_coerceE_w64_to_w32_mod ww hco32 hdem2 ev0
            (Q := fun n => (Arg.var x).eval ρ = some (.lit (.nat n)))
            (fun w1 hm1 ev1 => eval_tArgE_w64 fc ww hu64 hxa hdem1 henv ev1)
          refine ⟨.lit (.nat (na % U32.base)), ?_, .w32 hres, ext⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
            evalRhs_word1 (P := P) (w := .w32) haEv rfl rfl (Or.inl rfl)
        · simp only [h64, Bool.false_eq_true, ↓reduceIte] at hprim
          by_cases h32 : TypedLower.argIsW32Var vm (.var x) = true
          · simp only [h32, ↓reduceIte] at hprim
            obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
            refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w32_of_TypedLower.argIsW32Var h32 hxa henv ev0
            rw [← Nat.mod_eq_of_lt (isU32Word_lt hnaW)] at hnaW
            refine ⟨.lit (.nat (na % U32.base)), ?_, .w32 hnaW, ext⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
              evalRhs_word1 (P := P) (w := .w32) haEv rfl rfl (Or.inl rfl)
          · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hprim
            obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
            obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
            obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
            have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
            have hdem1 := hleM.trans hdem2
            refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            simp only [callE, qualifyExprF, qualifyExpr,
              show qualifyName "u32_of_field" = Lower.qualified "u32_of_field" from rfl,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
            obtain ⟨_, wa, h1, _, eva, cal⟩ := TypedBackward.evalExprN_call1_inv ev0
            obtain ⟨na, haEv, hnaLt, rfl, ext⟩ :=
              eval_tArgE_natLimit fc ww (fun _ => hu32Tier) hxa hdem1 henv eva
            obtain ⟨rfl, hres⟩ := TypedGadgets.eval_u32_of_field fc u32
              (hasU32OfField ww.lw (hdem2.needU32OfField rfl)) hnaLt cal.toEvalFn
            refine ⟨.lit (.nat (na % U32.base)), ?_, .w32 hres, ext⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
              evalRhs_word1 (P := P) (w := .w32) haEv rfl rfl (Or.inl rfl)
      | erased =>
        dsimp only [TypedLower.argIsW64Var, TypedLower.argIsW32Var, Bool.false_eq_true, ↓reduceIte] at hprim
        obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
        obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
        obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
        have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem1 := hleM.trans hdem2
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [callE, qualifyExprF, qualifyExpr,
          show qualifyName "u32_of_field" = Lower.qualified "u32_of_field" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
        obtain ⟨_, wa, h1, _, eva, _⟩ := TypedBackward.evalExprN_call1_inv ev0
        obtain ⟨_, haEv, _, _, _⟩ := eval_tArgE_natLimit fc ww (fun _ => hu32Tier) hxa hdem1 henv eva
        cases haEv
    · exact False.elim (tLift_throw_false hprim)
  | toNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      change EvalExprN world dDepth [] locals (qualifyExprF F (u32ToFieldE' xa)) h w0 hm at ev0
      simp only [u32ToFieldE', callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
        show qualifyName "UInt32::compact" = "UInt32::compact" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, vc, h1, _, evC, calCf⟩ := TypedBackward.evalExprN_call1_inv ev0
      obtain ⟨_, wa, h0, _, eva, calC⟩ := TypedBackward.evalExprN_call1_inv evC
      obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨rfl, rfl⟩ := lib.compact na wa h0 vc h1 hnaW calC.toEvalFn
      obtain ⟨rfl, rfl⟩ := lib.compact_field _ h1 w0 hm calCf.toEvalFn
      have hnaLt : na < min (2 ^ 32) natLimit := lt_min (isU32Word_lt hnaW) (lt_trans (isU32Word_lt hnaW) (by decide))
      refine ⟨.lit (.nat na), ?_, .nat hnaLt, ext⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word1 (P := P) (w := .w32) haEv rfl rfl (Or.inr (isU32Word_lt hnaW))
    · exact False.elim (tLift_throw_false hprim)
  | convert w' =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      cases w' with
      | w8 =>
        have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hprim hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [callE, qualifyExprF, qualifyExpr,
          show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
          show qualifyName "UInt32::to_bytes" = "UInt32::to_bytes" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
        obtain ⟨_, vi, h2, _, evi, cu8⟩ := TypedBackward.evalExprN_call1_inv ev0
        obtain ⟨vs, evtb, hget⟩ := evalExprN_index_inv evi
        obtain ⟨_, wa, h1, _, eva, ctb⟩ := TypedBackward.evalExprN_call1_inv evtb
        obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        obtain ⟨rfl, rfl⟩ := lib.to_bytes na wa h1 (.tuple vs) h2 hnaW ctb.toEvalFn
        obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, hvsEq⟩ := hnaW
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ h2 w0 hm cu8.toEvalFn
        have hmod : U32.pack b0 b1 b2 b3 % 256 = b0 := by unfold U32.pack; omega
        have hpackLt : U32.pack b0 b1 b2 b3 < U32.base := U32.pack_lt hb0 hb1 hb2 hb3
        rw [← hmod] at hb0 ⊢
        refine ⟨.lit (.nat (U32.pack b0 b1 b2 b3 % 256)), ?_, .w8 hb0, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w32) (wop := .convert .w8) haEv rfl rfl (Or.inr hpackLt)
      | w16 =>
        obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hprim
        obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
        have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [Lower.letE, Lower.addE, TypedLower.mulE, Lower.litE, callE, vE, qualifyExprF, qualifyExpr,
          Lower.qualifyPat,
          show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
          show qualifyName "UInt32::to_bytes" = "UInt32::to_bytes" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev0
        obtain ⟨vtb, h1, evtb, evAdd⟩ := evalExprN_let_bind_inv ev0
        obtain ⟨_, wa, h0, _, eva, ctb⟩ := TypedBackward.evalExprN_call1_inv evtb
        obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem2 henv eva
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        obtain ⟨rfl, rfl⟩ := lib.to_bytes na wa h0 vtb h1 hnaW ctb.toEvalFn
        obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hnaW
        obtain ⟨vl, vr, h2, evL, evR, hadd⟩ := evalExprN_binary_inv evAdd
        obtain ⟨_, vi0, h1', _, evi0, cu0⟩ := TypedBackward.evalExprN_call1_inv evL
        obtain ⟨vs0, evt0, hg0⟩ := evalExprN_index_inv evi0
        obtain ⟨hl0, rfl⟩ := evalExprN_var_inv evt0
        simp at hl0; subst hl0
        simp at hg0; subst hg0
        obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ vl h2 cu0.toEvalFn
        obtain ⟨v256, vhi, h3, ev256, evHi, hmul⟩ := evalExprN_binary_inv evR
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
        obtain ⟨_, vi1, h2', _, evi1, cu1⟩ := TypedBackward.evalExprN_call1_inv evHi
        obtain ⟨vs1, evt1, hg1⟩ := evalExprN_index_inv evi1
        obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evt1
        simp at hl1; subst hl1
        simp at hg1; subst hg1
        obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ vhi _ cu1.toEvalFn
        simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
        simp only [evalBinOp, Except.ok.injEq] at hadd; subst hadd
        have hmod : U32.pack b0 b1 b2 b3 % 65536 = b0 + 256 * b1 := by unfold U32.pack; omega
        have hlt16 : U32.pack b0 b1 b2 b3 % 65536 < 65536 := by omega
        have hcast : ((b0 : F) + (256 : Nat) * (b1 : F)) = ((U32.pack b0 b1 b2 b3 % 65536 : Nat) : F) := by
          rw [hmod]; push_cast; ring
        rw [hcast]
        refine ⟨.lit (.nat (U32.pack b0 b1 b2 b3 % 65536)), ?_, .w16 hlt16, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w32) (wop := .convert .w16) haEv rfl rfl (Or.inr (U32.pack_lt hb0 hb1 hb2 hb3))
      | w32 =>
        have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hprim hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv ev0
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        refine ⟨.lit (.nat na), ?_, .w32 hnaW, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w32) (wop := .convert .w32) haEv rfl rfl (Or.inr (isU32Word_lt hnaW))
      | w64 =>
        obtain ⟨e64, s2, hco64, hcoT⟩ := bind_ok_inv hprim
        have hdem2 := (TypedBackward.coerceE_spec hcoT).1.demand.trans hdem
        have hdem1 := (TypedBackward.coerceE_spec hco64).1.demand.trans hdem2
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hcoT hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        exact eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco64 hdem2 ev0
          (fun w1 hm1 ev1 => by
            obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv ev1
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            refine ⟨.lit (.nat na), ?_, .w32 hnaW, ext⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
              evalRhs_word1 (P := P) (w := .w32) (wop := .convert .w64) haEv rfl rfl (Or.inr (isU32Word_lt hnaW)))
          (fun _ _ => trivial)
    · exact False.elim (tLift_throw_false hprim)
  | decEq | decLt | decLe | clz64 | mulWideLo | mulWideHi | divWideQ | divWideR
  | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
    dsimp only at hprim
    exact False.elim (tLift_throw_false hprim)

/-! ### Complete `.w64` Backward Soundness (`eval_tPrimE_w64_sound_N`) -/

set_option maxHeartbeats 1200000 in
/-- Complete backward soundness of `TypedLower.tPrimE` for ALL `.w64` (`UInt64`) primitives:
`add`, `sub`, `mul`, `div`, `mod`, `land`, `lor`, `xor`, `shiftRight` (both fast `.lit 32` and
general `u64_shr`), `shiftLeft` (`u64_shl`), `complement`, `neg`, `ofNat`, `toNat`,
`mulWideLo`, `mulWideHi`, and `convert` to all 4 widths.
Needs ZERO `WordArgsOk` hypothesis because every `.w64` operand lowering enforces `< 2^64` directly! -/
theorem eval_tPrimE_w64_sound_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap}
    {wop : IxCC.Src.WordOp} {as : List Arg} {target : Rep}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hlocVm : Lower.AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm (.word .w64 wop) as target st = .ok (res, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w64 wop) as) = .ok v →
      CoerceTargetOkWord target v) :
    ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w64 wop) as) = .ok v ∧
      TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
  have localName_ne : ∀ {i j : Nat}, i ≠ j → Lower.localName i ≠ Lower.localName j :=
    fun hij heq => hij (Lower.localName_inj heq)
  unfold tPrimE at hprim
  dsimp only at hprim
  obtain ⟨_, s0, hm0, hprim⟩ := bind_ok_inv hprim
  have hs0 := tMark_ok_inv hm0; subst hs0
  have tierOf : ∀ {sx : TState}, TypedBackward.DemandLe { st with demand := { st.demand with needU64Bitwise := true } }.demand sx.demand →
      TypedBackward.DemandLe sx.demand lp.demand → lp.tier = .u64 :=
    fun h1 h2 => TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered
      (h2.needU64Bitwise (h1.needU64Bitwise rfl))
  cases wop with
  | add =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64Extra := ww.u64Extra hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::add" = "UInt64::add" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
      obtain ⟨ws, hsumW, hvsEq, rfl⟩ := u64Extra.add na nb wa wb h2 (.tuple vs) hm hnaW hnbW cal.toEvalFn
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((na + nb) % U64.base)), ?_, .w64 hsumW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | sub =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::sub_with_borrow" = "UInt64::sub_with_borrow" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
      obtain ⟨wd, hsubW, hvsEq, rfl⟩ := u64.sub_with_borrow na nb wa wb h2 (.tuple vs) hm hnaW hnbW cal.toEvalFn
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      have hsubEq : (na + U64.base - nb) % U64.base = (U64.base - nb + na) % U64.base := by
        have hnbLt : nb < 2 ^ 64 := isU64Val_lt hnbW; unfold U64.base; congr 1; omega
      rw [hsubEq] at hsubW
      refine ⟨.lit (.nat ((U64.base - nb + na) % U64.base)), ?_, .w64 hsubW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | mul =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::mul" = "UInt64::mul" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
      obtain ⟨wlo, whi, hloW, _, hvsEq, rfl⟩ := u64.mul na nb wa wb h2 (.tuple vs) hm hnaW hnbW cal.toEvalFn
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((na * nb) % U64.base)), ?_, .w64 hloW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | div =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hprim⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      obtain ⟨tx, s4, htx, hprim⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv htx
      obtain ⟨ty, s5, hty, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hty
      have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem5
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      have hneedDM : lp.demand.needU64DivMod = true := hdem5.needU64DivMod rfl
      have hnext : st.nextLocal ≤ s2.nextLocal :=
        Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.letE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev0
      obtain ⟨wa, h1, eva, evLetY⟩ := evalExprN_let_bind_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨wb, h2, evb, evMatch⟩ := evalExprN_let_bind_inv evLetY
      have henv1 := (henv.extend ext1).cons_unused (w := wa) (hlocVm.not_mem hnext)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 henv1 evb
      obtain ⟨vscr, h3, evScr, hbr⟩ := TypedBackward.evalExprN_match_lit_wild_inv evMatch
      simp only [callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::is_zero" = "UInt64::is_zero" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evScr
      obtain ⟨_, vty, h2', _, evTy, ciz⟩ := TypedBackward.evalExprN_call1_inv evScr
      obtain ⟨hlTy, rfl⟩ := evalExprN_var_inv evTy
      simp at hlTy; subst hlTy
      obtain ⟨rfl, rfl⟩ := u64.is_zero nb wb _ vscr h3 hnbW ciz.toEvalFn
      rcases hbr with ⟨h1Eq, evZero⟩ | ⟨h1Ne, evDiv⟩
      · have hnb0 : nb = 0 := by
          by_contra hne
          simp only [hne, ↓reduceIte, Value.field.injEq] at h1Eq
          have := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
            (show ((0 : Nat) : F) = ((1 : Nat) : F) by simp [h1Eq])
          omega
        subst hnb0
        simp only [callE, Lower.litE, qualifyExprF, qualifyExpr,
          show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map, Nat.cast_zero] at evZero
        obtain ⟨_, v0, h3', _, evLit0, cff⟩ := TypedBackward.evalExprN_call1_inv evZero
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evLit0
        obtain ⟨zn, hznLt, hzf, hznW, rfl⟩ := u64.from_field _ _ _ _ cff.toEvalFn
        have hzn0 : zn = 0 := (fc.natCast_inj56 (by unfold natLimit; omega) hznLt
          (by simpa using Value.field.inj hzf)).symm
        subst hzn0
        refine ⟨.lit (.nat (na / 0)), ?_, .w64 (by simpa using hznW), ext1.trans ext2⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word2' (P := P) (w := .w64) (wop := .div) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
      · have hnbNe0 : nb ≠ 0 := by
          intro h0; subst h0; simp at h1Ne
        simp only [callE, vE, qualifyExprF, qualifyExpr,
          show qualifyName "w_divmod" = Lower.qualified "w_divmod" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evDiv
        obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv evDiv
        obtain ⟨_, vtx, vty', h2a, h2b, _, evTx, evTy', cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
        obtain ⟨hlTx, rfl⟩ := evalExprN_var_inv evTx
        have hneTxTy : (Lower.localName (s2.nextLocal + 1) == Lower.localName s2.nextLocal) = false :=
          beq_false_of_ne (localName_ne (by omega))
        simp [hneTxTy] at hlTx; subst hlTx
        obtain ⟨hlTy', rfl⟩ := evalExprN_var_inv evTy'
        simp at hlTy'; subst hlTy'
        obtain ⟨_, wq, wr, hqW, _, hvsEq, rfl⟩ := eval_w_divmod fc.toFieldCompatible u64 (hasWAdd ww.lw hneedDM)
          (hasWDivmod ww.lw hneedDM) hnaW hnbW cdm.toEvalFn
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        refine ⟨.lit (.nat (na / nb)), ?_, .w64 hqW, ext1.trans ext2⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | mod =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hprim⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      obtain ⟨tx, s4, htx, hprim⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv htx
      obtain ⟨ty, s5, hty, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hty
      have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem5
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      have hneedDM : lp.demand.needU64DivMod = true := hdem5.needU64DivMod rfl
      have hnext : st.nextLocal ≤ s2.nextLocal :=
        Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.letE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev0
      obtain ⟨wa, h1, eva, evLetY⟩ := evalExprN_let_bind_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨wb, h2, evb, evMatch⟩ := evalExprN_let_bind_inv evLetY
      have henv1 := (henv.extend ext1).cons_unused (w := wa) (hlocVm.not_mem hnext)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 henv1 evb
      obtain ⟨vscr, h3, evScr, hbr⟩ := TypedBackward.evalExprN_match_lit_wild_inv evMatch
      simp only [callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::is_zero" = "UInt64::is_zero" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evScr
      obtain ⟨_, vty, h2', _, evTy, ciz⟩ := TypedBackward.evalExprN_call1_inv evScr
      obtain ⟨hlTy, rfl⟩ := evalExprN_var_inv evTy
      simp at hlTy; subst hlTy
      obtain ⟨rfl, rfl⟩ := u64.is_zero nb wb _ vscr h3 hnbW ciz.toEvalFn
      have hneTxTy : (Lower.localName (s2.nextLocal + 1) == Lower.localName s2.nextLocal) = false :=
        beq_false_of_ne (localName_ne (by omega))
      rcases hbr with ⟨h1Eq, evZero⟩ | ⟨h1Ne, evMod⟩
      · have hnb0 : nb = 0 := by
          by_contra hne
          simp only [hne, ↓reduceIte, Value.field.injEq] at h1Eq
          have := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
            (show ((0 : Nat) : F) = ((1 : Nat) : F) by simp [h1Eq])
          omega
        subst hnb0
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evZero
        obtain ⟨hlTx, rfl⟩ := evalExprN_var_inv evZero
        simp [hneTxTy] at hlTx; subst hlTx
        refine ⟨.lit (.nat (na % 0)), ?_, .w64 (by simpa using hnaW), ext1.trans ext2⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word2' (P := P) (w := .w64) (wop := .mod) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
      · have hnbNe0 : nb ≠ 0 := by
          intro h0; subst h0; simp at h1Ne
        simp only [callE, vE, qualifyExprF, qualifyExpr,
          show qualifyName "w_divmod" = Lower.qualified "w_divmod" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evMod
        obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv evMod
        obtain ⟨_, vtx, vty', h2a, h2b, _, evTx, evTy', cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
        obtain ⟨hlTx, rfl⟩ := evalExprN_var_inv evTx
        simp [hneTxTy] at hlTx; subst hlTx
        obtain ⟨hlTy', rfl⟩ := evalExprN_var_inv evTy'
        simp at hlTy'; subst hlTy'
        obtain ⟨_, wq, wr, _, hrW, hvsEq, rfl⟩ := eval_w_divmod fc.toFieldCompatible u64 (hasWAdd ww.lw hneedDM)
          (hasWDivmod ww.lw hneedDM) hnaW hnbW cdm.toEvalFn
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        refine ⟨.lit (.nat (na % nb)), ?_, .w64 hrW, ext1.trans ext2⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | land =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::and" = "UInt64::and" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
      obtain ⟨handW, rfl⟩ := u64.and na nb wa wb h2 w0 hm hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat (na &&& nb)), ?_, .w64 handW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | lor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::or" = "UInt64::or" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
      obtain ⟨horW, rfl⟩ := u64.or na nb wa wb h2 w0 hm hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat (na ||| nb)), ?_, .w64 horW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | xor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::xor" = "UInt64::xor" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
      obtain ⟨hxorW, rfl⟩ := u64.xor na nb wa wb h2 w0 hm hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat (na ^^^ nb)), ?_, .w64 hxorW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | shiftRight =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      have hGen : ∀ {s1' : TState},
          (tArgE { P, cert, feat := scanFeatures P, sched } vm b .w64 >>= fun xb =>
           (fun s => .ok ((), { s with demand := { s.demand with needU64Shr := true, needDivMod56 := true, needPow56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
           coerceE { P, cert, feat := scanFeatures P, sched } .w64 target (callE "u64_shr" [xa, xb])) s1' = .ok (res, st') →
          TypedBackward.DemandLe { st with demand := { st.demand with needU64Bitwise := true } }.demand s1'.demand →
          (∀ w1 h1, EvalExprN world dDepth [] locals (qualifyExprF F xa) h w1 h1 →
            ∃ na, a.eval ρ = some (.lit (.nat na)) ∧ isU64Val na w1 ∧ Heap.Extends h h1) →
          ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w64 .shiftRight) [a, b]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro s1' hrem hle01' hxaEval
        obtain ⟨xb, s2, hxb, hrem⟩ := bind_ok_inv hrem
        obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hrem
        simp only [Except.ok.injEq, Prod.mk.injEq] at hm3
        obtain ⟨_, rfl⟩ := hm3
        have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needU64Shr := true, needDivMod56 := true, needPow56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
          constructor <;> intro hd <;> first | exact hd | rfl
        have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem2 := hleM.trans hdem3
        have hu64 := tierOf (hle01'.trans (TypedBackward.tArgE_spec hxb).1.demand) hdem2
        have hneNone : lp.tier ≠ .none := by simp [hu64]
        have lib := ww.u32Lib (Or.inr hu64)
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [callE, qualifyExprF, qualifyExpr,
          show qualifyName "u64_shr" = Lower.qualified "u64_shr" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
        obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
        obtain ⟨na, haEv, hnaW, ext1⟩ := hxaEval wa h1 eva
        obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
        obtain ⟨rfl, hshrW⟩ := eval_u64_shr fc (ww.lw.byteCheck hneNone) lib
          (ww.lw.hasSplit32_24 (hdem3.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem3.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem3.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem3.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem3.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem3.needDivMod56 rfl))
          (ww.lw.hasPow56Loop (hdem3.needPow56 rfl)) (ww.lw.hasPow56 (hdem3.needPow56 rfl))
          (hasU64Shr ww.lw (hdem3.needU64Shr rfl)) hnaW hnbW cal.toEvalFn
        refine ⟨.lit (.nat (na >>> (nb % 64))), ?_, .w64 hshrW, ext1.trans ext2⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
          evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
      -- Split on `b = .lit (.nat 32)` vs general `b`
      split at hprim
      · obtain ⟨tmp, s2, htmp, hprim⟩ := bind_ok_inv hprim
        obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv htmp
        obtain ⟨z0, s3, hz0, hco⟩ := bind_ok_inv hprim
        obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hz0
        have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
        have lib := ww.u32Lib (Or.inr hu64)
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [Lower.letE, callE, Lower.litE, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
          show qualifyName "UInt8::from_fields" = "UInt8::from_fields" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
          Nat.cast_zero] at ev0
        obtain ⟨wa, h1, eva, evLetZ⟩ := evalExprN_let_bind_inv ev0
        obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
        obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩ := hnaW
        obtain ⟨vz0, _, h2, evZ0, evArr⟩ := evalExprN_let_tuple2_wild_inv evLetZ
        obtain ⟨_, v0a, v0b, h1a, h1b, _, ev0a, ev0b, cz0⟩ := TypedBackward.evalExprN_call2_inv evZ0
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0a
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0b
        obtain ⟨hzTup, rfl, _⟩ := lib.u8_from_fields _ _ _ _ _ cz0.toEvalFn
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hzTup
        obtain ⟨rfl, _⟩ := hzTup
        obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, _, _, _, _, _, _, _,
          er0, er1, er2, er3, er4, er5, er6, er7, rfl⟩ := evalExprN_array8_inv evArr
        have hneTmpZ0 : (Lower.localName (s1.nextLocal + 1) == Lower.localName s1.nextLocal) = false :=
          beq_false_of_ne (localName_ne (by omega))
        have idxTmp : ∀ {i} {vi} {ha hb},
            EvalExprN world dDepth []
              ((Lower.localName (s1.nextLocal + 1), Value.field 0) ::
               (Lower.localName s1.nextLocal, Value.tuple
                 [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
                  .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F)]) :: locals)
              (.index (.var (Lower.localName s1.nextLocal)) i) ha vi hb →
            ([Value.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
              .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F)] :
              List (SourceValue F))[i]? = some vi ∧ hb = ha := by
          intro i vi ha hb evi
          obtain ⟨vs, evv, hg⟩ := evalExprN_index_inv evi
          obtain ⟨hl, rfl⟩ := evalExprN_var_inv evv
          simp [hneTmpZ0] at hl; subst hl
          exact ⟨hg, rfl⟩
        obtain ⟨hg0, rfl⟩ := idxTmp er0; simp at hg0; subst hg0
        obtain ⟨hg1, rfl⟩ := idxTmp er1; simp at hg1; subst hg1
        obtain ⟨hg2, rfl⟩ := idxTmp er2; simp at hg2; subst hg2
        obtain ⟨hg3, rfl⟩ := idxTmp er3; simp at hg3; subst hg3
        obtain ⟨hl4, rfl⟩ := evalExprN_var_inv er4; simp at hl4; subst hl4
        obtain ⟨hl5, rfl⟩ := evalExprN_var_inv er5; simp at hl5; subst hl5
        obtain ⟨hl6, rfl⟩ := evalExprN_var_inv er6; simp at hl6; subst hl6
        obtain ⟨hl7, rfl⟩ := evalExprN_var_inv er7; simp at hl7; subst hl7
        have hshr32 : U64.pack a0 a1 a2 a3 a4 a5 a6 a7 >>> (32 % 64) = U64.pack a4 a5 a6 a7 0 0 0 0 := by
          rw [show (32 : Nat) % 64 = 32 from rfl, u64_pack_split32,
            u64_shr_ge32 (U32.pack_lt ha0 ha1 ha2 ha3) (Nat.le_refl 32)]
          simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one]
          unfold U64.pack U32.pack; omega
        have hresW : isU64Val (U64.pack a0 a1 a2 a3 a4 a5 a6 a7 >>> (32 % 64))
            (.tuple [.field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F),
                     .field 0, .field 0, .field 0, .field 0]) := by
          refine ⟨a4, a5, a6, a7, 0, 0, 0, 0, ha4, ha5, ha6, ha7, by decide, by decide, by decide, by decide,
            hshr32, ?_⟩
          simp
        refine ⟨.lit (.nat (U64.pack a0 a1 a2 a3 a4 a5 a6 a7 >>> (32 % 64))), ?_, .w64 hresW, ext1⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
          evalRhs_word2' (P := P) (w := .w64) haEv (b := .lit (.nat 32)) rfl rfl rfl
            (U64.pack_lt ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7) (by decide)
      · have hprim' : (tArgE { P, cert, feat := scanFeatures P, sched } vm b .w64 >>= fun xb =>
            (fun s => .ok ((), { s with demand := { s.demand with needU64Shr := true, needDivMod56 := true, needPow56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
            coerceE { P, cert, feat := scanFeatures P, sched } .w64 target (callE "u64_shr" [xa, xb])) s1 = .ok (res, st') := hprim
        have hu64' : lp.tier = .u64 := by
          obtain ⟨xb, s2, hxb, hrem⟩ := bind_ok_inv hprim'
          obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hrem
          simp only [Except.ok.injEq, Prod.mk.injEq] at hm3
          obtain ⟨_, rfl⟩ := hm3
          have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needU64Shr := true, needDivMod56 := true, needPow56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
            constructor <;> intro hd <;> first | exact hd | rfl
          exact tierOf ((TypedBackward.tArgE_spec hxa).1.demand.trans (TypedBackward.tArgE_spec hxb).1.demand)
            (hleM.trans ((TypedBackward.coerceE_spec hco).1.demand.trans hdem))
        have hdem1' : TypedBackward.DemandLe s1.demand lp.demand := by
          obtain ⟨xb, s2, hxb, hrem⟩ := bind_ok_inv hprim'
          obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hrem
          simp only [Except.ok.injEq, Prod.mk.injEq] at hm3
          obtain ⟨_, rfl⟩ := hm3
          have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needU64Shr := true, needDivMod56 := true, needPow56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
            constructor <;> intro hd <;> first | exact hd | rfl
          exact (TypedBackward.tArgE_spec hxb).1.demand.trans
            (hleM.trans ((TypedBackward.coerceE_spec hco).1.demand.trans hdem))
        exact hGen hprim' (TypedBackward.tArgE_spec hxa).1.demand
          (fun w1 h1 ev1 => eval_tArgE_w64 fc ww hu64' hxa hdem1' henv ev1)
    · exact False.elim (tLift_throw_false hprim)
  | shiftLeft =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have hneNone : lp.tier ≠ .none := by simp [hu64]
      have lib := ww.u32Lib (Or.inr hu64)
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "u64_shl" = Lower.qualified "u64_shl" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
      obtain ⟨rfl, hshlW⟩ := eval_u64_shl fc (ww.lw.byteCheck hneNone) lib
        (ww.lw.hasSplit32_24 (hdem3.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem3.needCheckU24 rfl)))
        (ww.lw.hasCheckU56 (Or.inl (hdem3.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem3.needSubBorrow56 rfl))
        (ww.lw.hasMul56 (hdem3.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem3.needDivMod56 rfl))
        (ww.lw.hasPow56Loop (hdem3.needPow56 rfl)) (ww.lw.hasPow56 (hdem3.needPow56 rfl))
        (hasU32Mul ww.lw (hdem3.needU32Mul rfl)) (hasU64Shl ww.lw (hdem3.needU64Shl rfl))
        hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat ((na <<< (nb % 64)) % U64.base)), ?_, .w64 hshlW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | complement =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨tmp, s2, htmp, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv htmp
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have lib := ww.u32Lib (Or.inr hu64)
      have u64Extra := ww.u64Extra hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.letE, Lower.subE, Lower.litE, callE, vE, qualifyExprF, qualifyExpr,
        Lower.qualifyPat,
        show qualifyName "UInt64::from_fields" = "UInt64::from_fields" from rfl,
        show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev0
      obtain ⟨wa, h1, eva, evCall⟩ := evalExprN_let_bind_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩ := hnaW
      obtain ⟨_, varr, h2, _, evArr, cff⟩ := TypedBackward.evalExprN_call1_inv evCall
      obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, _, _, _, _, _, _, _,
        er0, er1, er2, er3, er4, er5, er6, er7, rfl⟩ := evalExprN_array8_inv evArr
      have subByte : ∀ {i bi : Nat} {ri : SourceValue F} {ha hb},
          ([Value.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
            .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F)] :
            List (SourceValue F))[i]? = some (.field (bi : F)) →
          bi < 256 →
          EvalExprN world dDepth []
            ((Lower.localName s1.nextLocal, Value.tuple
              [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
               .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F)]) :: locals)
            (.binary .sub (.literal ((255 : Nat) : F))
              (.call "UInt8::to_field" (some []) [.index (.var (Lower.localName s1.nextLocal)) i]))
            ha ri hb →
          ri = .field (((255 - bi : Nat) : F)) ∧ hb = ha := by
        intro i bi ri ha hb hget hbi evSub
        obtain ⟨v255, vu, hm0, ev255, evu, hsub⟩ := evalExprN_binary_inv evSub
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev255
        obtain ⟨_, vi, hm1, _, evi, cu8⟩ := TypedBackward.evalExprN_call1_inv evu
        obtain ⟨vs, evv, hg⟩ := evalExprN_index_inv evi
        obtain ⟨hl, rfl⟩ := evalExprN_var_inv evv
        simp at hl; subst hl
        rw [hget] at hg; simp at hg; subst hg
        obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ _ _ cu8.toEvalFn
        simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
        exact ⟨by rw [← Nat.cast_sub (by omega : bi ≤ 255)], rfl⟩
      obtain ⟨rfl, rfl⟩ := subByte (i := 0) (bi := a0) rfl ha0 er0
      obtain ⟨rfl, rfl⟩ := subByte (i := 1) (bi := a1) rfl ha1 er1
      obtain ⟨rfl, rfl⟩ := subByte (i := 2) (bi := a2) rfl ha2 er2
      obtain ⟨rfl, rfl⟩ := subByte (i := 3) (bi := a3) rfl ha3 er3
      obtain ⟨rfl, rfl⟩ := subByte (i := 4) (bi := a4) rfl ha4 er4
      obtain ⟨rfl, rfl⟩ := subByte (i := 5) (bi := a5) rfl ha5 er5
      obtain ⟨rfl, rfl⟩ := subByte (i := 6) (bi := a6) rfl ha6 er6
      obtain ⟨rfl, rfl⟩ := subByte (i := 7) (bi := a7) rfl ha7 er7
      obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
        he0, he1, he2, he3, he4, he5, he6, he7, _, hresW, rfl⟩ :=
        u64Extra.from_fields _ _ _ _ _ _ _ _ _ _ _ cff.toEvalFn
      have hinj : ∀ {x y : Nat}, x < 256 → y < 256 → (Value.field (x : F) : SourceValue F) = Value.field (y : F) → x = y :=
        fun hx hy hfeq => fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega) (Value.field.inj hfeq)
      have eq0 := hinj (by omega) hc0 he0; subst eq0
      have eq1 := hinj (by omega) hc1 he1; subst eq1
      have eq2 := hinj (by omega) hc2 he2; subst eq2
      have eq3 := hinj (by omega) hc3 he3; subst eq3
      have eq4 := hinj (by omega) hc4 he4; subst eq4
      have eq5 := hinj (by omega) hc5 he5; subst eq5
      have eq6 := hinj (by omega) hc6 he6; subst eq6
      have eq7 := hinj (by omega) hc7 he7; subst eq7
      have hcompEq : U64.pack (255 - a0) (255 - a1) (255 - a2) (255 - a3)
          (255 - a4) (255 - a5) (255 - a6) (255 - a7) =
          (2 ^ 64 - 1) ^^^ U64.pack a0 a1 a2 a3 a4 a5 a6 a7 := by
        rw [u64_complement_pack ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7,
          allOnes_xor_eq_sub (k := 64) (U64.pack_lt ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7)]
        rfl
      rw [hcompEq] at hresW
      refine ⟨.lit (.nat ((2 ^ 64 - 1) ^^^ U64.pack a0 a1 a2 a3 a4 a5 a6 a7)), ?_, .w64 hresW, ext1⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
        evalRhs_word1 (P := P) (w := .w64) (wop := .complement) haEv rfl rfl (Or.inr (U64.pack_lt ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7))
    · exact False.elim (tLift_throw_false hprim)
  | neg =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, Lower.litE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::sub_with_borrow" = "UInt64::sub_with_borrow" from rfl,
        show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map, Nat.cast_zero] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, wz, wa, h1, h2, _, evz, eva, csub⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨_, vz0, h0, _, evLit, cff⟩ := TypedBackward.evalExprN_call1_inv evz
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evLit
      obtain ⟨zn, hznLt, hzf, hznW, rfl⟩ := u64.from_field _ _ _ _ cff.toEvalFn
      have hzn0 : zn = 0 := (fc.natCast_inj56 (by unfold natLimit; omega) hznLt
        (by simpa using Value.field.inj hzf)).symm
      subst hzn0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨wd, hnegW, hvsEq, rfl⟩ := u64.sub_with_borrow 0 na wz wa h2 (.tuple vs) hm hznW hnaW csub.toEvalFn
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp only [Nat.zero_add] at hnegW
      refine ⟨.lit (.nat ((U64.base - na) % U64.base)), ?_, .w64 hnegW, ext1⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
        evalRhs_word1 (P := P) (w := .w64) haEv rfl rfl (Or.inr (isU64Val_lt hnaW))
    · exact False.elim (tLift_throw_false hprim)
  | ofNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · cases a with
      | lit l =>
        cases l with
        | nat n =>
          dsimp only at hprim
          have hu64 := tierOf (TypedBackward.DemandLe.refl _) ((TypedBackward.coerceE_spec hprim).1.demand.trans hdem)
          have u64Extra := ww.u64Extra hu64
          refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hprim hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          obtain ⟨hw0, rfl⟩ := eval_u64LitExpr fc u64Extra ev0
          refine ⟨.lit (.nat (n % U64.base)), ?_, .w64 hw0, Heap.Extends.refl _⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
            evalRhs_word1 (P := P) (w := .w64) (a := .lit (.nat n)) rfl rfl rfl (Or.inl rfl)
        | str s =>
          dsimp only [TypedLower.argIsW64Var, Bool.false_eq_true, ↓reduceIte] at hprim
          obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
          have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
          have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
          refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
          obtain ⟨_, wa, h1, _, eva, _⟩ := TypedBackward.evalExprN_call1_inv ev0
          obtain ⟨_, haEv, _, _, _⟩ := eval_tArgE_natLimit fc ww (fun _ => Or.inr hu64) hxa hdem1 henv eva
          cases haEv
      | var x =>
        dsimp only at hprim
        by_cases h64 : TypedLower.argIsW64Var vm (.var x) = true
        · simp only [h64, ↓reduceIte] at hprim
          obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
          have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
          have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
          refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv ev0
          rw [← Nat.mod_eq_of_lt (isU64Val_lt hnaW)] at hnaW
          refine ⟨.lit (.nat (na % U64.base)), ?_, .w64 hnaW, ext⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
            evalRhs_word1 (P := P) (w := .w64) haEv rfl rfl (Or.inl rfl)
        · simp only [h64, Bool.false_eq_true, ↓reduceIte] at hprim
          obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
          have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
          have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
          have u64 := ww.lw.u64 hu64
          refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
          obtain ⟨_, wa, h1, _, eva, cff⟩ := TypedBackward.evalExprN_call1_inv ev0
          obtain ⟨na, haEv, hnaLt, rfl, ext⟩ :=
            eval_tArgE_natLimit fc ww (fun _ => Or.inr hu64) hxa hdem1 henv eva
          obtain ⟨m, hmLt, hfeq, hu, rfl⟩ := u64.from_field _ _ _ _ cff.toEvalFn
          have hnm : na = m := fc.natCast_inj56 hnaLt hmLt (Value.field.inj hfeq)
          subst hnm
          rw [← Nat.mod_eq_of_lt (lt_trans hnaLt (by decide) : na < U64.base)] at hu
          refine ⟨.lit (.nat (na % U64.base)), ?_, .w64 hu, ext⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
            evalRhs_word1 (P := P) (w := .w64) haEv rfl rfl (Or.inl rfl)
      | erased =>
        dsimp only [TypedLower.argIsW64Var, Bool.false_eq_true, ↓reduceIte] at hprim
        obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
        have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [callE, qualifyExprF, qualifyExpr,
          show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
        obtain ⟨_, wa, h1, _, eva, _⟩ := TypedBackward.evalExprN_call1_inv ev0
        obtain ⟨_, haEv, _, _, _⟩ := eval_tArgE_natLimit fc ww (fun _ => Or.inr hu64) hxa hdem1 henv eva
        cases haEv
    · exact False.elim (tLift_throw_false hprim)
  | toNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      by_cases ht64 : target = .w64
      · subst ht64
        simp only [beq_self_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at hprim
        obtain ⟨rfl, rfl⟩ := hprim
        have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem
        obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem henv ev
        refine ⟨.lit (.nat na), ?_, .w64 hnaW, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word1 (P := P) (w := .w64) haEv rfl rfl (Or.inr (isU64Val_lt hnaW))
      · have hne : (target == .w64) = false := beq_false_of_ne ht64
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hprim
        have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
        have u64 := ww.lw.u64 hu64
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hprim hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [callE, qualifyExprF, qualifyExpr,
          show qualifyName "UInt64::to_field" = "UInt64::to_field" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
        obtain ⟨_, wa, h1, _, eva, ctf⟩ := TypedBackward.evalExprN_call1_inv ev0
        obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
        obtain ⟨hnLt, rfl, rfl⟩ := u64.to_field na wa h1 w0 hm hnaW ctf.toEvalFn
        refine ⟨.lit (.nat na), ?_, .nat (by simpa using hnLt), ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word1 (P := P) (w := .w64) haEv rfl rfl (Or.inr (isU64Val_lt hnaW))
    · exact False.elim (tLift_throw_false hprim)
  | mulWideLo =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::mul" = "UInt64::mul" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
      obtain ⟨wlo, whi, hloW, _, hvsEq, rfl⟩ := u64.mul na nb wa wb h2 (.tuple vs) hm hnaW hnbW cal.toEvalFn
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((na * nb) % U64.base)), ?_, .w64 hloW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | mulWideHi =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::mul" = "UInt64::mul" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
      obtain ⟨wlo, whi, _, hhiW, hvsEq, rfl⟩ := u64.mul na nb wa wb h2 (.tuple vs) hm hnaW hnbW cal.toEvalFn
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((na * nb) / U64.base)), ?_, .w64 hhiW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | convert w' =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      cases w' with
      | w8 =>
        have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
        have lib := ww.u32Lib (Or.inr hu64)
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hprim hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [callE, qualifyExprF, qualifyExpr,
          show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
        obtain ⟨_, vi, h1, _, evi, cu8⟩ := TypedBackward.evalExprN_call1_inv ev0
        obtain ⟨vs, eva, hget⟩ := evalExprN_index_inv evi
        obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
        obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, hvsEq⟩ := hnaW
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ _ _ cu8.toEvalFn
        have hmod : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 256 = b0 := by unfold U64.pack; omega
        have hpackLt : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 < U64.base :=
          U64.pack_lt hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
        rw [← hmod] at hb0 ⊢
        refine ⟨.lit (.nat (U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 256)), ?_, .w8 hb0, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w64) (wop := .convert .w8) haEv rfl rfl (Or.inr hpackLt)
      | w16 =>
        obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hprim
        obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
        have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
        have lib := ww.u32Lib (Or.inr hu64)
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [Lower.letE, Lower.addE, TypedLower.mulE, Lower.litE, callE, vE, qualifyExprF, qualifyExpr,
          Lower.qualifyPat,
          show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev0
        obtain ⟨wa, h1, eva, evAdd⟩ := evalExprN_let_bind_inv ev0
        obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
        obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := hnaW
        obtain ⟨vl, vr, h2, evL, evR, hadd⟩ := evalExprN_binary_inv evAdd
        obtain ⟨_, vi0, h1', _, evi0, cu0⟩ := TypedBackward.evalExprN_call1_inv evL
        obtain ⟨vs0, evt0, hg0⟩ := evalExprN_index_inv evi0
        obtain ⟨hl0, rfl⟩ := evalExprN_var_inv evt0
        simp at hl0; subst hl0
        simp at hg0; subst hg0
        obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ _ _ cu0.toEvalFn
        obtain ⟨v256, vhi, h3, ev256, evHi, hmul⟩ := evalExprN_binary_inv evR
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
        obtain ⟨_, vi1, h2', _, evi1, cu1⟩ := TypedBackward.evalExprN_call1_inv evHi
        obtain ⟨vs1, evt1, hg1⟩ := evalExprN_index_inv evi1
        obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evt1
        simp at hl1; subst hl1
        simp at hg1; subst hg1
        obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ _ _ cu1.toEvalFn
        simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
        simp only [evalBinOp, Except.ok.injEq] at hadd; subst hadd
        have hmod : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 65536 = b0 + 256 * b1 := by unfold U64.pack; omega
        have hlt16 : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 65536 < 65536 := by omega
        have hcast : ((b0 : F) + (256 : Nat) * (b1 : F)) =
            ((U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 65536 : Nat) : F) := by
          rw [hmod]; push_cast; ring
        rw [hcast]
        refine ⟨.lit (.nat (U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 65536)), ?_, .w16 hlt16, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w64) (wop := .convert .w16) haEv rfl rfl
            (Or.inr (U64.pack_lt hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7))
      | w32 =>
        obtain ⟨e32, s2, hco32, hcoT⟩ := bind_ok_inv hprim
        have hdem2 := (TypedBackward.coerceE_spec hcoT).1.demand.trans hdem
        have hdem1 := (TypedBackward.coerceE_spec hco32).1.demand.trans hdem2
        have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hcoT hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        obtain ⟨na, haEv, hres, ext⟩ := eval_coerceE_w64_to_w32_mod ww hco32 hdem2 ev0
          (Q := fun n => a.eval ρ = some (.lit (.nat n)) ∧ n < U64.base)
          (fun w1 hm1 ev1 => by
            obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv ev1
            exact ⟨na, ⟨haEv, isU64Val_lt hnaW⟩, hnaW, ext1⟩)
        refine ⟨.lit (.nat (na % U32.base)), ?_, .w32 hres, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
          evalRhs_word1 (P := P) (w := .w64) (wop := .convert .w32) haEv.1 rfl rfl (Or.inr haEv.2)
      | w64 =>
        have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hprim hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv ev0
        refine ⟨.lit (.nat na), ?_, .w64 hnaW, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w64) (wop := .convert .w64) haEv rfl rfl (Or.inr (isU64Val_lt hnaW))
    · exact False.elim (tLift_throw_false hprim)
  | decEq | decLt | decLe | clz64 | divWideQ | divWideR
  | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
    dsimp only at hprim
    exact False.elim (tLift_throw_false hprim)

/-! ### Complete `.w8` Backward Soundness (`eval_tPrimE_w8_sound_N`) -/

private theorem tArgRaw_w32_mem {cx : TCx} {vm : TVarMap} {a : Arg} {st st' : TState}
    {ea : Lower.Expr} {ra : Rep}
    (hraw : tArgRaw cx vm a st = .ok ((ea, ra), st')) (hra : ra = .w32) :
    ∃ p ∈ vm, p.2.2 = .w32 := by
  cases a with
  | var x =>
    unfold tArgRaw at hraw
    cases hl : vm.lookup x with
    | none => simp only [hl] at hraw; exact False.elim (tLift_throw_false hraw)
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hraw
      subst hra
      have hmem : ∀ (l : TVarMap), l.lookup x = some (nx, .w32) → (x, (nx, .w32)) ∈ l := by
        intro l; induction l with
        | nil => intro h; cases h
        | cons p tl ih =>
          rcases p with ⟨k, v⟩
          simp only [List.lookup]
          split
          · next heq =>
            intro h; simp only [Option.some.injEq] at h
            have hk : x = k := beq_iff_eq.mp heq
            subst hk h; exact List.mem_cons_self ..
          · intro h; exact List.mem_cons_of_mem _ (ih h)
      exact ⟨(x, (nx, .w32)), hmem vm hl, rfl⟩
  | lit l =>
    cases l with
    | nat n =>
      unfold tArgRaw at hraw
      by_cases hlt : n < natLimit
      · simp only [hlt, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at hraw
        obtain ⟨⟨_, rfl⟩, _⟩ := hraw; cases hra
      · simp only [hlt, ↓reduceIte] at hraw; exact False.elim (tLift_throw_false hraw)
    | str s =>
      unfold tArgRaw at hraw
      obtain ⟨_, _, _, hraw⟩ := bind_ok_inv hraw
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
      obtain ⟨⟨_, rfl⟩, _⟩ := hraw; cases hra
  | erased =>
    unfold tArgRaw at hraw
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
    obtain ⟨⟨_, rfl⟩, _⟩ := hraw; cases hra

set_option maxHeartbeats 1200000 in
/-- Complete backward soundness of `TypedLower.tPrimE` for ALL `.w8` (`UInt8`) primitives:
`ofNat`, `toNat`, `add`, `sub`, `mul`, `div`, `mod`, `land`, `lor`, `xor`,
`shiftLeft`, `shiftRight`, `complement`, `neg`, and `convert` to all 4 widths. -/
theorem eval_tPrimE_w8_sound_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap}
    {wop : IxCC.Src.WordOp} {as : List Arg} {target : Rep}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hu32Tier : (wop.resultWidth .w8 = .w32 ∨ target = .w32 ∨ ∃ p ∈ vm, p.2.2 = .w32) →
      lp.tier = .u32 ∨ lp.tier = .u64)
    (hlocVm : Lower.AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (hargsOk : WordArgsOk .w8 wop ρ as)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm (.word .w8 wop) as target st = .ok (res, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w8 wop) as) = .ok v →
      CoerceTargetOkWord target v) :
    ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w8 wop) as) = .ok v ∧
      TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
  have localName_ne : ∀ {i j : Nat}, i ≠ j → Lower.localName i ≠ Lower.localName j :=
    fun hij heq => hij (Lower.localName_inj heq)
  have hu32Vm : (∃ p ∈ vm, p.2.2 = .w32) → lp.tier = .u32 ∨ lp.tier = .u64 :=
    fun hvm => hu32Tier (Or.inr (Or.inr hvm))
  have hu32Tgt : (Rep.w8 = .w32 ∨ target = .w32) → lp.tier = .u32 ∨ lp.tier = .u64 :=
    fun h32 => hu32Tier (Or.inr (Or.inl (h32.resolve_left (by decide))))
  unfold tPrimE at hprim
  cases wop with
  | ofNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · have hNonLit :
          (tArgRaw { P, cert, feat := scanFeatures P, sched } vm a >>= fun (ea, ra) =>
           coerceE { P, cert, feat := scanFeatures P, sched } ra (.nat natLimit) ea >>= fun xa =>
           if ra.isFieldNat && ra.fieldBound ≤ 256 then
             coerceE { P, cert, feat := scanFeatures P, sched } .w8 target xa
           else
             (fun s => .ok ((), { s with demand := { s.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
             coerceE { P, cert, feat := scanFeatures P, sched } .w8 target
               (.project (callE "divmod_256_56" [xa]) 1)) st = .ok (res, st') →
          ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w8 .ofNat) [a]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro hnl
        obtain ⟨⟨ea, ra⟩, s1, hraw, hnl⟩ := bind_ok_inv hnl
        obtain ⟨xa, s2, hcoNat, hnl⟩ := bind_ok_inv hnl
        by_cases hfast : (ra.isFieldNat && ra.fieldBound ≤ 256) = true
        · simp only [hfast, ↓reduceIte] at hnl
          have hdem2 := (TypedBackward.coerceE_spec hnl).1.demand.trans hdem
          refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hnl hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          have hQraw : ∀ w1 hm1, EvalExprN world dDepth [] locals (qualifyExprF F ea) h w1 hm1 →
              ∃ v, (a.eval ρ = some v ∧ ∀ n, v = .lit (.nat n) → n < 256) ∧
                TVR P cert (scanFeatures P) hm1 ra v w1 ∧ Heap.Extends h hm1 := by
            intro w1 hm1 ev1
            obtain ⟨v, hav, htvr, ext⟩ := TypedBackward.eval_tArgRaw hraw henv ev1
            have hlt256 : ∀ n, v = .lit (.nat n) → n < 256 := by
              intro n hvn; subst hvn
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
              cases htvr with
              | nat hlt =>
                simp only [Rep.fieldBound] at hfast
                omega
              | w8 hlt => exact hlt
              | w16 _ => simp [Rep.fieldBound] at hfast
              | _ => simp [Rep.isFieldNat] at hfast
            exact ⟨v, ⟨hav, hlt256⟩, htvr, ext⟩
          obtain ⟨v, ⟨hav, hlt256⟩, htvr, ext⟩ := eval_coerceE_word fc ww (Or.inr rfl)
            (fun h32 => hu32Vm (tArgRaw_w32_mem hraw (h32.resolve_right (by decide))))
            hcoNat hdem2 ev0 hQraw
            (fun v _ => by
              cases v with
              | lit l => cases l with | nat n => exact fun _ hlt => absurd hlt (Nat.lt_irrefl _) | str _ => trivial
              | erased | ctor _ _ => trivial)
          cases htvr with
          | nat hnaLt =>
            rename_i na
            have _ := hnaLt
            have hna256 : na < 256 := hlt256 na rfl
            refine ⟨.lit (.nat (na % 256)), ?_, by rw [Nat.mod_eq_of_lt hna256]; exact .w8 hna256, ext⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
              evalRhs_word1 (P := P) (w := .w8) (wop := .ofNat) hav rfl rfl (Or.inl rfl)
        · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hnl
          obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hnl
          simp only [Except.ok.injEq, Prod.mk.injEq] at hm3
          obtain ⟨_, rfl⟩ := hm3
          have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
            constructor <;> intro hd <;> first | exact hd | rfl
          have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
          have hdem2 := hleM.trans hdem3
          have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
            (by simp [hdem3.needDivMod56 rfl])
          refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "divmod_256_56" = Lower.qualified "divmod_256_56" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
          obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
          obtain ⟨_, wa, h1, _, eva, cdm⟩ := TypedBackward.evalExprN_call1_inv evCall
          obtain ⟨v, hav, htvr, ext⟩ := eval_coerceE_word fc ww (Or.inr rfl)
            (fun h32 => hu32Vm (tArgRaw_w32_mem hraw (h32.resolve_right (by decide))))
            hcoNat hdem2 eva (fun w1 hm1 ev1 => TypedBackward.eval_tArgRaw hraw henv ev1)
            (fun v _ => by
              cases v with
              | lit l => cases l with | nat n => exact fun _ hlt => absurd hlt (Nat.lt_irrefl _) | str _ => trivial
              | erased | ctor _ _ => trivial)
          cases htvr with
          | nat hnaLt =>
            rename_i na
            have hnaLim : na < natLimit := by simpa using hnaLt
            obtain ⟨rfl, hvsEq⟩ := TypedGadgets.eval_divmod_256_56 fc (ww.lw.byteCheck hneNone)
              (ww.lw.hasDivMod256_56 (hdem3.needDivMod56 rfl)) hnaLim cdm.toEvalFn
            simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
            refine ⟨.lit (.nat (na % 256)), ?_, .w8 (Nat.mod_lt na (by decide)), ext⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
              evalRhs_word1 (P := P) (w := .w8) (wop := .ofNat) hav rfl rfl (Or.inl rfl)
      cases a with
      | var _ | erased => exact hNonLit hprim
      | lit l =>
        cases l with
        | str _ => exact hNonLit hprim
        | nat n =>
          dsimp only at hprim
          refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          simp only [Lower.litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
          refine ⟨.lit (.nat (n % 256)), ?_, .w8 (Nat.mod_lt n (by decide)), Heap.Extends.refl _⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
            evalRhs_word1 (P := P) (w := .w8) (wop := .ofNat) (a := .lit (.nat n)) rfl rfl rfl (Or.inl rfl)
    · exact False.elim (tLift_throw_false hprim)
  | toNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      obtain ⟨na, haEv, hna256, rfl, ext⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv ev0
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      refine ⟨.lit (.nat na), ?_, .w8 hna256, ext⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word1 (P := P) (w := .w8) (wop := .toNat) haEv rfl rfl (Or.inr hna256)
    · exact False.elim (tLift_throw_false hprim)
  | add =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
        (by simp [hdem3.needDivMod56 rfl])
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.addE, Lower.litE, callE, qualifyExprF, qualifyExpr,
        show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, vsum, v256, h1, h2, _, evSum, ev256, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨wa, wb, h0, eva, evb, haddBin⟩ := evalExprN_binary_inv evSum
      obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnb256, rfl, ext2⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      simp only [evalBinOp, Except.ok.injEq] at haddBin; subst haddBin
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
      obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
        (ww.lw.hasDivModU8 (hdem3.needDivMod56 rfl))
        (a := na + nb) (b := 256) (by unfold TypedGadgets.fieldBound64; omega) (Nat.le_refl 256)
        (by simpa [Nat.cast_add] using cdm.toEvalFn)
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((na + nb) % 256)), ?_, .w8 (Nat.mod_lt _ (by decide)), ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
        evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
    · exact False.elim (tLift_throw_false hprim)
  | sub =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
        (by simp [hdem3.needDivMod56 rfl])
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.subE, Lower.addE, Lower.litE, callE, qualifyExprF, qualifyExpr,
        show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, vdiff, v256, h1, h2, _, evDiff, ev256, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨vadd, wb, h0, evAdd, evb, hsubBin⟩ := evalExprN_binary_inv evDiff
      obtain ⟨wa, v256a, h0a, eva, ev256a, haddBin⟩ := evalExprN_binary_inv evAdd
      obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256a
      simp only [evalBinOp, Except.ok.injEq] at haddBin; subst haddBin
      obtain ⟨nb, hbEv, hnb256, rfl, ext2⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      simp only [evalBinOp, Except.ok.injEq] at hsubBin; subst hsubBin
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
      have hcast : ((na : F) + ((256 : Nat) : F) - (nb : F)) = (((256 - nb + na : Nat) : F)) := by
        have : 256 - nb + na = (na + 256) - nb := by omega
        rw [this, Nat.cast_sub (by omega : nb ≤ na + 256), Nat.cast_add]
      obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
        (ww.lw.hasDivModU8 (hdem3.needDivMod56 rfl))
        (a := 256 - nb + na) (b := 256) (by unfold TypedGadgets.fieldBound64; omega) (Nat.le_refl 256)
        (by rw [hcast] at cdm; exact cdm.toEvalFn)
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((256 - nb + na) % 256)), ?_, .w8 (Nat.mod_lt _ (by decide)), ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
        evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
    · exact False.elim (tLift_throw_false hprim)
  | mul =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
        (by simp [hdem3.needDivMod56 rfl])
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [TypedLower.mulE, Lower.litE, callE, qualifyExprF, qualifyExpr,
        show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, vprod, v256, h1, h2, _, evProd, ev256, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨wa, wb, h0, eva, evb, hmulBin⟩ := evalExprN_binary_inv evProd
      obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnb256, rfl, ext2⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      simp only [evalBinOp, Except.ok.injEq] at hmulBin; subst hmulBin
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
      have hmulBound : na * nb < TypedGadgets.fieldBound64 := by
        have h1 : na * nb ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
        unfold TypedGadgets.fieldBound64; omega
      obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
        (ww.lw.hasDivModU8 (hdem3.needDivMod56 rfl)) hmulBound (Nat.le_refl 256)
        (by simpa [Nat.cast_mul] using cdm.toEvalFn)
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((na * nb) % 256)), ?_, .w8 (Nat.mod_lt _ (by decide)), ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
        evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
    · exact False.elim (tLift_throw_false hprim)
  | div =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      have hNonLit :
          (tArgE { P, cert, feat := scanFeatures P, sched } vm b .w8 >>= fun xb =>
           (fun s => .ok ((), { s with demand := { s.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tx =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun ty =>
           coerceE { P, cert, feat := scanFeatures P, sched } .w8 target
             (Lower.letE tx xa (Lower.letE ty xb
               (Lower.matchE (vE ty) [(.literal 0, Lower.litE 0), (.wildcard, .project (callE "divmod_u8" [vE tx, vE ty]) 0)])))) s1 = .ok (res, st') →
          ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w8 .div) [a, b]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro hnl
        obtain ⟨xb, s2, hxb, hnl⟩ := bind_ok_inv hnl
        obtain ⟨_, s3, hm3, hnl⟩ := bind_ok_inv hnl
        simp only [Except.ok.injEq, Prod.mk.injEq] at hm3; obtain ⟨_, rfl⟩ := hm3
        have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
          constructor <;> intro hd <;> first | exact hd | rfl
        obtain ⟨tx, s4, htx, hnl⟩ := bind_ok_inv hnl
        simp only [Except.ok.injEq, Prod.mk.injEq] at htx; obtain ⟨rfl, rfl⟩ := htx
        obtain ⟨ty, s5, hty, hco⟩ := bind_ok_inv hnl
        simp only [Except.ok.injEq, Prod.mk.injEq] at hty; obtain ⟨rfl, rfl⟩ := hty
        have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem2 := hleM.trans hdem5
        have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
          (by simp [hdem5.needDivMod56 rfl])
        have hnext : st.nextLocal ≤ s2.nextLocal :=
          Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
        refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [Lower.letE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
          Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev0
        obtain ⟨wa, h1, eva, evLetY⟩ := evalExprN_let_bind_inv ev0
        obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        obtain ⟨wb, h2, evb, evMatch⟩ := evalExprN_let_bind_inv evLetY
        obtain ⟨nb, hbEv, hnb256, rfl, ext2⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2
          ((henv.extend ext1).cons_unused (hlocVm.not_mem hnext)) evb
          (fun n hn => hargsOk (by decide) b (by simp) n hn)
        obtain ⟨vscr, h3, evScr, hbr⟩ := TypedBackward.evalExprN_match_lit_wild_inv evMatch
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScr
        obtain ⟨hlTy, rfl⟩ := evalExprN_var_inv evScr
        simp at hlTy; subst hlTy
        rcases hbr with ⟨hnb0F, evZero⟩ | ⟨hnbNe0F, evDiv⟩
        · have hnb0 : nb = 0 := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
            (by simpa using Value.field.inj hnb0F)
          subst hnb0
          simp only [Lower.litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Nat.cast_zero] at evZero
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evZero
          refine ⟨.lit (.nat (na / 0)), ?_,
            by rw [Nat.div_zero]; simpa using (TVR.w8 (n := 0) (by decide) : TVR P cert (scanFeatures P) _ .w8 _ _), ext1.trans ext2⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
            evalRhs_word2' (P := P) (w := .w8) (wop := .div) haEv hbEv rfl rfl hna256 hnb256
        · simp only [callE, vE, qualifyExprF, qualifyExpr,
            show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at evDiv
          obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv evDiv
          obtain ⟨_, vtx, vty', h2a, h2b, _, evTx, evTy', cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
          have hneTxTy : (Lower.localName (s2.nextLocal + 1) == Lower.localName s2.nextLocal) = false :=
            beq_false_of_ne (localName_ne (by omega))
          obtain ⟨hlTx, rfl⟩ := evalExprN_var_inv evTx
          simp [hneTxTy] at hlTx; subst hlTx
          obtain ⟨hlTy', rfl⟩ := evalExprN_var_inv evTy'
          simp at hlTy'; subst hlTy'
          obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
            (ww.lw.hasDivModU8 (hdem5.needDivMod56 rfl))
            (by unfold TypedGadgets.fieldBound64; omega) (by omega) cdm.toEvalFn
          simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          refine ⟨.lit (.nat (na / nb)), ?_, .w8 (lt_of_le_of_lt (Nat.div_le_self _ _) hna256), ext1.trans ext2⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
            evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
      cases b with
      | var _ | erased => exact hNonLit hprim
      | lit l =>
        cases l with
        | str _ => exact hNonLit hprim
        | nat k =>
          dsimp only at hprim
          have hk256 : k < 256 := hargsOk (by decide) (.lit (.nat k)) (by simp) k rfl
          have hmEq : k % 256 = k := Nat.mod_eq_of_lt hk256
          rw [hmEq] at hprim
          by_cases hk0 : k = 0
          · subst hk0
            simp only [beq_self_eq_true, ↓reduceIte] at hprim
            have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            simp only [Lower.seqE, Lower.litE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
              Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Nat.cast_zero] at ev0
            obtain ⟨_, h1, eva, ev0'⟩ := evalExprN_let_wildcard_inv ev0
            obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0'
            refine ⟨.lit (.nat (na / 0)), ?_,
              by rw [Nat.div_zero]; simpa using (TVR.w8 (n := 0) (by decide) : TVR P cert (scanFeatures P) _ .w8 _ _), ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
              evalRhs_word2' (P := P) (w := .w8) (wop := .div) haEv (b := .lit (.nat 0)) rfl rfl rfl hna256 hk256
          · have hk0B : (k == 0) = false := beq_false_of_ne hk0
            simp only [hk0B, Bool.false_eq_true, ↓reduceIte] at hprim
            by_cases hk1 : k = 1
            · subst hk1
              simp only [beq_self_eq_true, ↓reduceIte] at hprim
              have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
              refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
                (fun w0 hm ev0 => ?_) hTarget
              obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv ev0
                (fun n hn => hargsOk (by decide) a (by simp) n hn)
              refine ⟨.lit (.nat (na / 1)), ?_, by rw [Nat.div_one]; exact .w8 hna256, ext1⟩
              simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
                evalRhs_word2' (P := P) (w := .w8) (wop := .div) haEv (b := .lit (.nat 1)) rfl rfl rfl hna256 hk256
            · have hk1B : (k == 1) = false := beq_false_of_ne hk1
              simp only [hk1B, Bool.false_eq_true, ↓reduceIte] at hprim
              obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
              obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
              have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
              have hdem1 := hleM.trans hdem2
              have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
                (by simp [hdem2.needDivMod56 rfl])
              refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
                (fun w0 hm ev0 => ?_) hTarget
              simp only [callE, Lower.litE, qualifyExprF, qualifyExpr,
                show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
                Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
              obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
              obtain ⟨_, wa, vk, h1, h2, _, eva, evk, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
              obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
                (fun n hn => hargsOk (by decide) a (by simp) n hn)
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evk
              obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
                (ww.lw.hasDivModU8 (hdem2.needDivMod56 rfl))
                (by unfold TypedGadgets.fieldBound64; omega) (by omega) cdm.toEvalFn
              simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
              refine ⟨.lit (.nat (na / k)), ?_, .w8 (lt_of_le_of_lt (Nat.div_le_self _ _) hna256), ext1⟩
              simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
                evalRhs_word2' (P := P) (w := .w8) haEv (b := .lit (.nat k)) rfl rfl rfl hna256 hk256
    · exact False.elim (tLift_throw_false hprim)
  | mod =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      have hNonLit :
          (tArgE { P, cert, feat := scanFeatures P, sched } vm b .w8 >>= fun xb =>
           (fun s => .ok ((), { s with demand := { s.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tx =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun ty =>
           coerceE { P, cert, feat := scanFeatures P, sched } .w8 target
             (Lower.letE tx xa (Lower.letE ty xb
               (Lower.matchE (vE ty) [(.literal 0, vE tx), (.wildcard, .project (callE "divmod_u8" [vE tx, vE ty]) 1)])))) s1 = .ok (res, st') →
          ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w8 .mod) [a, b]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro hnl
        obtain ⟨xb, s2, hxb, hnl⟩ := bind_ok_inv hnl
        obtain ⟨_, s3, hm3, hnl⟩ := bind_ok_inv hnl
        simp only [Except.ok.injEq, Prod.mk.injEq] at hm3; obtain ⟨_, rfl⟩ := hm3
        have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
          constructor <;> intro hd <;> first | exact hd | rfl
        obtain ⟨tx, s4, htx, hnl⟩ := bind_ok_inv hnl
        simp only [Except.ok.injEq, Prod.mk.injEq] at htx; obtain ⟨rfl, rfl⟩ := htx
        obtain ⟨ty, s5, hty, hco⟩ := bind_ok_inv hnl
        simp only [Except.ok.injEq, Prod.mk.injEq] at hty; obtain ⟨rfl, rfl⟩ := hty
        have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem2 := hleM.trans hdem5
        have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
          (by simp [hdem5.needDivMod56 rfl])
        have hnext : st.nextLocal ≤ s2.nextLocal :=
          Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
        refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [Lower.letE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
          Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev0
        obtain ⟨wa, h1, eva, evLetY⟩ := evalExprN_let_bind_inv ev0
        obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        obtain ⟨wb, h2, evb, evMatch⟩ := evalExprN_let_bind_inv evLetY
        obtain ⟨nb, hbEv, hnb256, rfl, ext2⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2
          ((henv.extend ext1).cons_unused (hlocVm.not_mem hnext)) evb
          (fun n hn => hargsOk (by decide) b (by simp) n hn)
        obtain ⟨vscr, h3, evScr, hbr⟩ := TypedBackward.evalExprN_match_lit_wild_inv evMatch
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScr
        obtain ⟨hlTy, rfl⟩ := evalExprN_var_inv evScr
        simp at hlTy; subst hlTy
        have hneTxTy : (Lower.localName (s2.nextLocal + 1) == Lower.localName s2.nextLocal) = false :=
          beq_false_of_ne (localName_ne (by omega))
        rcases hbr with ⟨hnb0F, evZero⟩ | ⟨hnbNe0F, evMod⟩
        · have hnb0 : nb = 0 := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
            (by simpa using Value.field.inj hnb0F)
          subst hnb0
          simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evZero
          obtain ⟨hlTx, rfl⟩ := evalExprN_var_inv evZero
          simp [hneTxTy] at hlTx; subst hlTx
          refine ⟨.lit (.nat (na % 0)), ?_, by rw [Nat.mod_zero]; exact .w8 hna256, ext1.trans ext2⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
            evalRhs_word2' (P := P) (w := .w8) (wop := .mod) haEv hbEv rfl rfl hna256 hnb256
        · simp only [callE, vE, qualifyExprF, qualifyExpr,
            show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at evMod
          obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv evMod
          obtain ⟨_, vtx, vty', h2a, h2b, _, evTx, evTy', cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
          obtain ⟨hlTx, rfl⟩ := evalExprN_var_inv evTx
          simp [hneTxTy] at hlTx; subst hlTx
          obtain ⟨hlTy', rfl⟩ := evalExprN_var_inv evTy'
          simp at hlTy'; subst hlTy'
          obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
            (ww.lw.hasDivModU8 (hdem5.needDivMod56 rfl))
            (by unfold TypedGadgets.fieldBound64; omega) (by omega) cdm.toEvalFn
          simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          refine ⟨.lit (.nat (na % nb)), ?_, .w8 (lt_of_le_of_lt (Nat.mod_le _ _) hna256), ext1.trans ext2⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
            evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
      cases b with
      | var _ | erased => exact hNonLit hprim
      | lit l =>
        cases l with
        | str _ => exact hNonLit hprim
        | nat k =>
          dsimp only at hprim
          have hk256 : k < 256 := hargsOk (by decide) (.lit (.nat k)) (by simp) k rfl
          have hmEq : k % 256 = k := Nat.mod_eq_of_lt hk256
          rw [hmEq] at hprim
          by_cases hk0 : k = 0
          · subst hk0
            simp only [beq_self_eq_true, ↓reduceIte] at hprim
            have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv ev0
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            refine ⟨.lit (.nat (na % 0)), ?_, by rw [Nat.mod_zero]; exact .w8 hna256, ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
              evalRhs_word2' (P := P) (w := .w8) (wop := .mod) haEv (b := .lit (.nat 0)) rfl rfl rfl hna256 hk256
          · have hk0B : (k == 0) = false := beq_false_of_ne hk0
            simp only [hk0B, Bool.false_eq_true, ↓reduceIte] at hprim
            by_cases hk1 : k = 1
            · subst hk1
              simp only [beq_self_eq_true, ↓reduceIte] at hprim
              have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
              refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
                (fun w0 hm ev0 => ?_) hTarget
              simp only [Lower.seqE, Lower.litE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
                Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Nat.cast_zero] at ev0
              obtain ⟨_, h1, eva, ev0'⟩ := evalExprN_let_wildcard_inv ev0
              obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
                (fun n hn => hargsOk (by decide) a (by simp) n hn)
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0'
              refine ⟨.lit (.nat (na % 1)), ?_,
                by rw [Nat.mod_one]; simpa using (TVR.w8 (n := 0) (by decide) : TVR P cert (scanFeatures P) _ .w8 _ _), ext1⟩
              simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
                evalRhs_word2' (P := P) (w := .w8) (wop := .mod) haEv (b := .lit (.nat 1)) rfl rfl rfl hna256 hk256
            · have hk1B : (k == 1) = false := beq_false_of_ne hk1
              simp only [hk1B, Bool.false_eq_true, ↓reduceIte] at hprim
              obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
              obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
              have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
              have hdem1 := hleM.trans hdem2
              have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
                (by simp [hdem2.needDivMod56 rfl])
              refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
                (fun w0 hm ev0 => ?_) hTarget
              simp only [callE, Lower.litE, qualifyExprF, qualifyExpr,
                show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
                Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
              obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
              obtain ⟨_, wa, vk, h1, h2, _, eva, evk, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
              obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
                (fun n hn => hargsOk (by decide) a (by simp) n hn)
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evk
              obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
                (ww.lw.hasDivModU8 (hdem2.needDivMod56 rfl))
                (by unfold TypedGadgets.fieldBound64; omega) (by omega) cdm.toEvalFn
              simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
              refine ⟨.lit (.nat (na % k)), ?_, .w8 (lt_of_le_of_lt (Nat.mod_le _ _) hna256), ext1⟩
              simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
                evalRhs_word2' (P := P) (w := .w8) haEv (b := .lit (.nat k)) rfl rfl rfl hna256 hk256
    · exact False.elim (tLift_throw_false hprim)
  | land =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered (hdem3.needU64Bitwise rfl)
      have lib := ww.u32Lib (Or.inr hu64)
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
        show qualifyName "UInt8::raw_and" = "UInt8::raw_and" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, vr, h2, _, evR, cu8⟩ := TypedBackward.evalExprN_call1_inv ev0
      obtain ⟨_, wa, wb, h1, h1', _, eva, evb, cand⟩ := TypedBackward.evalExprN_call2_inv evR
      obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnb256, rfl, ext2⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨rfl, rfl⟩ := lib.u8_raw_and na nb h1' vr h2 hna256 hnb256 cand.toEvalFn
      obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ w0 hm cu8.toEvalFn
      refine ⟨.lit (.nat (na &&& nb)), ?_, .w8 (lt_of_le_of_lt Nat.and_le_left hna256), ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
    · exact False.elim (tLift_throw_false hprim)
  | lor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered (hdem3.needU64Bitwise rfl)
      have lib := ww.u32Lib (Or.inr hu64)
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
        show qualifyName "UInt8::raw_or" = "UInt8::raw_or" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, vr, h2, _, evR, cu8⟩ := TypedBackward.evalExprN_call1_inv ev0
      obtain ⟨_, wa, wb, h1, h1', _, eva, evb, cor⟩ := TypedBackward.evalExprN_call2_inv evR
      obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnb256, rfl, ext2⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨rfl, rfl⟩ := lib.u8_raw_or na nb h1' vr h2 hna256 hnb256 cor.toEvalFn
      obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ w0 hm cu8.toEvalFn
      refine ⟨.lit (.nat (na ||| nb)), ?_, .w8 (Nat.or_lt_two_pow (n := 8) hna256 hnb256), ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
    · exact False.elim (tLift_throw_false hprim)
  | xor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered (hdem3.needU64Bitwise rfl)
      have lib := ww.u32Lib (Or.inr hu64)
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
        show qualifyName "UInt8::raw_xor" = "UInt8::raw_xor" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, vr, h2, _, evR, cu8⟩ := TypedBackward.evalExprN_call1_inv ev0
      obtain ⟨_, wa, wb, h1, h1', _, eva, evb, cxor⟩ := TypedBackward.evalExprN_call2_inv evR
      obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnb256, rfl, ext2⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨rfl, rfl⟩ := lib.u8_raw_xor na nb h1' vr h2 hna256 hnb256 cxor.toEvalFn
      obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ w0 hm cu8.toEvalFn
      refine ⟨.lit (.nat (na ^^^ nb)), ?_, .w8 (Nat.xor_lt_two_pow (n := 8) hna256 hnb256), ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
    · exact False.elim (tLift_throw_false hprim)
  | shiftLeft =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      have hVar :
          (tArgE { P, cert, feat := scanFeatures P, sched } vm b .w8 >>= fun xb =>
           (fun s => .ok ((), { s with demand := { s.demand with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tk =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tp =>
           coerceE { P, cert, feat := scanFeatures P, sched } .w8 target
             (.letValue (.tuple [.wildcard, .bind tk]) (callE "divmod_u8" [xb, Lower.litE 8])
               (Lower.letE tp (callE "pow_56" [Lower.litE 2, vE tk])
                 (.project (callE "divmod_u8" [TypedLower.mulE xa (vE tp), Lower.litE 256]) 1)))) s1 = .ok (res, st') →
          ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w8 .shiftLeft) [a, b]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro hv
        obtain ⟨xb, s2, hxb, hv⟩ := bind_ok_inv hv
        obtain ⟨_, s3, hm3, hv⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at hm3; obtain ⟨_, rfl⟩ := hm3
        have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
          constructor <;> intro hd <;> first | exact hd | rfl
        obtain ⟨tk, s4, htk, hv⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at htk; obtain ⟨rfl, rfl⟩ := htk
        obtain ⟨tp, s5, htp, hco⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at htp; obtain ⟨rfl, rfl⟩ := htp
        have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem2 := hleM.trans hdem5
        have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
          (by simp [hdem5.needDivMod56 rfl])
        have hnext : st.nextLocal ≤ s2.nextLocal :=
          Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
        refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [Lower.letE, TypedLower.mulE, Lower.litE, callE, vE, qualifyExprF, qualifyExpr,
          Lower.qualifyPat,
          show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
          show qualifyName "pow_56" = Lower.qualified "pow_56" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev0
        obtain ⟨_, vk, h1, evDm8, evLetP⟩ := evalExprN_let_wild_tuple2_inv ev0
        obtain ⟨_, wb, v8, h0a, h0b, _, evb, ev8, cdm8⟩ := TypedBackward.evalExprN_call2_inv evDm8
        obtain ⟨nb, hbEv, hnb256, rfl, extB⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2 henv evb
          (fun n hn => hargsOk (by decide) b (by simp) n hn)
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev8
        obtain ⟨rfl, _, hdm8Eq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasDivModU8 (hdem5.needDivMod56 rfl))
          (by unfold TypedGadgets.fieldBound64; omega) (by omega) cdm8.toEvalFn
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdm8Eq
        obtain ⟨_, rfl⟩ := hdm8Eq
        obtain ⟨vp, h2, evPow, evProj⟩ := evalExprN_let_bind_inv evLetP
        obtain ⟨_, v2, vk', h1a, h1b, _, ev2, evk', cpow⟩ := TypedBackward.evalExprN_call2_inv evPow
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2
        obtain ⟨hlk, rfl⟩ := evalExprN_var_inv evk'
        simp at hlk; subst hlk
        obtain ⟨rfl, _, rfl⟩ := TypedGadgets.eval_pow_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (ww.lw.hasPow56Loop (hdem5.needPow56 rfl)) (ww.lw.hasPow56 (hdem5.needPow56 rfl))
          (a := 2) (b := nb % 8) (by unfold natLimit; omega) (by unfold natLimit; omega) cpow.toEvalFn
        obtain ⟨vs, evCall2, hget⟩ := TypedBackward.evalExprN_project_inv evProj
        obtain ⟨_, vmul, v256, h3a, h3b, _, evMul, ev256, cdm256⟩ := TypedBackward.evalExprN_call2_inv evCall2
        obtain ⟨wa, vp', h2a, eva, evp', hmulBin⟩ := evalExprN_binary_inv evMul
        obtain ⟨na, haEv, hna256, rfl, extA⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1
          (((henv.extend extB).cons_unused (hlocVm.not_mem hnext)).cons_unused
            (hlocVm.not_mem (by omega : st.nextLocal ≤ s2.nextLocal + 1))) eva
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        obtain ⟨hlp, rfl⟩ := evalExprN_var_inv evp'
        simp at hlp; subst hlp
        simp only [evalBinOp, Except.ok.injEq] at hmulBin; subst hmulBin
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
        have hpowLe : 2 ^ (nb % 8) ≤ 128 := Nat.pow_le_pow_right (by decide) (by omega : nb % 8 ≤ 7)
        have hmulBound : na * 2 ^ (nb % 8) < TypedGadgets.fieldBound64 := by
          have := Nat.mul_le_mul (by omega : na ≤ 255) hpowLe
          unfold TypedGadgets.fieldBound64; omega
        obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasDivModU8 (hdem5.needDivMod56 rfl)) hmulBound (Nat.le_refl 256)
          (by simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using cdm256.toEvalFn)
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        rw [← Nat.shiftLeft_eq]
        refine ⟨.lit (.nat ((na <<< (nb % 8)) % 256)), ?_, .w8 (Nat.mod_lt _ (by decide)), extB.trans extA⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
      cases b with
      | var _ | erased => exact hVar hprim
      | lit l =>
        cases l with
        | str _ => exact hVar hprim
        | nat k =>
          dsimp only at hprim
          have hk256 : k < 256 := hargsOk (by decide) (.lit (.nat k)) (by simp) k rfl
          simp only [hk256, ↓reduceIte] at hprim
          by_cases hs0 : k % 8 = 0
          · simp only [hs0, beq_self_eq_true, ↓reduceIte] at hprim
            have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv ev0
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            have hsh0 : (na <<< (k % 8)) % 256 = na := by rw [hs0, Nat.shiftLeft_zero, Nat.mod_eq_of_lt hna256]
            refine ⟨.lit (.nat ((na <<< (k % 8)) % 256)), ?_, by rw [hsh0]; exact .w8 hna256, ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
              evalRhs_word2' (P := P) (w := .w8) haEv (b := .lit (.nat k)) rfl rfl rfl hna256 hk256
          · have hs0B : (k % 8 == 0) = false := beq_false_of_ne hs0
            simp only [hs0B, Bool.false_eq_true, ↓reduceIte] at hprim
            obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
            obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
            have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
            have hdem1 := hleM.trans hdem2
            have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
              (by simp [hdem2.needDivMod56 rfl])
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            simp only [TypedLower.mulE, Lower.litE, callE, qualifyExprF, qualifyExpr,
              show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
            obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
            obtain ⟨_, vmul, v256, h1, h2, _, evMul, ev256, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
            obtain ⟨wa, vp, h0, eva, evp, hmulBin⟩ := evalExprN_binary_inv evMul
            obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evp
            simp only [evalBinOp, Except.ok.injEq] at hmulBin; subst hmulBin
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
            have hpowLe : 2 ^ (k % 8) ≤ 128 := Nat.pow_le_pow_right (by decide) (by omega : k % 8 ≤ 7)
            have hmulBound : na * 2 ^ (k % 8) < TypedGadgets.fieldBound64 := by
              have := Nat.mul_le_mul (by omega : na ≤ 255) hpowLe
              unfold TypedGadgets.fieldBound64; omega
            obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
              (ww.lw.hasDivModU8 (hdem2.needDivMod56 rfl)) hmulBound (Nat.le_refl 256)
              (by simpa [Nat.cast_mul] using cdm.toEvalFn)
            simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
            rw [← Nat.shiftLeft_eq]
            refine ⟨.lit (.nat ((na <<< (k % 8)) % 256)), ?_, .w8 (Nat.mod_lt _ (by decide)), ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
              evalRhs_word2' (P := P) (w := .w8) haEv (b := .lit (.nat k)) rfl rfl rfl hna256 hk256
    · exact False.elim (tLift_throw_false hprim)
  | shiftRight =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      have hVar :
          (tArgE { P, cert, feat := scanFeatures P, sched } vm b .w8 >>= fun xb =>
           (fun s => .ok ((), { s with demand := { s.demand with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tk =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tp =>
           coerceE { P, cert, feat := scanFeatures P, sched } .w8 target
             (.letValue (.tuple [.wildcard, .bind tk]) (callE "divmod_u8" [xb, Lower.litE 8])
               (Lower.letE tp (callE "pow_56" [Lower.litE 2, vE tk])
                 (.project (callE "divmod_u8" [xa, vE tp]) 0)))) s1 = .ok (res, st') →
          ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w8 .shiftRight) [a, b]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro hv
        obtain ⟨xb, s2, hxb, hv⟩ := bind_ok_inv hv
        obtain ⟨_, s3, hm3, hv⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at hm3; obtain ⟨_, rfl⟩ := hm3
        have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
          constructor <;> intro hd <;> first | exact hd | rfl
        obtain ⟨tk, s4, htk, hv⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at htk; obtain ⟨rfl, rfl⟩ := htk
        obtain ⟨tp, s5, htp, hco⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at htp; obtain ⟨rfl, rfl⟩ := htp
        have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem2 := hleM.trans hdem5
        have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
          (by simp [hdem5.needDivMod56 rfl])
        have hnext : st.nextLocal ≤ s2.nextLocal :=
          Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
        refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [Lower.letE, Lower.litE, callE, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
          show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
          show qualifyName "pow_56" = Lower.qualified "pow_56" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev0
        obtain ⟨_, vk, h1, evDm8, evLetP⟩ := evalExprN_let_wild_tuple2_inv ev0
        obtain ⟨_, wb, v8, h0a, h0b, _, evb, ev8, cdm8⟩ := TypedBackward.evalExprN_call2_inv evDm8
        obtain ⟨nb, hbEv, hnb256, rfl, extB⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2 henv evb
          (fun n hn => hargsOk (by decide) b (by simp) n hn)
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev8
        obtain ⟨rfl, _, hdm8Eq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasDivModU8 (hdem5.needDivMod56 rfl))
          (by unfold TypedGadgets.fieldBound64; omega) (by omega) cdm8.toEvalFn
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdm8Eq
        obtain ⟨_, rfl⟩ := hdm8Eq
        obtain ⟨vp, h2, evPow, evProj⟩ := evalExprN_let_bind_inv evLetP
        obtain ⟨_, v2, vk', h1a, h1b, _, ev2, evk', cpow⟩ := TypedBackward.evalExprN_call2_inv evPow
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2
        obtain ⟨hlk, rfl⟩ := evalExprN_var_inv evk'
        simp at hlk; subst hlk
        obtain ⟨rfl, _, rfl⟩ := TypedGadgets.eval_pow_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (ww.lw.hasPow56Loop (hdem5.needPow56 rfl)) (ww.lw.hasPow56 (hdem5.needPow56 rfl))
          (a := 2) (b := nb % 8) (by unfold natLimit; omega) (by unfold natLimit; omega) cpow.toEvalFn
        obtain ⟨vs, evCall2, hget⟩ := TypedBackward.evalExprN_project_inv evProj
        obtain ⟨_, wa, vp', h3a, h3b, _, eva, evp', cdmP⟩ := TypedBackward.evalExprN_call2_inv evCall2
        obtain ⟨na, haEv, hna256, rfl, extA⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1
          (((henv.extend extB).cons_unused (hlocVm.not_mem hnext)).cons_unused
            (hlocVm.not_mem (by omega : st.nextLocal ≤ s2.nextLocal + 1))) eva
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        obtain ⟨hlp, rfl⟩ := evalExprN_var_inv evp'
        simp at hlp; subst hlp
        have hpowLe : 2 ^ (nb % 8) ≤ 256 :=
          le_trans (Nat.pow_le_pow_right (by decide) (by omega : nb % 8 ≤ 7)) (by decide)
        obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasDivModU8 (hdem5.needDivMod56 rfl))
          (a := na) (by unfold TypedGadgets.fieldBound64; omega) hpowLe
          (by simpa [Nat.cast_pow, Nat.cast_ofNat] using cdmP.toEvalFn)
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        rw [← Nat.shiftRight_eq_div_pow]
        refine ⟨.lit (.nat (na >>> (nb % 8))), ?_,
          .w8 (lt_of_le_of_lt (Nat.shiftRight_le _ _) hna256), extB.trans extA⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
          evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
      cases b with
      | var _ | erased => exact hVar hprim
      | lit l =>
        cases l with
        | str _ => exact hVar hprim
        | nat k =>
          dsimp only at hprim
          have hk256 : k < 256 := hargsOk (by decide) (.lit (.nat k)) (by simp) k rfl
          simp only [hk256, ↓reduceIte] at hprim
          by_cases hs0 : k % 8 = 0
          · simp only [hs0, beq_self_eq_true, ↓reduceIte] at hprim
            have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv ev0
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            have hsh0 : na >>> (k % 8) = na := by rw [hs0, Nat.shiftRight_zero]
            refine ⟨.lit (.nat (na >>> (k % 8))), ?_, by rw [hsh0]; exact .w8 hna256, ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
              evalRhs_word2' (P := P) (w := .w8) haEv (b := .lit (.nat k)) rfl rfl rfl hna256 hk256
          · have hs0B : (k % 8 == 0) = false := beq_false_of_ne hs0
            simp only [hs0B, Bool.false_eq_true, ↓reduceIte] at hprim
            obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
            obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
            have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
            have hdem1 := hleM.trans hdem2
            have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
              (by simp [hdem2.needDivMod56 rfl])
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            simp only [Lower.litE, callE, qualifyExprF, qualifyExpr,
              show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
            obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
            obtain ⟨_, wa, vp, h1, h2, _, eva, evp, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
            obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evp
            have hpowLe : 2 ^ (k % 8) ≤ 256 :=
              le_trans (Nat.pow_le_pow_right (by decide) (by omega : k % 8 ≤ 7)) (by decide)
            obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
              (ww.lw.hasDivModU8 (hdem2.needDivMod56 rfl))
              (by unfold TypedGadgets.fieldBound64; omega) hpowLe cdm.toEvalFn
            simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
            rw [← Nat.shiftRight_eq_div_pow]
            refine ⟨.lit (.nat (na >>> (k % 8))), ?_,
              .w8 (lt_of_le_of_lt (Nat.shiftRight_le _ _) hna256), ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
              evalRhs_word2' (P := P) (w := .w8) haEv (b := .lit (.nat k)) rfl rfl rfl hna256 hk256
    · exact False.elim (tLift_throw_false hprim)
  | complement =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.subE, Lower.litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
      obtain ⟨v255, wa, h1, ev255, eva, hsub⟩ := evalExprN_binary_inv ev0
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev255
      obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
      have hxor : (255 : Nat) ^^^ na = 255 - na := allOnes_xor_eq_sub (k := 8) hna256
      have hcast : ((255 : Nat) : F) - (na : F) = (((255 ^^^ na : Nat) : F)) := by
        rw [hxor, Nat.cast_sub (by omega : na ≤ 255)]
      rw [hcast]
      refine ⟨.lit (.nat (255 ^^^ na)), ?_, .w8 (by omega), ext1⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
        evalRhs_word1 (P := P) (w := .w8) (wop := .complement) haEv rfl rfl (Or.inr hna256)
    · exact False.elim (tLift_throw_false hprim)
  | neg =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨tmp, s2, htmp, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv htmp
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.letE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev0
      obtain ⟨wa, h1, eva, evMatch⟩ := evalExprN_let_bind_inv ev0
      obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨vscr, h2, evScr, hbr⟩ := TypedBackward.evalExprN_match_lit_wild_inv evMatch
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScr
      obtain ⟨hl, rfl⟩ := evalExprN_var_inv evScr
      simp at hl; subst hl
      rcases hbr with ⟨hna0F, evZero⟩ | ⟨hnaNe0F, evSub⟩
      · have hna0 : na = 0 := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
          (by simpa using Value.field.inj hna0F)
        subst hna0
        simp only [Lower.litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Nat.cast_zero] at evZero
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evZero
        refine ⟨.lit (.nat ((256 - 0) % 256)), ?_,
          by simpa using (TVR.w8 (n := 0) (by decide) : TVR P cert (scanFeatures P) _ .w8 _ _), ext1⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w8) (wop := .neg) haEv rfl rfl (Or.inr hna256)
      · have hnaPos : 0 < na := by
          by_contra h0
          have : na = 0 := by omega
          subst this; simp at hnaNe0F
        simp only [Lower.subE, Lower.litE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSub
        obtain ⟨v256, vtmp, h3, ev256, evTmp, hsub⟩ := evalExprN_binary_inv evSub
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
        obtain ⟨hl', rfl⟩ := evalExprN_var_inv evTmp
        simp at hl'; subst hl'
        simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
        have hmod : (256 - na) % 256 = 256 - na := Nat.mod_eq_of_lt (by omega)
        have hcast : ((256 : Nat) : F) - (na : F) = ((((256 - na) % 256 : Nat) : F)) := by
          rw [hmod, Nat.cast_sub (by omega : na ≤ 256)]
        rw [hcast]
        refine ⟨.lit (.nat ((256 - na) % 256)), ?_, .w8 (by omega), ext1⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w8) (wop := .neg) haEv rfl rfl (Or.inr hna256)
    · exact False.elim (tLift_throw_false hprim)
  | convert w' =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      cases w' with
      | w8 =>
        have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        obtain ⟨na, haEv, hna256, rfl, ext⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv ev0
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        refine ⟨.lit (.nat na), ?_, .w8 hna256, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w8) (wop := .convert .w8) haEv rfl rfl (Or.inr hna256)
      | w16 =>
        have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        refine eval_coerceE_word fc ww (Or.inl rfl)
          (fun h32 => hu32Tier (Or.inr (Or.inl (h32.resolve_left (by decide))))) hprim hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        obtain ⟨na, haEv, hna256, rfl, ext⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv ev0
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        refine ⟨.lit (.nat na), ?_, .w16 (by omega), ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w8) (wop := .convert .w16) haEv rfl rfl (Or.inr hna256)
      | w32 =>
        obtain ⟨e32, s2, hco32, hcoT⟩ := bind_ok_inv hprim
        have hdem2 := (TypedBackward.coerceE_spec hcoT).1.demand.trans hdem
        have hdem1 := (TypedBackward.coerceE_spec hco32).1.demand.trans hdem2
        have h32Tier : lp.tier = .u32 ∨ lp.tier = .u64 := hu32Tier (Or.inl rfl)
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => h32Tier) hcoT hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        exact eval_coerceE_word fc ww (Or.inl rfl) (fun _ => h32Tier) hco32 hdem2 ev0
          (fun w1 hm1 ev1 => by
            obtain ⟨na, haEv, hna256, rfl, ext⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv ev1
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            refine ⟨.lit (.nat na), ?_, .w8 hna256, ext⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
              evalRhs_word1 (P := P) (w := .w8) (wop := .convert .w32) haEv rfl rfl (Or.inr hna256))
          (fun v hv => by
            cases v with
            | lit l =>
              cases l with
              | nat n =>
                -- Extract `n < 256 < U32.base` from `evalRhs`!
                simp only [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs] at hv
                cases ha : a.eval ρ with
                | none => simp [ha] at hv
                | some va =>
                  cases va with
                  | lit la =>
                    cases la with
                    | nat na =>
                      have hna256 : na < 256 := hargsOk (by decide) a (by simp) na ha
                      simp only [ha, Option.map, IxCC.Fir.primResult, IxCC.Fir.natArgs,
                        IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, IxCC.Src.WordOp.arity,
                        IxCC.Src.WordOp.isDecision, IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val,
                        IxCC.Src.Width.size, IxCC.Src.Width.bits, hna256] at hv
                      simp at hv; subst hv; unfold CoerceTargetOkWord; dsimp only; unfold U32.base; omega
                    | str _ => simp [ha, IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Fir.arrResult] at hv
                  | erased | ctor _ _ => simp [ha, IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Fir.arrResult] at hv
              | str _ => trivial
            | erased | ctor _ _ => trivial)
      | w64 =>
        obtain ⟨e64, s2, hco64, hcoT⟩ := bind_ok_inv hprim
        have hdem2 := (TypedBackward.coerceE_spec hcoT).1.demand.trans hdem
        have hdem1 := (TypedBackward.coerceE_spec hco64).1.demand.trans hdem2
        refine eval_coerceE_word fc ww (Or.inl rfl)
          (fun h32 => hu32Tier (Or.inr (Or.inl (h32.resolve_left (by decide))))) hcoT hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        exact eval_coerceE_word fc ww (Or.inl rfl) (fun h32 => by rcases h32 with h | h <;> cases h)
          hco64 hdem2 ev0
          (fun w1 hm1 ev1 => by
            obtain ⟨na, haEv, hna256, rfl, ext⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv ev1
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            refine ⟨.lit (.nat na), ?_, .w8 hna256, ext⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
              evalRhs_word1 (P := P) (w := .w8) (wop := .convert .w64) haEv rfl rfl (Or.inr hna256))
          (fun _ _ => trivial)
    · exact False.elim (tLift_throw_false hprim)
  | decEq | decLt | decLe | clz64 | mulWideLo | mulWideHi | divWideQ | divWideR
  | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
    dsimp only at hprim
    exact False.elim (tLift_throw_false hprim)

/-! ### Complete `.w16` Backward Soundness (`eval_tPrimE_w16_sound_N`) -/

set_option maxHeartbeats 1200000 in
/-- Complete backward soundness of `TypedLower.tPrimE` for ALL `.w16` (`UInt16`) primitives:
`ofNat`, `toNat`, `add`, `sub`, `mul`, `div`, `mod`, `land`, `lor`, `xor`,
`shiftLeft`, `shiftRight`, `complement`, `neg`, and `convert` to all 4 widths. -/
theorem eval_tPrimE_w16_sound_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap}
    {wop : IxCC.Src.WordOp} {as : List Arg} {target : Rep}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hu32Tier : (wop.resultWidth .w16 = .w32 ∨ target = .w32 ∨ ∃ p ∈ vm, p.2.2 = .w32) →
      lp.tier = .u32 ∨ lp.tier = .u64)
    (hlocVm : Lower.AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (hargsOk : WordArgsOk .w16 wop ρ as)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm (.word .w16 wop) as target st = .ok (res, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w16 wop) as) = .ok v →
      CoerceTargetOkWord target v) :
    ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w16 wop) as) = .ok v ∧
      TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
  have localName_ne : ∀ {i j : Nat}, i ≠ j → Lower.localName i ≠ Lower.localName j :=
    fun hij heq => hij (Lower.localName_inj heq)
  have hu32Vm : (∃ p ∈ vm, p.2.2 = .w32) → lp.tier = .u32 ∨ lp.tier = .u64 :=
    fun hvm => hu32Tier (Or.inr (Or.inr hvm))
  have hu32Tgt : (Rep.w16 = .w32 ∨ target = .w32) → lp.tier = .u32 ∨ lp.tier = .u64 :=
    fun h32 => hu32Tier (Or.inr (Or.inl (h32.resolve_left (by decide))))
  -- Shared helper for `.w16` byte-split bitwise ops (`land`, `lor`, `xor`)
  have hBitwise16 : ∀ {a b : Arg} {u8Op : String} {natOp : Nat → Nat → Nat}
      (hneOf : wop ≠ .ofNat)
      (hqOp : qualifyName u8Op = u8Op)
      (hspec : ∀ (hu64 : lp.tier = .u64) (x y : Nat) (h0 : Heap F) (r0 : SourceValue F) (h1 : Heap F),
        x < 256 → y < 256 →
        EvalFn world u8Op [.field (x : F), .field (y : F)] h0 r0 h1 →
        r0 = .field ((natOp x y : Nat) : F) ∧ h1 = h0)
      (hsplit : ∀ x y, natOp (x % 256) (y % 256) + 256 * natOp (x / 256) (y / 256) = natOp x y)
      (hlt16 : ∀ x y, x < 65536 → y < 65536 → natOp x y < 65536)
      (heval : ∀ na nb, na < 65536 → nb < 65536 →
        a.eval ρ = some (.lit (.nat na)) → b.eval ρ = some (.lit (.nat nb)) →
        IxCC.Fir.evalRhs P ρ (.prim (.word .w16 wop) [a, b]) = .ok (.lit (.nat (natOp na nb)))),
      (tArgE { P, cert, feat := scanFeatures P, sched } vm a .w16 >>= fun xa =>
       tArgE { P, cert, feat := scanFeatures P, sched } vm b .w16 >>= fun xb =>
       (fun s => .ok ((), { s with demand := { s.demand with needU64Bitwise := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
       (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun ahi =>
       (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun alo =>
       (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun bhi =>
       (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun blo =>
       coerceE { P, cert, feat := scanFeatures P, sched } .w16 target
         (.letValue (.tuple [.bind ahi, .bind alo]) (callE "divmod_u8" [xa, Lower.litE 256])
           (.letValue (.tuple [.bind bhi, .bind blo]) (callE "divmod_u8" [xb, Lower.litE 256])
             (Lower.addE (callE "UInt8::to_field" [callE u8Op [vE alo, vE blo]])
               (TypedLower.mulE (Lower.litE 256)
                 (callE "UInt8::to_field" [callE u8Op [vE ahi, vE bhi]])))))) st = .ok (res, st') →
      as = [a, b] →
      ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w16 wop) as) = .ok v ∧
        TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
    intro a b u8Op natOp hneOf hqOp hspec hsplit hlt16 heval hbw hasEq
    subst hasEq
    obtain ⟨xa, s1, hxa, hbw⟩ := bind_ok_inv hbw
    obtain ⟨xb, s2, hxb, hbw⟩ := bind_ok_inv hbw
    obtain ⟨_, s3, hm3, hbw⟩ := bind_ok_inv hbw
    simp only [Except.ok.injEq, Prod.mk.injEq] at hm3; obtain ⟨_, rfl⟩ := hm3
    have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needU64Bitwise := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
      constructor <;> intro hd <;> first | exact hd | rfl
    obtain ⟨ahi, s4, h1f, hbw⟩ := bind_ok_inv hbw
    simp only [Except.ok.injEq, Prod.mk.injEq] at h1f; obtain ⟨rfl, rfl⟩ := h1f
    obtain ⟨alo, s5, h2f, hbw⟩ := bind_ok_inv hbw
    simp only [Except.ok.injEq, Prod.mk.injEq] at h2f; obtain ⟨rfl, rfl⟩ := h2f
    obtain ⟨bhi, s6, h3f, hbw⟩ := bind_ok_inv hbw
    simp only [Except.ok.injEq, Prod.mk.injEq] at h3f; obtain ⟨rfl, rfl⟩ := h3f
    obtain ⟨blo, s7, h4f, hco⟩ := bind_ok_inv hbw
    simp only [Except.ok.injEq, Prod.mk.injEq] at h4f; obtain ⟨rfl, rfl⟩ := h4f
    have hdem7 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
    have hdem2 := hleM.trans hdem7
    have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
    have hu64 := TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered (hdem7.needU64Bitwise rfl)
    have hneNone : lp.tier ≠ .none := by simp [hu64]
    have lib := ww.u32Lib (Or.inr hu64)
    have hnext : st.nextLocal ≤ s2.nextLocal :=
      Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
    refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
      (fun w0 hm ev0 => ?_) hTarget
    simp only [Lower.addE, TypedLower.mulE, Lower.litE, callE, vE, qualifyExprF, qualifyExpr,
      Lower.qualifyPat, hqOp,
      show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
      show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
      Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev0
    obtain ⟨vahi, valo, h1, evDmA, evLetB⟩ := evalExprN_let_tuple2_inv ev0
    obtain ⟨_, wa, v256a, h0a, h0b, _, eva, ev256a, cdmA⟩ := TypedBackward.evalExprN_call2_inv evDmA
    obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
      (fun n hn => hargsOk hneOf a (by simp) n hn)
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256a
    obtain ⟨rfl, _, hdmAEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
      (ww.lw.hasDivModU8 (hdem7.needDivMod56 rfl))
      (by unfold TypedGadgets.fieldBound64; omega) (Nat.le_refl 256) cdmA.toEvalFn
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdmAEq
    obtain ⟨rfl, rfl⟩ := hdmAEq
    obtain ⟨vbhi, vblo, h2, evDmB, evAdd⟩ := evalExprN_let_tuple2_inv evLetB
    obtain ⟨_, wb, v256b, h1a, h1b, _, evb, ev256b, cdmB⟩ := TypedBackward.evalExprN_call2_inv evDmB
    obtain ⟨nb, hbEv, hnb16, rfl, ext2⟩ := eval_tArgE_w16 fc ww hu32Vm hxb hdem2
      (((henv.extend ext1).cons_unused (hlocVm.not_mem (by omega : st.nextLocal ≤ s2.nextLocal + 1))).cons_unused
        (hlocVm.not_mem hnext)) evb
      (fun n hn => hargsOk hneOf b (by simp) n hn)
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256b
    obtain ⟨rfl, _, hdmBEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
      (ww.lw.hasDivModU8 (hdem7.needDivMod56 rfl))
      (by unfold TypedGadgets.fieldBound64; omega) (Nat.le_refl 256) cdmB.toEvalFn
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdmBEq
    obtain ⟨rfl, rfl⟩ := hdmBEq
    have hne31 : (Lower.localName (s2.nextLocal + 3) == Lower.localName (s2.nextLocal + 1)) = false :=
      beq_false_of_ne (localName_ne (by omega))
    have hne21 : (Lower.localName (s2.nextLocal + 2) == Lower.localName (s2.nextLocal + 1)) = false :=
      beq_false_of_ne (localName_ne (by omega))
    have hne01 : (Lower.localName s2.nextLocal == Lower.localName (s2.nextLocal + 1)) = false :=
      beq_false_of_ne (localName_ne (by omega))
    have hne23 : (Lower.localName (s2.nextLocal + 2) == Lower.localName (s2.nextLocal + 3)) = false :=
      beq_false_of_ne (localName_ne (by omega))
    have hne20 : (Lower.localName (s2.nextLocal + 2) == Lower.localName s2.nextLocal) = false :=
      beq_false_of_ne (localName_ne (by omega))
    have hne30 : (Lower.localName (s2.nextLocal + 3) == Lower.localName s2.nextLocal) = false :=
      beq_false_of_ne (localName_ne (by omega))
    obtain ⟨vloR, vhiR, h3, evLo, evHi, haddBin⟩ := evalExprN_binary_inv evAdd
    obtain ⟨_, vloOp, h2', _, evLoOp, cuLo⟩ := TypedBackward.evalExprN_call1_inv evLo
    obtain ⟨_, v1, v2, h2a, h2b, _, ev1, ev2, copLo⟩ := TypedBackward.evalExprN_call2_inv evLoOp
    obtain ⟨hl1, rfl⟩ := evalExprN_var_inv ev1
    simp [hne21, hne31, hne01] at hl1; subst hl1
    obtain ⟨hl2, rfl⟩ := evalExprN_var_inv ev2
    simp [hne23] at hl2; subst hl2
    obtain ⟨rfl, rfl⟩ := hspec hu64 (na % 256) (nb % 256) _ _ _ (by omega) (by omega) copLo.toEvalFn
    obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ _ _ cuLo.toEvalFn
    obtain ⟨v256c, vhiU, h4, ev256c, evHiU, hmulBin⟩ := evalExprN_binary_inv evHi
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256c
    obtain ⟨_, vhiOp, h3', _, evHiOp, cuHi⟩ := TypedBackward.evalExprN_call1_inv evHiU
    obtain ⟨_, v3, v4, h3a, h3b, _, ev3, ev4, copHi⟩ := TypedBackward.evalExprN_call2_inv evHiOp
    obtain ⟨hl3, rfl⟩ := evalExprN_var_inv ev3
    simp [hne20, hne30] at hl3; subst hl3
    obtain ⟨hl4, rfl⟩ := evalExprN_var_inv ev4
    simp at hl4; subst hl4
    obtain ⟨rfl, rfl⟩ := hspec hu64 (na / 256) (nb / 256) _ _ _ (by omega) (by omega) copHi.toEvalFn
    obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ _ _ cuHi.toEvalFn
    simp only [evalBinOp, Except.ok.injEq] at hmulBin; subst hmulBin
    simp only [evalBinOp, Except.ok.injEq] at haddBin; subst haddBin
    have hcast : ((natOp (na % 256) (nb % 256) : Nat) : F) +
        ((256 : Nat) : F) * ((natOp (na / 256) (nb / 256) : Nat) : F) = ((natOp na nb : Nat) : F) := by
      rw [← hsplit na nb]; push_cast; ring
    rw [hcast]
    exact ⟨.lit (.nat (natOp na nb)), heval na nb hna16 hnb16 haEv hbEv,
      .w16 (hlt16 na nb hna16 hnb16), ext1.trans ext2⟩
  unfold tPrimE at hprim
  cases wop with
  | ofNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · have hNonLit :
          (tArgE { P, cert, feat := scanFeatures P, sched } vm a (.nat natLimit) >>= fun xa =>
           (fun s => .ok ((), { s with demand := { s.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
           coerceE { P, cert, feat := scanFeatures P, sched } .w16 target
             (.project (callE "divmod_56" [xa, Lower.litE 65536]) 1)) st = .ok (res, st') →
          ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w16 .ofNat) [a]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro hnl
        obtain ⟨xa, s1, hxa, hnl⟩ := bind_ok_inv hnl
        obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hnl
        simp only [Except.ok.injEq, Prod.mk.injEq] at hm2; obtain ⟨_, rfl⟩ := hm2
        have hleM : TypedBackward.DemandLe s1.demand { s1 with demand := { s1.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
          constructor <;> intro hd <;> first | exact hd | rfl
        have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem1 := hleM.trans hdem2
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
          (by simp [hdem2.needDivMod56 rfl])
        refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [callE, Lower.litE, qualifyExprF, qualifyExpr,
          show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
        obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
        obtain ⟨_, wa, v65, h1, h2, _, eva, ev65, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
        obtain ⟨na, haEv, hnaLim, rfl, ext⟩ := eval_tArgE_natLimit fc ww hu32Vm hxa hdem1 henv eva
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
        obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem2.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem2.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem2.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem2.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem2.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem2.needDivMod56 rfl))
          hnaLim (by unfold natLimit; omega) cdm.toEvalFn
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        refine ⟨.lit (.nat (na % 65536)), ?_, .w16 (Nat.mod_lt na (by decide)), ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w16) (wop := .ofNat) haEv rfl rfl (Or.inl rfl)
      cases a with
      | var _ | erased => exact hNonLit hprim
      | lit l =>
        cases l with
        | str _ => exact hNonLit hprim
        | nat n =>
          dsimp only at hprim
          refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          simp only [Lower.litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
          refine ⟨.lit (.nat (n % 65536)), ?_, .w16 (Nat.mod_lt n (by decide)), Heap.Extends.refl _⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
            evalRhs_word1 (P := P) (w := .w16) (wop := .ofNat) (a := .lit (.nat n)) rfl rfl rfl (Or.inl rfl)
    · exact False.elim (tLift_throw_false hprim)
  | toNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      obtain ⟨na, haEv, hna16, rfl, ext⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv ev0
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      refine ⟨.lit (.nat na), ?_, .w16 hna16, ext⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word1 (P := P) (w := .w16) (wop := .toNat) haEv rfl rfl (Or.inr hna16)
    · exact False.elim (tLift_throw_false hprim)
  | add =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
        (by simp [hdem3.needDivMod56 rfl])
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.addE, Lower.litE, callE, qualifyExprF, qualifyExpr,
        show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, vsum, v65, h1, h2, _, evSum, ev65, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨wa, wb, h0, eva, evb, haddBin⟩ := evalExprN_binary_inv evSum
      obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnb16, rfl, ext2⟩ := eval_tArgE_w16 fc ww hu32Vm hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      simp only [evalBinOp, Except.ok.injEq] at haddBin; subst haddBin
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
      obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
        (ww.lw.hasSplit32_24 (hdem3.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem3.needCheckU24 rfl)))
        (ww.lw.hasCheckU56 (Or.inl (hdem3.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem3.needSubBorrow56 rfl))
        (ww.lw.hasMul56 (hdem3.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem3.needDivMod56 rfl))
        (a := na + nb) (b := 65536) (by unfold natLimit; omega) (by unfold natLimit; omega)
        (by simpa [Nat.cast_add] using cdm.toEvalFn)
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((na + nb) % 65536)), ?_, .w16 (Nat.mod_lt _ (by decide)), ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
        evalRhs_word2' (P := P) (w := .w16) haEv hbEv rfl rfl hna16 hnb16
    · exact False.elim (tLift_throw_false hprim)
  | sub =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
        (by simp [hdem3.needDivMod56 rfl])
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.subE, Lower.addE, Lower.litE, callE, qualifyExprF, qualifyExpr,
        show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, vdiff, v65, h1, h2, _, evDiff, ev65, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨vadd, wb, h0, evAdd, evb, hsubBin⟩ := evalExprN_binary_inv evDiff
      obtain ⟨wa, v65a, h0a, eva, ev65a, haddBin⟩ := evalExprN_binary_inv evAdd
      obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65a
      simp only [evalBinOp, Except.ok.injEq] at haddBin; subst haddBin
      obtain ⟨nb, hbEv, hnb16, rfl, ext2⟩ := eval_tArgE_w16 fc ww hu32Vm hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      simp only [evalBinOp, Except.ok.injEq] at hsubBin; subst hsubBin
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
      have hcast : ((na : F) + ((65536 : Nat) : F) - (nb : F)) = (((65536 - nb + na : Nat) : F)) := by
        have : 65536 - nb + na = (na + 65536) - nb := by omega
        rw [this, Nat.cast_sub (by omega : nb ≤ na + 65536), Nat.cast_add]
      obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
        (ww.lw.hasSplit32_24 (hdem3.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem3.needCheckU24 rfl)))
        (ww.lw.hasCheckU56 (Or.inl (hdem3.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem3.needSubBorrow56 rfl))
        (ww.lw.hasMul56 (hdem3.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem3.needDivMod56 rfl))
        (a := 65536 - nb + na) (b := 65536) (by unfold natLimit; omega) (by unfold natLimit; omega)
        (by rw [hcast] at cdm; exact cdm.toEvalFn)
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((65536 - nb + na) % 65536)), ?_, .w16 (Nat.mod_lt _ (by decide)), ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
        evalRhs_word2' (P := P) (w := .w16) haEv hbEv rfl rfl hna16 hnb16
    · exact False.elim (tLift_throw_false hprim)
  | mul =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
        (by simp [hdem3.needDivMod56 rfl])
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [TypedLower.mulE, Lower.litE, callE, qualifyExprF, qualifyExpr,
        show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, vprod, v65, h1, h2, _, evProd, ev65, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨wa, wb, h0, eva, evb, hmulBin⟩ := evalExprN_binary_inv evProd
      obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnb16, rfl, ext2⟩ := eval_tArgE_w16 fc ww hu32Vm hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      simp only [evalBinOp, Except.ok.injEq] at hmulBin; subst hmulBin
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
      have hmulBound : na * nb < natLimit := by
        have := Nat.mul_le_mul (by omega : na ≤ 65535) (by omega : nb ≤ 65535)
        unfold natLimit; omega
      obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
        (ww.lw.hasSplit32_24 (hdem3.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem3.needCheckU24 rfl)))
        (ww.lw.hasCheckU56 (Or.inl (hdem3.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem3.needSubBorrow56 rfl))
        (ww.lw.hasMul56 (hdem3.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem3.needDivMod56 rfl))
        (b := 65536) hmulBound (by unfold natLimit; omega) (by simpa [Nat.cast_mul] using cdm.toEvalFn)
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((na * nb) % 65536)), ?_, .w16 (Nat.mod_lt _ (by decide)), ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
        evalRhs_word2' (P := P) (w := .w16) haEv hbEv rfl rfl hna16 hnb16
    · exact False.elim (tLift_throw_false hprim)
  | div =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hprim⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      obtain ⟨tx, s4, htx, hprim⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv htx
      obtain ⟨ty, s5, hty, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hty
      have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem5
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
        (by simp [hdem5.needDivMod56 rfl])
      have hnext : st.nextLocal ≤ s2.nextLocal :=
        Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.letE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev0
      obtain ⟨wa, h1, eva, evLetY⟩ := evalExprN_let_bind_inv ev0
      obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨wb, h2, evb, evMatch⟩ := evalExprN_let_bind_inv evLetY
      obtain ⟨nb, hbEv, hnb16, rfl, ext2⟩ := eval_tArgE_w16 fc ww hu32Vm hxb hdem2
        ((henv.extend ext1).cons_unused (hlocVm.not_mem hnext)) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨vscr, h3, evScr, hbr⟩ := TypedBackward.evalExprN_match_lit_wild_inv evMatch
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScr
      obtain ⟨hlTy, rfl⟩ := evalExprN_var_inv evScr
      simp at hlTy; subst hlTy
      rcases hbr with ⟨hnb0F, evZero⟩ | ⟨_, evDiv⟩
      · have hnb0 : nb = 0 := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
          (by simpa using Value.field.inj hnb0F)
        subst hnb0
        simp only [Lower.litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Nat.cast_zero] at evZero
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evZero
        refine ⟨.lit (.nat (na / 0)), ?_,
          by rw [Nat.div_zero]; simpa using (TVR.w16 (n := 0) (by decide) : TVR P cert (scanFeatures P) _ .w16 _ _), ext1.trans ext2⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word2' (P := P) (w := .w16) (wop := .div) haEv hbEv rfl rfl hna16 hnb16
      · simp only [callE, vE, qualifyExprF, qualifyExpr,
          show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evDiv
        obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv evDiv
        obtain ⟨_, vtx, vty', h2a, h2b, _, evTx, evTy', cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
        have hneTxTy : (Lower.localName (s2.nextLocal + 1) == Lower.localName s2.nextLocal) = false :=
          beq_false_of_ne (localName_ne (by omega))
        obtain ⟨hlTx, rfl⟩ := evalExprN_var_inv evTx
        simp [hneTxTy] at hlTx; subst hlTx
        obtain ⟨hlTy', rfl⟩ := evalExprN_var_inv evTy'
        simp at hlTy'; subst hlTy'
        obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (by unfold natLimit; omega) (by unfold natLimit; omega) cdm.toEvalFn
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        refine ⟨.lit (.nat (na / nb)), ?_, .w16 (lt_of_le_of_lt (Nat.div_le_self _ _) hna16), ext1.trans ext2⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word2' (P := P) (w := .w16) haEv hbEv rfl rfl hna16 hnb16
    · exact False.elim (tLift_throw_false hprim)
  | mod =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hprim⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      obtain ⟨tx, s4, htx, hprim⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv htx
      obtain ⟨ty, s5, hty, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hty
      have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem5
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
        (by simp [hdem5.needDivMod56 rfl])
      have hnext : st.nextLocal ≤ s2.nextLocal :=
        Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.letE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev0
      obtain ⟨wa, h1, eva, evLetY⟩ := evalExprN_let_bind_inv ev0
      obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨wb, h2, evb, evMatch⟩ := evalExprN_let_bind_inv evLetY
      obtain ⟨nb, hbEv, hnb16, rfl, ext2⟩ := eval_tArgE_w16 fc ww hu32Vm hxb hdem2
        ((henv.extend ext1).cons_unused (hlocVm.not_mem hnext)) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨vscr, h3, evScr, hbr⟩ := TypedBackward.evalExprN_match_lit_wild_inv evMatch
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScr
      obtain ⟨hlTy, rfl⟩ := evalExprN_var_inv evScr
      simp at hlTy; subst hlTy
      have hneTxTy : (Lower.localName (s2.nextLocal + 1) == Lower.localName s2.nextLocal) = false :=
        beq_false_of_ne (localName_ne (by omega))
      rcases hbr with ⟨hnb0F, evZero⟩ | ⟨_, evMod⟩
      · have hnb0 : nb = 0 := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
          (by simpa using Value.field.inj hnb0F)
        subst hnb0
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evZero
        obtain ⟨hlTx, rfl⟩ := evalExprN_var_inv evZero
        simp [hneTxTy] at hlTx; subst hlTx
        refine ⟨.lit (.nat (na % 0)), ?_, by rw [Nat.mod_zero]; exact .w16 hna16, ext1.trans ext2⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word2' (P := P) (w := .w16) (wop := .mod) haEv hbEv rfl rfl hna16 hnb16
      · simp only [callE, vE, qualifyExprF, qualifyExpr,
          show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evMod
        obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv evMod
        obtain ⟨_, vtx, vty', h2a, h2b, _, evTx, evTy', cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
        obtain ⟨hlTx, rfl⟩ := evalExprN_var_inv evTx
        simp [hneTxTy] at hlTx; subst hlTx
        obtain ⟨hlTy', rfl⟩ := evalExprN_var_inv evTy'
        simp at hlTy'; subst hlTy'
        obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (by unfold natLimit; omega) (by unfold natLimit; omega) cdm.toEvalFn
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        refine ⟨.lit (.nat (na % nb)), ?_, .w16 (lt_of_le_of_lt (Nat.mod_le _ _) hna16), ext1.trans ext2⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word2' (P := P) (w := .w16) haEv hbEv rfl rfl hna16 hnb16
    · exact False.elim (tLift_throw_false hprim)
  | land =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · exact hBitwise16 (u8Op := "UInt8::raw_and") (natOp := (· &&& ·)) (by decide) rfl
        (fun hu64 x y h0 r0 h1 hx hy e => (ww.u32Lib (Or.inr hu64)).u8_raw_and x y h0 r0 h1 hx hy e)
        (fun _ _ => u16_land_split)
        (fun _ _ hx _ => lt_of_le_of_lt Nat.and_le_left hx)
        (fun _ _ hx hy ha hb => by
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
            evalRhs_word2' (P := P) (w := .w16) (wop := .land) ha hb rfl rfl hx hy)
        hprim rfl
    · exact False.elim (tLift_throw_false hprim)
  | lor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · exact hBitwise16 (u8Op := "UInt8::raw_or") (natOp := (· ||| ·)) (by decide) rfl
        (fun hu64 x y h0 r0 h1 hx hy e => (ww.u32Lib (Or.inr hu64)).u8_raw_or x y h0 r0 h1 hx hy e)
        (fun _ _ => u16_lor_split)
        (fun _ _ hx hy => Nat.or_lt_two_pow (n := 16) hx hy)
        (fun _ _ hx hy ha hb => by
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
            evalRhs_word2' (P := P) (w := .w16) (wop := .lor) ha hb rfl rfl hx hy)
        hprim rfl
    · exact False.elim (tLift_throw_false hprim)
  | xor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · exact hBitwise16 (u8Op := "UInt8::raw_xor") (natOp := (· ^^^ ·)) (by decide) rfl
        (fun hu64 x y h0 r0 h1 hx hy e => (ww.u32Lib (Or.inr hu64)).u8_raw_xor x y h0 r0 h1 hx hy e)
        (fun _ _ => u16_xor_split)
        (fun _ _ hx hy => Nat.xor_lt_two_pow (n := 16) hx hy)
        (fun _ _ hx hy ha hb => by
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
            evalRhs_word2' (P := P) (w := .w16) (wop := .xor) ha hb rfl rfl hx hy)
        hprim rfl
    · exact False.elim (tLift_throw_false hprim)
  | shiftLeft =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      have hVar :
          (tArgE { P, cert, feat := scanFeatures P, sched } vm b .w16 >>= fun xb =>
           (fun s => .ok ((), { s with demand := { s.demand with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tk =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tp =>
           coerceE { P, cert, feat := scanFeatures P, sched } .w16 target
             (.letValue (.tuple [.wildcard, .bind tk]) (callE "divmod_56" [xb, Lower.litE 16])
               (Lower.letE tp (callE "pow_56" [Lower.litE 2, vE tk])
                 (.project (callE "divmod_56" [TypedLower.mulE xa (vE tp), Lower.litE 65536]) 1)))) s1 = .ok (res, st') →
          ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w16 .shiftLeft) [a, b]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro hv
        obtain ⟨xb, s2, hxb, hv⟩ := bind_ok_inv hv
        obtain ⟨_, s3, hm3, hv⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at hm3; obtain ⟨_, rfl⟩ := hm3
        have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
          constructor <;> intro hd <;> first | exact hd | rfl
        obtain ⟨tk, s4, htk, hv⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at htk; obtain ⟨rfl, rfl⟩ := htk
        obtain ⟨tp, s5, htp, hco⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at htp; obtain ⟨rfl, rfl⟩ := htp
        have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem2 := hleM.trans hdem5
        have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
          (by simp [hdem5.needDivMod56 rfl])
        have hnext : st.nextLocal ≤ s2.nextLocal :=
          Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
        refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [Lower.letE, TypedLower.mulE, Lower.litE, callE, vE, qualifyExprF, qualifyExpr,
          Lower.qualifyPat,
          show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
          show qualifyName "pow_56" = Lower.qualified "pow_56" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev0
        obtain ⟨_, vk, h1, evDm16, evLetP⟩ := evalExprN_let_wild_tuple2_inv ev0
        obtain ⟨_, wb, v16, h0a, h0b, _, evb, ev16, cdm16⟩ := TypedBackward.evalExprN_call2_inv evDm16
        obtain ⟨nb, hbEv, hnb16, rfl, extB⟩ := eval_tArgE_w16 fc ww hu32Vm hxb hdem2 henv evb
          (fun n hn => hargsOk (by decide) b (by simp) n hn)
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev16
        obtain ⟨rfl, _, hdm16Eq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (by unfold natLimit; omega) (by unfold natLimit; omega) cdm16.toEvalFn
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdm16Eq
        obtain ⟨_, rfl⟩ := hdm16Eq
        obtain ⟨vp, h2, evPow, evProj⟩ := evalExprN_let_bind_inv evLetP
        obtain ⟨_, v2, vk', h1a, h1b, _, ev2, evk', cpow⟩ := TypedBackward.evalExprN_call2_inv evPow
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2
        obtain ⟨hlk, rfl⟩ := evalExprN_var_inv evk'
        simp at hlk; subst hlk
        obtain ⟨rfl, _, rfl⟩ := TypedGadgets.eval_pow_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (ww.lw.hasPow56Loop (hdem5.needPow56 rfl)) (ww.lw.hasPow56 (hdem5.needPow56 rfl))
          (a := 2) (b := nb % 16) (by unfold natLimit; omega) (by unfold natLimit; omega) cpow.toEvalFn
        obtain ⟨vs, evCall2, hget⟩ := TypedBackward.evalExprN_project_inv evProj
        obtain ⟨_, vmul, v65, h3a, h3b, _, evMul, ev65, cdm65⟩ := TypedBackward.evalExprN_call2_inv evCall2
        obtain ⟨wa, vp', h2a, eva, evp', hmulBin⟩ := evalExprN_binary_inv evMul
        obtain ⟨na, haEv, hna16, rfl, extA⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1
          (((henv.extend extB).cons_unused (hlocVm.not_mem hnext)).cons_unused
            (hlocVm.not_mem (by omega : st.nextLocal ≤ s2.nextLocal + 1))) eva
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        obtain ⟨hlp, rfl⟩ := evalExprN_var_inv evp'
        simp at hlp; subst hlp
        simp only [evalBinOp, Except.ok.injEq] at hmulBin; subst hmulBin
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
        have hpowLe : 2 ^ (nb % 16) ≤ 32768 := Nat.pow_le_pow_right (by decide) (by omega : nb % 16 ≤ 15)
        have hmulBound : na * 2 ^ (nb % 16) < natLimit := by
          have := Nat.mul_le_mul (by omega : na ≤ 65535) hpowLe
          unfold natLimit; omega
        obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (b := 65536) hmulBound (by unfold natLimit; omega)
          (by simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using cdm65.toEvalFn)
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        rw [← Nat.shiftLeft_eq]
        refine ⟨.lit (.nat ((na <<< (nb % 16)) % 65536)), ?_, .w16 (Nat.mod_lt _ (by decide)), extB.trans extA⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word2' (P := P) (w := .w16) haEv hbEv rfl rfl hna16 hnb16
      cases b with
      | var _ | erased => exact hVar hprim
      | lit l =>
        cases l with
        | str _ => exact hVar hprim
        | nat k =>
          dsimp only at hprim
          have hk16 : k < 65536 := hargsOk (by decide) (.lit (.nat k)) (by simp) k rfl
          simp only [hk16, ↓reduceIte] at hprim
          by_cases hs0 : k % 16 = 0
          · simp only [hs0, beq_self_eq_true, ↓reduceIte] at hprim
            have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv ev0
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            have hsh0 : (na <<< (k % 16)) % 65536 = na := by
              rw [hs0, Nat.shiftLeft_zero, Nat.mod_eq_of_lt hna16]
            refine ⟨.lit (.nat ((na <<< (k % 16)) % 65536)), ?_, by rw [hsh0]; exact .w16 hna16, ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
              evalRhs_word2' (P := P) (w := .w16) haEv (b := .lit (.nat k)) rfl rfl rfl hna16 hk16
          · have hs0B : (k % 16 == 0) = false := beq_false_of_ne hs0
            simp only [hs0B, Bool.false_eq_true, ↓reduceIte] at hprim
            obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
            obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
            have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
            have hdem1 := hleM.trans hdem2
            have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
              (by simp [hdem2.needDivMod56 rfl])
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            simp only [TypedLower.mulE, Lower.litE, callE, qualifyExprF, qualifyExpr,
              show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
            obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
            obtain ⟨_, vmul, v65, h1, h2, _, evMul, ev65, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
            obtain ⟨wa, vp, h0, eva, evp, hmulBin⟩ := evalExprN_binary_inv evMul
            obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evp
            simp only [evalBinOp, Except.ok.injEq] at hmulBin; subst hmulBin
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
            have hpowLe : 2 ^ (k % 16) ≤ 32768 := Nat.pow_le_pow_right (by decide) (by omega : k % 16 ≤ 15)
            have hmulBound : na * 2 ^ (k % 16) < natLimit := by
              have := Nat.mul_le_mul (by omega : na ≤ 65535) hpowLe
              unfold natLimit; omega
            obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
              (ww.lw.hasSplit32_24 (hdem2.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem2.needCheckU24 rfl)))
              (ww.lw.hasCheckU56 (Or.inl (hdem2.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem2.needSubBorrow56 rfl))
              (ww.lw.hasMul56 (hdem2.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem2.needDivMod56 rfl))
              (b := 65536) hmulBound (by unfold natLimit; omega) (by simpa [Nat.cast_mul] using cdm.toEvalFn)
            simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
            rw [← Nat.shiftLeft_eq]
            refine ⟨.lit (.nat ((na <<< (k % 16)) % 65536)), ?_, .w16 (Nat.mod_lt _ (by decide)), ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
              evalRhs_word2' (P := P) (w := .w16) haEv (b := .lit (.nat k)) rfl rfl rfl hna16 hk16
    · exact False.elim (tLift_throw_false hprim)
  | shiftRight =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      have hVar :
          (tArgE { P, cert, feat := scanFeatures P, sched } vm b .w16 >>= fun xb =>
           (fun s => .ok ((), { s with demand := { s.demand with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tk =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tp =>
           coerceE { P, cert, feat := scanFeatures P, sched } .w16 target
             (.letValue (.tuple [.wildcard, .bind tk]) (callE "divmod_56" [xb, Lower.litE 16])
               (Lower.letE tp (callE "pow_56" [Lower.litE 2, vE tk])
                 (.project (callE "divmod_56" [xa, vE tp]) 0)))) s1 = .ok (res, st') →
          ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w16 .shiftRight) [a, b]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro hv
        obtain ⟨xb, s2, hxb, hv⟩ := bind_ok_inv hv
        obtain ⟨_, s3, hm3, hv⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at hm3; obtain ⟨_, rfl⟩ := hm3
        have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
          constructor <;> intro hd <;> first | exact hd | rfl
        obtain ⟨tk, s4, htk, hv⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at htk; obtain ⟨rfl, rfl⟩ := htk
        obtain ⟨tp, s5, htp, hco⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at htp; obtain ⟨rfl, rfl⟩ := htp
        have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem2 := hleM.trans hdem5
        have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
          (by simp [hdem5.needDivMod56 rfl])
        have hnext : st.nextLocal ≤ s2.nextLocal :=
          Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
        refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [Lower.letE, Lower.litE, callE, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
          show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
          show qualifyName "pow_56" = Lower.qualified "pow_56" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev0
        obtain ⟨_, vk, h1, evDm16, evLetP⟩ := evalExprN_let_wild_tuple2_inv ev0
        obtain ⟨_, wb, v16, h0a, h0b, _, evb, ev16, cdm16⟩ := TypedBackward.evalExprN_call2_inv evDm16
        obtain ⟨nb, hbEv, hnb16, rfl, extB⟩ := eval_tArgE_w16 fc ww hu32Vm hxb hdem2 henv evb
          (fun n hn => hargsOk (by decide) b (by simp) n hn)
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev16
        obtain ⟨rfl, _, hdm16Eq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (by unfold natLimit; omega) (by unfold natLimit; omega) cdm16.toEvalFn
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdm16Eq
        obtain ⟨_, rfl⟩ := hdm16Eq
        obtain ⟨vp, h2, evPow, evProj⟩ := evalExprN_let_bind_inv evLetP
        obtain ⟨_, v2, vk', h1a, h1b, _, ev2, evk', cpow⟩ := TypedBackward.evalExprN_call2_inv evPow
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2
        obtain ⟨hlk, rfl⟩ := evalExprN_var_inv evk'
        simp at hlk; subst hlk
        obtain ⟨rfl, hpLt, rfl⟩ := TypedGadgets.eval_pow_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (ww.lw.hasPow56Loop (hdem5.needPow56 rfl)) (ww.lw.hasPow56 (hdem5.needPow56 rfl))
          (a := 2) (b := nb % 16) (by unfold natLimit; omega) (by unfold natLimit; omega) cpow.toEvalFn
        obtain ⟨vs, evCall2, hget⟩ := TypedBackward.evalExprN_project_inv evProj
        obtain ⟨_, wa, vp', h3a, h3b, _, eva, evp', cdmP⟩ := TypedBackward.evalExprN_call2_inv evCall2
        obtain ⟨na, haEv, hna16, rfl, extA⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1
          (((henv.extend extB).cons_unused (hlocVm.not_mem hnext)).cons_unused
            (hlocVm.not_mem (by omega : st.nextLocal ≤ s2.nextLocal + 1))) eva
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        obtain ⟨hlp, rfl⟩ := evalExprN_var_inv evp'
        simp at hlp; subst hlp
        obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (a := na) (by unfold natLimit; omega) hpLt
          (by simpa [Nat.cast_pow, Nat.cast_ofNat] using cdmP.toEvalFn)
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        rw [← Nat.shiftRight_eq_div_pow]
        refine ⟨.lit (.nat (na >>> (nb % 16))), ?_,
          .w16 (lt_of_le_of_lt (Nat.shiftRight_le _ _) hna16), extB.trans extA⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
          evalRhs_word2' (P := P) (w := .w16) haEv hbEv rfl rfl hna16 hnb16
      cases b with
      | var _ | erased => exact hVar hprim
      | lit l =>
        cases l with
        | str _ => exact hVar hprim
        | nat k =>
          dsimp only at hprim
          have hk16 : k < 65536 := hargsOk (by decide) (.lit (.nat k)) (by simp) k rfl
          simp only [hk16, ↓reduceIte] at hprim
          by_cases hs0 : k % 16 = 0
          · simp only [hs0, beq_self_eq_true, ↓reduceIte] at hprim
            have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv ev0
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            have hsh0 : na >>> (k % 16) = na := by rw [hs0, Nat.shiftRight_zero]
            refine ⟨.lit (.nat (na >>> (k % 16))), ?_, by rw [hsh0]; exact .w16 hna16, ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
              evalRhs_word2' (P := P) (w := .w16) haEv (b := .lit (.nat k)) rfl rfl rfl hna16 hk16
          · have hs0B : (k % 16 == 0) = false := beq_false_of_ne hs0
            simp only [hs0B, Bool.false_eq_true, ↓reduceIte] at hprim
            obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
            obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
            have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
            have hdem1 := hleM.trans hdem2
            have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
              (by simp [hdem2.needDivMod56 rfl])
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            simp only [Lower.litE, callE, qualifyExprF, qualifyExpr,
              show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
            obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
            obtain ⟨_, wa, vp, h1, h2, _, eva, evp, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
            obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evp
            have hpowLim : 2 ^ (k % 16) < natLimit := by
              have : 2 ^ (k % 16) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
              unfold natLimit; omega
            obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
              (ww.lw.hasSplit32_24 (hdem2.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem2.needCheckU24 rfl)))
              (ww.lw.hasCheckU56 (Or.inl (hdem2.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem2.needSubBorrow56 rfl))
              (ww.lw.hasMul56 (hdem2.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem2.needDivMod56 rfl))
              (by unfold natLimit; omega) hpowLim cdm.toEvalFn
            simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
            rw [← Nat.shiftRight_eq_div_pow]
            refine ⟨.lit (.nat (na >>> (k % 16))), ?_,
              .w16 (lt_of_le_of_lt (Nat.shiftRight_le _ _) hna16), ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
              evalRhs_word2' (P := P) (w := .w16) haEv (b := .lit (.nat k)) rfl rfl rfl hna16 hk16
    · exact False.elim (tLift_throw_false hprim)
  | complement =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.subE, Lower.litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
      obtain ⟨v65535, wa, h1, ev65535, eva, hsub⟩ := evalExprN_binary_inv ev0
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65535
      obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
      have hxor : (65535 : Nat) ^^^ na = 65535 - na := allOnes_xor_eq_sub (k := 16) hna16
      have hcast : ((65535 : Nat) : F) - (na : F) = (((65535 ^^^ na : Nat) : F)) := by
        rw [hxor, Nat.cast_sub (by omega : na ≤ 65535)]
      rw [hcast]
      refine ⟨.lit (.nat (65535 ^^^ na)), ?_, .w16 (by omega), ext1⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
        evalRhs_word1 (P := P) (w := .w16) (wop := .complement) haEv rfl rfl (Or.inr hna16)
    · exact False.elim (tLift_throw_false hprim)
  | neg =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨tmp, s2, htmp, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv htmp
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.letE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev0
      obtain ⟨wa, h1, eva, evMatch⟩ := evalExprN_let_bind_inv ev0
      obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨vscr, h2, evScr, hbr⟩ := TypedBackward.evalExprN_match_lit_wild_inv evMatch
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScr
      obtain ⟨hl, rfl⟩ := evalExprN_var_inv evScr
      simp at hl; subst hl
      rcases hbr with ⟨hna0F, evZero⟩ | ⟨hnaNe0F, evSub⟩
      · have hna0 : na = 0 := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
          (by simpa using Value.field.inj hna0F)
        subst hna0
        simp only [Lower.litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Nat.cast_zero] at evZero
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evZero
        refine ⟨.lit (.nat ((65536 - 0) % 65536)), ?_,
          by simpa using (TVR.w16 (n := 0) (by decide) : TVR P cert (scanFeatures P) _ .w16 _ _), ext1⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w16) (wop := .neg) haEv rfl rfl (Or.inr hna16)
      · have hnaPos : 0 < na := by
          by_contra h0
          have : na = 0 := by omega
          subst this; simp at hnaNe0F
        simp only [Lower.subE, Lower.litE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSub
        obtain ⟨v65, vtmp, h3, ev65, evTmp, hsub⟩ := evalExprN_binary_inv evSub
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
        obtain ⟨hl', rfl⟩ := evalExprN_var_inv evTmp
        simp at hl'; subst hl'
        simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
        have hmod : (65536 - na) % 65536 = 65536 - na := Nat.mod_eq_of_lt (by omega)
        have hcast : ((65536 : Nat) : F) - (na : F) = ((((65536 - na) % 65536 : Nat) : F)) := by
          rw [hmod, Nat.cast_sub (by omega : na ≤ 65536)]
        rw [hcast]
        refine ⟨.lit (.nat ((65536 - na) % 65536)), ?_, .w16 (by omega), ext1⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w16) (wop := .neg) haEv rfl rfl (Or.inr hna16)
    · exact False.elim (tLift_throw_false hprim)
  | convert w' =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      cases w' with
      | w8 =>
        obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
        obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
        have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem1 := hleM.trans hdem2
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
          (by simp [hdem2.needDivMod56 rfl])
        refine eval_coerceE_word fc ww (Or.inl rfl)
          (fun h32 => hu32Tier (Or.inr (Or.inl (h32.resolve_left (by decide))))) hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [callE, Lower.litE, qualifyExprF, qualifyExpr,
          show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
        obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
        obtain ⟨_, wa, v256, h1, h2, _, eva, ev256, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
        obtain ⟨na, haEv, hna16, rfl, ext⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
        obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasDivModU8 (hdem2.needDivMod56 rfl))
          (by unfold TypedGadgets.fieldBound64; omega) (Nat.le_refl 256) cdm.toEvalFn
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        refine ⟨.lit (.nat (na % 256)), ?_, .w8 (Nat.mod_lt na (by decide)), ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w16) (wop := .convert .w8) haEv rfl rfl (Or.inr hna16)
      | w16 =>
        have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        obtain ⟨na, haEv, hna16, rfl, ext⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv ev0
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        refine ⟨.lit (.nat na), ?_, .w16 hna16, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w16) (wop := .convert .w16) haEv rfl rfl (Or.inr hna16)
      | w32 =>
        obtain ⟨e32, s2, hco32, hcoT⟩ := bind_ok_inv hprim
        have hdem2 := (TypedBackward.coerceE_spec hcoT).1.demand.trans hdem
        have hdem1 := (TypedBackward.coerceE_spec hco32).1.demand.trans hdem2
        have h32Tier : lp.tier = .u32 ∨ lp.tier = .u64 := hu32Tier (Or.inl rfl)
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => h32Tier) hcoT hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        exact eval_coerceE_word fc ww (Or.inl rfl) (fun _ => h32Tier) hco32 hdem2 ev0
          (fun w1 hm1 ev1 => by
            obtain ⟨na, haEv, hna16, rfl, ext⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv ev1
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            refine ⟨.lit (.nat na), ?_, .w16 hna16, ext⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
              evalRhs_word1 (P := P) (w := .w16) (wop := .convert .w32) haEv rfl rfl (Or.inr hna16))
          (fun v hv => by
            cases v with
            | lit l =>
              cases l with
              | nat n =>
                simp only [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs] at hv
                cases ha : a.eval ρ with
                | none => simp [ha] at hv
                | some va =>
                  cases va with
                  | lit la =>
                    cases la with
                    | nat na =>
                      have hna16 : na < 65536 := hargsOk (by decide) a (by simp) na ha
                      simp only [ha, Option.map, IxCC.Fir.primResult, IxCC.Fir.natArgs,
                        IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, IxCC.Src.WordOp.arity,
                        IxCC.Src.WordOp.isDecision, IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val,
                        IxCC.Src.Width.size, IxCC.Src.Width.bits, hna16] at hv
                      simp at hv; subst hv; unfold CoerceTargetOkWord; dsimp only; unfold U32.base; omega
                    | str _ => simp [ha, IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Fir.arrResult] at hv
                  | erased | ctor _ _ => simp [ha, IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Fir.arrResult] at hv
              | str _ => trivial
            | erased | ctor _ _ => trivial)
      | w64 =>
        obtain ⟨e64, s2, hco64, hcoT⟩ := bind_ok_inv hprim
        have hdem2 := (TypedBackward.coerceE_spec hcoT).1.demand.trans hdem
        have hdem1 := (TypedBackward.coerceE_spec hco64).1.demand.trans hdem2
        refine eval_coerceE_word fc ww (Or.inl rfl)
          (fun h32 => hu32Tier (Or.inr (Or.inl (h32.resolve_left (by decide))))) hcoT hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        exact eval_coerceE_word fc ww (Or.inl rfl) (fun h32 => by rcases h32 with h | h <;> cases h)
          hco64 hdem2 ev0
          (fun w1 hm1 ev1 => by
            obtain ⟨na, haEv, hna16, rfl, ext⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv ev1
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            refine ⟨.lit (.nat na), ?_, .w16 hna16, ext⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
              evalRhs_word1 (P := P) (w := .w16) (wop := .convert .w64) haEv rfl rfl (Or.inr hna16))
          (fun _ _ => trivial)
    · exact False.elim (tLift_throw_false hprim)
  | decEq | decLt | decLe | clz64 | mulWideLo | mulWideHi | divWideQ | divWideR
  | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
    dsimp only at hprim
    exact False.elim (tLift_throw_false hprim)

/-! ### Unified Word-Primitive Backward Soundness Dispatcher (`eval_tPrimE_word_sound_N`) -/

/-- **Unified backward soundness dispatcher for ALL fixed-width word primitives in
`TypedLower.tPrimE`** across `.w8`, `.w16`, `.w32`, and `.w64`, for arbitrary `as : List Arg`,
arbitrary `vm : TVarMap`, and arbitrary `target : Rep` (ZERO `isNatCoreRep`/`datasNatCoreReps`
restrictions!). Ready to drop straight into `TypedBackward.eval_tPrimE` and `BigNatWholeProof`. -/
theorem eval_tPrimE_word_sound_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap}
    {w : IxCC.Src.Width} {wop : IxCC.Src.WordOp} {as : List Arg} {target : Rep}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hu32Tier : (w = .w32 ∨ wop.resultWidth w = .w32 ∨ target = .w32 ∨ ∃ p ∈ vm, p.2.2 = .w32) →
      lp.tier = .u32 ∨ lp.tier = .u64)
    (hlocVm : Lower.AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (hargsOk : WordArgsOk w wop ρ as)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm (.word w wop) as target st = .ok (res, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, IxCC.Fir.evalRhs P ρ (.prim (.word w wop) as) = .ok v →
      CoerceTargetOkWord target v) :
    ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word w wop) as) = .ok v ∧
      TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
  cases w with
  | w8 =>
    exact eval_tPrimE_w8_sound_N fc ww (fun h32 => hu32Tier (Or.inr h32))
      hlocVm hargsOk hprim hdem henv ev hTarget
  | w16 =>
    exact eval_tPrimE_w16_sound_N fc ww (fun h32 => hu32Tier (Or.inr h32))
      hlocVm hargsOk hprim hdem henv ev hTarget
  | w32 =>
    exact eval_tPrimE_w32_sound_N fc ww (hu32Tier (Or.inl rfl))
      hargsOk hprim hdem henv ev hTarget
  | w64 =>
    exact eval_tPrimE_w64_sound_N fc ww hlocVm hprim hdem henv ev hTarget

/-- Convenience drop-in corollary of `eval_tPrimE_word_sound_N` accepting
`TypedBackward.CoerceTargetOk` directly (matching `TypedBackward.eval_tPrimE`'s `hTarget`). -/
theorem eval_tPrimE_word_sound_N_of_coerceTargetOk {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap}
    {w : IxCC.Src.Width} {wop : IxCC.Src.WordOp} {as : List Arg} {target : Rep}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hu32Tier : (w = .w32 ∨ wop.resultWidth w = .w32 ∨ target = .w32 ∨ ∃ p ∈ vm, p.2.2 = .w32) →
      lp.tier = .u32 ∨ lp.tier = .u64)
    (hlocVm : Lower.AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (hargsOk : WordArgsOk w wop ρ as)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm (.word w wop) as target st = .ok (res, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, IxCC.Fir.evalRhs P ρ (.prim (.word w wop) as) = .ok v →
      TypedBackward.CoerceTargetOk P cert (scanFeatures P) target v) :
    ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word w wop) as) = .ok v ∧
      TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' :=
  eval_tPrimE_word_sound_N fc ww hu32Tier hlocVm hargsOk hprim hdem henv ev
    (fun v hv => coerceTargetOk_toWord (hTarget v hv))

end WordPrimSound

/-! ## Axiom Hygiene Pins (`S4-03` Part 1) -/

/--
info: 'IxCC.AiurBackend.TypedWordBackward.wordWorld_of_checkTypedWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms wordWorld_of_checkTypedWorld

/-- info: 'IxCC.AiurBackend.TypedWordBackward.eval_w_divmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_w_divmod

/-- info: 'IxCC.AiurBackend.TypedWordBackward.eval_u64_shr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_u64_shr

/-- info: 'IxCC.AiurBackend.TypedWordBackward.eval_u64_shl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_u64_shl

/-- info: 'IxCC.AiurBackend.TypedWordBackward.eval_tPrimE_word_sound_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_tPrimE_word_sound_N

/-- info: 'IxCC.AiurBackend.TypedWordBackward.eval_u64ToObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_u64ToObj

/-- info: 'IxCC.AiurBackend.TypedWordBackward.eval_objToU32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_objToU32

/-- info: 'IxCC.AiurBackend.TypedWordBackward.eval_objToU64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_objToU64

/-- info: 'IxCC.AiurBackend.TypedWordBackward.eval_objLowU32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_objLowU32

/-- info: 'IxCC.AiurBackend.TypedWordBackward.eval_objLowU64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_objLowU64

end IxCC.AiurBackend.TypedWordBackward
