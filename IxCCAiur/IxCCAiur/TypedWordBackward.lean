import IxCCAiur.TypedBackward
import IxCCAiur.KernelPrimSpec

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
open IxCC.AiurBackend.Lower (callE vE qualifyExprF qualifyExpr qualifyName)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedBackward (TVR TEnvRel TVR_w32_inv TVR_w64_inv
  evalExprN_project_inv evalExprN_call2_inv)
open IxCC.AiurBackend.Backward (EvalExprN EvalFnN evalExprN_var_inv)
open IxCC.AiurBackend.Gadgets (isU64Val U64Contracts)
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
    (hlow : TypedLower.lowerProgram P cert sched = .ok lp)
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

end IxCC.AiurBackend.TypedWordBackward
