import IxCC.Cfg.Rc.ArrayNative
import IxCC.Cfg.Rc.Public

/-! # Certified RC Array Public Lowering & Unified Dispatch (`IxCC.Cfg.Rc.ArrayPublic`)

Wraps `Cfg.Rc.ArrayNative.lower` with the public `cx_drop` export calling unified `Gen.decArr`,
and provides `Cfg.Rc.Public.lowerUnified`, which dispatches:
* array-free programs to the exact unchanged `Cfg.Rc.Public.lower` (100% byte-identical), and
* array-using programs to `Cfg.Rc.ArrayPublic.lower`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Native

/-- Exact caller-saved clobber sets for the certified RC array route (`Gen.decArr` +
`Rt.Rc.Array.Ops` + tagged-ABI wrappers): preserves all tight core RC clobbers from
`Layout.clobbers` and adds minimal caller-saved clobber sets for leaf/read-only array runtime
procedures (`arrClassFor`, `arrClassWords`, `Ops.size`, `Ops.get`, `Ops.allocCell`,
`wrapEmpty`, `wrapSize`, `wrapGet`). Validated mechanically by `Xv.Validate` / `Xv.Stacking`. -/
def Layout.arrClobbers (l : Layout) (base : Xv.Xl.Env) (fn : Lir.FunId) : List X86.GPR :=
  let b := ArrayNative.arrBase l
  if fn == b + 0 then [.rax, .rcx, .rdx, .rsi, .rdi]           -- arrClassFor (leaf, bsr + shl cl)
  else if fn == b + 1 then [.rax, .rcx, .rdx, .rsi]            -- arrClassWords (leaf, shl cl)
  else if fn == b + 5 then [.rax]                              -- Ops.size (1-load leaf)
  else if fn == b + 6 then [.rax, .rcx, .rdx]                  -- Ops.get (bounds-checked load leaf)
  else if fn == b + 13 then [.rax, .rcx, .rdx]                 -- Ops.allocCell (leaf allocator)
  else if fn == ArrayNative.arrOpWrapperId l 0 then [.rax]     -- wrapEmpty
  else if fn == ArrayNative.arrOpWrapperId l 2 then [.rax, .rcx, .r11] -- wrapSize
  else if fn == ArrayNative.arrOpWrapperId l 3 then [.rax, .rcx, .rdx, .rsi, .r11] -- wrapGet
  else l.clobbers base fn

/-- Clobber environment for the certified RC array route. -/
def Layout.arrEnv (l : Layout) (base : Xv.Xl.Env) : Xv.Xl.Env :=
  { base with clobbers := l.arrClobbers base }

end IxCC.Cfg.Rc.Native

namespace IxCC.Cfg.Rc.ArrayPublic

open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.Public

/-- Lower an array-using `Cfg.Rc.Program` to a `Public.Lowered` runtime with `cx_drop` calling
unified `Gen.decArr`. -/
def lower (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except String Lowered := do
  let original ← ArrayNative.lower config F bodies P borrows uniqs ll
  let layout : Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  let drop := original.program.funcs.size
  let program : Lir.Program :=
    { original.program with funcs := original.program.funcs.push (dropWrapper layout.decProc) }
  program.check
  return { runtime := { original with program }, drop }

end IxCC.Cfg.Rc.ArrayPublic

namespace IxCC.Cfg.Rc.Public

/-- Unified certified plain-RC public lowering:
* array-free programs run the exact unchanged `Cfg.Rc.Public.lower` (preserving 100% byte-identity);
* programs with array primitives run `Cfg.Rc.ArrayPublic.lower` (unified `Gen.decArr` + boxed array
  runtime procedures and tagged-ABI wrappers). -/
def lowerUnified (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except String Lowered :=
  if F.hasArrPrim then
    ArrayPublic.lower config F bodies P borrows uniqs ll
  else
    Public.lower config F bodies P borrows uniqs

/-- Exact byte-identity preservation for all array-free programs: `lowerUnified` reduces
definitionally to `Public.lower` whenever `F.hasArrPrim = false`. -/
theorem lowerUnified_arrayFree_eq (config : Rt.Config) (F : Fir.Program)
    (bodies : Src.NatMap Own.Plain.Code) (P : Program)
    (borrows : Own.Plain.BorrowSigs := .leaf) (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : Rt.Rc.Array.ListLayout := {})
    (hfree : F.hasArrPrim = false) :
    lowerUnified config F bodies P borrows uniqs ll =
      Public.lower config F bodies P borrows uniqs := by
  simp [lowerUnified, hfree]

end IxCC.Cfg.Rc.Public
