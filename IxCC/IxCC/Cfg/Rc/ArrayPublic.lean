import IxCC.Cfg.Rc.ArrayInline

/-! # Certified RC Array Public Lowering (`IxCC.Cfg.Rc.ArrayPublic`)

Wraps `Cfg.Rc.ArrayInline.lowerPublic` (inline RC + array fast paths for `inc`, `dec`,
`Array.empty`, `Array.size`, bounds-checked `Array.get`, and unique in-place `Array.set`,
with the public `cx_drop` export calling the unified release at `l.decProc`: `Gen.decArr`
replaced by `FastDecArr.fastDecArr`). `Cfg.Rc.Public.lowerUnifiedAuto`
lowers every program through it except array-free ones admitted with deep uniqueness. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Native

/-- Exact caller-saved clobber sets for the certified RC array route (`FastDecArr.fastDecArr` +
`Rt.Rc.Array.Ops` + tagged-ABI wrappers): preserves all tight core RC clobbers from
`Layout.clobbers` and adds minimal caller-saved clobber sets for leaf/read-only array runtime
procedures (`arrClassFor`, `arrClassWords`, `Ops.size`, `Ops.get`, `Ops.allocCell`,
`wrapEmpty`, `wrapSize`, `wrapGet`). Validated mechanically by `Xv.Validate` / `Xv.Stacking`. -/
def Layout.arrClobbers (l : Layout) (base : Xv.Xl.Env) (fn : Lir.FunId) : List X86.GPR :=
  let b := ArrayNative.arrBase l
  if fn == b + 0 then [.rax, .rcx, .rdx, .rsi, .rdi]           -- arrClassFor (leaf, bsr + shl cl)
  else if fn == b + 1 then [.rax, .rcx, .rdx, .rsi]            -- arrClassWords (leaf, shl cl)
  else if fn == b + 5 then [.rax]                              -- Ops.size (1-load leaf)
  else if fn == b + 6 then [.rax, .rcx, .rdx]                  -- Ops.get .boxed (bounds-checked load leaf)
  else if fn == b + 13 then [.rax, .rcx, .rdx]                 -- Ops.allocCell (leaf allocator)
  else if fn == b + 29 then [.rax, .rcx, .rdx]                 -- Ops.get .w8 (bounds-checked load leaf)
  else if fn == b + 39 then [.rax, .rcx, .rdx]                 -- Ops.get .w32 (bounds-checked load leaf)
  else if fn == ArrayNative.arrOpWrapperId l 0 then [.rax]     -- wrapEmpty
  else if fn == ArrayNative.arrOpWrapperId l 2 then [.rax, .rcx, .r11] -- wrapSize
  else l.clobbers base fn

/-- Clobber environment for the certified RC array route. -/
def Layout.arrEnv (l : Layout) (base : Xv.Xl.Env) : Xv.Xl.Env :=
  { base with clobbers := l.arrClobbers base }

end IxCC.Cfg.Rc.Native

namespace IxCC.Cfg.Rc.ArrayPublic

open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.Public

/-- Lower an array-using `Cfg.Rc.Program` to a `Public.Lowered` runtime with certified inline
RC & array fast paths (`ArrayInline.lowerPublic`) and `cx_drop` calling the unified release (`FastDecArr.fastDecArr`). -/
def lower (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except String Lowered :=
  ArrayInline.lowerPublic config F bodies P borrows uniqs ll

end IxCC.Cfg.Rc.ArrayPublic
