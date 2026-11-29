import IxCC.Cfg.Rc.ArrayNative
import IxCC.Cfg.Rc.Public

/-! # Certified RC Array Public Lowering & Unified Dispatch (`IxCC.Cfg.Rc.ArrayPublic`)

Wraps `Cfg.Rc.ArrayNative.lower` with the public `cx_drop` export calling unified `Gen.decArr`,
and provides `Cfg.Rc.Public.lowerUnified`, which dispatches:
* array-free programs to the exact unchanged `Cfg.Rc.Public.lower` (100% byte-identical), and
* array-using programs to `Cfg.Rc.ArrayPublic.lower`. -/

set_option autoImplicit false

namespace IxCC.Fir

mutual
/-- Whether a `Fir.Code` term contains any array primitive (`Lam.Prim.arr`). -/
def Code.hasArrPrim : Code → Bool
  | .bind _ rhs k => rhs.isArrPrim || k.hasArrPrim
  | .jp _ _ _ b k => b.hasArrPrim || k.hasArrPrim
  | .case _ alts d => altsHaveArrPrim alts || optHasArrPrim d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def altsHaveArrPrim : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => b.hasArrPrim || altsHaveArrPrim rest

def optHasArrPrim : Option Code → Bool
  | none => false
  | some c => c.hasArrPrim
end

/-- Whether any function in `F` contains an array primitive (`Lam.Prim.arr`). -/
def Program.hasArrPrim (F : Program) : Bool :=
  (List.range F.size).any fun f =>
    match F.fun? f with
    | some fd => fd.body.hasArrPrim
    | none => false

/-- Whether a `Fir.Rhs` is a `toList` array primitive. -/
def Rhs.isToListPrim : Rhs → Bool
  | .prim (.arr .toList) _ => true
  | _ => false

mutual
/-- Whether a `Fir.Code` term contains a `toList` array primitive (`Lam.Prim.arr .toList`). -/
def Code.hasToList : Code → Bool
  | .bind _ rhs k => rhs.isToListPrim || k.hasToList
  | .jp _ _ _ b k => b.hasToList || k.hasToList
  | .case _ alts d => altsHaveToList alts || optHasToList d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def altsHaveToList : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => b.hasToList || altsHaveToList rest

def optHasToList : Option Code → Bool
  | none => false
  | some c => c.hasToList
end

/-- Whether any function in `F` contains a `toList` array primitive (`Lam.Prim.arr .toList`). -/
def Program.hasToList (F : Program) : Bool :=
  (List.range F.size).any fun f =>
    match F.fun? f with
    | some fd => fd.body.hasToList
    | none => false

end IxCC.Fir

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
