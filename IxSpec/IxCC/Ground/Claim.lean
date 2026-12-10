import IxCC.Ixon.Address
import IxCK.Kernel.Expr

set_option autoImplicit false

namespace IxCC.Correct

/-- The type of a root's parameter. `Nat` is Lean's `Nat`: no width. -/
inductive ArgTy where
  | nat
  | erased (term : Ix.Kernel.Expr .anon)
  deriving DecidableEq, Repr, Inhabited

/-- The number of `Nat` parameters: the arguments an invocation passes. -/
def ArgTy.natCount : List ArgTy → Nat
  | [] => 0
  | .nat :: ps => natCount ps + 1
  | .erased _ :: ps => natCount ps

/-- A field of a first-order data constructor. -/
inductive FieldTy where
  | nat
  | sub (ty : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- One constructor of a first-order data type: its address and its fields. -/
structure DataCtor where
  addr : Ixon.Address
  fields : List FieldTy
  deriving DecidableEq, Repr, Inhabited

/-- A first-order data family. -/
structure DataTy where
  levels : List Ix.Kernel.Level
  params : List (Ix.Kernel.Expr .anon)
  types : List (List DataCtor)
  root : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The type of a root's result. -/
inductive ResTy where
  | nat
  | enum (ctors : List Ixon.Address)
  | word (bits : Nat) (ofNat : Ixon.Address)
  | data (ty : DataTy)
  deriving DecidableEq, Repr, Inhabited

/-- The constants a `ByteArray` literal is built from, by address. -/
structure BytesAddrs where
  byteArrayMk : Ixon.Address
  arrayMk : Ixon.Address
  listNil : Ixon.Address
  listCons : Ixon.Address
  uint8 : Ixon.Address
  uint8OfNat : Ixon.Address
  deriving DecidableEq, Repr, Inhabited

/-- How arguments reach the process and how the result leaves it. -/
inductive Convention where
  | argvDecimal
  | stdinBytes (bytes : BytesAddrs)
  deriving DecidableEq, Repr, Inhabited

/-- The application binary interface of the root. -/
structure Abi where
  convention : Convention := .argvDecimal
  params : List ArgTy
  result : ResTy
  deriving DecidableEq, Repr, Inhabited

namespace Abi

def arity (abi : Abi) : Nat := ArgTy.natCount abi.params

end Abi

end IxCC.Correct
