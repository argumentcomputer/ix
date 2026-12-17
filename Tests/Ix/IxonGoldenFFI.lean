module
public import Tests.Ix.IxonGolden

public section
namespace Tests.IxonGolden
open Ixon

@[extern "rs_roundtrip_ixon_expr"] opaque roundtripExpr : @& Expr → Expr
@[extern "rs_roundtrip_ixon_constant"] opaque roundtripConstant : @& Constant → Constant
@[extern "rs_eq_expr_serialization"] opaque equalExprBytes : @& Expr → @& ByteArray → Bool
@[extern "rs_eq_constant_serialization"] opaque equalConstantBytes : @& Constant → @& ByteArray → Bool

def runFFI (cases : List ExprCase) : IO Nat := do
  let mut checks := 0
  for ⟨name, expr, _⟩ in cases do
    unless roundtripExpr expr == expr do
      throw <| IO.userError s!"{name}: FFI roundtrip differs"
    unless equalExprBytes expr (runPut (putExpr expr)) do
      throw <| IO.userError s!"{name}: Lean/Rust bytes differ"
    checks := checks + 2
  let typ := Expr.all (.sort 0) (.letE true .borrow (.sort 0) (.var 0) (.sort 0))
  let value := lambdaTelescope
  let ctor : Constructor := ⟨true, 5, 1, 2, 3, FieldModes.ofArray #[.shared, .inherited, .shared], typ⟩
  let ind : Inductive := ⟨false, 5, 2, 3, typ, #[ctor]⟩
  let recr : Recursor := ⟨true, false, 5, 1, 2, 3, 4, typ, #[⟨3, value⟩]⟩
  let defn : Definition := ⟨.opaq, .part, { alloc := .noRc, boundedStack := true }, 5, typ, value⟩
  let defnIp : Definition := { defn with asserts := { inPlace := true } }
  let defnUb : Definition := { defn with asserts := { alloc := .noAlloc, unboxed := true } }
  let defnBoth : Definition := { defn with asserts := { boundedStack := true, inPlace := true, unboxed := true } }
  -- the extension byte follows the flags byte; a zero or reserved extension byte is refused
  for (bad : UInt8) in [0, 4, 8, 0x80] do
    let bytes := runPut (putDefinition defnIp)
    let patched := bytes.set! 1 bad
    if (runGet getDefinition patched).toOption.isSome then
      throw <| IO.userError s!"definition: non-canonical extension byte {bad} accepted"
    checks := checks + 1
  let infos : Array (String × ConstantInfo) := #[
    ("definition", .defn defn), ("definition in_place", .defn defnIp),
    ("definition no_alloc unboxed", .defn defnUb), ("definition all asserts", .defn defnBoth), ("recursor", .recr recr),
    ("axiom", .axio ⟨true, 5, typ⟩), ("quotient", .quot ⟨.lift, 5, typ⟩),
    ("mutual", .muts #[.defn defn, .indc ind, .recr recr])]
  for (name, info) in infos do
    let c : Constant := ⟨info, #[value], #[], #[.zero],
      #[⟨false, 0, 0, #[.never ⟨.uniqueBorrowed, .borrowed⟩, .ifAllZero #[0] ⟨.erased, .shared⟩]⟩]⟩
    unless roundtripConstant c == c do
      throw <| IO.userError s!"{name}: declaration FFI roundtrip differs"
    unless equalConstantBytes c (serConstant c) do
      throw <| IO.userError s!"{name}: declaration Lean/Rust bytes differ"
    checks := checks + 2
  return checks

end Tests.IxonGolden
