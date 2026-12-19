module

public import IxCK.Kernel.Checker.FinalCheck

@[expose] public section

/-!
# Certified Unmodified-Kernel x86-64 Bridge (`IxCK.Experimental.X86.FinalBridge`)

Minimal additive wrapper calling the **unmodified** certified kernel
(`Ix.Kernel.CoreFinal` and `Ix.Kernel.checkDeclsTrieFinal`) through clean
1-argument `Nat → Nat` entrypoints suitable for direct compilation via
`ix compile` + `ixcc compile --rc on --opt --nat-cells --exe ... --embed-cert --grounded`
and `ixcc verify-exe --nat-cells --grounded`.

Zero edits to `IxCK/Kernel/Checker/*`, zero `IxCC` imports, zero `String` literals,
zero `Std.HashMap`, zero `USize`.

Two targets are exposed for empirical budget and performance measurement:
1. `finalCoreCheckSlice (caseId : Nat) : Nat` — typing core only (`annotateFinal`,
   `inferFinal`, `ensureSortFinal`, `isDefEqFinal`, without `NativeFast` inductive
   installation); fast-compiling baseline.
2. `finalCheckSlice (caseId : Nat) : Nat` — full declaration checker
   (`checkDeclsTrieFinal`), exercising basis installation, theorem/definition
   checking, and arbitrary-precision `Nat` reduction.
-/

set_option autoImplicit false

namespace Ix.Experimental.X86

open Ix.Kernel

def bridgeFuel : Nat := 128

/-- Construct a deterministic 32-byte `Address` from one byte tag (zero `String` literals). -/
def mkTagBytesLoop (tag : UInt8) : Nat → Array UInt8 → Array UInt8
  | 0, acc => acc
  | n + 1, acc => mkTagBytesLoop tag n (acc.push tag)

def mkTagAddress (tag : UInt8) : Address :=
  ⟨ByteArray.mk (mkTagBytesLoop tag 32 (Array.emptyWithCapacity 32))⟩

/-- Universe-polymorphic identity type `∀ (α : Sort (u + 1)), α → α`. -/
def bridgePolyIdType : Expr .anon :=
  let sortU1 : Expr .anon := .sort (.succ (.param 0))
  .forallE sortU1 (.forallE (.bvar 0) (.bvar 1) .leanNever) .leanNever

/-- Valid polymorphic identity term `fun (α : Sort (u + 1)) (x : α) => x`. -/
def bridgePolyIdVal : Expr .anon :=
  let sortU1 : Expr .anon := .sort (.succ (.param 0))
  .lam sortU1 (.lam (.bvar 0) (.bvar 0) .leanNever) .leanNever

/-- Ill-typed negative control `fun (α : Sort (u + 1)) (_ : α) => α`. -/
def bridgePolyIdBadVal : Expr .anon :=
  let sortU1 : Expr .anon := .sort (.succ (.param 0))
  .lam sortU1 (.lam (.bvar 0) (.bvar 1) .leanNever) .leanNever

/-- Run unmodified `CoreFinal` (`annotateFinal` + `inferFinal` + `ensureSortFinal` +
`isDefEqFinal`) on a `(type, value)` pair against `ctx`. Returns `true` iff accepted. -/
def runCorePair (ctx : FinalEnv .anon) (ty val : Expr .anon) : Bool :=
  match annotateFinal bridgeFuel ctx false 0 ty with
  | .error _ => false
  | .ok tyA =>
    match inferFinal bridgeFuel ctx 0 tyA with
    | .error _ => false
    | .ok stype =>
      match ensureSortFinal bridgeFuel ctx 0 stype with
      | .error _ => false
      | .ok _ =>
        match annotateFinal bridgeFuel ctx false 0 val with
        | .error _ => false
        | .ok valA =>
          match inferFinal bridgeFuel ctx 0 valA with
          | .error _ => false
          | .ok vtype =>
            match isDefEqFinal bridgeFuel ctx 0 vtype tyA with
            | .ok true => true
            | _ => false

/-- Check `Nat` literal `> 2^63` (`2^100`) typing in unmodified `CoreFinal` over
the pinned `Nat` basis (`BasisKind.natK.declsA`). -/
def runCoreBigNat : Bool :=
  let trie := mkTrieOfEnv ⟨BasisKind.natK.declsA⟩
  let ctx := mkFinalEnvAt0 trie
  let big : Nat := (1 : Nat) <<< 100
  let natTy : Expr .anon := .const natName []
  let bigVal : Expr .anon := .lit (.natVal big)
  runCorePair ctx natTy bigVal

def coreBenchLoop (ctx : FinalEnv .anon) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    let ok := runCorePair ctx bridgePolyIdType bridgePolyIdVal
    coreBenchLoop ctx n (if ok then acc + 1 else acc)

/-- **Certified `CoreFinal` x86-64 entrypoint (`Nat → Nat`, Mode `0x03` grounded compatible)**:
* `0`: negative control (`polyIdBadVal` → `0`)
* `1`: valid `polyId.{u}` → `1`
* `2`: valid `False → False` over pinned `False` basis → `1`
* `3`: negative control (bad `False` proof → `0`)
* `4`: arbitrary-precision `Nat` literal `2^100` over pinned `Nat` basis → `1`
* `≥ 100`: micro-benchmark running `caseId - 100` checks of `polyId` via unmodified `CoreFinal`. -/
def finalCoreCheckSlice (caseId : Nat) : Nat :=
  if caseId == 0 then
    let ctx := mkFinalEnvAt0 KeyTrie.empty
    if runCorePair ctx bridgePolyIdType bridgePolyIdBadVal then 1 else 0
  else if caseId == 1 then
    let ctx := mkFinalEnvAt0 KeyTrie.empty
    if runCorePair ctx bridgePolyIdType bridgePolyIdVal then 1 else 0
  else if caseId == 2 then
    let ctx := mkFinalEnvAt0 (mkTrieOfEnv ⟨BasisKind.falseK.declsA⟩)
    let fTy : Expr .anon := .const falseName []
    let impF : Expr .anon := .forallE fTy fTy .leanNever
    let idF : Expr .anon := .lam fTy (.bvar 0) .leanNever
    if runCorePair ctx impF idF then 1 else 0
  else if caseId == 3 then
    let ctx := mkFinalEnvAt0 (mkTrieOfEnv ⟨BasisKind.falseK.declsA⟩)
    if runCorePair ctx (.const falseName []) (.sort .zero) then 1 else 0
  else if caseId == 4 then
    if runCoreBigNat then 1 else 0
  else if Nat.ble 100 caseId then
    let ctx := mkFinalEnvAt0 KeyTrie.empty
    coreBenchLoop ctx (caseId - 100) 0
  else 0

/-- Check one full declaration list via unmodified `Ix.Kernel.checkDeclsTrieFinal`. -/
def runFullFinalCase (caseId : Nat) : Bool :=
  let key : Key .anon := .id (mkTagAddress (UInt8.ofNat (caseId &&& 0xFF)))
  if caseId == 1 then
    let cv : ConstantVal .anon := ⟨key, [0], bridgePolyIdType⟩
    let planned : List (ConstantInfo .anon) := [.defnInfo cv bridgePolyIdVal (.regular 1)]
    let ds : List (Declaration .anon) := [.defnDecl cv bridgePolyIdVal (.regular 1)]
    match checkDeclsTrieFinal bridgeFuel false [] planned ds with
    | .ok _ => true
    | .error _ => false
  else if caseId == 2 then
    let fTy : Expr .anon := .const falseName []
    let impFRaw : Expr .anon := .forallE fTy fTy .leanNever
    let idFRaw : Expr .anon := .lam fTy (.bvar 0) .leanNever
    let impFAnn : Expr .anon := .forallE fTy fTy .leanAlways
    let idFAnn : Expr .anon := .lam fTy (.bvar 0) .leanAlways
    let planned : List (ConstantInfo .anon) :=
      BasisKind.falseK.declsA ++ [.thmInfo ⟨key, [], impFAnn⟩ idFAnn]
    let ds : List (Declaration .anon) :=
      [.basisDecl .falseK, .thmDecl ⟨key, [], impFRaw⟩ idFRaw]
    match checkDeclsTrieFinal bridgeFuel false [] planned ds with
    | .ok _ => true
    | .error _ => false
  else if caseId == 3 then
    let cv : ConstantVal .anon := ⟨key, [], .const falseName []⟩
    let planned : List (ConstantInfo .anon) :=
      BasisKind.falseK.declsA ++ [.thmInfo cv (.sort .zero)]
    let ds : List (Declaration .anon) :=
      [.basisDecl .falseK, .thmDecl cv (.sort .zero)]
    match checkDeclsTrieFinal bridgeFuel false [] planned ds with
    | .ok _ => true
    | .error _ => false
  else if caseId == 4 then
    let big : Nat := (1 : Nat) <<< 100
    let cv : ConstantVal .anon := ⟨key, [], .const natName []⟩
    let val : Expr .anon := .lit (.natVal big)
    let planned : List (ConstantInfo .anon) :=
      BasisKind.natK.declsA ++ [.defnInfo cv val (.regular 1)]
    let ds : List (Declaration .anon) :=
      [.basisDecl .natK, .defnDecl cv val (.regular 1)]
    match checkDeclsTrieFinal bridgeFuel false [] planned ds with
    | .ok _ => true
    | .error _ => false
  else
    let cv : ConstantVal .anon := ⟨key, [0], bridgePolyIdType⟩
    let planned : List (ConstantInfo .anon) := [.defnInfo cv bridgePolyIdBadVal (.regular 1)]
    let ds : List (Declaration .anon) := [.defnDecl cv bridgePolyIdBadVal (.regular 1)]
    match checkDeclsTrieFinal bridgeFuel false [] planned ds with
    | .ok _ => true
    | .error _ => false

def fullBenchLoop : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    let ok := runFullFinalCase 1
    fullBenchLoop n (if ok then acc + 1 else acc)

/-- **Full certified `checkDeclsTrieFinal` x86-64 entrypoint (`Nat → Nat`)**:
runs unmodified `Ix.Kernel.checkDeclsTrieFinal` (already proved into `StrongModel`
and `no_proof_of_False` in `IxCK/Kernel/Audit/FinalAudit.lean`). -/
def finalCheckSlice (caseId : Nat) : Nat :=
  if Nat.ble 100 caseId then
    fullBenchLoop (caseId - 100) 0
  else
    if runFullFinalCase caseId then 1 else 0

end Ix.Experimental.X86
