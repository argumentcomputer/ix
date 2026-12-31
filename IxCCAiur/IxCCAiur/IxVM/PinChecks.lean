import Ix.Cert.ProgramBridge.CompiledPackageChecks

/-! # Executable pin checks for compiled IxVM

The compiler CLI and the soundness proofs share the sixteen-field root check
and static ROM depth bound. Their inputs come from the compiled certificate
and its circuit metadata.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.CompiledChain

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.Tiling.Grouped (allChips)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.ProgramBridge (CompiledCertOf)
open Ix.Cert.IxVMBridge (unitWireFp zeroDigest shapedCheckFast)

/-- The sixteen scalar `.field` wire arguments for a 16-word `--params-entry` entry
`IxVM::verify_claim(d0..d15 : G) -> ()`. -/
def digestFieldWires (d : Fin 16 → Fp) : List (Aiur.WireValue Fp) :=
  (List.ofFn d).map fun x => ⟨.field, [x]⟩

/-- Source message of a 16-scalar-field entry `entry(d0..d15 : G) -> ()`. -/
def fields16EntryMessage (entry : String) (d : Fin 16 → Fp) : Aiur.Circuit.Message Fp :=
  ⟨entry, digestFieldWires d, unitWireFp⟩

/-- Root message of a 16-scalar-field entry in `cert.compiled.system`. -/
def fields16RootMessage {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id) (d : Fin 16 → Fp) :
    Aiur.Circuit.Message Fp :=
  Erasure.message cert.compiled.system (fields16EntryMessage entry d)

/-- Runnable root-message check for a 16-scalar-field `--params-entry` entry
`entry(d0..d15 : G) -> ()` evaluated at the zero digest. -/
def rootChecksFields16B {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (callableId : String → Nat) (idx : ℕ) : Bool :=
  !cert.cfg.recursive entry &&
    !cert.cfg.names.contains entry &&
    (match cert.compiled.system.findChip? entry with
      | some target =>
        decide (Erasure.messageShape (fields16EntryMessage entry zeroDigest) =
          Erasure.signature target)
      | none => true) &&
    shapedCheckFast (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan) callableId
      (fields16RootMessage cert zeroDigest) (2 ^ 63) &&
    (match (Depth.system cert.cfg cert.prepared.system).checkContext
        (Erasure.rawROM ⟨[]⟩) (fields16RootMessage cert zeroDigest) with
      | .ok () => true
      | .error _ => false) &&
    callableId entry == idx

end IxCCAiur.IxVM.CompiledChain

namespace IxCCAiur.IxVM.CompiledVerifyBridge

mutual

/-- Static upper bound on the inline `.construct` nesting depth of any `Aiur.Value` decoded
from a given `Aiur.Layout`. -/
def layoutInlineDepth : Aiur.Layout → Nat
  | .field => 0
  | .ptr _ => 0
  | .tuple ls => layoutListInlineDepth ls
  | .enum _ ctors => 1 + layoutCtorListInlineDepth ctors
termination_by l => sizeOf l

/-- Maximum `layoutInlineDepth` across a tuple's component layouts. -/
def layoutListInlineDepth : List Aiur.Layout → Nat
  | [] => 0
  | l :: ls => Nat.max (layoutInlineDepth l) (layoutListInlineDepth ls)
termination_by ls => sizeOf ls

/-- Maximum `layoutInlineDepth` across an enum's constructor payload layouts. -/
def layoutCtorListInlineDepth : List (String × Aiur.Layout) → Nat
  | [] => 0
  | (_, l) :: rest => Nat.max (layoutInlineDepth l) (layoutCtorListInlineDepth rest)
termination_by cs => sizeOf cs

end

/-- Static inline constructor depth bound for a single `Aiur.Ty` under `decls`. -/
def tyInlineDepth (decls : Aiur.Declarations) (ty : Aiur.Ty) : Nat :=
  match (decls.layout ty).toOption with
  | some layout => layoutInlineDepth layout
  | none => 0

/-- Maximum `tyInlineDepth` across all circuit memory types `tys`. -/
def maxMemoryInlineDepth (decls : Aiur.Declarations) (tys : List Aiur.Ty) : Nat :=
  tys.foldl (fun acc ty => Nat.max acc (tyInlineDepth decls ty)) 0

/-- Static upper bound on `BigNatChainBridge.romValDepthBound` for any `WidthROM` of length
`≤ romCap` decoded through `(Erasure.typedROM sys rom).decode decls`. -/
def staticRomValDepthBound {F : Type} (sys : Aiur.Circuit.System F)
    (decls : Aiur.Declarations) (romCap : Nat) : Nat :=
  (romCap * (Aiur.Circuit.Erasure.memoryTypes sys).length) *
    maxMemoryInlineDepth decls (Aiur.Circuit.Erasure.memoryTypes sys)

/-- Effective static `romDepth` parameter for `checkStaticHfuelParametric` / `checkStaticHfuel55`:
`0` whenever `ptrSlope = 0` (no pointer-equality recursion overhead), otherwise
`staticRomValDepthBound sys decls romCap`. -/
def effectiveRomDepthBound {F : Type} (sys : Aiur.Circuit.System F)
    (decls : Aiur.Declarations) (ptrSlope romCap : Nat) : Nat :=
  if ptrSlope == 0 then 0 else staticRomValDepthBound sys decls romCap

end IxCCAiur.IxVM.CompiledVerifyBridge
