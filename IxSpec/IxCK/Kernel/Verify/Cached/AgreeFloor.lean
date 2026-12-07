module

public import IxCK.Kernel.Cached.Installed

public section

/-!
# Install skeletons (`InstallSkel`, `envSkels`, `streamSkels`)

Extracted from `IxCK/Kernel/Verify/Cached/AgreeFloor.lean` (definitions only).
An install skeleton records the exact constants installed by the fold — names,
kinds, constructor arities, and recursor rule constructors — forgetting
annotated types/values, inductive caps, and rule right-hand sides.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

/-- The install skeleton of a constant. -/
inductive InstallSkel (md : Mode) where
  | ax   (n : Key md)
  | defn (n : Key md)
  | thm  (n : Key md)
  | ind  (n : Key md)
  | ctor (n : Key md) (numParams numFields : Nat)
  | recr (n : Key md) (majorIdx rulePrefix : Nat) (ctors : List (Key md))
  | proj (n : Key md)
  deriving DecidableEq, Repr, Inhabited

/-- The declared name of a skeleton. -/
@[expose] def skelName : InstallSkel md → Key md
  | .ax n | .defn n | .thm n | .ind n => n
  | .ctor n _ _ | .recr n _ _ _ | .proj n => n

/-- The skeleton of an installed constant. -/
@[expose] def ciSkel : ConstantInfo md → InstallSkel md
  | .axiomInfo cv => .ax cv.name
  | .defnInfo cv _ _ => .defn cv.name
  | .thmInfo cv _ => .thm cv.name
  | .indInfo cv _ => .ind cv.name
  | .ctorInfo cv nP nF => .ctor cv.name nP nF
  | .recInfo cv mI rP rules => .recr cv.name mI rP (rules.map (·.ctor))
  | .projInfo tbl => .proj (projTableName tbl.structName)

/-- The skeleton list of an environment (newest first, as `consts`). -/
@[expose] def envSkels (env : Env md) : List (InstallSkel md) := env.consts.map ciSkel

/-- Lookup at the skeleton level. -/
@[expose] def skFind? (sk : List (InstallSkel md)) (n : Key md) : Option (InstallSkel md) :=
  sk.find? (fun s => skelName s == n)

/-- The skeleton `checkIndMemberS`/`checkIndMemberT` installs. -/
@[expose] def indMemberSkel : ConstantInfo md → InstallSkel md
  | .indInfo cv _ => .ind cv.name
  | .ctorInfo cv nP nF => .ctor cv.name nP nF
  | ci => .ax ci.name

/-- The skeleton the recursor group installs for one member. -/
@[expose] def recMemberSkel : ConstantInfo md → InstallSkel md
  | .recInfo cv mI rP rules => .recr cv.name mI rP (rules.map (·.ctor))
  | ci => .ax ci.name

/-- The member fold's specification step. -/
@[expose] def indMemberSkels (sk : List (InstallSkel md)) (ci : ConstantInfo md) :
    List (InstallSkel md) := indMemberSkel ci :: sk

/-- The recursor group's specification step. -/
@[expose] def recMemberSkels (sk : List (InstallSkel md)) (ci : ConstantInfo md) :
    List (InstallSkel md) := recMemberSkel ci :: sk

/-- `installProjFnStep*`'s specification: the model lookup decides. -/
@[expose] def projFnStepSkels (T ctorName : Key md) (nP : Nat)
    (sk : List (InstallSkel md)) (i : Nat) : List (InstallSkel md) :=
  if (skFind? sk (projModelName T i)).isSome then
    .recr (projFnName T i) nP nP [ctorName] :: sk
  else sk

/-- The inductive-type-former members of a block. -/
@[expose] def isIndCI : ConstantInfo md → Bool
  | .indInfo _ _ => true
  | _ => false

/-- The constructor members of a block. -/
@[expose] def isCtorCI : ConstantInfo md → Bool
  | .ctorInfo _ _ _ => true
  | _ => false

/-- The recursor members of a block. -/
@[expose] def isRecCI : ConstantInfo md → Bool
  | .recInfo _ _ _ _ => true
  | _ => false

/-- The non-recursor members of a block. -/
@[expose] def isNonRecCI : ConstantInfo md → Bool
  | .recInfo _ _ _ _ => false
  | _ => true

/-- The modeled inductive-block clause's specification. -/
@[expose] def indDeclSkelsModeled (block : List (ConstantInfo md)) (sk : List (InstallSkel md)) :
    List (InstallSkel md) :=
  let base := (block.filter isRecCI).foldl recMemberSkels
    ((block.filter isNonRecCI).foldl indMemberSkels sk)
  match block.filter isIndCI, block.filter isCtorCI with
  | [.indInfo cvT _], [.ctorInfo cvC nP nF] =>
    if ctorTargetsFam cvC.type cvT.name cvT.levelParams nP nF then
      (List.range nF).foldl (projFnStepSkels cvT.name cvC.name nP) base
    else base
  | _, _ => base

/-- The constructors' conses at the skeleton level. -/
@[expose] def sumCtorSkels (nP : Nat) (cs : List (Key md × Nat)) (sk : List (InstallSkel md)) :
    List (InstallSkel md) :=
  cs.foldl (fun acc c => .ctor c.1 nP c.2 :: acc) sk

/-- The direct sum install's skeleton. -/
@[expose] def sumSkels (p : InductiveShape md) (sk : List (InstallSkel md)) :
    List (InstallSkel md) :=
  .recr p.cvR.name p.majorIdx p.rulePrefix (p.ctors.map (·.1.name)) ::
    sumCtorSkels p.nP (p.ctors.map fun c => (c.1.name, c.2))
      (.ind p.cvT.name :: sk)

/-- The fixpoint route's skeleton: the sum's, with the projection table on top
at a structure-like block (one constructor, no index). -/
@[expose] def nativeSkels (p : NativeParts md) (sk : List (InstallSkel md)) : List (InstallSkel md) :=
  if p.ctors.length == 1 && p.nIdx == 0 then
    .proj (projTableName p.cvT.name) :: sumSkels p.toInductiveShape sk
  else sumSkels p.toInductiveShape sk

/-- The inductive-block dispatch skeleton. -/
@[expose] def indDeclSkels (nP : Nat) (block : List (ConstantInfo md)) (sk : List (InstallSkel md)) :
    List (InstallSkel md) :=
  match nativeParts? nP block with
  | some p => nativeSkels p sk
  | none => indDeclSkelsModeled block sk

/-- The skeletons one declaration installs. -/
@[expose] def declCSkels : Declaration md → List (InstallSkel md) → List (InstallSkel md)
  | .defnDecl cv _ _, sk => .defn cv.name :: sk
  | .thmDecl cv _, sk => .thm cv.name :: sk
  | .opaqueDecl cv _, sk =>
    if cv.name.isCompilerTrustOpaque then sk else .ax cv.name :: sk
  | .axiomDecl cv, sk =>
    if cv.name = sorryAxName ∨ cv.name = quotSoundName ∨ cv.name.isCompilerTrustAxiom = true then sk
    else .ax cv.name :: sk
  | .basisDecl kind, sk =>
    kind.declsA.foldl (fun acc ci => ciSkel ci :: acc) sk
  | .quotDecl k _, sk =>
    match k with
    | .type => BasisKind.quotK.declsA.foldl (fun acc ci => ciSkel ci :: acc) sk
    | _ => sk
  | .indDecl block nP, sk =>
    match basisPinHit block with
    | some kind => kind.declsA.foldl (fun acc ci => ciSkel ci :: acc) sk
    | none => indDeclSkels nP block sk

/-- The declaration-stream specification: the skeletons a stream installs, newest first. -/
@[expose] def streamSkels (ds : List (Declaration md)) : List (InstallSkel md) :=
  ds.foldl (fun sk pd => declCSkels pd sk) []

end Ix.Kernel.Cached
