import IxCC.Ground.ExtRes
import IxCC.Ground.ExtShape

/-!
# Grounding of a `String` result (`IxCC.Ground.StrRes`)

A Lean `String` is `String.ofByteArray (bytes : ByteArray) (isValidUTF8 : …)`; its only data
field is `bytes`. The gate `groundCheckAStrRes` decides, for root 0 at `n` `Nat` parameters whose
declared result is the `String` of the pinned `String.ofByteArray`, the hypotheses of the
byte-field reading (`IxCC.Grounding.rootSoundStr_bytes`) over the array check (`groundCheckArrL`
and its companions, as `groundCheckAExtRes`), with the `ByteArray` schema read from the type of
`String.ofByteArray`'s field 0. Its soundness is `IxCCCorrect.GroundStrRes`.

* `strResIds?`: the untrusted reading of the `String` constants and of field 0's type;
* `strResStoredPB`, `strUtf8StoredPB`, `rootCheckStrResPB`: production mirrors of
  `IxCC.Grounding.strResStoredB`, `IxCC.Grounding.strUtf8StoredB` (the byte field determines
  the `String`) and `IxCC.Grounding.rootCheckStrResB`;
* `groundOkBALStr`: the decided hypotheses; `groundRefusalStr` names the first that fails;
* `strResShapeB`: on the shape certificate, that root 0's result has a byte field with a kernel
  reading at `ByteArray` (`IxCCCorrect.GroundStrRes.strRes_readsT`), as `dataResShapeB` decides
  it for a data result.
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open IxCC.Src (Value Term CId Program Levels)
open IxCC.Grounding

/-- The constants of a `String` result of `root` (untrusted): the inductive of the pinned
`String.ofByteArray`, that constructor, and the type of its field 0. `none` when `root`'s
declared result is not that inductive. -/
def strResIds? (p : Program) (root : CId) : Option (CId × CId × Term) := do
  let ofBA ← p.known.stringOfByteArray
  let str ← ctorInd? p ofBA
  let ty ← match p.decl? ofBA with
    | some (.ctor _ _ _ _ _ _ ty) => some ty
    | _ => none
  let b ← (Src.Term.pis ty).1.head?
  match resTermOf p root with
  | .const r [] => if r == str then some (str, ofBA, b.2) else none
  | _ => none

/-- Production mirror of `IxCC.Grounding.strResStoredB`. -/
def strResStoredPB (env : KEnv) (sch : ExtSchemaP) (κ : CId → KKey) (str ofBA : CId) : Bool :=
  (match env.find? (κ str) with
   | some (.indInfo _ _) => true
   | _ => false) &&
  (match env.find? (κ ofBA) with
   | some (.ctorInfo cvC np nf) =>
     np == 0 && nf == 2 &&
     match cvC.type with
     | .forallE d (.forallE _ _ _) _ => decide (d = .const (κ sch.byteArray.ind) [])
     | _ => false
   | _ => false) &&
  (match env.findProj? (κ str) 0 with
   | some e => decide (e.ctor = κ ofBA) && decide (e.structSort = .succ .zero)
   | none => false) &&
  (match env.find? (κ sch.byteArray.ind) with
   | some ci => ci.toConstantVal.levelParams == []
   | none => false)

/-- Production mirror of `IxCC.Grounding.utf8PropStoredB`. -/
def utf8PropStoredPB (env : KEnv) (sch : ExtSchemaP) (κ : CId → KKey) (kv : KKey) : Bool :=
  match env.find? kv with
  | some civ =>
    civ.toConstantVal.levelParams == [] &&
    match civ.toConstantVal.type with
    | .forallE d s _ => decide (d = .const (κ sch.byteArray.ind) []) && decide (s = .sort .zero)
    | _ => false
  | none => false

/-- Production mirror of `IxCC.Grounding.strUtf8StoredB`: `String.ofByteArray`'s second field
is a proof of a predicate on its `ByteArray` field, so the byte field determines the value. -/
def strUtf8StoredPB (env : KEnv) (sch : ExtSchemaP) (κ : CId → KKey) (ofBA : CId) : Bool :=
  match env.find? (κ ofBA) with
  | some (.ctorInfo cvC np nf) =>
    np == 0 && nf == 2 && cvC.levelParams == [] &&
    match cvC.type with
    | .forallE d (.forallE P _ _) _ =>
      decide (d = .const (κ sch.byteArray.ind) []) &&
      match P with
      | .app (.const kv us) a => decide (us = []) && decide (a = .bvar 0) &&
          utf8PropStoredPB env sch κ kv
      | _ => false
    | _ => false
  | _ => false

/-- Production mirror of `IxCC.Grounding.rootCheckStrResB`. -/
def rootCheckStrResPB (p : Program) (env : KEnv) (sch : ExtSchemaP) (κ : CId → KKey)
    (Sl : List CId) (ann : Src.Relevance.Ann) (root : CId) (args : List FoTyExtP) (str : CId) :
    Bool :=
  decide (root ∈ Sl) &&
  (lvlsOf p root == 0 &&
    match constClass ann root with
    | some r => r.irrAt [] == false
    | none => false) &&
  (match env.find? (κ root) with
   | some ci => ci.toConstantVal.levelParams == [] &&
       decide (ci.toConstantVal.type =
         piTele (args.map fun t => (t.kexpr sch κ, { pw := Ix.Kernel.PropWhen.never }))
           (.const (κ str) []))
   | none => false) &&
  args.all (extTypeStoredPB p env sch κ Sl)

/-- The decided hypotheses of the byte-field reading of a `String` result over the array check,
at `n` `Nat` parameters, with the root's key at `target`. -/
def groundOkBALStr (src : Program) (sch : ExtSchemaP) (ann : Src.Relevance.Ann)
    (key : Ixon.Address → Option KKey) (target addr : Ixon.Address) (root str ofBA : CId)
    (n : Nat) (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId) (env' : KEnv)
    (Inst : List (CId × Levels)) (aux : ArrayAuxKeys) : Bool :=
  rootCheckStrResPB src env' sch κ Sl ann root (List.replicate n .nat) str &&
  strResStoredPB env' sch κ str ofBA &&
  strUtf8StoredPB env' sch κ ofBA &&
  extTypeStoredPB src env' sch κ Sl .byteArray &&
  extResCanonB src env' sch κ lpsOf Sl (some aux) .byteArray &&
  groundCheckArrL src env' κ lpsOf ann Sl aux &&
  noCanonAB src env' κ Sl &&
  litDefsB env' &&
  instCheckB src env' κ lpsOf [root] Inst &&
  headRegimeSBL src env' κ lpsOf ann Sl &&
  arrOkCtorPB src ann Inst &&
  decide (addr = target) &&
  decide (key target = some (κ root))

/-- The first conjunct of `groundOkBALStr` that fails, by name; for the array check, the names
of its failing parts (untrusted, for the refusal message only). -/
def groundRefusalStr (src : Program) (sch : ExtSchemaP) (ann : Src.Relevance.Ann)
    (key : Ixon.Address → Option KKey) (target addr : Ixon.Address) (root str ofBA : CId)
    (n : Nat) (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId) (env' : KEnv)
    (Inst : List (CId × Levels)) (aux : ArrayAuxKeys) : String :=
  let arrL := fun (_ : Unit) =>
    let bad := ((checkPartsArrL src env' κ lpsOf ann Sl aux).filter (!·.2)).map (·.1)
    let bad := if Sl.all (punitSortB src env' κ) then bad else bad ++ ["punitSort"]
    s!"checkArrL: {",".intercalate bad}"
  let parts : List (String × (Unit → Bool)) :=
    [("rootCheckStrRes", fun _ => rootCheckStrResPB src env' sch κ Sl ann root
        (List.replicate n .nat) str),
     ("strResStored", fun _ => strResStoredPB env' sch κ str ofBA),
     ("strUtf8Stored", fun _ => strUtf8StoredPB env' sch κ ofBA),
     ("byteArrayStored", fun _ => extTypeStoredPB src env' sch κ Sl .byteArray),
     ("byteArrayCanon", fun _ => extResCanonB src env' sch κ lpsOf Sl (some aux) .byteArray),
     ("checkArrL", fun _ => groundCheckArrL src env' κ lpsOf ann Sl aux),
     ("noCanon", fun _ => noCanonAB src env' κ Sl),
     ("litDefs", fun _ => litDefsB env'),
     ("instCheck", fun _ => instCheckB src env' κ lpsOf [root] Inst),
     ("headRegime", fun _ => headRegimeSBL src env' κ lpsOf ann Sl),
     ("arrOk", fun _ => arrOkCtorPB src ann Inst),
     ("target", fun _ => decide (addr = target) && decide (key target = some (κ root)))]
  match parts.find? fun x => !x.2 () with
  | some ("checkArrL", _) => arrL ()
  | some (name, _) => name
  | none => "none"

/-- **Grounding of a `String` result at `n` `Nat` parameters**, read through its byte field:
`groundOkBALStr` on the closure of root 0 seeded with `String.ofByteArray` and the constructors a
`ByteArray` is built from, at the environment's array keys. Each refusal names its decision. -/
def groundCheckAStrRes (k : Src.KernelFront.Kernel) (src : Program) (ann : Src.Relevance.Ann)
    (n : Nat) (target : Ixon.Address) : Except String Unit :=
  match src.roots.head? with
  | none => .error "noRoot"
  | some (addr, root) =>
    match strResIds? src root with
    | none => .error "strResIds: root 0's declared result is not the String of the pinned \
        String.ofByteArray"
    | some (str, ofBA, baTy) =>
      match extSchemaOf? src baTy with
      | none => .error "strSchema: the program has no schema for String.ofByteArray's field 0"
      | some sch =>
        let κ := keyMap k.rd
        let Sl := slWithArraysP src (closureOfExt src root (ofBA :: resultSeeds src sch .byteArray))
        if budgetB src k.acc.env κ Sl then
          let lpsOf := lpsMap k.acc.env κ
          let env' := selEnv src k.acc.env κ Sl
          let Inst := instWithArraysP src ((instWalk src [root] instFuel).getD [])
          let keyAt : Ixon.Address → Option KKey :=
            fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption
          match arrayAuxOfEnv? k.acc.env keyAt with
          | some aux =>
            if groundOkBALStr src sch ann keyAt target addr root str ofBA n κ lpsOf Sl env' Inst
                aux then
              .ok ()
            else
              .error (groundRefusalStr src sch ann keyAt target addr root str ofBA n κ lpsOf Sl
                env' Inst aux)
          | none => .error "arrayKeys: the environment has no Array keys"
        else
          .error "budget: the kernel's stored terms of the root's closure exceed 2^24 tree nodes"

/-- **Root 0's `String` result reads through its byte field**, decided on the shape certificate
`sc`: an instance of root 0 at no levels and `n` `Nat` parameters whose result shape is a data
entry every constructor of which is the pinned `String.ofByteArray` (`strResIds?`) with a field 0
whose shape `resShapeB` accepts at `ByteArray`, under the schema of field 0's type. -/
def strResShapeB (src : Program) (sc : SrcShape.Cert) (n : Nat) : Bool :=
  match src.roots.head? with
  | some (_, root) =>
    match strResIds? src root with
    | some (_, ofBA, baTy) =>
      match extSchemaOf? src baTy with
      | some sch =>
        sc.insts.any fun e =>
          decide (e.1 = root) && decide (e.2.1 = ([] : Levels)) &&
          decide (e.2.2 = IxCC.Shape.arrows (List.replicate n .nat) (SrcShape.resAfter n e.2.2)) &&
          match SrcShape.resAfter n e.2.2 with
          | .data d =>
            match sc.datas[d]? with
            | some E => E.ctors.all fun c => c.1 == ofBA &&
                match c.2 with
                | x :: _ => resShapeB src sc sch .byteArray x
                | [] => false
            | none => false
          | _ => false
      | none => false
    | none => false
  | none => false

end IxCC.Correct
