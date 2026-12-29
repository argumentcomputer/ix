import IxCCAiur.WitnessIOProofs
import IxCCAiur.RecursiveEntryProof

/-!
# Byte streams represented by a typed head and an object-list tail

The byte converter allocates each remaining byte and successor in separate
heap cells. Its successful evaluation preserves the input's byte order across
these allocations for both supported head representations.
-/

namespace IxCC.AiurBackend.WitnessIO

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Backward
open Lower (qualified qualifyExprF qualifyName)
open Gadgets (WorldHasFn)

variable {F : Type} [Field F] [DecidableEq F]

/-- In the generic object representation the byte and the remaining list each occupy
a heap cell. Every byte cell contains the natural-number constructor. -/
inductive ObjSpineBytes (d : DataByteListDesc) (h : Heap F) : List UInt8 → SourceValue F → Prop where
  | nil : ObjSpineBytes d h [] (.construct Lower.objQName d.nilCtor [])
  | cons {b : UInt8} {bs : List UInt8} {byteAddr tailAddr : Nat} {rest : SourceValue F}
      (byteCell : h[byteAddr]? = some (.construct Lower.objQName "N" [.field (b.toNat : F)]))
      (tailCell : h[tailAddr]? = some rest) (tail : ObjSpineBytes d h bs rest) :
      ObjSpineBytes d h (b :: bs) (.construct Lower.objQName d.consCtor
        [.ptr (.enum Lower.objQName) byteAddr, .ptr (.enum Lower.objQName) tailAddr])

omit [DecidableEq F] in
theorem ObjSpineBytes.mono {d : DataByteListDesc} {h h' : Heap F} {bs : List UInt8} {v : SourceValue F}
    (ext : Heap.Extends h h') (rep : ObjSpineBytes d h bs v) : ObjSpineBytes d h' bs v := by
  induction rep with
  | nil => exact .nil
  | cons bh th _ ih => exact .cons (ext.getElem?_eq bh) (ext.getElem?_eq th) ih

theorem streamToObjSpine_sound {world : World F} (io : IxVMIOWorld world) (d : DataByteListDesc)
    (noColon : Lower.hasDoubleColon (streamToObjSpineName d).toList = false)
    (checked : WorldHasFn world (qualified (streamToObjSpineName d)) ["s"]
      (qualifyExprF F (streamToObjSpineBody d)))
    {bs : List UInt8} {v result : SourceValue F} {h h' : Heap F} (input : ByteStreamRel h bs v)
    (ev : EvalFn world (qualified (streamToObjSpineName d)) [v] h result h') :
    Heap.Extends h h' ∧ ObjSpineBytes d h' bs result := by
  induction bs generalizing h h' v result with
  | nil | cons b bs ih =>
    obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
    have plain : Lower.isPlainExpr (qualifyExprF F (streamToObjSpineBody d)) = true := by
      rw [Lower.isPlainExpr_qualifyExprF]
      exact isPlainExpr_streamToObjSpineBody d
    obtain ⟨_, body⟩ := evalFnN_plain_inv checked plain evN
    have nameEq : qualifyName (streamToObjSpineName d) = qualified (streamToObjSpineName d) := by
      simp [qualifyName, noColon]
    have objEq : qualifyName Lower.objName = Lower.objQName := by decide
    have inst : instanceName [] Lower.objQName (some []) = Lower.objQName := by
      simp [instanceName, Instance.symbol]
    simp only [streamToObjSpineBody, Lower.mk, Lower.natE, Lower.callE, Lower.vE, Lower.matchE,
      qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Generic.Expr.map, Generic.Pattern.map,
      List.map, Option.map_some, Nat.cast_zero, nameEq, objEq] at body
    have br := evalExprN_step_branch_inv io rfl input body
    first
    | cases br with
      | construct args =>
        cases args
        rw [inst]
        exact ⟨Heap.Extends.refl _, .nil⟩
    | obtain ⟨tailPtr, tailInput, con⟩ := br
      cases con with
      | construct args =>
        cases args with | cons putByte others =>
        cases others with | cons putRest done =>
        cases done
        obtain ⟨word, _, wordRun, rfl, rfl⟩ := evalExprN_store_inv putByte
        cases wordRun with
        | construct byteArgs =>
          cases byteArgs with | cons varByte empty =>
          cases empty
          obtain ⟨found, rfl⟩ := evalExprN_var_inv varByte
          simp at found
          subst found
          simp only [inst] at *
          obtain ⟨rest, lastHeap, recurse, rfl, rfl⟩ := evalExprN_store_inv putRest
          obtain ⟨_, _, _, _, varTail, runTail⟩ := KernelPrimSpec.evalExprN_call1_inv recurse
          obtain ⟨foundTail, rfl⟩ := evalExprN_var_inv varTail
          simp at foundTail
          subst foundTail
          obtain ⟨ext, rep⟩ := ih (tailInput.mono (Heap.Extends.snoc _ _)) runTail.toEvalFn
          have endExt := Heap.Extends.snoc lastHeap rest
          have tailTy : rest.type = .enum Lower.objQName := by cases rep <;> simp
          rw [tailTy]
          refine ⟨((Heap.Extends.snoc _ _).trans ext).trans endExt, ?_⟩
          have headTy : (Value.construct Lower.objQName "N" [.field (b.toNat : F)] : SourceValue F).type =
              .enum Lower.objQName := by simp
          rw [headTy]
          apply ObjSpineBytes.cons (rest := rest) (byteAddr := _) (tailAddr := lastHeap.length)
          · apply endExt.getElem?_eq
            apply ext.getElem?_eq
            simp
          · simp
          · exact rep.mono endExt

/-- A narrow byte field or its natural-number object for the head of the typed list. -/
def firstByte (boxed : Bool) (b : UInt8) : SourceValue F :=
  if boxed then .construct Lower.objQName "N" [.field (b.toNat : F)] else .field (b.toNat : F)

/-- The outer constructor has the concrete list type. Its second argument is
the object spine, whose successors and bytes are stored in heap cells. -/
inductive TailObjBytes (d : DataByteListDesc) (boxed : Bool) (h : Heap F) :
    List UInt8 → SourceValue F → Prop where
  | nil : TailObjBytes d boxed h [] (.construct (qualified d.enumName) d.nilCtor [])
  | cons {b : UInt8} {bs : List UInt8} {v : SourceValue F} (tail : ObjSpineBytes d h bs v) :
      TailObjBytes d boxed h (b :: bs)
        (.construct (qualified d.enumName) d.consCtor [firstByte boxed b, v])

omit [DecidableEq F] in
theorem TailObjBytes.mono {d : DataByteListDesc} {boxed : Bool} {h h' : Heap F}
    {bs : List UInt8} {v : SourceValue F} (ext : Heap.Extends h h')
    (rep : TailObjBytes d boxed h bs v) : TailObjBytes d boxed h' bs v := by
  cases rep with
  | nil => exact .nil
  | cons tail => exact .cons (tail.mono ext)

private theorem firstByte_sound {world : World F} (boxed : Bool) (b : UInt8)
    {depth : Nat} {env : Environment F Nat} {h h' : Heap F} {v : SourceValue F}
    (find : env.find? (·.1 == "b") = some ("b", .field (b.toNat : F)))
    (ev : EvalExprN world depth [] env (qualifyExprF F
      (if boxed then Lower.natE (Lower.vE "b") else Lower.vE "b")) h v h') :
    h' = h ∧ v = firstByte boxed b := by
  cases boxed with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Lower.vE, qualifyExprF, Lower.qualifyExpr, Generic.Expr.map] at ev
    obtain ⟨found, rfl⟩ := evalExprN_var_inv ev
    rw [find] at found
    exact ⟨rfl, by simpa [firstByte] using found.symm⟩
  | true =>
    have objEq : qualifyName Lower.objName = Lower.objQName := by decide
    simp only [ite_true, Lower.natE, Lower.mk, Lower.vE, qualifyExprF,
      Lower.qualifyExpr, Generic.Expr.map, List.map, Option.map_some, objEq] at ev
    cases ev with | construct args =>
    cases args with | cons var empty =>
    cases empty
    obtain ⟨found, rfl⟩ := evalExprN_var_inv var
    rw [find] at found
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at found
    subst found
    exact ⟨rfl, by simp [firstByte, instanceName, Instance.symbol]⟩

theorem streamToTailObjByteList_sound {world : World F} (io : IxVMIOWorld world)
    (d : DataByteListDesc) (boxed : Bool)
    (enumLocal : Lower.hasDoubleColon d.enumName.toList = false)
    (spineLocal : Lower.hasDoubleColon (streamToObjSpineName d).toList = false)
    (spineChecked : WorldHasFn world (qualified (streamToObjSpineName d)) ["s"]
      (qualifyExprF F (streamToObjSpineBody d)))
    (outerChecked : WorldHasFn world (qualified (streamToTailObjByteListName d boxed)) ["s"]
      (qualifyExprF F (streamToTailObjByteListBody d boxed)))
    {bs : List UInt8} {src result : SourceValue F} {h h' : Heap F} (input : ByteStreamRel h bs src)
    (ev : EvalFn world (qualified (streamToTailObjByteListName d boxed)) [src] h result h') :
    Heap.Extends h h' ∧ TailObjBytes d boxed h' bs result := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  have plain : Lower.isPlainExpr (qualifyExprF F (streamToTailObjByteListBody d boxed)) = true := by
    rw [Lower.isPlainExpr_qualifyExprF]
    exact isPlainExpr_streamToTailObjByteListBody d boxed
  obtain ⟨_, body⟩ := evalFnN_plain_inv outerChecked plain evN
  have enumEq : qualifyName d.enumName = qualified d.enumName := by simp [qualifyName, enumLocal]
  have spineEq : qualifyName (streamToObjSpineName d) = qualified (streamToObjSpineName d) := by
    simp [qualifyName, spineLocal]
  have inst : instanceName [] (qualified d.enumName) (some []) = qualified d.enumName := by
    simp [instanceName, Instance.symbol]
  simp only [streamToTailObjByteListBody, Lower.callE, Lower.vE, Lower.matchE, qualifyExprF,
    Lower.qualifyExpr, Lower.qualifyPat, Generic.Expr.map, Generic.Pattern.map, List.map,
    Option.map_some, Nat.cast_zero, enumEq, spineEq] at body
  have br := evalExprN_step_branch_inv io rfl input body
  cases bs with
  | nil =>
    cases br with | construct args =>
    cases args
    rw [inst]
    exact ⟨Heap.Extends.refl _, .nil⟩
  | cons b bs =>
    obtain ⟨tailPtr, tailInput, con⟩ := br
    cases con with | construct args =>
    cases args with | cons head rest =>
    cases rest with | cons tail empty =>
    cases empty
    obtain ⟨rfl, rfl⟩ := firstByte_sound boxed b (by simp) head
    obtain ⟨_, _, _, _, varTail, recurse⟩ := KernelPrimSpec.evalExprN_call1_inv tail
    obtain ⟨found, rfl⟩ := evalExprN_var_inv varTail
    simp at found
    subst found
    obtain ⟨ext, rel⟩ := streamToObjSpine_sound io d spineLocal spineChecked tailInput recurse.toEvalFn
    rw [inst]
    exact ⟨ext, .cons rel⟩

/-- info: 'IxCC.AiurBackend.WitnessIO.streamToObjSpine_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms streamToObjSpine_sound

/-- info: 'IxCC.AiurBackend.WitnessIO.streamToTailObjByteList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms streamToTailObjByteList_sound

end IxCC.AiurBackend.WitnessIO
