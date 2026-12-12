import IxCCAiur.Compression.Refine.Rep.Sys
import Ix.Cert.MultiStarkSource.Obs.Names

/-! # The representations' instance names are the prepared program's (`Refine.Rep.Names`)

The node enums of `Rep/Proof.lean` and `Rep/Sys.lean` are the instance symbols the derived path
lemmas use (`MultiStarkSource.Aggregate.Obs.Names`), and a non-generic enum's constructions carry
the enum's own name. Each equation is proved by symbolic reduction of the instance symbol. -/

set_option autoImplicit false

namespace Refine

open Aiur.Generic.SourceSemantics (instanceName)
open MultiStarkSource.Aggregate.Obs.Names

private theorem ofList_eq_str {cs : List Char} {s : String} (h : cs = s.toList) :
    String.ofList cs = s := by
  rw [h, String.ofList_toList]

private def singleStr (c : Char) : String := String.ofList [c]

private theorem ofList_cons_eq (c : Char) (cs : List Char) :
    String.ofList (c :: cs) = singleStr c ++ String.ofList cs := by
  have h : c :: cs = [c] ++ cs := rfl
  rw [h, String.ofList_append, singleStr]

private theorem singleStr_eq {c : Char} {s : String} (h : [c] = s.toList) : singleStr c = s :=
  ofList_eq_str h

private theorem flatMap_escapeChar_of_all :
    ∀ cs : List Char,
      cs.all (fun c =>
        c != '"' && c != '\\' && c != '\n' && c != '\r' && decide (0x20 ≤ c.toNat)) = true →
      cs.flatMap Aiur.Generic.Symbol.escapeChar = cs
  | [], _ => rfl
  | c :: cs, h => by
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hrest⟩ := h
    simp only [List.flatMap_cons, Aiur.Generic.Symbol.escapeChar, h1, h2, h3, h4, h5,
      ↓reduceIte, List.cons_append, List.nil_append, flatMap_escapeChar_of_all cs hrest]

private theorem ofList_symbol_string (s : String)
    (h : s.toList.all (fun c =>
      c != '"' && c != '\\' && c != '\n' && c != '\r' && decide (0x20 ≤ c.toNat)) = true) :
    String.ofList (Aiur.Generic.Symbol.string s) = "\"" ++ s ++ "\"" := by
  have h1 : Aiur.Generic.Symbol.string s = ['"'] ++ s.toList ++ ['"'] := by
    simp only [Aiur.Generic.Symbol.string, flatMap_escapeChar_of_all s.toList h,
      List.cons_append, List.nil_append]
  have hq : String.ofList ['"'] = "\"" := ofList_eq_str (by simp only [String.reduceToList])
  rw [h1, String.ofList_append, String.ofList_append, String.ofList_toList, hq]

private theorem ofList_litField : String.ofList Aiur.Generic.Symbol.litField = "\"field\"" :=
  ofList_eq_str (by simp only [Aiur.Generic.Symbol.litField, String.reduceToList])

private theorem ofList_litArray :
    String.ofList Aiur.Generic.Symbol.litArray = "{\"array\":{\"element\":" :=
  ofList_eq_str (by simp only [Aiur.Generic.Symbol.litArray, String.reduceToList])

private theorem ofList_litLength : String.ofList Aiur.Generic.Symbol.litLength = ",\"length\":" :=
  ofList_eq_str (by simp only [Aiur.Generic.Symbol.litLength, String.reduceToList])

private theorem ofList_litPtr : String.ofList Aiur.Generic.Symbol.litPtr = "{\"ptr\":{\"target\":" :=
  ofList_eq_str (by simp only [Aiur.Generic.Symbol.litPtr, String.reduceToList])

private theorem ofList_litNamed :
    String.ofList Aiur.Generic.Symbol.litNamed = "{\"named\":{\"args\":" :=
  ofList_eq_str (by simp only [Aiur.Generic.Symbol.litNamed, String.reduceToList])

private theorem ofList_litName : String.ofList Aiur.Generic.Symbol.litName = ",\"name\":" :=
  ofList_eq_str (by simp only [Aiur.Generic.Symbol.litName, String.reduceToList])

private theorem ofList_litClose2 : String.ofList Aiur.Generic.Symbol.litClose2 = "}}" :=
  ofList_eq_str (by simp only [Aiur.Generic.Symbol.litClose2, String.reduceToList])

private theorem ofList_litKeyName : String.ofList Aiur.Generic.Symbol.litKeyName = "{\"name\":" :=
  ofList_eq_str (by simp only [Aiur.Generic.Symbol.litKeyName, String.reduceToList])

private theorem ofList_litKeyTypes :
    String.ofList Aiur.Generic.Symbol.litKeyTypes = ",\"types\":" :=
  ofList_eq_str (by simp only [Aiur.Generic.Symbol.litKeyTypes, String.reduceToList])

private theorem nodeEnumName_eq_str (t : Aiur.Generic.Ty) :
    Aiur.Library.List.nodeEnumName t =
      "${\"name\":\"Lists::Node\",\"types\":[" ++ String.ofList (Aiur.Generic.Symbol.ty t) ++ "]}" := by
  simp only [Aiur.Library.List.nodeEnumName, Aiur.Generic.Instance.symbol, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, Aiur.Generic.Symbol.key, Aiur.Generic.Symbol.tys,
    Aiur.Generic.Symbol.elems, ofList_cons_eq, String.ofList_append, ofList_litKeyName,
    ofList_symbol_string "Lists::Node" (by simp only [String.reduceToList]; decide), ofList_litKeyTypes]
  have hnil : String.ofList [] = "" := rfl
  have hd : singleStr '$' = "$" := singleStr_eq (by simp only [String.reduceToList])
  have hl : singleStr '[' = "[" := singleStr_eq (by simp only [String.reduceToList])
  have hr : singleStr ']' = "]" := singleStr_eq (by simp only [String.reduceToList])
  have hb : singleStr '}' = "}" := singleStr_eq (by simp only [String.reduceToList])
  simp only [hnil, hd, hl, hr, hb, ← String.append_assoc, String.reduceAppend]
  simp only [String.append_assoc, String.reduceAppend]

private theorem ofList_ty_field :
    String.ofList (Aiur.Generic.Symbol.ty .field) = "\"field\"" := by
  simp only [Aiur.Generic.Symbol.ty, ofList_litField]

private theorem ofList_ty_u64 :
    String.ofList (Aiur.Generic.Symbol.ty u64Ty) =
      "{\"array\":{\"element\":\"field\",\"length\":8}}" := by
  simp only [u64Ty, Aiur.Generic.Symbol.ty, Aiur.Generic.Symbol.decimal, Nat.reduceLT, ↓reduceDIte,
    Nat.digitChar, Nat.reduceEqDiff, ↓reduceIte, String.ofList_append, ofList_litArray,
    ofList_litField, ofList_litLength, ofList_litClose2]
  have h8 : String.ofList ['8'] = "8" := ofList_eq_str (by simp only [String.reduceToList])
  simp only [h8, String.reduceAppend]

private theorem ofList_ty_ext :
    String.ofList (Aiur.Generic.Symbol.ty extTy) =
      "{\"array\":{\"element\":\"field\",\"length\":3}}" := by
  simp only [extTy, Aiur.Generic.Symbol.ty, Aiur.Generic.Symbol.decimal, Nat.reduceLT, ↓reduceDIte,
    Nat.digitChar, Nat.reduceEqDiff, ↓reduceIte, String.ofList_append, ofList_litArray,
    ofList_litField, ofList_litLength, ofList_litClose2]
  have h3 : String.ofList ['3'] = "3" := ofList_eq_str (by simp only [String.reduceToList])
  simp only [h3, String.reduceAppend]

private theorem ofList_ty_digestP :
    String.ofList (Aiur.Generic.Symbol.ty digestPTy) =
      "{\"ptr\":{\"target\":{\"array\":{\"element\":{\"array\":{\"element\":\"field\",\"length\":8}},\"length\":4}}}}" := by
  have hstep : Aiur.Generic.Symbol.ty digestPTy =
      Aiur.Generic.Symbol.litPtr ++
        (Aiur.Generic.Symbol.litArray ++
          (Aiur.Generic.Symbol.ty u64Ty ++
            (Aiur.Generic.Symbol.litLength ++
              (Aiur.Generic.Symbol.decimal 4 ++ Aiur.Generic.Symbol.litClose2))) ++
          Aiur.Generic.Symbol.litClose2) := by
    simp only [digestPTy, Aiur.Generic.Symbol.ty]
  rw [hstep]
  simp only [Aiur.Generic.Symbol.decimal, Nat.reduceLT, ↓reduceDIte, Nat.digitChar,
    Nat.reduceEqDiff, ↓reduceIte, String.ofList_append, ofList_litPtr, ofList_litArray,
    ofList_ty_u64, ofList_litLength, ofList_litClose2]
  have h4 : String.ofList ['4'] = "4" := ofList_eq_str (by simp only [String.reduceToList])
  simp only [h4, String.reduceAppend]

private theorem ofList_ty_listTy (t : Aiur.Generic.Ty) :
    String.ofList (Aiur.Generic.Symbol.ty (listTy t)) =
      "{\"ptr\":{\"target\":{\"named\":{\"args\":[" ++
        String.ofList (Aiur.Generic.Symbol.ty t) ++ "],\"name\":\"Lists::Node\"}}}}" := by
  have hstep : Aiur.Generic.Symbol.ty (listTy t) =
      Aiur.Generic.Symbol.litPtr ++
        (Aiur.Generic.Symbol.litNamed ++
          ('[' :: (Aiur.Generic.Symbol.ty t ++ [']']) ++
            (Aiur.Generic.Symbol.litName ++
              (Aiur.Generic.Symbol.string "Lists::Node" ++ Aiur.Generic.Symbol.litClose2))) ++
          Aiur.Generic.Symbol.litClose2) := by
    simp only [listTy, Aiur.Generic.Symbol.ty, Aiur.Generic.Symbol.tys, Aiur.Generic.Symbol.elems]
  rw [hstep]
  simp only [ofList_cons_eq, String.ofList_append, ofList_litPtr, ofList_litNamed, ofList_litName,
    ofList_symbol_string "Lists::Node" (by simp only [String.reduceToList]; decide), ofList_litClose2]
  have hnil : String.ofList [] = "" := rfl
  have hl : singleStr '[' = "[" := singleStr_eq (by simp only [String.reduceToList])
  have hr : singleStr ']' = "]" := singleStr_eq (by simp only [String.reduceToList])
  simp only [hnil, hl, hr, ← String.append_assoc, String.reduceAppend]
  simp only [String.append_assoc, String.reduceAppend]

private theorem namedNodeEnum_eq_str (s : String)
    (h : s.toList.all (fun c =>
      c != '"' && c != '\\' && c != '\n' && c != '\r' && decide (0x20 ≤ c.toNat)) = true) :
    namedNodeEnum s =
      "${\"name\":\"Lists::Node\",\"types\":[{\"named\":{\"args\":[],\"name\":\"" ++
        s ++ "\"}}]}" := by
  simp only [namedNodeEnum, nodeEnumName_eq_str, Aiur.Generic.Symbol.ty, Aiur.Generic.Symbol.tys,
    String.ofList_append, ofList_litNamed, ofList_litName, ofList_symbol_string s h,
    ofList_litClose2]
  have hbr : String.ofList ['[', ']'] = "[]" := ofList_eq_str (by simp only [String.reduceToList])
  simp only [hbr, ← String.append_assoc, String.reduceAppend]
  simp only [String.append_assoc, String.reduceAppend]

theorem u64NodeEnum_eq : u64NodeEnum = «Lists::Node<[Field; 8]>» := by
  rw [u64NodeEnum, nodeEnumName_eq_str, show Aiur.Generic.Ty.array .field 8 = u64Ty from rfl,
    ofList_ty_u64, «Lists::Node<[Field; 8]>»]
  simp only [String.reduceAppend]

theorem fieldNodeEnum_eq : fieldNodeEnum = «Lists::Node<Field>» := by
  rw [fieldNodeEnum, nodeEnumName_eq_str, ofList_ty_field, «Lists::Node<Field>»]
  simp only [String.reduceAppend]

theorem u64ListNodeEnum_eq : u64ListNodeEnum = «Lists::Node<&Lists::Node<[Field; 8]>>» := by
  rw [u64ListNodeEnum, nodeEnumName_eq_str,
    show Aiur.Generic.Ty.ptr (.named "Lists::Node" [.array .field 8]) = listTy u64Ty from rfl,
    ofList_ty_listTy, ofList_ty_u64, «Lists::Node<&Lists::Node<[Field; 8]>>»]
  simp only [String.reduceAppend]

theorem u64List3NodeEnum_eq :
    u64List3NodeEnum = «Lists::Node<&Lists::Node<&Lists::Node<[Field; 8]>>>» := by
  rw [u64List3NodeEnum, nodeEnumName_eq_str, ofList_ty_listTy, ofList_ty_listTy, ofList_ty_u64,
    «Lists::Node<&Lists::Node<&Lists::Node<[Field; 8]>>>»]
  simp only [String.reduceAppend]

theorem extNodeEnum_eq : extNodeEnum = «Lists::Node<[Field; 3]>» := by
  rw [extNodeEnum, nodeEnumName_eq_str, ofList_ty_ext, «Lists::Node<[Field; 3]>»]
  simp only [String.reduceAppend]

theorem extListNodeEnum_eq : extListNodeEnum = «Lists::Node<&Lists::Node<[Field; 3]>>» := by
  rw [extListNodeEnum, nodeEnumName_eq_str, ofList_ty_listTy, ofList_ty_ext,
    «Lists::Node<&Lists::Node<[Field; 3]>>»]
  simp only [String.reduceAppend]

theorem roundNodeEnum_eq :
    roundNodeEnum = «Lists::Node<&Lists::Node<&Lists::Node<[Field; 3]>>>» := by
  rw [roundNodeEnum, nodeEnumName_eq_str, ofList_ty_listTy, ofList_ty_listTy, ofList_ty_ext,
    «Lists::Node<&Lists::Node<&Lists::Node<[Field; 3]>>>»]
  simp only [String.reduceAppend]

theorem digestPNodeEnum_eq : digestPNodeEnum = «Lists::Node<&[[Field; 8]; 4]>» := by
  rw [digestPNodeEnum, nodeEnumName_eq_str, ofList_ty_digestP, «Lists::Node<&[[Field; 8]; 4]>»]
  simp only [String.reduceAppend]

theorem capListNodeEnum_eq : capListNodeEnum = «Lists::Node<&Lists::Node<&[[Field; 8]; 4]>>» := by
  rw [capListNodeEnum, nodeEnumName_eq_str, ofList_ty_listTy, ofList_ty_digestP,
    «Lists::Node<&Lists::Node<&[[Field; 8]; 4]>>»]
  simp only [String.reduceAppend]

theorem batchOpeningNodeEnum_eq :
    batchOpeningNodeEnum = «Lists::Node<ProofDeserialize::BatchMultiOpening>» := by
  rw [batchOpeningNodeEnum, namedNodeEnum_eq_str _ (by simp only [String.reduceToList]; decide),
    «Lists::Node<ProofDeserialize::BatchMultiOpening>»]
  simp only [String.reduceAppend]

theorem commitStepNodeEnum_eq :
    commitStepNodeEnum = «Lists::Node<ProofDeserialize::CommitPhaseMultiStep>» := by
  rw [commitStepNodeEnum, namedNodeEnum_eq_str _ (by simp only [String.reduceToList]; decide),
    «Lists::Node<ProofDeserialize::CommitPhaseMultiStep>»]
  simp only [String.reduceAppend]

theorem proofNodeEnum_eq : proofNodeEnum = «Lists::Node<ProofDeserialize::Proof>» := by
  rw [proofNodeEnum, namedNodeEnum_eq_str _ (by simp only [String.reduceToList]; decide), «Lists::Node<ProofDeserialize::Proof>»]
  simp only [String.reduceAppend]

theorem headerNodeEnum_eq : headerNodeEnum = «Lists::Node<ProofDeserialize::ShardHeader>» := by
  rw [headerNodeEnum, namedNodeEnum_eq_str _ (by simp only [String.reduceToList]; decide),
    «Lists::Node<ProofDeserialize::ShardHeader>»]
  simp only [String.reduceAppend]

theorem messageNodeEnum_eq : messageNodeEnum = «Lists::Node<ProofDeserialize::BatchMessage>» := by
  rw [messageNodeEnum, namedNodeEnum_eq_str _ (by simp only [String.reduceToList]; decide),
    «Lists::Node<ProofDeserialize::BatchMessage>»]
  simp only [String.reduceAppend]

theorem sysNodeNodeEnum_eq : sysNodeNodeEnum = «Lists::Node<SystemDeserialize::SysNode>» := by
  rw [sysNodeNodeEnum, namedNodeEnum_eq_str _ (by simp only [String.reduceToList]; decide),
    «Lists::Node<SystemDeserialize::SysNode>»]
  simp only [String.reduceAppend]

theorem sysLookupNodeEnum_eq : sysLookupNodeEnum = «Lists::Node<SystemDeserialize::SysLookup>» := by
  rw [sysLookupNodeEnum, namedNodeEnum_eq_str _ (by simp only [String.reduceToList]; decide),
    «Lists::Node<SystemDeserialize::SysLookup>»]
  simp only [String.reduceAppend]

theorem sysCircuitNodeEnum_eq :
    sysCircuitNodeEnum = «Lists::Node<SystemDeserialize::SysCircuit>» := by
  rw [sysCircuitNodeEnum, namedNodeEnum_eq_str _ (by simp only [String.reduceToList]; decide),
    «Lists::Node<SystemDeserialize::SysCircuit>»]
  simp only [String.reduceAppend]

theorem optIdxNodeEnum_eq : optIdxNodeEnum = «Lists::Node<SystemDeserialize::OptIdx>» := by
  rw [optIdxNodeEnum, namedNodeEnum_eq_str _ (by simp only [String.reduceToList]; decide),
    «Lists::Node<SystemDeserialize::OptIdx>»]
  simp only [String.reduceAppend]

/-- A construction of a non-generic enum carries the enum's name, in any type environment. -/
theorem instanceName_plain (types : List (String × Aiur.Generic.Ty)) (name : String)
    (args : Option (List Aiur.Generic.Ty)) (h : args.getD [] = []) :
    instanceName types name args = name := by
  simp [instanceName, h, Aiur.Generic.Instance.symbol]

end Refine
