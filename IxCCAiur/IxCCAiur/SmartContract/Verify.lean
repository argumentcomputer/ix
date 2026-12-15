import IxCCAiur.SmartContract.Types
import IxCCAiur.SmartContract.KeyBridge
import IxCCAiur.SmartContract.Pipeline
import IxCCAiur.SmartContract.Soundness
import Ix.Cert.MultiStark.Verifier
import Ix.Cert.MultiStark.PinnedVerifier
import Ix.Cert.MultiStark.FieldModel
import CertiFriP3.Wire
import CertiFriProofs.P3.WireRoundTrip

/-! # Pure-Lean Smart-Contract Proof & State-Transition Verifier (`IxCCAiur.SmartContract.Verify`)

100% pure-Lean, zero-FFI verifier for certified smart-contract Multi-STARK batch proofs and
state transitions, paired with its machine-checked soundness bridge directly into
`IxCCAiur.SmartContract.KeyBridge` and `IxCCAiur.SmartContract.Soundness`.

Strictly 0/0 TCB-clean (zero direct or transitive `IxVM_A` imports under
`Scripts/CheckTcbDisjointness.lean` Fence 2c). Zero `sorry`, zero custom `axiom`,
zero `native_decide`, zero `bv_decide`, zero `partial`, zero `unsafe`. Every theorem
depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.SmartContract.Verify

open CertiFri CertiFri.P3
open CertiFri.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark
open IxCC.AiurBackend.SmartContract

/-! ## 1. Verified Output Structures -/

/-- Verified public contract call returned by `verifyCallProof`. -/
structure VerifiedCall where
  entryIdx : Nat
  vkDigest : IxCC.Ixon.Address
  args : List Nat
  output : TransitionOutput
  claimsBytes : ByteArray
  deriving BEq, DecidableEq, Repr

/-- Verified state transition returned by `verifyTransitionProof`. -/
structure VerifiedTransition where
  entryIdx : Nat
  vkDigest : IxCC.Ixon.Address
  mode : StateMode
  oldState : List Nat
  newState : List Nat
  actionArgs : List Nat
  args : List Nat
  output : TransitionOutput
  claimsBytes : ByteArray
  deriving BEq, DecidableEq, Repr

/-! ## 2. Pure Claims Encoding & Decoding -/

/-- Canonical Goldilocks order matches `Aiur.Library.U32.Goldilocks.modulus`. -/
theorem goldilocks_order_eq_modulus :
    CertiFri.P3.Goldilocks.order = Aiur.Library.U32.Goldilocks.modulus :=
  rfl

/-- Encode the expected output words of a contract return value under `abi`:
- `.nat _`, `.nat v` with `v < Goldilocks.order` → `[v]`;
- `.enum _ _ ctorNames _`, `.enum tag` with `tag < ctorNames.length ≤ Goldilocks.order` →
  `[]` when `ctorNames.length = 1` (implicit tag), `[tag]` otherwise;
- `.predicate _`, `.unit` → `[]`. -/
def expectedOutputWords (abi : ContractAbi) (out : TransitionOutput) :
    Except String (List Nat) :=
  match abi, out with
  | .nat _, .nat v =>
    if v < CertiFri.P3.Goldilocks.order then
      .ok [v]
    else
      .error s!"expectedOutputWords: Nat output {v} exceeds Goldilocks order"
  | .enum _ _ ctorNames _, .enum tag =>
    if tag < ctorNames.length && ctorNames.length ≤ CertiFri.P3.Goldilocks.order then
      .ok (if ctorNames.length == 1 then [] else [tag])
    else
      .error s!"expectedOutputWords: enum tag {tag} out of bounds for {ctorNames.length} constructors"
  | .predicate _, .unit =>
    .ok []
  | _, _ =>
    .error s!"expectedOutputWords: output {repr out} does not match ABI {repr abi}"

/-- Pure-Lean `CertiFri.P3.Wire` encoder for a single smart-contract public claim:
function channel `1`, callable index `entryIdx`, input `args`, and output `outWords`. -/
def encodeContractClaims (entryIdx : Nat) (args outWords : List Nat) : ByteArray :=
  CertiFri.P3.Wire.encodeClaims
    #[(#[1, entryIdx] ++ args.toArray ++ outWords.toArray).map CertiFri.P3.Goldilocks.ofNat]

/-- Pure-Lean decoder for a single smart-contract public claim against `(entryIdx, arity, abi)`. -/
def decodeSingleContractClaim (claimsBytes : ByteArray) (entryIdx arity : Nat)
    (abi : ContractAbi) : Except String (List Nat × TransitionOutput) :=
  if entryIdx < CertiFri.P3.Goldilocks.order then
    match CertiFri.P3.Wire.decodeClaims claimsBytes with
    | none =>
      .error "decodeSingleContractClaim: failed to decode claims bytes"
    | some claims =>
      match claims.toList with
      | [words] =>
        if hSz : 2 + arity ≤ words.size then
          let chan := (words[0]'(by omega)).toNat
          let idx := (words[1]'(by omega)).toNat
          if chan == 1 then
            if idx == entryIdx then
              let args := ((words.toList.drop 2).take arity).map (·.toNat)
              let outWords := (words.toList.drop (2 + arity)).map (·.toNat)
              match abi with
              | .nat a =>
                if a == arity then
                  match outWords with
                  | [v] => .ok (args, .nat v)
                  | _ =>
                    .error s!"decodeSingleContractClaim: Nat ABI expects 1 output word, got {outWords.length}"
                else
                  .error s!"decodeSingleContractClaim: ABI arity {a} does not match expected arity {arity}"
              | .enum a _ ctorNames _ =>
                if a == arity then
                  if ctorNames.length ≤ CertiFri.P3.Goldilocks.order then
                    if ctorNames.length == 1 then
                      match outWords with
                      | [] => .ok (args, .enum 0)
                      | _ =>
                        .error s!"decodeSingleContractClaim: 1-constructor enum expects 0 output words, got {outWords.length}"
                    else
                      match outWords with
                      | [tag] =>
                        if tag < ctorNames.length then
                          .ok (args, .enum tag)
                        else
                          .error s!"decodeSingleContractClaim: enum tag {tag} out of bounds for {ctorNames.length} constructors"
                      | _ =>
                        .error s!"decodeSingleContractClaim: multi-constructor enum expects 1 output word, got {outWords.length}"
                  else
                    .error s!"decodeSingleContractClaim: enum constructor count {ctorNames.length} exceeds Goldilocks order"
                else
                  .error s!"decodeSingleContractClaim: ABI arity {a} does not match expected arity {arity}"
              | .predicate a =>
                if a == arity then
                  match outWords with
                  | [] => .ok (args, .unit)
                  | _ =>
                    .error s!"decodeSingleContractClaim: predicate ABI expects 0 output words, got {outWords.length}"
                else
                  .error s!"decodeSingleContractClaim: ABI arity {a} does not match expected arity {arity}"
            else
              .error s!"decodeSingleContractClaim: expected entryIdx {entryIdx}, got {idx}"
          else
            .error s!"decodeSingleContractClaim: expected CALL channel 1, got {chan}"
        else
          .error s!"decodeSingleContractClaim: claim has {words.size} words, expected at least {2 + arity}"
      | _ =>
        .error s!"decodeSingleContractClaim: expected 1 claim, got {claims.size}"
  else
    .error s!"decodeSingleContractClaim: entryIdx {entryIdx} exceeds Goldilocks order"

private theorem baseToFp_eq_natCast_toNat (a : CertiFri.P3.Goldilocks) :
    Ix.Cert.MultiStark.baseToFp a = ((a.toNat : Nat) : Fp) :=
  rfl

private theorem goldilocks_toNat_ofNat {n : Nat} (hn : n < CertiFri.P3.Goldilocks.order) :
    (CertiFri.P3.Goldilocks.ofNat n).toNat = n := by
  unfold CertiFri.P3.Goldilocks.ofNat CertiFri.P3.Goldilocks.ofUInt64 CertiFri.P3.Goldilocks.toNat
  rw [Nat.mod_eq_of_lt hn]
  have hsz : n < UInt64.size := by
    unfold CertiFri.P3.Goldilocks.order at hn
    rw [UInt64.size]
    omega
  have htoNat : n.toUInt64.toNat = n := by
    change (UInt64.ofNat n).toNat = n
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hsz]
  have hlt : n.toUInt64 < (0xFFFFFFFF00000001 : UInt64) := by
    rw [UInt64.lt_iff_toNat_lt, htoNat]
    exact hn
  simp only [hlt, ↓reduceDIte, htoNat]

private theorem map_toNat_ofNat_of_lt {xs : List Nat}
    (hlt : ∀ x ∈ xs, x < CertiFri.P3.Goldilocks.order) :
    (xs.map CertiFri.P3.Goldilocks.ofNat).map (·.toNat) = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons]
    have hx : x < CertiFri.P3.Goldilocks.order := hlt x List.mem_cons_self
    have hrest : ∀ y ∈ rest, y < CertiFri.P3.Goldilocks.order :=
      fun y hy => hlt y (List.mem_cons_of_mem _ hy)
    rw [goldilocks_toNat_ofNat hx, ih hrest]

private theorem map_zmod_val_natCast_of_lt {xs : List Nat}
    (hlt : ∀ x ∈ xs, x < Aiur.Library.U32.Goldilocks.modulus) :
    (xs.map (Nat.cast : Nat → Fp)).map ZMod.val = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons]
    have hx : x < Aiur.Library.U32.Goldilocks.modulus := hlt x List.mem_cons_self
    have hrest : ∀ y ∈ rest, y < Aiur.Library.U32.Goldilocks.modulus :=
      fun y hy => hlt y (List.mem_cons_of_mem _ hy)
    rw [ZMod.val_natCast_of_lt hx, ih hrest]

private theorem list_split_two_arity {α : Type} (l : List α) (arity : Nat)
    (h : 2 + arity ≤ l.length) :
    l = l[0]'(by omega) :: l[1]'(by omega) :: ((l.drop 2).take arity ++ l.drop (2 + arity)) := by
  cases l with
  | nil => simp at h
  | cons a rest =>
    cases rest with
    | nil => simp at h; omega
    | cons b tl =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.drop_succ_cons,
        List.drop_zero, List.cons.injEq, true_and]
      have hdrop : (a :: b :: tl).drop (2 + arity) = tl.drop arity := by
        rw [show 2 + arity = arity + 2 by omega, ← List.drop_drop]
        simp
      rw [hdrop, List.take_append_drop]

private theorem words_map_baseToFp_eq (words : Array CertiFri.P3.Goldilocks)
    {entryIdx arity : Nat} (hSz : 2 + arity ≤ words.size)
    (hChan : (words[0]'(by omega)).toNat = 1)
    (hIdx : (words[1]'(by omega)).toNat = entryIdx) :
    words.toList.map Ix.Cert.MultiStark.baseToFp =
      KeyBridge.claimFpOf entryIdx
        ((((words.toList.drop 2).take arity).map (·.toNat)).map (Nat.cast : Nat → Fp) ++
          ((words.toList.drop (2 + arity)).map (·.toNat)).map (Nat.cast : Nat → Fp)) := by
  have hLen : 2 + arity ≤ words.toList.length := by simpa using hSz
  have hSplit := list_split_two_arity words.toList arity hLen
  conv_lhs => rw [hSplit]
  have h0 : (words.toList[0]'(by omega)).toNat = 1 := by simpa using hChan
  have h1 : (words.toList[1]'(by omega)).toNat = entryIdx := by simpa using hIdx
  simp only [List.map_cons, List.map_append, List.map_map, Function.comp_def,
    baseToFp_eq_natCast_toNat, KeyBridge.claimFpOf, h0, h1, Nat.cast_one]
  rfl

private theorem mem_args_lt_modulus (words : Array CertiFri.P3.Goldilocks) (arity : Nat)
    {a : Nat} (ha : a ∈ ((words.toList.drop 2).take arity).map (·.toNat)) :
    a < Aiur.Library.U32.Goldilocks.modulus := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
  exact CertiFri.P3.Goldilocks.toNat_lt_order w

private theorem mem_outWords_lt_modulus (words : Array CertiFri.P3.Goldilocks) (arity : Nat)
    {v : Nat} (hv : v ∈ (words.toList.drop (2 + arity)).map (·.toNat)) :
    v < Aiur.Library.U32.Goldilocks.modulus := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  exact CertiFri.P3.Goldilocks.toNat_lt_order w

/-- ABI-specific claim invariant established by `decodeSingleContractClaim`. -/
def AbiClaimSpec (claimsBytes : ByteArray) (entryIdx : Nat) (args : List Nat)
    (out : TransitionOutput) : ContractAbi → Prop
  | .nat _ =>
    ∃ v : Nat,
      out = .nat v ∧
      v < Aiur.Library.U32.Goldilocks.modulus ∧
      (v : Fp).val = v ∧
      KeyBridge.ClaimsFor entryIdx (args.map (Nat.cast : Nat → Fp) ++ [(v : Fp)]) claimsBytes
  | .enum _ _ ctorNames _ =>
    ∃ tag : Fin ctorNames.length,
      out = .enum tag.1 ∧
      KeyBridge.ClaimsFor entryIdx
        (args.map (Nat.cast : Nat → Fp) ++ KeyBridge.enumTagWords ctorNames.length tag.1)
        claimsBytes
  | .predicate _ =>
    out = .unit ∧
    KeyBridge.ClaimsFor entryIdx (args.map (Nat.cast : Nat → Fp)) claimsBytes

/-- **Soundness of `decodeSingleContractClaim`**: any decoded `(args, out)` has exact length
`arity`, every argument word is canonical below `Goldilocks.modulus` (so casting into `Fp` and
reading back `ZMod.val` is the identity), and `claimsBytes` satisfies `KeyBridge.ClaimsFor` for
the exact `Nat`, `Enum` (implicit 1-ctor or tagged multi-ctor), or `Predicate` ABI wire words. -/
theorem decodeSingleContractClaim_claimsFor
    {claimsBytes : ByteArray} {entryIdx arity : Nat} {abi : ContractAbi}
    {args : List Nat} {out : TransitionOutput}
    (h : decodeSingleContractClaim claimsBytes entryIdx arity abi = .ok (args, out)) :
    abi.arity = arity ∧
    args.length = arity ∧
    (∀ a ∈ args, a < Aiur.Library.U32.Goldilocks.modulus) ∧
    (args.map (Nat.cast : Nat → Fp)).map ZMod.val = args ∧
    AbiClaimSpec claimsBytes entryIdx args out abi := by
  unfold decodeSingleContractClaim at h
  split at h
  · rename_i hEntry
    cases hDec : CertiFri.P3.Wire.decodeClaims claimsBytes with
    | none => simp [hDec] at h
    | some claims =>
      rw [hDec] at h
      dsimp only at h
      cases hList : claims.toList with
      | nil => rw [hList] at h; cases h
      | cons words rest =>
        cases rest with
        | cons w2 rest2 => rw [hList] at h; cases h
        | nil =>
          rw [hList] at h
          have hClaimsEq : claims = #[words] := by
            cases claims
            cases hList
            rfl
          rw [hClaimsEq] at hDec
          dsimp only at h
          split at h
          · rename_i hSz
            split at h
            · rename_i hChanB
              have hChan : (words[0]'(by omega)).toNat = 1 := beq_iff_eq.mp hChanB
              split at h
              · rename_i hIdxB
                have hIdx : (words[1]'(by omega)).toNat = entryIdx := beq_iff_eq.mp hIdxB
                have hBase := words_map_baseToFp_eq words hSz hChan hIdx
                have hArgsLen : (((words.toList.drop 2).take arity).map (·.toNat)).length = arity := by
                  simp only [List.length_map, List.length_take, List.length_drop, Array.length_toList]
                  omega
                have hArgsLt : ∀ a ∈ ((words.toList.drop 2).take arity).map (·.toNat),
                    a < Aiur.Library.U32.Goldilocks.modulus :=
                  fun a ha => mem_args_lt_modulus words arity ha
                cases abi with
                | nat a =>
                  dsimp only at h
                  split at h
                  · rename_i hArityB
                    have hArity : a = arity := beq_iff_eq.mp hArityB
                    cases hOut : (words.toList.drop (2 + arity)).map (·.toNat) with
                    | nil => simp [hOut] at h
                    | cons v tl =>
                      cases tl with
                      | cons _ _ => simp [hOut] at h
                      | nil =>
                        simp only [hOut, Except.ok.injEq, Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl⟩ := h
                        have hvLt : v < Aiur.Library.U32.Goldilocks.modulus :=
                          mem_outWords_lt_modulus words arity (by simp [hOut])
                        refine ⟨hArity, hArgsLen, hArgsLt, map_zmod_val_natCast_of_lt hArgsLt,
                          v, rfl, hvLt, ZMod.val_natCast_of_lt hvLt, words, hDec, ?_⟩
                        rw [hBase, hOut]
                        rfl
                  · cases h
                | «enum» a ind ctorNames ctorAddrs =>
                  dsimp only at h
                  split at h
                  · rename_i hArityB
                    have hArity : a = arity := beq_iff_eq.mp hArityB
                    split at h
                    · rename_i hCtorOrder
                      split at h
                      · rename_i hOneB
                        have hOne : ctorNames.length = 1 := beq_iff_eq.mp hOneB
                        cases hOut : (words.toList.drop (2 + arity)).map (·.toNat) with
                        | cons _ _ => simp [hOut] at h
                        | nil =>
                          simp only [hOut, Except.ok.injEq, Prod.mk.injEq] at h
                          obtain ⟨rfl, rfl⟩ := h
                          refine ⟨hArity, hArgsLen, hArgsLt, map_zmod_val_natCast_of_lt hArgsLt,
                            ⟨0, by omega⟩, rfl, words, hDec, ?_⟩
                          rw [hBase, hOut]
                          simp [KeyBridge.enumTagWords, Aiur.Layout.enumWords, hOne]
                      · rename_i hNotOneB
                        have hNotOne : ctorNames.length ≠ 1 := by
                          intro h1
                          exact hNotOneB (beq_iff_eq.mpr h1)
                        cases hOut : (words.toList.drop (2 + arity)).map (·.toNat) with
                        | nil => simp [hOut] at h
                        | cons tag tl =>
                          cases tl with
                          | cons _ _ => simp [hOut] at h
                          | nil =>
                            simp only [hOut] at h
                            split at h
                            · rename_i hTagLt
                              simp only [Except.ok.injEq, Prod.mk.injEq] at h
                              obtain ⟨rfl, rfl⟩ := h
                              refine ⟨hArity, hArgsLen, hArgsLt, map_zmod_val_natCast_of_lt hArgsLt,
                                ⟨tag, hTagLt⟩, rfl, words, hDec, ?_⟩
                              rw [hBase, hOut]
                              simp [KeyBridge.enumTagWords, Aiur.Layout.enumWords, hNotOne]
                            · cases h
                    · cases h
                  · cases h
                | predicate a =>
                  dsimp only at h
                  split at h
                  · rename_i hArityB
                    have hArity : a = arity := beq_iff_eq.mp hArityB
                    cases hOut : (words.toList.drop (2 + arity)).map (·.toNat) with
                    | cons _ _ => simp [hOut] at h
                    | nil =>
                      simp only [hOut, Except.ok.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      refine ⟨hArity, hArgsLen, hArgsLt, map_zmod_val_natCast_of_lt hArgsLt,
                        rfl, words, hDec, ?_⟩
                      rw [hBase, hOut]
                      simp
                  · cases h
              · cases h
            · cases h
          · cases h
  · cases h

/-- **Exact round-trip theorem** for `encodeContractClaims` followed by
`decodeSingleContractClaim`: any canonical `(entryIdx, args, out)` encoded with
`expectedOutputWords` decodes identically back to `(args, out)`. -/
theorem decodeSingleContractClaim_encodeContractClaims
    {entryIdx arity : Nat} {abi : ContractAbi}
    {args outWords : List Nat} {out : TransitionOutput}
    (hEntry : entryIdx < CertiFri.P3.Goldilocks.order)
    (hArityAbi : abi.arity = arity)
    (hArityArgs : args.length = arity)
    (hArgs : ∀ a ∈ args, a < CertiFri.P3.Goldilocks.order)
    (hOut : expectedOutputWords abi out = .ok outWords)
    (hWireLen : 2 + args.length + outWords.length < 18446744073709551616) :
    decodeSingleContractClaim (encodeContractClaims entryIdx args outWords) entryIdx arity abi =
      .ok (args, out) := by
  set words : Array CertiFri.P3.Goldilocks :=
    (#[1, entryIdx] ++ args.toArray ++ outWords.toArray).map CertiFri.P3.Goldilocks.ofNat with hWords
  have hWordsSize : words.size = 2 + args.length + outWords.length := by
    simp [hWords]
    omega
  have hWireOk : CertiFri.P3.Wire.ClaimsWireOk #[words] := by
    refine ⟨by simp, ?_⟩
    intro c hc
    have hcEq : c = words := by simpa using hc
    subst hcEq
    rw [hWordsSize]
    exact hWireLen
  have hDec : CertiFri.P3.Wire.decodeClaims (encodeContractClaims entryIdx args outWords) =
      some #[words] :=
    CertiFri.P3.Wire.decodeClaims_encodeClaims #[words] hWireOk
  have hWordsList : words.toList =
      (1 :: entryIdx :: (args ++ outWords)).map CertiFri.P3.Goldilocks.ofNat := by
    simp [hWords]
  have hSz : 2 + arity ≤ words.size := by omega
  have hOneLt : 1 < CertiFri.P3.Goldilocks.order := by
    unfold CertiFri.P3.Goldilocks.order
    decide
  have hChan : (words[0]'(by omega)).toNat = 1 := by
    have : words[0]'(by omega) = words.toList[0]'(by simpa using (by omega : 0 < words.size)) := rfl
    rw [this]
    simp [hWordsList, goldilocks_toNat_ofNat hOneLt]
  have hIdx : (words[1]'(by omega)).toNat = entryIdx := by
    have : words[1]'(by omega) = words.toList[1]'(by simpa using (by omega : 1 < words.size)) := rfl
    rw [this]
    simp [hWordsList, goldilocks_toNat_ofNat hEntry]
  have hMapArgs : (args.map CertiFri.P3.Goldilocks.ofNat).map (·.toNat) = args :=
    map_toNat_ofNat_of_lt hArgs
  have hOutLt : ∀ w ∈ outWords, w < CertiFri.P3.Goldilocks.order := by
    cases abi with
    | nat a =>
      cases out with
      | nat v =>
        simp only [expectedOutputWords] at hOut
        split at hOut
        · rename_i hv
          cases hOut
          intro w hw
          simp only [List.mem_singleton] at hw
          rwa [hw]
        · cases hOut
      | «enum» _ => cases hOut
      | unit => cases hOut
    | «enum» a ind ctorNames ctorAddrs =>
      cases out with
      | «enum» tag =>
        simp only [expectedOutputWords] at hOut
        split at hOut
        · rename_i hTagAnd
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hTagAnd
          cases hOut
          split
          · intro w hw; cases hw
          · intro w hw
            simp only [List.mem_singleton] at hw
            subst hw
            omega
        · cases hOut
      | nat _ => cases hOut
      | unit => cases hOut
    | predicate a =>
      cases out with
      | unit =>
        cases hOut
        intro w hw; cases hw
      | nat _ => cases hOut
      | «enum» _ => cases hOut
  have hMapOut : (outWords.map CertiFri.P3.Goldilocks.ofNat).map (·.toNat) = outWords :=
    map_toNat_ofNat_of_lt hOutLt
  have hExtractArgs : ((words.toList.drop 2).take arity).map (·.toNat) = args := by
    rw [hWordsList]
    simp only [List.map_cons, List.drop_succ_cons, List.drop_zero, List.map_append]
    rw [List.take_append_of_le_length (by simp [hArityArgs]),
      List.take_of_length_le (by simp [hArityArgs])]
    exact hMapArgs
  have hExtractOut : (words.toList.drop (2 + arity)).map (·.toNat) = outWords := by
    rw [hWordsList]
    have hdrop2 : ((1 :: entryIdx :: (args ++ outWords)).map CertiFri.P3.Goldilocks.ofNat).drop
        (2 + arity) =
        ((args ++ outWords).map CertiFri.P3.Goldilocks.ofNat).drop arity := by
      rw [show 2 + arity = arity + 2 by omega, ← List.drop_drop]
      simp
    rw [hdrop2, List.map_append,
      List.drop_append_of_le_length (by simp [hArityArgs]),
      List.drop_of_length_le (by simp [hArityArgs]), List.nil_append]
    exact hMapOut
  unfold decodeSingleContractClaim
  simp only [hEntry, ↓reduceIte, hDec, hSz, ↓reduceDIte, hChan, hIdx,
    beq_self_eq_true, hExtractArgs, hExtractOut]
  cases abi with
  | nat a =>
    cases out with
    | nat v =>
      simp only [expectedOutputWords] at hOut
      have hArity : a = arity := hArityAbi
      split at hOut
      · cases hOut
        simp [hArity]
      · cases hOut
    | «enum» _ => cases hOut
    | unit => cases hOut
  | «enum» a ind ctorNames ctorAddrs =>
    cases out with
    | «enum» tag =>
      simp only [expectedOutputWords] at hOut
      have hArity : a = arity := hArityAbi
      split at hOut
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        obtain ⟨hTagLt, hCtorLe⟩ := hCond
        cases hOut
        by_cases hOne : ctorNames.length = 1
        · have hTag0 : tag = 0 := by omega
          subst hTag0
          have hOrderPos : 0 < CertiFri.P3.Goldilocks.order := by
            unfold CertiFri.P3.Goldilocks.order
            decide
          simp [hArity, hOne, Nat.ne_of_gt hOrderPos]
        · have hOneB : (ctorNames.length == 1) = false := beq_false_of_ne hOne
          simp [hArity, hCtorLe, hOneB, hTagLt]
      · cases hOut
    | nat _ => cases hOut
    | unit => cases hOut
  | predicate a =>
    cases out with
    | unit =>
      have hArity : a = arity := hArityAbi
      cases hOut
      simp [hArity]
    | nat _ => cases hOut
    | «enum» _ => cases hOut

/-! ## 3. Pure-Lean Proof & State-Transition Verifiers -/

/-- **Pure-Lean smart-contract call proof verifier** (zero FFI):
1. checks `blake3Addr vkBytes == binding.vkDigest`;
2. decodes `vkBytes` via `CertiFri.P3.Wire.decodeKey`;
3. checks `KeyBridge.contractKeySafetyOk key`;
4. checks `proofBytes.size ≤ Pinned.MAX_PROOF_BYTES`;
5. decodes and validates the single public claim under `(binding.entryIdx, binding.arity, binding.abi)`;
6. runs `Ix.Cert.MultiStark.verifyBatchBytes vkBytes claimsBytes proofBytes none`. -/
def verifyCallProof (binding : ContractBinding) (vkBytes claimsBytes proofBytes : ByteArray) :
    Except String VerifiedCall :=
  if blake3Addr vkBytes == binding.vkDigest then
    match CertiFri.P3.Wire.decodeKey vkBytes with
    | none =>
      .error "verifyCallProof: failed to decode verifying key bytes"
    | some key =>
      if KeyBridge.contractKeySafetyOk key then
        if proofBytes.size ≤ Ix.Cert.MultiStark.Pinned.MAX_PROOF_BYTES then
          match decodeSingleContractClaim claimsBytes binding.entryIdx binding.arity binding.abi with
          | .error e => .error e
          | .ok (args, output) =>
            if Ix.Cert.MultiStark.verifyBatchBytes vkBytes claimsBytes proofBytes none then
              .ok {
                entryIdx := binding.entryIdx
                vkDigest := binding.vkDigest
                args
                output
                claimsBytes
              }
            else
              .error "verifyCallProof: Multi-STARK batch proof verification failed"
        else
          .error s!"verifyCallProof: proof size {proofBytes.size} exceeds MAX_PROOF_BYTES ({Ix.Cert.MultiStark.Pinned.MAX_PROOF_BYTES})"
      else
        .error "verifyCallProof: verifying key failed contractKeySafetyOk"
  else
    .error "verifyCallProof: vkBytes BLAKE3 digest does not match ContractBinding.vkDigest"

/-- **Pure-Lean smart-contract state-transition proof verifier** (zero FFI):
verifies the underlying call proof via `verifyCallProof` and enforces the `StateMode`
state-slot, state-prefix, and output-acceptance invariants. -/
def verifyTransitionProof (binding : ContractBinding) (mode : StateMode) (currentState : List Nat)
    (vkBytes claimsBytes proofBytes : ByteArray) : Except String VerifiedTransition :=
  match verifyCallProof binding vkBytes claimsBytes proofBytes with
  | .error e => .error e
  | .ok vc =>
    match mode with
    | .predicate k acceptTag =>
      if currentState.length == k then
        if 2 * k ≤ vc.args.length then
          if vc.args.take k == currentState then
            if vc.output == .enum acceptTag then
              .ok {
                entryIdx := vc.entryIdx
                vkDigest := vc.vkDigest
                mode := .predicate k acceptTag
                oldState := currentState
                newState := (vc.args.drop k).take k
                actionArgs := vc.args.drop (2 * k)
                args := vc.args
                output := vc.output
                claimsBytes
              }
            else
              .error s!"verifyTransitionProof: predicate output {repr vc.output} != expected acceptTag {acceptTag}"
          else
            .error "verifyTransitionProof: claimed oldState prefix does not match currentState"
        else
          .error s!"verifyTransitionProof: predicate mode requires at least {2 * k} args, got {vc.args.length}"
      else
        .error s!"verifyTransitionProof: currentState length {currentState.length} != expected stateSlots {k}"
    | .directNat =>
      if currentState.length == 1 then
        if 1 ≤ vc.args.length then
          if vc.args.take 1 == currentState then
            match vc.output with
            | .nat newVal =>
              .ok {
                entryIdx := vc.entryIdx
                vkDigest := vc.vkDigest
                mode := .directNat
                oldState := currentState
                newState := [newVal]
                actionArgs := vc.args.drop 1
                args := vc.args
                output := .nat newVal
                claimsBytes
              }
            | _ =>
              .error s!"verifyTransitionProof: directNat mode requires Nat output, got {repr vc.output}"
          else
            .error "verifyTransitionProof: claimed oldState prefix does not match currentState"
        else
          .error "verifyTransitionProof: directNat mode requires at least 1 arg"
      else
        .error s!"verifyTransitionProof: directNat mode requires 1 state slot, got {currentState.length}"
    | .stateless =>
      .ok {
        entryIdx := vc.entryIdx
        vkDigest := vc.vkDigest
        mode := .stateless
        oldState := currentState
        newState := currentState
        actionArgs := vc.args
        args := vc.args
        output := vc.output
        claimsBytes
      }

/-! ## 4. Machine-Checked Soundness Bridge Theorems -/

/-- Direct pinned-verifier bridge: whenever `verifyBatchBytes` accepts on a pinned verifying key,
Ix's `batchPolicyOk` holds and CertiFRI's `verifyBytesPinnedOf keyedDigest` accepts. -/
theorem verifyBatchBytes_policy_pinnedOf {vkBytes : ByteArray} {key : Key}
    (hk : decodeKey vkBytes = some key) (hpin : key.params.stage1Pinning = true)
    {claimsBytes proofBytes : ByteArray} {maxLogDeg? : Option Nat}
    (h : Ix.Cert.MultiStark.verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true) :
    Ix.Cert.MultiStark.Pinned.batchPolicyOk key
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
    (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOf
      CertiFri.P3.Encoding.keyedDigest vkBytes claimsBytes
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes = true := by
  obtain ⟨-, hpol, hv⟩ := Ix.Cert.MultiStark.verifyBatchBytes_pinned_eq_true hk hpin h
  refine ⟨hpol, ?_⟩
  rw [CertiFri.Stark.Profile.verifyBytesPinnedOf_keyedDigest]
  exact hv

/-- **Soundness unpacking of `verifyCallProof`**: recovers the cryptographic VK digest binding,
decoded key, `contractKeySafetyOk`, stage-1 pinning, DoS proof-size bound, `verifyBatchBytes`,
`Pinned.batchPolicyOk`, CertiFRI's `verifyBytesPinnedOf keyedDigest`, and the decoded public
claim (yielding `KeyBridge.ClaimsFor` and canonical `Nat` bounds via
`decodeSingleContractClaim_claimsFor`). -/
theorem verifyCallProof_sound
    {binding : ContractBinding} {vkBytes claimsBytes proofBytes : ByteArray}
    {vc : VerifiedCall}
    (h : verifyCallProof binding vkBytes claimsBytes proofBytes = .ok vc) :
    vc.entryIdx = binding.entryIdx ∧
    vc.vkDigest = binding.vkDigest ∧
    vc.claimsBytes = claimsBytes ∧
    blake3Addr vkBytes = binding.vkDigest ∧
    proofBytes.size ≤ Ix.Cert.MultiStark.Pinned.MAX_PROOF_BYTES ∧
    (∃ key : Key,
      decodeKey vkBytes = some key ∧
      KeyBridge.contractKeySafetyOk key = true ∧
      key.params.stage1Pinning = true ∧
      Ix.Cert.MultiStark.verifyBatchBytes vkBytes claimsBytes proofBytes none = true ∧
      Ix.Cert.MultiStark.Pinned.batchPolicyOk key
        (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
      (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOf
        CertiFri.P3.Encoding.keyedDigest vkBytes claimsBytes
        (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    decodeSingleContractClaim claimsBytes binding.entryIdx binding.arity binding.abi =
      .ok (vc.args, vc.output) := by
  unfold verifyCallProof at h
  split at h
  · rename_i hDigestB
    have hDigest : blake3Addr vkBytes = binding.vkDigest := beq_iff_eq.mp hDigestB
    cases hDecK : decodeKey vkBytes with
    | none => simp [hDecK] at h
    | some key =>
      rw [hDecK] at h
      dsimp only at h
      split at h
      · rename_i hSafe
        split at h
        · rename_i hSize
          cases hClaim : decodeSingleContractClaim claimsBytes binding.entryIdx
              binding.arity binding.abi with
          | error _ => simp [hClaim] at h
          | ok pair =>
            obtain ⟨args, output⟩ := pair
            rw [hClaim] at h
            dsimp only at h
            split at h
            · rename_i hBatch
              cases h
              have hKeyOk : Ix.Cert.MultiStark.Pinned.keyOk key = true :=
                (KeyBridge.contractKeySafetyOk_spec hSafe).1
              have hPin : key.params.stage1Pinning = true :=
                (Ix.Cert.MultiStark.Pinned.keyOk_checks hKeyOk).1
              obtain ⟨hPol, hPinnedOf⟩ := verifyBatchBytes_policy_pinnedOf hDecK hPin hBatch
              exact ⟨rfl, rfl, rfl, hDigest, hSize,
                ⟨key, rfl, hSafe, hPin, hBatch, hPol, hPinnedOf⟩, rfl⟩
            · cases h
        · cases h
      · cases h
  · cases h

/-- Mode-specific state-transition invariant established by `verifyTransitionProof`. -/
def StateModeSpec (currentState : List Nat) (vt : VerifiedTransition) : StateMode → Prop
  | .predicate k acceptTag =>
    currentState.length = k ∧
    vt.newState.length = k ∧
    vt.args = currentState ++ vt.newState ++ vt.actionArgs ∧
    vt.output = .enum acceptTag
  | .directNat =>
    currentState.length = 1 ∧
    ∃ newVal : Nat,
      vt.output = .nat newVal ∧
      vt.newState = [newVal] ∧
      vt.args = currentState ++ vt.actionArgs
  | .stateless =>
    vt.newState = currentState ∧
    vt.actionArgs = vt.args

/-- **Soundness unpacking of `verifyTransitionProof`**: recovers every guarantee of
`verifyCallProof_sound` together with the exact `StateMode` state-slot, list-concatenation,
and acceptance-output invariants. -/
theorem verifyTransitionProof_sound
    {binding : ContractBinding} {mode : StateMode} {currentState : List Nat}
    {vkBytes claimsBytes proofBytes : ByteArray} {vt : VerifiedTransition}
    (h : verifyTransitionProof binding mode currentState vkBytes claimsBytes proofBytes = .ok vt) :
    vt.entryIdx = binding.entryIdx ∧
    vt.vkDigest = binding.vkDigest ∧
    vt.mode = mode ∧
    vt.oldState = currentState ∧
    vt.claimsBytes = claimsBytes ∧
    blake3Addr vkBytes = binding.vkDigest ∧
    proofBytes.size ≤ Ix.Cert.MultiStark.Pinned.MAX_PROOF_BYTES ∧
    (∃ key : Key,
      decodeKey vkBytes = some key ∧
      KeyBridge.contractKeySafetyOk key = true ∧
      key.params.stage1Pinning = true ∧
      Ix.Cert.MultiStark.verifyBatchBytes vkBytes claimsBytes proofBytes none = true ∧
      Ix.Cert.MultiStark.Pinned.batchPolicyOk key
        (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
      (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOf
        CertiFri.P3.Encoding.keyedDigest vkBytes claimsBytes
        (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    decodeSingleContractClaim claimsBytes binding.entryIdx binding.arity binding.abi =
      .ok (vt.args, vt.output) ∧
    StateModeSpec currentState vt mode := by
  unfold verifyTransitionProof at h
  cases hCall : verifyCallProof binding vkBytes claimsBytes proofBytes with
  | error _ => simp [hCall] at h
  | ok vc =>
    rw [hCall] at h
    dsimp only at h
    obtain ⟨hEntry, hVkDig, hCl, hBlake, hSize, hKeyEx, hDecClaim⟩ := verifyCallProof_sound hCall
    cases mode with
    | predicate k acceptTag =>
      dsimp only at h
      split at h
      · rename_i hCurLenB
        have hCurLen : currentState.length = k := beq_iff_eq.mp hCurLenB
        split at h
        · rename_i h2k
          split at h
          · rename_i hPrefB
            have hPref : vc.args.take k = currentState := beq_iff_eq.mp hPrefB
            split at h
            · rename_i hOutB
              have hOut : vc.output = .enum acceptTag := by
                cases hO : vc.output with
                | nat _ => rw [hO] at hOutB; cases hOutB
                | «enum» tag =>
                  rw [hO] at hOutB
                  exact congrArg TransitionOutput.enum
                    (beq_iff_eq.mp (show (tag == acceptTag) = true from hOutB))
                | unit => rw [hO] at hOutB; cases hOutB
              cases h
              have hNewLen : ((vc.args.drop k).take k).length = k := by
                simp only [List.length_take, List.length_drop]
                omega
              have hSplit : vc.args = currentState ++ (vc.args.drop k).take k ++ vc.args.drop (2 * k) := by
                rw [List.append_assoc, ← hPref]
                have hDrop2k : vc.args.drop (2 * k) = (vc.args.drop k).drop k := by
                  rw [List.drop_drop, show k + k = 2 * k by omega]
                rw [hDrop2k, List.take_append_drop, List.take_append_drop]
              exact ⟨hEntry, hVkDig, rfl, rfl, rfl, hBlake, hSize, hKeyEx, hDecClaim,
                hCurLen, hNewLen, hSplit, hOut⟩
            · cases h
          · cases h
        · cases h
      · cases h
    | directNat =>
      dsimp only at h
      split at h
      · rename_i hCurLenB
        have hCurLen : currentState.length = 1 := beq_iff_eq.mp hCurLenB
        split at h
        · rename_i h1Le
          split at h
          · rename_i hPrefB
            have hPref : vc.args.take 1 = currentState := beq_iff_eq.mp hPrefB
            cases hOut : vc.output with
            | nat newVal =>
              rw [hOut] at h
              cases h
              have hSplit : vc.args = currentState ++ vc.args.drop 1 := by
                rw [← hPref, List.take_append_drop]
              exact ⟨hEntry, hVkDig, rfl, rfl, rfl, hBlake, hSize, hKeyEx,
                hOut ▸ hDecClaim, hCurLen, newVal, rfl, rfl, hSplit⟩
            | «enum» _ => simp [hOut] at h
            | unit => simp [hOut] at h
          · cases h
        · cases h
      · cases h
    | stateless =>
      cases h
      exact ⟨hEntry, hVkDig, rfl, rfl, rfl, hBlake, hSize, hKeyEx, hDecClaim, rfl, rfl⟩

/-- **Predicate state-transition soundness corollary (`ClaimsFor` + `verifyBytesPinnedOf` +
`batchPolicyOk`)**: bridges an accepted `.predicate k acceptTag` transition proof directly to
the exact `ClaimsFor`, `batchPolicyOk`, and `verifyBytesPinnedOf keyedDigest` predicates
quantified in `Soundness.certifiedContract_enum_vk_soundness_VSet`. -/
theorem verifyTransitionProof_predicate_claimsFor
    {binding : ContractBinding} {k acceptTag : Nat} {currentState : List Nat}
    {vkBytes claimsBytes proofBytes : ByteArray} {vt : VerifiedTransition}
    (h : verifyTransitionProof binding (.predicate k acceptTag) currentState
      vkBytes claimsBytes proofBytes = .ok vt) :
    blake3Addr vkBytes = binding.vkDigest ∧
    currentState.length = k ∧
    vt.newState.length = k ∧
    vt.args = currentState ++ vt.newState ++ vt.actionArgs ∧
    vt.args.length = binding.arity ∧
    vt.output = .enum acceptTag ∧
    (∀ a ∈ vt.args, a < Aiur.Library.U32.Goldilocks.modulus) ∧
    (∃ (ind : IxCC.Src.CId) (ctorNames : List String) (ctorAddrs : List IxCC.Ixon.Address),
      binding.abi = .enum binding.arity ind ctorNames ctorAddrs ∧
      ∃ (pub : { as : List Fp // as.length = binding.arity } × Fin ctorNames.length),
        pub.1.1.map ZMod.val = vt.args ∧
        pub.2.1 = acceptTag ∧
        KeyBridge.ClaimsFor binding.entryIdx
          (pub.1.1 ++ KeyBridge.enumTagWords ctorNames.length pub.2.1) claimsBytes) ∧
    (∃ key : Key,
      decodeKey vkBytes = some key ∧
      KeyBridge.contractKeySafetyOk key = true ∧
      Ix.Cert.MultiStark.Pinned.batchPolicyOk key
        (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
      (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOf
        CertiFri.P3.Encoding.keyedDigest vkBytes claimsBytes
        (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes = true) := by
  obtain ⟨-, -, -, -, -, hBlake, -, ⟨key, hDecK, hSafe, -, -, hPol, hPinnedOf⟩, hDecClaim,
    hCurLen, hNewLen, hArgsEq, hOutEq⟩ := verifyTransitionProof_sound h
  obtain ⟨hAbiArity, hArgsLen, hArgsLt, hValEq, hAbiSpec⟩ :=
    decodeSingleContractClaim_claimsFor hDecClaim
  cases hAbi : binding.abi with
  | nat a =>
    rw [hAbi] at hAbiSpec
    obtain ⟨v, hvEq, -⟩ := hAbiSpec
    rw [hOutEq] at hvEq
    cases hvEq
  | predicate a =>
    rw [hAbi] at hAbiSpec
    have hUnit := hAbiSpec.1
    rw [hOutEq] at hUnit
    cases hUnit
  | «enum» a ind ctorNames ctorAddrs =>
    rw [hAbi] at hAbiArity hAbiSpec
    have hA : a = binding.arity := hAbiArity
    subst hA
    obtain ⟨tag, hTagOut, hClaimsFor⟩ := hAbiSpec
    rw [hOutEq] at hTagOut
    have hTagVal : tag.1 = acceptTag := (TransitionOutput.enum.inj hTagOut).symm
    let pub : { as : List Fp // as.length = binding.arity } × Fin ctorNames.length :=
      (⟨vt.args.map (Nat.cast : Nat → Fp), by simp [hArgsLen]⟩, tag)
    exact ⟨hBlake, hCurLen, hNewLen, hArgsEq, hArgsLen, hOutEq, hArgsLt,
      ⟨ind, ctorNames, ctorAddrs, rfl, pub, hValEq, hTagVal, hClaimsFor⟩,
      ⟨key, hDecK, hSafe, hPol, hPinnedOf⟩⟩

/-- **Direct-`Nat` state-transition soundness corollary (`ClaimsFor` + `verifyBytesPinnedOf` +
`batchPolicyOk`)**: bridges an accepted `.directNat` transition proof directly to the exact
`ClaimsFor`, `batchPolicyOk`, and `verifyBytesPinnedOf keyedDigest` predicates quantified in
`Soundness.certifiedContract_nat_vk_soundness_VSet`. -/
theorem verifyTransitionProof_directNat_claimsFor
    {binding : ContractBinding} {currentState : List Nat}
    {vkBytes claimsBytes proofBytes : ByteArray} {vt : VerifiedTransition}
    (h : verifyTransitionProof binding .directNat currentState
      vkBytes claimsBytes proofBytes = .ok vt) :
    blake3Addr vkBytes = binding.vkDigest ∧
    currentState.length = 1 ∧
    binding.abi = .nat binding.arity ∧
    (∃ newVal : Nat,
      vt.output = .nat newVal ∧
      vt.newState = [newVal] ∧
      vt.args = currentState ++ vt.actionArgs ∧
      vt.args.length = binding.arity ∧
      (∀ a ∈ vt.args, a < Aiur.Library.U32.Goldilocks.modulus) ∧
      newVal < Aiur.Library.U32.Goldilocks.modulus ∧
      ∃ (pub : { as : List Fp // as.length = binding.arity } × Fp),
        pub.1.1.map ZMod.val = vt.args ∧
        pub.2.val = newVal ∧
        KeyBridge.ClaimsFor binding.entryIdx (pub.1.1 ++ [pub.2]) claimsBytes) ∧
    (∃ key : Key,
      decodeKey vkBytes = some key ∧
      KeyBridge.contractKeySafetyOk key = true ∧
      Ix.Cert.MultiStark.Pinned.batchPolicyOk key
        (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
      (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOf
        CertiFri.P3.Encoding.keyedDigest vkBytes claimsBytes
        (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes = true) := by
  obtain ⟨-, -, -, -, -, hBlake, -, ⟨key, hDecK, hSafe, -, -, hPol, hPinnedOf⟩, hDecClaim,
    hCurLen, newVal, hOutEq, hNewState, hArgsEq⟩ := verifyTransitionProof_sound h
  obtain ⟨hAbiArity, hArgsLen, hArgsLt, hValEq, hAbiSpec⟩ :=
    decodeSingleContractClaim_claimsFor hDecClaim
  cases hAbi : binding.abi with
  | nat a =>
    rw [hAbi] at hAbiArity hAbiSpec
    have hA : a = binding.arity := hAbiArity
    subst hA
    obtain ⟨v, hvEq, hvLt, hvVal, hClaimsFor⟩ := hAbiSpec
    rw [hOutEq] at hvEq
    have hvEqNew : newVal = v := TransitionOutput.nat.inj hvEq
    subst hvEqNew
    let pub : { as : List Fp // as.length = binding.arity } × Fp :=
      (⟨vt.args.map (Nat.cast : Nat → Fp), by simp [hArgsLen]⟩, (newVal : Fp))
    exact ⟨hBlake, hCurLen, rfl,
      ⟨newVal, hOutEq, hNewState, hArgsEq, hArgsLen, hArgsLt, hvLt, pub, hValEq, hvVal, hClaimsFor⟩,
      ⟨key, hDecK, hSafe, hPol, hPinnedOf⟩⟩
  | «enum» _ _ _ _ =>
    rw [hAbi] at hAbiSpec
    obtain ⟨tag, hTagEq, -⟩ := hAbiSpec
    rw [hOutEq] at hTagEq
    cases hTagEq
  | predicate _ =>
    rw [hAbi] at hAbiSpec
    have hUnit := hAbiSpec.1
    rw [hOutEq] at hUnit
    cases hUnit

/-- **`CertifiedContract` bridge for `.directNat` transitions**: specializes
`verifyTransitionProof_directNat_claimsFor` to a compiled `CertifiedContract` and its own
`c.core.vkBytes`, resolving `key = c.core.key` and deriving `c.core.gf.correctAbi.result = .nat`
directly for `Soundness.certifiedContract_nat_vk_soundness_VSet`. -/
theorem verifyTransitionProof_certifiedContract_directNat
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    {currentState : List Nat} {claimsBytes proofBytes : ByteArray} {vt : VerifiedTransition}
    (h : verifyTransitionProof c.binding .directNat currentState
      c.core.vkBytes claimsBytes proofBytes = .ok vt) :
    c.core.gf.correctAbi.result = .nat ∧
    Ix.Cert.MultiStark.Pinned.batchPolicyOk c.core.key
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
    (Ix.Cert.MultiStark.Pinned.aiurProfile c.core.key).verifyBytesPinnedOf
      CertiFri.P3.Encoding.keyedDigest c.core.vkBytes claimsBytes
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
    ∃ (newVal : Nat) (pub : { as : List Fp // as.length = c.binding.arity } × Fp),
      currentState.length = 1 ∧
      vt.newState = [newVal] ∧
      pub.1.1.map ZMod.val = currentState ++ vt.actionArgs ∧
      pub.2.val = newVal ∧
      KeyBridge.ClaimsFor c.core.entryIdx (pub.1.1 ++ [pub.2]) claimsBytes := by
  obtain ⟨-, hCurLen, hAbiNat, ⟨newVal, -, hNewState, hArgsEq, -, -, -, pub, hValEq, hvVal, hClaims⟩,
    ⟨key, hDecK, -, hPol, hPinnedOf⟩⟩ := verifyTransitionProof_directNat_claimsFor h
  have hKeyEq : key = c.core.key := by
    have hrt := c.core.vk_decode_roundtrip
    rw [hDecK] at hrt
    exact Option.some.inj hrt
  subst hKeyEq
  have hResNat : c.core.gf.correctAbi.result = .nat := by
    cases hw : c.core.abiWitness with
    | nat _ _ hAbiRes _ _ => exact hAbiRes
    | «enum» _ _ _ _ _ _ _ _ =>
      simp [CertifiedContract.binding, CertifiedContractCore.toBinding,
        ContractAbiWitness.toContractAbi, hw] at hAbiNat
  exact ⟨hResNat, hPol, hPinnedOf, newVal, pub, hCurLen, hNewState,
    hValEq.trans hArgsEq, hvVal, hClaims⟩

/-- **`CertifiedContract` bridge for `.predicate k acceptTag` transitions**: specializes
`verifyTransitionProof_predicate_claimsFor` to an enum-returning `CertifiedContract` and its own
`c.core.vkBytes`, resolving `key = c.core.key` and `ctors.ctorNames` directly for
`Soundness.certifiedContract_enum_vk_soundness_VSet`. -/
theorem verifyTransitionProof_certifiedContract_predicate
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    {arity : Nat} {hArity : c.core.gf.correctAbi.arity = arity}
    {ind : IxCC.Src.CId}
    {hResEnum : IxCC.Correct.resTy c.core.gf.front.levels.src c.core.gf.rootCid = some (.enum ind)}
    {hRetEnum : c.core.retRep = .enum ind}
    {ctors : EnumCtorBinding c.core.gf.front.levels.fir ind}
    {hCtorAddrs : ctors.ctorAddrs = ctors.ctorCids.map c.core.gf.front.levels.src.addr}
    {hRootCheck : KeyBridge.rootChecksScalarEnumB c.core.cert
      (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf c.core.cert c.core.ex))
      c.core.entryIdx arity ind ctors.ctorNames = true}
    (hEnum : c.core.abiWitness =
      .enum arity hArity ind hResEnum hRetEnum ctors hCtorAddrs hRootCheck)
    {k acceptTag : Nat} {currentState : List Nat} {claimsBytes proofBytes : ByteArray}
    {vt : VerifiedTransition}
    (h : verifyTransitionProof c.binding (.predicate k acceptTag) currentState
      c.core.vkBytes claimsBytes proofBytes = .ok vt) :
    Ix.Cert.MultiStark.Pinned.batchPolicyOk c.core.key
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
    (Ix.Cert.MultiStark.Pinned.aiurProfile c.core.key).verifyBytesPinnedOf
      CertiFri.P3.Encoding.keyedDigest c.core.vkBytes claimsBytes
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
    ∃ (pub : { as : List Fp // as.length = arity } × Fin ctors.ctorNames.length),
      currentState.length = k ∧
      vt.newState.length = k ∧
      pub.1.1.map ZMod.val = currentState ++ vt.newState ++ vt.actionArgs ∧
      pub.2.1 = acceptTag ∧
      KeyBridge.ClaimsFor c.core.entryIdx
        (pub.1.1 ++ KeyBridge.enumTagWords ctors.ctorNames.length pub.2.1) claimsBytes := by
  obtain ⟨-, hCurLen, hNewLen, hArgsEq, -, -, -,
    ⟨ind', ctorNames', ctorAddrs', hAbiEq, pub, hValEq, hTagEq, hClaims⟩,
    ⟨key, hDecK, -, hPol, hPinnedOf⟩⟩ := verifyTransitionProof_predicate_claimsFor h
  have hKeyEq : key = c.core.key := by
    have hrt := c.core.vk_decode_roundtrip
    rw [hDecK] at hrt
    exact Option.some.inj hrt
  subst hKeyEq
  have hBindArity : c.binding.arity = arity := by
    simp [CertifiedContract.binding, CertifiedContractCore.toBinding, ContractAbiWitness.arity, hEnum]
  have hBindAbi : c.binding.abi = .enum arity ind ctors.ctorNames ctors.ctorAddrs := by
    simp [CertifiedContract.binding, CertifiedContractCore.toBinding,
      ContractAbiWitness.toContractAbi, hEnum]
  rw [hBindAbi, hBindArity] at hAbiEq
  have hCtorNamesEq : ctors.ctorNames = ctorNames' := (ContractAbi.enum.inj hAbiEq).2.2.1
  let pub' : { as : List Fp // as.length = arity } × Fin ctors.ctorNames.length :=
    (⟨pub.1.1, pub.1.2.trans hBindArity⟩, ⟨pub.2.1, hCtorNamesEq ▸ pub.2.2⟩)
  refine ⟨hPol, hPinnedOf, pub', hCurLen, hNewLen, hValEq.trans hArgsEq, hTagEq, ?_⟩
  change KeyBridge.ClaimsFor c.core.entryIdx
    (pub.1.1 ++ KeyBridge.enumTagWords ctors.ctorNames.length pub.2.1) claimsBytes
  rw [hCtorNamesEq]
  exact hClaims

/-! ## 5. Executable Pure-Lean Unit Self-Tests -/

section SelfTests

private def testEnumAbi2 : ContractAbi :=
  .enum 3 0 ["reject", "accept"] []

private def testEnumAbi1 : ContractAbi :=
  .enum 1 0 ["only"] []

#guard expectedOutputWords (.nat 2) (.nat 42) == .ok [42]
#guard (expectedOutputWords (.nat 2) (.nat CertiFri.P3.Goldilocks.order)).isOk == false
#guard (expectedOutputWords (.nat 2) .unit).isOk == false
#guard expectedOutputWords testEnumAbi2 (.enum 1) == .ok [1]
#guard (expectedOutputWords testEnumAbi2 (.enum 2)).isOk == false
#guard expectedOutputWords testEnumAbi1 (.enum 0) == .ok []
#guard (expectedOutputWords testEnumAbi1 (.enum 1)).isOk == false
#guard expectedOutputWords (.predicate 2) .unit == .ok []
#guard (expectedOutputWords (.predicate 2) (.nat 0)).isOk == false

#guard decodeSingleContractClaim (encodeContractClaims 0 [10, 20] [30]) 0 2 (.nat 2) ==
  .ok ([10, 20], .nat 30)
#guard decodeSingleContractClaim (encodeContractClaims 3 [1, 2, 7] [1]) 3 3 testEnumAbi2 ==
  .ok ([1, 2, 7], .enum 1)
#guard decodeSingleContractClaim (encodeContractClaims 5 [99] []) 5 1 testEnumAbi1 ==
  .ok ([99], .enum 0)
#guard decodeSingleContractClaim (encodeContractClaims 2 [7, 8] []) 2 2 (.predicate 2) ==
  .ok ([7, 8], .unit)

-- Negative controls: wrong entryIdx, wrong channel, trailing/missing words, multi-claim, bad tag
#guard (decodeSingleContractClaim (encodeContractClaims 1 [10, 20] [30]) 0 2 (.nat 2)).isOk == false
#guard (decodeSingleContractClaim
  (CertiFri.P3.Wire.encodeClaims #[#[CertiFri.P3.Goldilocks.ofNat 2, CertiFri.P3.Goldilocks.ofNat 0,
    CertiFri.P3.Goldilocks.ofNat 10, CertiFri.P3.Goldilocks.ofNat 20, CertiFri.P3.Goldilocks.ofNat 30]])
  0 2 (.nat 2)).isOk == false
#guard (decodeSingleContractClaim (encodeContractClaims 0 [10, 20] [30, 31]) 0 2 (.nat 2)).isOk == false
#guard (decodeSingleContractClaim (encodeContractClaims 0 [10] [30]) 0 2 (.nat 2)).isOk == false
#guard (decodeSingleContractClaim (encodeContractClaims 3 [1, 2, 7] [2]) 3 3 testEnumAbi2).isOk == false
#guard (decodeSingleContractClaim (encodeContractClaims 5 [99] [0]) 5 1 testEnumAbi1).isOk == false
#guard (decodeSingleContractClaim (CertiFri.P3.Wire.encodeClaims #[]) 0 0 (.predicate 0)).isOk == false
#guard (decodeSingleContractClaim (encodeContractClaims 0 [10, 20] [30] ++ ⟨#[0]⟩) 0 2 (.nat 2)).isOk == false

private def testDummyBinding : ContractBinding :=
  { sourceAddr := blake3Addr ByteArray.empty
    syntaxAddr := blake3Addr ByteArray.empty
    envRoot := blake3Addr ByteArray.empty
    targetName := "test"
    targetAddr := blake3Addr ByteArray.empty
    entryName := "main"
    entryIdx := 0
    arity := 2
    abi := .nat 2
    packageDigest := blake3Addr ByteArray.empty
    vkDigest := blake3Addr ByteArray.empty
    hasFixedTables := false }

-- Negative controls for `verifyCallProof` / `verifyTransitionProof`: wrong VK digest & undecodable VK
#guard (verifyCallProof testDummyBinding ⟨#[1, 2, 3]⟩
  (encodeContractClaims 0 [1, 2] [3]) ByteArray.empty).isOk == false
#guard (verifyCallProof testDummyBinding ByteArray.empty
  (encodeContractClaims 0 [1, 2] [3]) ByteArray.empty).isOk == false
#guard (verifyTransitionProof testDummyBinding .directNat [1] ByteArray.empty
  (encodeContractClaims 0 [1, 2] [3]) ByteArray.empty).isOk == false

end SelfTests

/-! ## 6. Axiom Fences -/

/-- info: 'IxCC.AiurBackend.SmartContract.Verify.goldilocks_order_eq_modulus' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms goldilocks_order_eq_modulus

/--
info: 'IxCC.AiurBackend.SmartContract.Verify.decodeSingleContractClaim_claimsFor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decodeSingleContractClaim_claimsFor

/--
info: 'IxCC.AiurBackend.SmartContract.Verify.decodeSingleContractClaim_encodeContractClaims' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decodeSingleContractClaim_encodeContractClaims

/--
info: 'IxCC.AiurBackend.SmartContract.Verify.verifyBatchBytes_policy_pinnedOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytes_policy_pinnedOf

/--
info: 'IxCC.AiurBackend.SmartContract.Verify.verifyCallProof_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verifyCallProof_sound

/--
info: 'IxCC.AiurBackend.SmartContract.Verify.verifyTransitionProof_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verifyTransitionProof_sound

/--
info: 'IxCC.AiurBackend.SmartContract.Verify.verifyTransitionProof_predicate_claimsFor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verifyTransitionProof_predicate_claimsFor

/--
info: 'IxCC.AiurBackend.SmartContract.Verify.verifyTransitionProof_directNat_claimsFor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verifyTransitionProof_directNat_claimsFor

/--
info: 'IxCC.AiurBackend.SmartContract.Verify.verifyTransitionProof_certifiedContract_directNat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verifyTransitionProof_certifiedContract_directNat

/--
info: 'IxCC.AiurBackend.SmartContract.Verify.verifyTransitionProof_certifiedContract_predicate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verifyTransitionProof_certifiedContract_predicate

end IxCC.AiurBackend.SmartContract.Verify
