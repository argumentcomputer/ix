import IxCCAiur.TypedGadgets
import IxCCAiur.Backward
import IxCCAiur.PtrEqReflect
import IxCCAiur.PeepholeContracts
import IxCC.Fir.Proof.Shape

set_option linter.unusedTactic false

/-! # Certified Backward Simulation for Typed / Unboxed `Fir → Formal Aiur` (`IxCCAiur.TypedBackward`)

Proves end-to-end backward simulation from `Aiur.Generic.SourceSemantics.EvalFn` on
programs lowered by `IxCC.AiurBackend.TypedLower.lowerProgram` back to `IxCC.Fir.run`,
covering:

1. **`eval_u32_mul` and `eval_u32_shl`** under `TypedGadgets.FieldCompatible64 F`
   (sound via the `hi ≠ 2^32 - 1` Goldilocks wraparound guard in `TypedLower.u32MulFn`).
2. **Typed Value Relation (`TVR` & `TVRDataFields`)** across all nine `TypedRep.Rep`
   representations (`.irr`, `.nat b`, `.w8`, `.w16`, `.w32`, `.w64`, `.enum ind`,
   `.data d` with inline acyclic & heap-pointer cyclic fields, and fallback `.obj`),
   together with heap-extension monotonicity (`TVR.extend`) and inversion lemmas.
3. **`TypedLoweredWorld` & `typedLoweredWorld_of_check`**: tier-aware world hypothesis
   discharged directly from `TypedWorld.checkTypedWorld`.
4. **Peephole backward simulation (`evalExprN_of_rewriteExpr_noU32`)**: strips
   `Peephole.rewriteExpr` (including dead constant-binding elimination `tryDropDeadConst`)
   on all `noU32Calls` expressions.
5. **Complete backward simulation for the certified `Nat`/enum/data/obj core fragment**
   (`natCoreProgram`): covers all 16 `Nat` primitives, `coerceE`, `OffMap` + `nz`
   countdown subtraction (`stepDownNat`, `natAdd (base - d) k`, `proj x natSucc 0`,
   `natPred`, `natSub _ 1`), join points with arbitrary capture filtering
   (`filterJpCaptures`), `tCaseE`, `tFunE`, `tEntryE`, and Goldilocks circuit
   composition (`typed_circuit_sound_goldilocks`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.TypedBackward

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program Fun FunId Var JoinId Arg Rhs Code Alt CtorInfo Env
  evalArgs lookupJ projVal boolVal evalRhs evalCall bindAll primResult natArgs)
open IxCC.Key
open IxCC.Lam (Lit Prim)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert FunShapes ValOk ValsOk EnvOk ArgOk ArgsOk ParamsOk
  PrimOk RhsOk CodeOk AltsOk OptOk Checked)
open IxCC.AiurBackend.Lower
  (Ty Expr Pat Fn natLimit natDigits moduleName qualified objName bytesName objQName bytesQName
   objTy bytesTy funName entryName jpFunName localName entryParamName ctorNameOf
   allDistinct objCtorNames mk natE erasedE bytesE strE pN pC callE vE litE letE seqE
   matchE addE subE assertion trapE wordE qualifyName qualifyTy qualifyExpr qualifyPat
   qualifyExprF qualifyPatF isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   AllLocalLt qualifyName_obj ctorEntry?_sound ctorEntry?_complete ctorNameOf_inj_of_nodup
   localName_inj entryParamName_inj qualifyName_funName qualifyName_jpFunName qualifyName_entryName
   qualifyName_u64_from_field qualifyName_u64_to_field qualifyName_u64_and qualifyName_u64_or
   qualifyName_u64_xor)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.World
open IxCC.AiurBackend.Backward
  (BytesRep VR VRs VR_N_inv VR_E_inv VR_S_inv VR_ctor_inv
   EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN
   evalFnN_plain_inv evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv
   evalExprN_let_wildcard_inv evalExprN_call_inv evalExprN_construct_inv
   evalExprN_store_inv evalExprN_load_inv evalExprN_ptrEq_inv evalExprN_binary_inv evalArgsN_append_inv
   eval_bytesE eval_projE EvalCapArgs find?_eq_of_evalCapArgs eval_capNames
   firstPerKey_nil_find?)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.PtrEqReflect
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedGadgets

/-! ## Section 1: Soundness of `Prog::u32_mul` and `Prog::u32_shl` -/

section U32MulShl

variable {F : Type} [Field F] [DecidableEq F]

private theorem evalExpr_var_eq {world : World F} {locals : Environment F Nat}
    {nm : String} {v r : SourceValue F} {h h' : Heap F}
    (hlook : locals.find? (·.1 == nm) = some (nm, v))
    (ev : EvalExpr world [] locals (.var nm) h r h') :
    r = v ∧ h' = h := by
  obtain ⟨hl, rfl⟩ := evalExpr_var_inv ev
  rw [hlook, Option.some.injEq, Prod.mk.injEq] at hl
  exact ⟨hl.2.symm, rfl⟩

private theorem eval_u32ToField_var {world : World F} (u32 : U32Contracts world)
    {locals : Environment F Nat} {nm : String} {n : Nat} {w r : SourceValue F}
    {h h' : Heap F} (hw : isU32Val n w)
    (hlook : locals.find? (·.1 == nm) = some (nm, w))
    (ev : EvalExpr world [] locals
      (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var nm]])
      h r h') :
    r = .field (n : F) ∧ h' = h := by
  obtain ⟨vc, _, evc, ccf⟩ := evalExpr_call1_inv ev
  obtain ⟨vw, _, evw, cc⟩ := evalExpr_call1_inv evc
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evw
  obtain ⟨rfl, rfl⟩ := u32.compact _ _ _ _ _ hw cc
  exact u32.compact_field _ _ _ _ ccf

private theorem body_u32MulFn :
    u32MulFn.body =
      .letValue (.bind "p")
        (.binary .mul
          (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "a"]])
          (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "b"]]))
        (.letValue (.array [.bind "h0", .bind "h1", .bind "h2", .bind "h3",
                            .bind "h4", .bind "h5", .bind "h6", .bind "h7"])
          (.hint (.array .field 8) (.var "p") "bytes_le")
          (.letValue (.bind "lo")
            (.call "UInt32::from_fields" (some []) [.array [.var "h0", .var "h1", .var "h2", .var "h3"]])
            (.letValue (.bind "hi")
              (.call "UInt32::from_fields" (some []) [.array [.var "h4", .var "h5", .var "h6", .var "h7"]])
              (.letValue (.bind "hif")
                (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "hi"]])
                (.letValue .wildcard
                  (.builtin (.assertEq (assertion "u32_mul: recomposition failed"))
                    [.binary .add
                      (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "lo"]])
                      (.binary .mul (.literal (2 ^ 32)) (.var "hif")),
                     .var "p"])
                  (.matchValue (.var "hif")
                    [(.literal (2 ^ 32 - 1),
                      .letValue .wildcard
                        (.builtin (.assertEq (assertion "u32_mul: hi = 2^32 - 1 overflow"))
                          [.literal 0, .literal 1])
                        (.var "lo")),
                     (.wildcard, .var "lo")])))))) := rfl

/-- Exact soundness of `Prog::u32_mul` under `FieldCompatible64 F`:
because `(2^32 - 1)^2 = 1 + 2^32 * (2^32 - 2) < 2^64 - 2^32 + 1 = fieldBound64` and
the `hi ≠ 2^32 - 1` guard bounds `lo + 2^32 * hi ≤ 2^64 - 2^32 - 1 < fieldBound64`,
no Goldilocks wraparound forgery is possible and the result is `(a * b) % 2^32`. -/
theorem eval_u32_mul {world : World F}
    (fc : FieldCompatible64 F) (u32 : U32Contracts world)
    (hfn : WorldHasFn world (qualified "u32_mul") ["a", "b"]
      (qualifyExprF F u32MulFn.body))
    {a b : Nat} {wa wb r : SourceValue F} {h h' : Heap F}
    (hwa : isU32Val a wa) (hwb : isU32Val b wb)
    (ev : EvalFn world (qualified "u32_mul") [wa, wb] h r h') :
    h' = h ∧ isU32Val ((a * b) % U32.base) r := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn
    (by rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_u32MulFn) ev
  rw [body_u32MulFn] at body
  simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
    qualifyName_u32_compact_field, qualifyName_u32_compact, qualifyName_u32_from_fields,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
    Nat.cast_zero, Nat.cast_one] at body
  -- 1. `p = a * b`
  obtain ⟨vp, _, evp, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨va, vb, _, eva, evb, hmul⟩ := evalExpr_binary_inv evp
  obtain ⟨rfl, rfl⟩ := eval_u32ToField_var u32 hwa (by simp) eva
  obtain ⟨rfl, rfl⟩ := eval_u32ToField_var u32 hwb (by simp) evb
  simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
  -- 2. `[h0..h7] = hint bytes_le p`
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, _, evh, k2⟩ := evalExpr_let_array8_inv k1
  obtain ⟨_, evp'⟩ := evalExpr_hint_inv evh
  obtain ⟨_, rfl⟩ := evalExpr_var_inv evp'
  -- 3. `lo = UInt32::from_fields [h0..h3]`
  obtain ⟨vlo, _, evlo, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨va1, _, eva1, cff1⟩ := evalExpr_call1_inv evlo
  obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv eva1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl, rfl, rfl, hloVal, rfl⟩ :=
    u32.from_fields _ _ _ _ _ _ _ cff1
  -- 4. `hi = UInt32::from_fields [h4..h7]`
  obtain ⟨vhi, _, evhi, k4⟩ := evalExpr_let_bind_inv k3
  obtain ⟨va2, _, eva2, cff2⟩ := evalExpr_call1_inv evhi
  obtain ⟨u4, u5, u6, u7, _, _, _, e4, e5, e6, e7, rfl⟩ := evalExpr_array4_inv eva2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e7
  obtain ⟨b4, b5, b6, b7, hb4, hb5, hb6, hb7, rfl, rfl, rfl, rfl, hhiVal, rfl⟩ :=
    u32.from_fields _ _ _ _ _ _ _ cff2
  -- 5. `hif = u32ToField hi`
  obtain ⟨vhif, _, evhif, k5⟩ := evalExpr_let_bind_inv k4
  obtain ⟨rfl, rfl⟩ := eval_u32ToField_var u32 hhiVal (by simp) evhif
  -- 6. `assertEq(lo + 2^32 * hif, p)`
  obtain ⟨_, _, hass, k6⟩ := evalExpr_let_wildcard_inv k5
  obtain ⟨vl, vr, _, evl, evr, hrecEq, _⟩ := evalExpr_assertEq_inv hass
  obtain ⟨vla, vlb, _, evla, evlb, hadd⟩ := evalExpr_binary_inv evl
  obtain ⟨rfl, rfl⟩ := eval_u32ToField_var u32 hloVal (by simp) evla
  obtain ⟨vm1, vm2, _, evm1, evm2, hmul2⟩ := evalExpr_binary_inv evlb
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evm1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evm2
  simp only [evalBinOp, Except.ok.injEq] at hmul2; subst hmul2
  simp only [evalBinOp, Except.ok.injEq] at hadd; subst hadd
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr
  -- 7. `match hif { 2^32 - 1 => assertEq(0, 1); lo, _ => lo }`
  obtain ⟨vhif', _, evhif', hbr⟩ := evalExpr_match_lit_wild_inv k6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evhif'
  rcases hbr with ⟨_, hbad⟩ | ⟨hhiNeF, hgood⟩
  · exfalso
    obtain ⟨_, _, h01, _⟩ := evalExpr_let_wildcard_inv hbad
    obtain ⟨v0, v1, _, ev0, ev1, heq01, _⟩ := evalExpr_assertEq_inv h01
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1
    exact zero_ne_one (Value.field.inj heq01)
  · obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) hgood
    set lo := U32.pack b0 b1 b2 b3
    set hi := U32.pack b4 b5 b6 b7
    have hloLt : lo < U32.base := U32.pack_lt hb0 hb1 hb2 hb3
    have hhiLt : hi < U32.base := U32.pack_lt hb4 hb5 hb6 hb7
    have hhiNe : hi ≠ 2 ^ 32 - 1 := by
      intro heq
      apply hhiNeF
      rw [heq]
    have hhiLe : hi ≤ 2 ^ 32 - 2 := by unfold U32.base at hhiLt; omega
    have haLt : a < U32.base := isU32Val_lt hwa
    have hbLt : b < U32.base := isU32Val_lt hwb
    have hprodLt : a * b < fieldBound64 := by
      have haLe : a ≤ 2 ^ 32 - 1 := by unfold U32.base at haLt; omega
      have hbLe : b ≤ 2 ^ 32 - 1 := by unfold U32.base at hbLt; omega
      have hmulLe : a * b ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul haLe hbLe
      have hbound : (2 ^ 32 - 1) * (2 ^ 32 - 1) < fieldBound64 := by decide
      exact lt_of_le_of_lt hmulLe hbound
    have hrecLt : lo + 2 ^ 32 * hi < fieldBound64 := by
      unfold U32.base fieldBound64 at *; omega
    have hlift : lo + 2 ^ 32 * hi = a * b := by
      apply fc.natCast_inj hrecLt hprodLt
      simpa [Nat.cast_add, Nat.cast_mul] using Value.field.inj hrecEq
    have hmod : lo = (a * b) % U32.base := by
      have hbase : (2 ^ 32 : Nat) = U32.base := rfl
      rw [← hlift, hbase, Nat.mul_comm U32.base, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hloLt]
    rw [← hmod]
    exact ⟨rfl, hloVal⟩

private theorem body_u32ShlFn :
    u32ShlFn.body =
      .letValue (.bind "s")
        (.call "UInt8::to_field" (some [])
          [.index (.call "UInt32::to_bytes" (some []) [.var "b"]) 0])
        (.letValue (.tuple [.wildcard, .bind "k"])
          (.call "divmod_56" (some []) [.var "s", .literal 32])
          (.letValue (.bind "p")
            (.call "pow_56" (some []) [.literal 2, .var "k"])
            (.call "u32_mul" (some [])
              [.var "a", .call "UInt32::from_field" (some []) [.var "p"]]))) := rfl

/-- Contract-parameterized soundness of `Prog::u32_shl`:
left shift `(a <<< (b % 32)) % 2^32`. -/
theorem eval_u32_shl_of_contracts {world : World F}
    (fc : FieldCompatible64 F) (u32 : U32Contracts world)
    (hfn : WorldHasFn world (qualified "u32_shl") ["a", "b"]
      (qualifyExprF F u32ShlFn.body))
    (hdivmodSpec : ∀ a b h r h', a < natLimit → b < natLimit →
      EvalFn world (qualified "divmod_56") [.field (a : F), .field (b : F)] h r h' →
      h' = h ∧ 0 < b ∧ r = .tuple [.field ((a / b : Nat) : F), .field ((a % b : Nat) : F)])
    (hpowSpec : ∀ a b h r h', a < natLimit → b < natLimit →
      EvalFn world (qualified "pow_56") [.field (a : F), .field (b : F)] h r h' →
      h' = h ∧ a ^ b < natLimit ∧ r = .field ((a ^ b : Nat) : F))
    (hmulSpec : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
      EvalFn world (qualified "u32_mul") [wa, wb] h r h' →
      h' = h ∧ isU32Val ((a * b) % U32.base) r)
    {a b : Nat} {wa wb r : SourceValue F} {h h' : Heap F}
    (hwa : isU32Val a wa) (hwb : isU32Val b wb)
    (ev : EvalFn world (qualified "u32_shl") [wa, wb] h r h') :
    h' = h ∧ isU32Val ((Nat.shiftLeft a (b % 32)) % U32.base) r := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn
    (by rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_u32ShlFn) ev
  rw [body_u32ShlFn] at body
  simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyName_u8_to_field,
    qualifyName_u32_to_bytes, qualifyName_divmod_56, qualifyName_pow_56,
    qualifyName_u32_mul, qualifyName_u32_from_field,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hwb
  obtain ⟨vs, _, evs, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨vi, _, evi, cu8⟩ := evalExpr_call1_inv evs
  obtain ⟨vt, evt, hproj⟩ := evalExpr_index_inv evi
  obtain ⟨vb', _, evb', ctb⟩ := evalExpr_call1_inv evt
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb'
  obtain ⟨rfl, rfl⟩ := u32.to_bytes _ _ _ _ _ ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ ctb
  simp only [projectValue, List.getElem?_cons_zero, pure, Except.pure, Except.ok.injEq] at hproj
  subst hproj
  obtain ⟨rfl, rfl⟩ := u32.u8_to_field _ _ _ _ cu8
  obtain ⟨_, vk, _, evdm, k2⟩ := evalExpr_let_wild_tuple2_inv k1
  obtain ⟨vs', v32, _, _, evs', ev32, cdm⟩ := evalExpr_call2_inv evdm
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evs'
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev32
  obtain ⟨rfl, _, hdmEq⟩ :=
    hdivmodSpec b0 32 _ _ _ (by unfold natLimit; omega) (by unfold natLimit; omega) cdm
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdmEq
  obtain ⟨_, rfl⟩ := hdmEq
  have hkMod : b0 % 32 = U32.pack b0 b1 b2 b3 % 32 := by
    unfold U32.pack; omega
  obtain ⟨vp, _, evp, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨v2, vk', _, _, ev2, evk', cpow⟩ := evalExpr_call2_inv evp
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evk'
  obtain ⟨rfl, _, rfl⟩ :=
    hpowSpec 2 (b0 % 32) _ _ _ (by unfold natLimit; omega) (by unfold natLimit; omega) cpow
  obtain ⟨va', vpw, _, _, eva', evpw, cmul⟩ := evalExpr_call2_inv k3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva'
  obtain ⟨vp', _, evp', cff⟩ := evalExpr_call1_inv evpw
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evp'
  obtain ⟨n, hn, hpeq, hnVal, rfl⟩ := u32.from_field _ _ _ _ cff
  have hpowLt32 : 2 ^ (b0 % 32) < U32.base := by
    have hle : b0 % 32 ≤ 31 := by omega
    have h1 : 2 ^ (b0 % 32) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) hle
    have h2 : 2 ^ 31 < U32.base := by decide
    exact lt_of_le_of_lt h1 h2
  have hpn : 2 ^ (b0 % 32) = n :=
    fc.natCast_inj (lt_trans hpowLt32 (by decide)) (lt_trans hn (by decide))
      (by simpa [Nat.cast_pow] using Value.field.inj hpeq)
  subst hpn
  obtain ⟨rfl, hres⟩ := hmulSpec a (2 ^ (b0 % 32)) va' vpw _ _ _ hwa hnVal cmul
  have hshlEq : Nat.shiftLeft a (U32.pack b0 b1 b2 b3 % 32) =
      a * 2 ^ (U32.pack b0 b1 b2 b3 % 32) := Nat.shiftLeft_eq a _
  rw [hshlEq, ← hkMod]
  exact ⟨rfl, hres⟩

/-- Operational soundness of `Prog::u32_shl` directly from `WorldHasFn` bindings. -/
theorem eval_u32_shl {world : World F} {usePair : Bool}
    (fc : FieldCompatible64 F) (hbc : ByteCheckSpec world usePair) (u32 : U32Contracts world)
    (hsplit : WorldHasFn world (qualified "split_32_24") ["x"]
      (qualifyExprF F (split32_24Fn usePair).body))
    (hu24 : WorldHasFn world (qualified "check_u24") ["x"]
      (qualifyExprF F (checkU24Fn usePair).body))
    (hu56 : WorldHasFn world (qualified "check_u56") ["x"]
      (qualifyExprF F (checkU56Fn usePair).body))
    (hsub : WorldHasFn world (qualified "sub_borrow_56") ["x", "y"]
      (qualifyExprF F (subBorrow56Fn usePair).body))
    (hmul : WorldHasFn world (qualified "mul_56") ["x", "y"]
      (qualifyExprF F mul56Fn.body))
    (hdivmod : WorldHasFn world (qualified "divmod_56") ["x", "y"]
      (qualifyExprF F divmod56Fn.body))
    (hloop : WorldHasFn world (qualified "pow_56_loop") ["base", "exp", "acc"]
      (qualifyExprF F pow56LoopFn.body))
    (hpow : WorldHasFn world (qualified "pow_56") ["base", "exp"]
      (qualifyExprF F pow56Fn.body))
    (hu32Mul : WorldHasFn world (qualified "u32_mul") ["a", "b"]
      (qualifyExprF F u32MulFn.body))
    (hfn : WorldHasFn world (qualified "u32_shl") ["a", "b"]
      (qualifyExprF F u32ShlFn.body))
    {a b : Nat} {wa wb r : SourceValue F} {h h' : Heap F}
    (hwa : isU32Val a wa) (hwb : isU32Val b wb)
    (ev : EvalFn world (qualified "u32_shl") [wa, wb] h r h') :
    h' = h ∧ isU32Val ((Nat.shiftLeft a (b % 32)) % U32.base) r :=
  eval_u32_shl_of_contracts fc u32 hfn
    (fun _ _ _ _ _ hx hy e => eval_divmod_56 fc hbc hsplit hu24 hu56 hsub hmul hdivmod hx hy e)
    (fun _ _ _ _ _ hx hy e =>
      eval_pow_56 fc hbc hsplit hu24 hu56 hsub hmul hdivmod hloop hpow hx hy e)
    (fun _ _ _ _ _ _ _ ha hb e => eval_u32_mul fc u32 hu32Mul ha hb e)
    hwa hwb ev

end U32MulShl

/-! ## Section 2: Typed Value Relation (`TVR` & `TVRDataFields`) -/

section TypedValueRel

variable {F : Type} [Field F]

mutual

/-- Typed value relation connecting a Fir runtime value `v` to its unboxed Aiur
representation `w` on heap `h` at representation `r : Rep`. -/
inductive TVR (P : Program) (cert : ShapeCert) (feat : Features) (h : Heap F) :
    Rep → Fir.Val → SourceValue F → Prop where
  | irr :
      TVR P cert feat h .irr .erased (.tuple [])
  | nat {b n : Nat} (hsmall : n < min b natLimit) :
      TVR P cert feat h (.nat b) (.lit (.nat n)) (.field (n : F))
  | w8 {n : Nat} (hsmall : n < 256) :
      TVR P cert feat h .w8 (.lit (.nat n)) (.field (n : F))
  | w16 {n : Nat} (hsmall : n < 65536) :
      TVR P cert feat h .w16 (.lit (.nat n)) (.field (n : F))
  | w32 {n : Nat} {w : SourceValue F} (hw : isU32Val n w) :
      TVR P cert feat h .w32 (.lit (.nat n)) w
  | w64 {n : Nat} {w : SourceValue F} (hw : isU64Val n w) :
      TVR P cert feat h .w64 (.lit (.nat n)) w
  | enumVal {ind : Src.CId} {ks : List CtorKey} {c : CtorInfo} {idx : Nat} {entry : Lam.CtorInfo}
      (henum : cert.enum? ind = some ks)
      (hmem : c.key ∈ ks)
      (atIdx : P.ctors[idx]? = some entry)
      (keyEq : entry.key = c.key)
      (harity : entry.arity = 0) :
      TVR P cert feat h (.enum ind) (.ctor c [])
        (.construct (enumQName ind) (ctorNameOf idx c.key) [])
  | dataVal {d : Nat} {D : DataDecl CtorKey} {c : CtorInfo}
      {fl : List Shape} {idx : Nat} {entry : Lam.CtorInfo}
      {fs : List Fir.Val} {ws : List (SourceValue F)}
      (hnoPtr : dataIsPtr P cert feat d = false)
      (hdata : cert.data? d = some D)
      (hctor : (c.key, fl) ∈ D.ctors)
      (atIdx : P.ctors[idx]? = some entry)
      (keyEq : entry.key = c.key)
      (arityEq : fs.length = entry.arity)
      (flLen : fl.length = entry.arity)
      (fields : TVRDataFields P cert feat h d fl fs ws) :
      TVR P cert feat h (.data d) (.ctor c fs)
        (.construct (dataQName d) (ctorNameOf idx c.key) ws)
  | dataPtrVal {d : Nat} {D : DataDecl CtorKey} {c : CtorInfo}
      {fl : List Shape} {idx : Nat} {entry : Lam.CtorInfo}
      {fs : List Fir.Val} {ws : List (SourceValue F)} {addr : Nat}
      (hptr : dataIsPtr P cert feat d = true)
      (atAddr : h[addr]? = some (.construct (dataQName d) (ctorNameOf idx c.key) ws))
      (hdata : cert.data? d = some D)
      (hctor : (c.key, fl) ∈ D.ctors)
      (atIdx : P.ctors[idx]? = some entry)
      (keyEq : entry.key = c.key)
      (arityEq : fs.length = entry.arity)
      (flLen : fl.length = entry.arity)
      (fields : TVRDataFields P cert feat h d fl fs ws) :
      TVR P cert feat h (.data d) (.ctor c fs)
        (.ptr (.enum (dataQName d)) addr)
  | obj {v : Fir.Val} {w : SourceValue F}
      (hvr : VR P objQName bytesQName h v w) :
      TVR P cert feat h .obj v w

/-- Field-list relation for dedicated inductive enum `D<owner>`: each field lives
inline unboxed or behind a heap pointer according to `dataFieldNeedsPtr`. -/
inductive TVRDataFields (P : Program) (cert : ShapeCert) (feat : Features) (h : Heap F) :
    Nat → List Shape → List Fir.Val → List (SourceValue F) → Prop where
  | nil {owner : Nat} :
      TVRDataFields P cert feat h owner [] [] []
  | consInline {owner : Nat} {sh : Shape} {fl : List Shape} {v : Fir.Val} {vs : List Fir.Val}
      {w : SourceValue F} {ws : List (SourceValue F)}
      (hnoPtr : dataFieldNeedsPtr P cert feat owner (repOf P cert feat sh) = false)
      (head : TVR P cert feat h (repOf P cert feat sh) v w)
      (tail : TVRDataFields P cert feat h owner fl vs ws) :
      TVRDataFields P cert feat h owner (sh :: fl) (v :: vs) (w :: ws)
  | consPtr {owner : Nat} {sh : Shape} {fl : List Shape} {v : Fir.Val} {vs : List Fir.Val}
      {addr : Nat} {w : SourceValue F} {ws : List (SourceValue F)}
      (hptr : dataFieldNeedsPtr P cert feat owner (repOf P cert feat sh) = true)
      (atAddr : h[addr]? = some w)
      (head : TVR P cert feat h (repOf P cert feat sh) v w)
      (tail : TVRDataFields P cert feat h owner fl vs ws) :
      TVRDataFields P cert feat h owner (sh :: fl) (v :: vs) (.ptr w.type addr :: ws)

end

mutual

theorem TVR.extend {P : Program} {cert : ShapeCert} {feat : Features}
    {h h' : Heap F} (ext : Heap.Extends h h') :
    ∀ {r : Rep} {v : Fir.Val} {w : SourceValue F},
      TVR P cert feat h r v w → TVR P cert feat h' r v w
  | _, _, _, .irr => .irr
  | _, _, _, .nat hs => .nat hs
  | _, _, _, .w8 hs => .w8 hs
  | _, _, _, .w16 hs => .w16 hs
  | _, _, _, .w32 hw => .w32 hw
  | _, _, _, .w64 hw => .w64 hw
  | _, _, _, .enumVal he hm hi hk ha => .enumVal he hm hi hk ha
  | _, _, _, .dataVal hnp hd hc hi hk ha hfl hfs =>
    .dataVal hnp hd hc hi hk ha hfl (TVRDataFields.extend ext hfs)
  | _, _, _, .dataPtrVal hp hat hd hc hi hk ha hfl hfs =>
    .dataPtrVal hp (ext.getElem?_eq hat) hd hc hi hk ha hfl (TVRDataFields.extend ext hfs)
  | _, _, _, .obj hvr => .obj (hvr.extend ext)

theorem TVRDataFields.extend {P : Program} {cert : ShapeCert} {feat : Features}
    {h h' : Heap F} (ext : Heap.Extends h h') :
    ∀ {owner : Nat} {fl : List Shape} {vs : List Fir.Val} {ws : List (SourceValue F)},
      TVRDataFields P cert feat h owner fl vs ws →
      TVRDataFields P cert feat h' owner fl vs ws
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .consInline hnp hd tl =>
    .consInline hnp (TVR.extend ext hd) (TVRDataFields.extend ext tl)
  | _, _, _, _, .consPtr hp ha hd tl =>
    .consPtr hp (ext.getElem?_eq ha) (TVR.extend ext hd) (TVRDataFields.extend ext tl)

end

theorem TVRDataFields.length_eq {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} {owner : Nat} :
    ∀ {fl : List Shape} {vs : List Fir.Val} {ws : List (SourceValue F)},
      TVRDataFields P cert feat h owner fl vs ws →
      vs.length = fl.length ∧ ws.length = fl.length
  | _, _, _, .nil => ⟨rfl, rfl⟩
  | _, _, _, .consInline _ _ tl =>
    let ⟨h1, h2⟩ := tl.length_eq
    ⟨congrArg Nat.succ h1, congrArg Nat.succ h2⟩
  | _, _, _, .consPtr _ _ _ tl =>
    let ⟨h1, h2⟩ := tl.length_eq
    ⟨congrArg Nat.succ h1, congrArg Nat.succ h2⟩

theorem TVRDataFields.getElem?_some {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} {owner : Nat} :
    ∀ {i : Nat} {fl : List Shape} {vs : List Fir.Val} {ws : List (SourceValue F)} {sh : Shape},
      TVRDataFields P cert feat h owner fl vs ws →
      fl[i]? = some sh →
      ∃ v wRaw,
        vs[i]? = some v ∧
        ws[i]? = some wRaw ∧
        ((dataFieldNeedsPtr P cert feat owner (repOf P cert feat sh) = false ∧
            TVR P cert feat h (repOf P cert feat sh) v wRaw) ∨
         (dataFieldNeedsPtr P cert feat owner (repOf P cert feat sh) = true ∧
            ∃ addr w, wRaw = .ptr w.type addr ∧ h[addr]? = some w ∧
              TVR P cert feat h (repOf P cert feat sh) v w))
  | 0, _ :: _, _ :: _, _ :: _, _, .consInline hnp hd _, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    exact ⟨_, _, rfl, rfl, Or.inl ⟨hnp, hd⟩⟩
  | 0, _ :: _, _ :: _, _ :: _, _, .consPtr hp ha hd _, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    exact ⟨_, _, rfl, rfl, Or.inr ⟨hp, _, _, rfl, ha, hd⟩⟩
  | _ + 1, _ :: _, _ :: _, _ :: _, _, .consInline _ _ tl, hget =>
    tl.getElem?_some hget
  | _ + 1, _ :: _, _ :: _, _ :: _, _, .consPtr _ _ _ tl, hget =>
    tl.getElem?_some hget
  | _, [], [], [], _, .nil, hget => by simp at hget

/-! ### Inversion Lemmas for `TVR` -/

theorem TVR_irr_inv {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {v : Fir.Val} {w : SourceValue F} (hr : TVR P cert feat h .irr v w) :
    v = .erased ∧ w = .tuple [] := by
  cases hr; exact ⟨rfl, rfl⟩

theorem TVR_nat_inv {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {b : Nat} {v : Fir.Val} {w : SourceValue F} (hr : TVR P cert feat h (.nat b) v w) :
    ∃ n : Nat, n < min b natLimit ∧ n < natLimit ∧ v = .lit (.nat n) ∧ w = .field (n : F) := by
  cases hr with
  | nat hsmall =>
    exact ⟨_, hsmall, lt_of_lt_of_le hsmall (Nat.min_le_right _ _), rfl, rfl⟩

theorem TVR_w8_inv {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {v : Fir.Val} {w : SourceValue F} (hr : TVR P cert feat h .w8 v w) :
    ∃ n : Nat, n < 256 ∧ v = .lit (.nat n) ∧ w = .field (n : F) := by
  cases hr with
  | w8 hsmall => exact ⟨_, hsmall, rfl, rfl⟩

theorem TVR_w16_inv {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {v : Fir.Val} {w : SourceValue F} (hr : TVR P cert feat h .w16 v w) :
    ∃ n : Nat, n < 65536 ∧ v = .lit (.nat n) ∧ w = .field (n : F) := by
  cases hr with
  | w16 hsmall => exact ⟨_, hsmall, rfl, rfl⟩

theorem TVR_w32_inv {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {v : Fir.Val} {w : SourceValue F} (hr : TVR P cert feat h .w32 v w) :
    ∃ n : Nat, isU32Val n w ∧ v = .lit (.nat n) := by
  cases hr with
  | w32 hw => exact ⟨_, hw, rfl⟩

theorem TVR_w64_inv {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {v : Fir.Val} {w : SourceValue F} (hr : TVR P cert feat h .w64 v w) :
    ∃ n : Nat, isU64Val n w ∧ v = .lit (.nat n) := by
  cases hr with
  | w64 hw => exact ⟨_, hw, rfl⟩

theorem TVR_enum_inv {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {ind : Src.CId} {v : Fir.Val} {w : SourceValue F}
    (hr : TVR P cert feat h (.enum ind) v w) :
    ∃ ks c idx entry,
      cert.enum? ind = some ks ∧ c.key ∈ ks ∧ P.ctors[idx]? = some entry ∧
      entry.key = c.key ∧ entry.arity = 0 ∧
      v = .ctor c [] ∧ w = .construct (enumQName ind) (ctorNameOf idx c.key) [] := by
  cases hr with
  | enumVal he hm hi hk ha => exact ⟨_, _, _, _, he, hm, hi, hk, ha, rfl, rfl⟩

/-- Unboxed `D<d>` constructor node relation (before optional `&D<d>` pointer indirection):
holds for both unboxed `dataVal` values and dereferenced `dataPtrVal` heap nodes. -/
def TVRDataNode (P : Program) (cert : ShapeCert) (feat : Features) (h : Heap F)
    (d : Nat) (v : Fir.Val) (node : SourceValue F) : Prop :=
  ∃ D c fl idx entry fs ws,
    cert.data? d = some D ∧ (c.key, fl) ∈ D.ctors ∧ P.ctors[idx]? = some entry ∧
    entry.key = c.key ∧ fs.length = entry.arity ∧ fl.length = entry.arity ∧
    TVRDataFields P cert feat h d fl fs ws ∧
    v = .ctor c fs ∧ node = .construct (dataQName d) (ctorNameOf idx c.key) ws

theorem TVRDataNode.extend {P : Program} {cert : ShapeCert} {feat : Features}
    {h h' : Heap F} (ext : Heap.Extends h h') {d : Nat} {v : Fir.Val} {node : SourceValue F}
    (hn : TVRDataNode P cert feat h d v node) :
    TVRDataNode P cert feat h' d v node := by
  obtain ⟨D, c, fl, idx, entry, fs, ws, hd, hc, hi, hk, ha, hfl, hfs, hv, hnd⟩ := hn
  exact ⟨D, c, fl, idx, entry, fs, ws, hd, hc, hi, hk, ha, hfl, hfs.extend ext, hv, hnd⟩

/-- Scrutinee value relation for `tCaseE`: for `.data d`, holds on the unboxed `D<d>` node
(`TVRDataNode`, since `tCodeE` dereferences `&D<d>` before calling `tCaseE`); for all other
representations, coincides with `TVR`. -/
def TVRScrut (P : Program) (cert : ShapeCert) (feat : Features) (h : Heap F) :
    Rep → Fir.Val → SourceValue F → Prop
  | .data d, v, w => TVRDataNode P cert feat h d v w
  | r, v, w => TVR P cert feat h r v w

theorem TVR_data_unbox {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {d : Nat} {v : Fir.Val} {w : SourceValue F}
    (hr : TVR P cert feat h (.data d) v w) :
    (dataIsPtr P cert feat d = false ∧ TVRDataNode P cert feat h d v w) ∨
    (dataIsPtr P cert feat d = true ∧
      ∃ addr node, w = .ptr (.enum (dataQName d)) addr ∧ h[addr]? = some node ∧
        TVRDataNode P cert feat h d v node) := by
  cases hr with
  | dataVal hnp hd hc hi hk ha hfl hfs =>
    exact Or.inl ⟨hnp, _, _, _, _, _, _, _, hd, hc, hi, hk, ha, hfl, hfs, rfl, rfl⟩
  | dataPtrVal hp hat hd hc hi hk ha hfl hfs =>
    exact Or.inr ⟨hp, _, _, rfl, hat, _, _, _, _, _, _, _, hd, hc, hi, hk, ha, hfl, hfs, rfl, rfl⟩

theorem TVR_data_noPtr_inv {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {d : Nat} {v : Fir.Val} {w : SourceValue F}
    (hnp : dataIsPtr P cert feat d = false)
    (hr : TVR P cert feat h (.data d) v w) :
    TVRDataNode P cert feat h d v w := by
  rcases TVR_data_unbox hr with ⟨_, hnd⟩ | ⟨hp, _⟩
  · exact hnd
  · rw [hnp] at hp; cases hp

theorem TVR_data_ptr_inv {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {d : Nat} {v : Fir.Val} {w : SourceValue F}
    (hp : dataIsPtr P cert feat d = true)
    (hr : TVR P cert feat h (.data d) v w) :
    ∃ addr node, w = .ptr (.enum (dataQName d)) addr ∧ h[addr]? = some node ∧
      TVRDataNode P cert feat h d v node := by
  rcases TVR_data_unbox hr with ⟨hnp, _⟩ | ⟨_, hrest⟩
  · rw [hp] at hnp; cases hnp
  · exact hrest

theorem TVR_obj_inv {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {v : Fir.Val} {w : SourceValue F} (hr : TVR P cert feat h .obj v w) :
    VR P objQName bytesQName h v w := by
  cases hr with
  | obj hvr => exact hvr

theorem TVR.fieldNat_inv {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {r : Rep} {v : Fir.Val} {w : SourceValue F}
    (hfn : r.isFieldNat = true) (hr : TVR P cert feat h r v w) :
    ∃ n : Nat, n < r.fieldBound ∧ n < natLimit ∧ v = .lit (.nat n) ∧ w = .field (n : F) := by
  cases r with
  | nat b =>
    obtain ⟨n, hsm, hlt, rfl, rfl⟩ := TVR_nat_inv hr
    exact ⟨n, hsm, hlt, rfl, rfl⟩
  | w8 =>
    obtain ⟨n, hsm, rfl, rfl⟩ := TVR_w8_inv hr
    exact ⟨n, hsm, lt_trans hsm (by decide), rfl, rfl⟩
  | w16 =>
    obtain ⟨n, hsm, rfl, rfl⟩ := TVR_w16_inv hr
    exact ⟨n, hsm, lt_trans hsm (by decide), rfl, rfl⟩
  | irr | w32 | w64 | «enum» _ | data _ | obj => simp [Rep.isFieldNat] at hfn

theorem TVR.of_fieldNat {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {r : Rep} {n : Nat} (hfn : r.isFieldNat = true) (hlt : n < r.fieldBound) :
    TVR P cert feat h r (.lit (.nat n)) (.field (n : F)) := by
  cases r with
  | nat b => exact .nat hlt
  | w8 => exact .w8 hlt
  | w16 => exact .w16 hlt
  | irr | w32 | w64 | «enum» _ | data _ | obj => simp [Rep.isFieldNat] at hfn

/-! ### `HeapValueEq` Injectivity on `BytesRep`, `VR`, and `TVR` -/

omit [Field F] in
private theorem byteArray_toList_loop (bs : ByteArray) :
    ∀ (k i : Nat) (r : List UInt8), bs.size - i = k →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i
  | 0, i, r, h => by
    unfold ByteArray.toList.loop
    rw [ite_eq_right (show ¬ i < bs.size by omega)]
    rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; change bs.size ≤ i; omega),
      List.append_nil]
  | k + 1, i, r, h => by
    have hi : i < bs.size := by omega
    unfold ByteArray.toList.loop
    rw [ite_eq_left hi, byteArray_toList_loop bs k (i + 1) _ (by omega),
      List.drop_eq_getElem_cons (i := i) (by rw [Array.length_toList]; exact hi)]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    congr 2
    simp [ByteArray.get!, getElem!_pos bs.data i hi]

omit [Field F] in
private theorem byteArray_toList_eq_data (bs : ByteArray) : bs.toList = bs.data.toList := by
  unfold ByteArray.toList
  rw [byteArray_toList_loop bs _ 0 [] rfl]
  simp

omit [Field F] in
private theorem str_toUTF8_toList_inj {s₁ s₂ : String} (h : s₁.toUTF8.toList = s₂.toUTF8.toList) :
    s₁ = s₂ := by
  rw [byteArray_toList_eq_data, byteArray_toList_eq_data] at h
  have hd : s₁.toUTF8.data = s₂.toUTF8.data := Array.toList_inj.mp h
  have hba : s₁.toByteArray = s₂.toByteArray := by
    cases h1 : s₁.toByteArray
    cases h2 : s₂.toByteArray
    have : s₁.toUTF8 = s₁.toByteArray := rfl
    have : s₂.toUTF8 = s₂.toByteArray := rfl
    simp_all
  exact String.toByteArray_inj.mp hba

omit [Field F] in
theorem heapValueEq_field_inv {h : Heap F} {a b : F}
    (heq : HeapValueEq h (.field a) (.field b)) : a = b := by
  cases heq; rfl

omit [Field F] in
theorem heapValueEq_tuple_inv {h : Heap F} {xs ys : List (SourceValue F)}
    (heq : HeapValueEq h (.tuple xs) (.tuple ys)) :
    List.Forall₂ (HeapValueEq h) xs ys := by
  cases heq with
  | refl => exact List.forall₂_same.mpr (fun v _ => .refl v)
  | tuple items => exact items

omit [Field F] in
theorem heapValueEq_construct_inv {h : Heap F} {n₁ n₂ c₁ c₂ : String}
    {xs ys : List (SourceValue F)}
    (heq : HeapValueEq h (.construct n₁ c₁ xs) (.construct n₂ c₂ ys)) :
    n₁ = n₂ ∧ c₁ = c₂ ∧ List.Forall₂ (HeapValueEq h) xs ys := by
  cases heq with
  | refl => exact ⟨rfl, rfl, List.forall₂_same.mpr (fun v _ => .refl v)⟩
  | construct items => exact ⟨rfl, rfl, items⟩

omit [Field F] in
theorem heapValueEq_ptr_inv {h : Heap F} {ty₁ ty₂ : Aiur.Ty} {a₁ a₂ : Nat}
    {s₁ s₂ : SourceValue F}
    (heq : HeapValueEq h (.ptr ty₁ a₁) (.ptr ty₂ a₂))
    (h1 : h[a₁]? = some s₁) (h2 : h[a₂]? = some s₂) :
    ty₁ = ty₂ ∧ HeapValueEq h s₁ s₂ := by
  cases heq with
  | refl =>
    rw [h1, Option.some.injEq] at h2; subst h2
    exact ⟨rfl, .refl s₁⟩
  | ptr hp1 hp2 _ _ contents =>
    rw [h1, Option.some.injEq] at hp1; subst hp1
    rw [h2, Option.some.injEq] at hp2; subst hp2
    exact ⟨rfl, contents⟩

theorem isU32Val_heapValueEq_unique (fc : FieldCompatible F) {h : Heap F}
    {n₁ n₂ : Nat} {w₁ w₂ : SourceValue F}
    (h1 : isU32Val n₁ w₁) (h2 : isU32Val n₂ w₂) (heq : HeapValueEq h w₁ w₂) : n₁ = n₂ := by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩ := h1
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := h2
  have hfor := heapValueEq_tuple_inv heq
  cases hfor with | cons e0 hfor =>
  cases hfor with | cons e1 hfor =>
  cases hfor with | cons e2 hfor =>
  cases hfor with | cons e3 hfor =>
  cases hfor
  have inj : ∀ {x y : Nat}, x < 256 → y < 256 → HeapValueEq h (.field (x : F)) (.field (y : F)) → x = y := by
    intro x y hx hy he
    exact fc (lt_trans hx (by decide)) (lt_trans hy (by decide)) (heapValueEq_field_inv he)
  rw [inj ha0 hb0 e0, inj ha1 hb1 e1, inj ha2 hb2 e2, inj ha3 hb3 e3]

theorem isU64Val_heapValueEq_unique (fc : FieldCompatible F) {h : Heap F}
    {n₁ n₂ : Nat} {w₁ w₂ : SourceValue F}
    (h1 : isU64Val n₁ w₁) (h2 : isU64Val n₂ w₂) (heq : HeapValueEq h w₁ w₂) : n₁ = n₂ := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩ := h1
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := h2
  have hfor := heapValueEq_tuple_inv heq
  cases hfor with | cons e0 hfor =>
  cases hfor with | cons e1 hfor =>
  cases hfor with | cons e2 hfor =>
  cases hfor with | cons e3 hfor =>
  cases hfor with | cons e4 hfor =>
  cases hfor with | cons e5 hfor =>
  cases hfor with | cons e6 hfor =>
  cases hfor with | cons e7 hfor =>
  cases hfor
  have inj : ∀ {x y : Nat}, x < 256 → y < 256 → HeapValueEq h (.field (x : F)) (.field (y : F)) → x = y := by
    intro x y hx hy he
    exact fc (lt_trans hx (by decide)) (lt_trans hy (by decide)) (heapValueEq_field_inv he)
  rw [inj ha0 hb0 e0, inj ha1 hb1 e1, inj ha2 hb2 e2, inj ha3 hb3 e3,
      inj ha4 hb4 e4, inj ha5 hb5 e5, inj ha6 hb6 e6, inj ha7 hb7 e7]

private theorem BytesRep_heapValueEq_inj (fc : FieldCompatible F) {be : String} {h : Heap F} :
    ∀ {bs₁ bs₂ : List UInt8} {w₁ w₂ : SourceValue F},
      BytesRep be h bs₁ w₁ → BytesRep be h bs₂ w₂ → HeapValueEq h w₁ w₂ → bs₁ = bs₂
  | _, _, _, _, .nil, .nil, _ => rfl
  | _, _, _, _, .nil, .cons _ _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq; exact absurd hc (by decide)
  | _, _, _, _, .cons _ _, .nil, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq; exact absurd hc (by decide)
  | _, _, _, _, .cons (b := b1) at1 tl1, .cons (b := b2) at2 tl2, heq => by
    obtain ⟨_, _, hfor⟩ := heapValueEq_construct_inv heq
    cases hfor with | cons hb hfor =>
    cases hfor with | cons hp hfor =>
    cases hfor
    have hbn : b1.toNat = b2.toNat :=
      fc (lt_trans b1.toBitVec.isLt (by decide)) (lt_trans b2.toBitVec.isLt (by decide))
        (heapValueEq_field_inv hb)
    have hbeq : b1 = b2 := UInt8.toNat_inj.mp hbn
    have htl : _ = _ := BytesRep_heapValueEq_inj fc tl1 tl2 (heapValueEq_ptr_inv hp at1 at2).2
    rw [hbeq, htl]

mutual

theorem VR_heapValueEq_inj (fc : FieldCompatible F) {P : Program} {e be : String} {h : Heap F}
    (hnd : (objCtorNames P).Nodup) :
    ∀ {v₁ v₂ : Fir.Val} {w₁ w₂ : SourceValue F},
      VR P e be h v₁ w₁ → VR P e be h v₂ w₂ → HeapValueEq h w₁ w₂ → FirValKeyEq v₁ v₂
  | _, _, _, _, .nat hsm1, .nat hsm2, heq => by
    obtain ⟨_, _, hfor⟩ := heapValueEq_construct_inv heq
    cases hfor with | cons hf hnil =>
    cases hnil
    have hEq := fc (lt_trans hsm1 (by decide)) (lt_trans hsm2 (by decide)) (heapValueEq_field_inv hf)
    rw [hEq]; exact .lit (.nat _)
  | _, _, _, _, .erased, .erased, _ => .erased
  | _, _, _, _, .str hb1, .str hb2, heq => by
    obtain ⟨_, _, hfor⟩ := heapValueEq_construct_inv heq
    cases hfor with | cons hbw hnil =>
    cases hnil
    have hEq := str_toUTF8_toList_inj (BytesRep_heapValueEq_inj fc hb1 hb2 hbw)
    rw [hEq]; exact .lit (.str _)
  | _, _, _, _, .ctor at1 key1 _ fs1, .ctor at2 key2 _ fs2, heq => by
    obtain ⟨_, hc, hfor⟩ := heapValueEq_construct_inv heq
    rw [← key1, ← key2] at hc
    obtain ⟨rfl, rfl⟩ := ctorNameOf_inj_of_nodup hnd at1 at2 hc
    exact .ctor (key1.symm.trans key2) (VRs_heapValueEq_inj fc hnd fs1 fs2 hfor)
  | _, _, _, _, .nat _, .erased, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq; exact absurd hc (by decide)
  | _, _, _, _, .nat _, .str _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq; exact absurd hc (by decide)
  | _, _, _, _, .nat _, .ctor (c := c) (idx := idx) _ _ _ _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq
    exact False.elim (Lower.ctorNameOf_ne_N idx c.key hc.symm)
  | _, _, _, _, .erased, .nat _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq; exact absurd hc (by decide)
  | _, _, _, _, .erased, .str _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq; exact absurd hc (by decide)
  | _, _, _, _, .erased, .ctor (c := c) (idx := idx) _ _ _ _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq
    exact False.elim (Lower.ctorNameOf_ne_E idx c.key hc.symm)
  | _, _, _, _, .str _, .nat _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq; exact absurd hc (by decide)
  | _, _, _, _, .str _, .erased, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq; exact absurd hc (by decide)
  | _, _, _, _, .str _, .ctor (c := c) (idx := idx) _ _ _ _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq
    exact False.elim (Lower.ctorNameOf_ne_S idx c.key hc.symm)
  | _, _, _, _, .ctor (c := c) (idx := idx) _ _ _ _, .nat _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq
    exact False.elim (Lower.ctorNameOf_ne_N idx c.key hc)
  | _, _, _, _, .ctor (c := c) (idx := idx) _ _ _ _, .erased, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq
    exact False.elim (Lower.ctorNameOf_ne_E idx c.key hc)
  | _, _, _, _, .ctor (c := c) (idx := idx) _ _ _ _, .str _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq
    exact False.elim (Lower.ctorNameOf_ne_S idx c.key hc)

theorem VRs_heapValueEq_inj (fc : FieldCompatible F) {P : Program} {e be : String} {h : Heap F}
    (hnd : (objCtorNames P).Nodup) :
    ∀ {vs₁ vs₂ : List Fir.Val} {ps₁ ps₂ : List (SourceValue F)},
      VRs P e be h vs₁ ps₁ → VRs P e be h vs₂ ps₂ →
      List.Forall₂ (HeapValueEq h) ps₁ ps₂ → List.Forall₂ FirValKeyEq vs₁ vs₂
  | _, _, _, _, .nil, .nil, _ => .nil
  | _, _, _, _, .cons at1 hd1 tl1, .cons at2 hd2 tl2, hfor => by
    cases hfor with
    | cons hp hrest =>
      exact .cons (VR_heapValueEq_inj fc hnd hd1 hd2 (heapValueEq_ptr_inv hp at1 at2).2)
        (VRs_heapValueEq_inj fc hnd tl1 tl2 hrest)

end

mutual

/-- **Heap-Equality Injectivity on `TVR`**: if two `Fir.Val` values `v₁, v₂` are both
related by `TVR` at the same representation `r` to Aiur values `w₁, w₂` satisfying
`HeapValueEq h w₁ w₂`, then `v₁` and `v₂` are structurally key-equivalent (`FirValKeyEq`). -/
theorem TVR_heapValueEq_inj (fc : FieldCompatible F)
    {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    (hnd : (objCtorNames P).Nodup) (hwf : cert.WF) :
    ∀ {r : Rep} {v₁ v₂ : Fir.Val} {w₁ w₂ : SourceValue F},
      TVR P cert feat h r v₁ w₁ → TVR P cert feat h r v₂ w₂ →
      HeapValueEq h w₁ w₂ → FirValKeyEq v₁ v₂
  | _, _, _, _, _, .irr, .irr, _ => .erased
  | _, _, _, _, _, .nat hsm1, .nat hsm2, heq => by
    have hlt1 : _ < natLimit := lt_of_lt_of_le hsm1 (Nat.min_le_right _ _)
    have hlt2 : _ < natLimit := lt_of_lt_of_le hsm2 (Nat.min_le_right _ _)
    have hEq := fc (lt_trans hlt1 (by decide)) (lt_trans hlt2 (by decide)) (heapValueEq_field_inv heq)
    rw [hEq]; exact .lit (.nat _)
  | _, _, _, _, _, .w8 hsm1, .w8 hsm2, heq => by
    have hEq := fc (lt_trans hsm1 (by decide)) (lt_trans hsm2 (by decide)) (heapValueEq_field_inv heq)
    rw [hEq]; exact .lit (.nat _)
  | _, _, _, _, _, .w16 hsm1, .w16 hsm2, heq => by
    have hEq := fc (lt_trans hsm1 (by decide)) (lt_trans hsm2 (by decide)) (heapValueEq_field_inv heq)
    rw [hEq]; exact .lit (.nat _)
  | _, _, _, _, _, .w32 hw1, .w32 hw2, heq => by
    rw [isU32Val_heapValueEq_unique fc hw1 hw2 heq]; exact .lit (.nat _)
  | _, _, _, _, _, .w64 hw1, .w64 hw2, heq => by
    rw [isU64Val_heapValueEq_unique fc hw1 hw2 heq]; exact .lit (.nat _)
  | _, _, _, _, _, .enumVal _ _ at1 key1 _, .enumVal _ _ at2 key2 _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq
    rw [← key1, ← key2] at hc
    obtain ⟨rfl, rfl⟩ := ctorNameOf_inj_of_nodup hnd at1 at2 hc
    exact .ctor (key1.symm.trans key2) .nil
  | _, _, _, _, _, .dataVal _ hd1 hc1 at1 key1 _ _ fs1, .dataVal _ hd2 hc2 at2 key2 _ _ fs2, heq => by
    obtain ⟨_, hcn, hfor⟩ := heapValueEq_construct_inv heq
    rw [← key1, ← key2] at hcn
    obtain ⟨rfl, rfl⟩ := ctorNameOf_inj_of_nodup hnd at1 at2 hcn
    have hck : _ = _ := key1.symm.trans key2
    rw [hd1, Option.some.injEq] at hd2; subst hd2
    have hflEq : _ = _ := hwf _ _ hd1 _ _ _ hc1 (hck.symm ▸ hc2)
    subst hflEq
    exact .ctor hck (TVRDataFields_heapValueEq_inj fc hnd hwf fs1 fs2 hfor)
  | _, _, _, _, _, .dataVal hnp _ _ _ _ _ _ _, .dataPtrVal hp _ _ _ _ _ _ _ _, _ => by
    rw [hnp] at hp; cases hp
  | _, _, _, _, _, .dataPtrVal hp _ _ _ _ _ _ _ _, .dataVal hnp _ _ _ _ _ _ _, _ => by
    rw [hnp] at hp; cases hp
  | _, _, _, _, _, .dataPtrVal _ atA1 hd1 hc1 at1 key1 _ _ fs1,
      .dataPtrVal _ atA2 hd2 hc2 at2 key2 _ _ fs2, heq => by
    have hndEq := (heapValueEq_ptr_inv heq atA1 atA2).2
    obtain ⟨_, hcn, hfor⟩ := heapValueEq_construct_inv hndEq
    rw [← key1, ← key2] at hcn
    obtain ⟨rfl, rfl⟩ := ctorNameOf_inj_of_nodup hnd at1 at2 hcn
    have hck : _ = _ := key1.symm.trans key2
    rw [hd1, Option.some.injEq] at hd2; subst hd2
    have hflEq : _ = _ := hwf _ _ hd1 _ _ _ hc1 (hck.symm ▸ hc2)
    subst hflEq
    exact .ctor hck (TVRDataFields_heapValueEq_inj fc hnd hwf fs1 fs2 hfor)
  | _, _, _, _, _, .obj hvr1, .obj hvr2, heq =>
    VR_heapValueEq_inj fc hnd hvr1 hvr2 heq

theorem TVRDataFields_heapValueEq_inj (fc : FieldCompatible F)
    {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    (hnd : (objCtorNames P).Nodup) (hwf : cert.WF) :
    ∀ {owner : Nat} {fl : List Shape} {fs₁ fs₂ : List Fir.Val} {ws₁ ws₂ : List (SourceValue F)},
      TVRDataFields P cert feat h owner fl fs₁ ws₁ →
      TVRDataFields P cert feat h owner fl fs₂ ws₂ →
      List.Forall₂ (HeapValueEq h) ws₁ ws₂ →
      List.Forall₂ FirValKeyEq fs₁ fs₂
  | _, _, _, _, _, _, .nil, .nil, _ => .nil
  | _, _, _, _, _, _, .consInline _ hd1 tl1, .consInline _ hd2 tl2, hfor => by
    cases hfor with
    | cons he hrest =>
      exact .cons (TVR_heapValueEq_inj fc hnd hwf hd1 hd2 he)
        (TVRDataFields_heapValueEq_inj fc hnd hwf tl1 tl2 hrest)
  | _, _, _, _, _, _, .consInline hnp _ _, .consPtr hp _ _ _, _ => by
    rw [hnp] at hp; cases hp
  | _, _, _, _, _, _, .consPtr hp _ _ _, .consInline hnp _ _, _ => by
    rw [hnp] at hp; cases hp
  | _, _, _, _, _, _, .consPtr _ at1 hd1 tl1, .consPtr _ at2 hd2 tl2, hfor => by
    cases hfor with
    | cons hp hrest =>
      exact .cons (TVR_heapValueEq_inj fc hnd hwf hd1 hd2 (heapValueEq_ptr_inv hp at1 at2).2)
        (TVRDataFields_heapValueEq_inj fc hnd hwf tl1 tl2 hrest)

end

end TypedValueRel

/-! ## Section 3: Qualification, `tTrapE` Elimination, Demand Monotonicity, and `TypedLoweredWorld` -/

section WorldAndDemand

variable {F : Type} [Field F] [DecidableEq F]

private theorem digitChar_ne_colon {a : Nat} (ha : a < 10) : Nat.digitChar a ≠ ':' := by
  have : ∀ x : Fin 10, Nat.digitChar x.1 ≠ ':' := by decide
  exact this ⟨a, ha⟩

private theorem natDigits_no_colon : ∀ n c, c ∈ natDigits n → c ≠ ':' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hc
    unfold natDigits at hc
    split at hc
    · simp only [List.mem_singleton] at hc
      subst hc
      exact digitChar_ne_colon ‹_›
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hl | rfl
      · exact ih (n / 10) (by omega) c hl
      · exact digitChar_ne_colon (Nat.mod_lt n (by omega))

@[simp] theorem qualifyName_enumName (ind : Src.CId) :
    qualifyName (enumName ind) = enumQName ind := by
  unfold qualifyName enumQName
  have h : Lower.hasDoubleColon (enumName ind).toList = false := by
    apply Lower.hasDoubleColon_false_of_no_colon
    intro c hc
    simp only [enumName, String.toList_ofList, List.mem_cons] at hc
    rcases hc with rfl | hd
    · decide
    · exact natDigits_no_colon ind c hd
  simp [h]

@[simp] theorem qualifyName_slowFunName (fid : FunId) :
    qualifyName (slowFunName fid) = qualified (slowFunName fid) := by
  unfold qualifyName
  have h : Lower.hasDoubleColon (slowFunName fid).toList = false := by
    apply Lower.hasDoubleColon_false_of_no_colon
    intro c hc
    simp only [slowFunName, String.toList_ofList, List.cons_append, List.mem_cons,
      List.mem_append] at hc
    rcases hc with rfl | (hd | hsuf)
    · decide
    · exact natDigits_no_colon fid c hd
    · simp only [List.not_mem_nil, or_false] at hsuf
      rcases hsuf with rfl | rfl | rfl | rfl | rfl <;> decide
  simp [h]

@[simp] theorem qualifyName_dataName (d : Nat) :
    qualifyName (dataName d) = dataQName d := by
  unfold qualifyName dataQName
  have h : Lower.hasDoubleColon (dataName d).toList = false := by
    apply Lower.hasDoubleColon_false_of_no_colon
    intro c hc
    simp only [dataName, String.toList_ofList, List.mem_cons] at hc
    rcases hc with rfl | hd
    · decide
    · exact natDigits_no_colon d c hd
  simp [h]

/-- Any `seqE (assertEq(0, 1)) dv` expression (as emitted by `TypedLower.tTrapE`)
admits no `EvalExprN` derivation. -/
theorem evalExprN_assert01_elim {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {msg : String} {dv : Lower.Expr}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (qualifyExprF F (seqE (.builtin (.assertEq (assertion msg)) [litE 0, litE 1]) dv)) h r h') :
    False := by
  simp only [seqE, litE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at ev
  obtain ⟨_, _, hass, _⟩ := evalExprN_let_wildcard_inv ev
  obtain ⟨vl, vr, _, ev0, ev1, heq, _⟩ := evalExpr_assertEq_inv hass.toEvalExpr
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1
  exact (zero_ne_one (α := F)) (by simpa using Value.field.inj heq)

/-- Partial order on `TypedLower.Demand`: every demand bit set in `d1` is also set in `d2`. -/
structure DemandLe (d1 d2 : Demand) : Prop where
  needObj : d1.needObj = true → d2.needObj = true
  needBytes : d1.needBytes = true → d2.needBytes = true
  needCheckU56 : d1.needCheckU56 = true → d2.needCheckU56 = true
  needCheckU16 : d1.needCheckU16 = true → d2.needCheckU16 = true
  needCheckU24 : d1.needCheckU24 = true → d2.needCheckU24 = true
  needSubBorrow56 : d1.needSubBorrow56 = true → d2.needSubBorrow56 = true
  needMul56 : d1.needMul56 = true → d2.needMul56 = true
  needDivMod56 : d1.needDivMod56 = true → d2.needDivMod56 = true
  needPow56 : d1.needPow56 = true → d2.needPow56 = true
  needGcd56 : d1.needGcd56 = true → d2.needGcd56 = true
  needShl56 : d1.needShl56 = true → d2.needShl56 = true
  needShr56 : d1.needShr56 = true → d2.needShr56 = true
  needU32Mul : d1.needU32Mul = true → d2.needU32Mul = true
  needU32Comp : d1.needU32Comp = true → d2.needU32Comp = true
  needU32Div : d1.needU32Div = true → d2.needU32Div = true
  needU32Mod : d1.needU32Mod = true → d2.needU32Mod = true
  needU32Shl : d1.needU32Shl = true → d2.needU32Shl = true
  needU32Shr : d1.needU32Shr = true → d2.needU32Shr = true
  needU32OfField : d1.needU32OfField = true → d2.needU32OfField = true
  needU64Bitwise : d1.needU64Bitwise = true → d2.needU64Bitwise = true
  needU64Shl : d1.needU64Shl = true → d2.needU64Shl = true
  needU64Shr : d1.needU64Shr = true → d2.needU64Shr = true
  needU64DivMod : d1.needU64DivMod = true → d2.needU64DivMod = true
  needDataCoerce : d1.needDataCoerce = true → d2.needDataCoerce = true

theorem DemandLe.refl (d : Demand) : DemandLe d d :=
  ⟨id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩

theorem DemandLe.trans {d1 d2 d3 : Demand} (h12 : DemandLe d1 d2) (h23 : DemandLe d2 d3) :
    DemandLe d1 d3 :=
  ⟨fun h => h23.needObj (h12.needObj h),
   fun h => h23.needBytes (h12.needBytes h),
   fun h => h23.needCheckU56 (h12.needCheckU56 h),
   fun h => h23.needCheckU16 (h12.needCheckU16 h),
   fun h => h23.needCheckU24 (h12.needCheckU24 h),
   fun h => h23.needSubBorrow56 (h12.needSubBorrow56 h),
   fun h => h23.needMul56 (h12.needMul56 h),
   fun h => h23.needDivMod56 (h12.needDivMod56 h),
   fun h => h23.needPow56 (h12.needPow56 h),
   fun h => h23.needGcd56 (h12.needGcd56 h),
   fun h => h23.needShl56 (h12.needShl56 h),
   fun h => h23.needShr56 (h12.needShr56 h),
   fun h => h23.needU32Mul (h12.needU32Mul h),
   fun h => h23.needU32Comp (h12.needU32Comp h),
   fun h => h23.needU32Div (h12.needU32Div h),
   fun h => h23.needU32Mod (h12.needU32Mod h),
   fun h => h23.needU32Shl (h12.needU32Shl h),
   fun h => h23.needU32Shr (h12.needU32Shr h),
   fun h => h23.needU32OfField (h12.needU32OfField h),
   fun h => h23.needU64Bitwise (h12.needU64Bitwise h),
   fun h => h23.needU64Shl (h12.needU64Shl h),
   fun h => h23.needU64Shr (h12.needU64Shr h),
   fun h => h23.needU64DivMod (h12.needU64DivMod h),
   fun h => h23.needDataCoerce (h12.needDataCoerce h)⟩

/-- World hypothesis for a typed lowered program `lp`:
* `TypedLower.lowerProgram P cert sched profileRows = .ok lp` for some PGO `profileRows`
  (untrusted advice: the profile only prunes `ptrEq` fast-path wrappers);
* whenever `lp.tier ≠ .none`, `world` satisfies `ByteCheckSpec world (lp.tier == .u32 || lp.tier == .u64)`;
* whenever `lp.tier = .u64`, `world` satisfies `U64Contracts world`;
* every function in `lp.program.functions` is bound in `world` under `Prog::<name>` with its qualified body. -/
structure TypedLoweredWorld (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (world : World F) : Prop where
  lowered : ∃ profileRows : Std.HashMap String Nat,
    TypedLower.lowerProgram P cert sched profileRows = .ok lp
  byteCheck : lp.tier ≠ .none → ByteCheckSpec world (lp.tier == .u32 || lp.tier == .u64)
  u64 : lp.tier = .u64 → U64Contracts world
  u32Lib : lp.tier = .u64 → TypedWorld.U32LibraryContracts world
  hasFn : ∀ g ∈ lp.program.functions,
    WorldHasFn world (Lower.qualified g.name) (g.params.map Prod.fst) (qualifyExprF F g.body)

/-- Discharge `TypedLoweredWorld` directly from the executable `TypedWorld.checkTypedWorld`
check (plus `checkU8FromFields` only in the `.u32` tier). -/
theorem typedLoweredWorld_of_check (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {profileRows : Std.HashMap String Nat}
    (hlow : TypedLower.lowerProgram P cert sched profileRows = .ok lp)
    (s : Generic.Source F)
    (hchk : checkTypedWorld s lp = true)
    (hu8f : lp.tier = .u32 → checkU8FromFields s = true) :
    TypedLoweredWorld P cert sched lp s.world := by
  unfold checkTypedWorld at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨htables, hfuncs⟩ := hchk
  have hall : ∀ g ∈ lp.program.functions, checkFunction s g = true := List.all_eq_true.mp hfuncs
  refine ⟨⟨_, hlow⟩, ?_, ?_, ?_, ?_⟩
  · intro hne
    cases ht : lp.tier with
    | none => exact False.elim (hne ht)
    | byte256 =>
      rw [ht] at htables
      exact byteCheckSpec_false_of_check htables
    | u32 =>
      rw [ht] at htables
      simp only [Bool.and_eq_true] at htables
      exact byteCheckSpec_true_of_check htables.1 (hu8f ht)
    | u64 =>
      rw [ht] at htables
      simp only [Bool.and_eq_true] at htables
      exact byteCheckSpec_true_of_u64LibraryWorld
        (u64LibraryWorld_of_check s (u8TablesMatch_of_check htables.1.1) htables.2)
  · intro hu64
    rw [hu64] at htables
    simp only [Bool.and_eq_true] at htables
    exact U64Contracts.ofLibraryWorld
      (u64LibraryWorld_of_check s (u8TablesMatch_of_check htables.1.1) htables.2)
      fc.toFieldCompatible
  · intro hu64
    rw [hu64] at htables
    simp only [Bool.and_eq_true] at htables
    exact TypedWorld.u32Contracts_of_check fc.toU32Compatible htables.1.1 htables.1.2
  · intro g hg
    obtain ⟨f, hfind, htp, hparams, hbody⟩ := checkFunction_sound (hall g hg)
    have hnoDollar : (Lower.qualified g.name).toList.head? ≠ some '$' := by
      simp [Lower.qualified, moduleName]
    have hwf := worldHasFn_of_findFunction? s hnoDollar hfind htp
    rwa [hparams, hbody] at hwf

/-- Discharge `TypedLoweredWorld` purely from `TypedWorld.checkTypedWorld` across
ALL tiers (`.none`, `.byte256`, `.u32`, `.u64`), with no extra `.u32` hypothesis. -/
theorem typedLoweredWorld_of_check_all (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {profileRows : Std.HashMap String Nat}
    (hlow : TypedLower.lowerProgram P cert sched profileRows = .ok lp)
    (s : Generic.Source F)
    (hchk : checkTypedWorld s lp = true) :
    TypedLoweredWorld P cert sched lp s.world := by
  unfold checkTypedWorld at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨htables, hfuncs⟩ := hchk
  have hall : ∀ g ∈ lp.program.functions, checkFunction s g = true := List.all_eq_true.mp hfuncs
  refine ⟨⟨_, hlow⟩, ?_, ?_, ?_, ?_⟩
  · intro hne
    cases ht : lp.tier with
    | none => exact False.elim (hne ht)
    | byte256 =>
      rw [ht] at htables
      exact byteCheckSpec_false_of_check htables
    | u32 =>
      rw [ht] at htables
      simp only [Bool.and_eq_true] at htables
      exact (TypedWorld.u32Contracts_of_check fc.toU32Compatible htables.1 htables.2).u8_from_fields
    | u64 =>
      rw [ht] at htables
      simp only [Bool.and_eq_true] at htables
      exact byteCheckSpec_true_of_u64LibraryWorld
        (u64LibraryWorld_of_check s (u8TablesMatch_of_check htables.1.1) htables.2)
  · intro hu64
    rw [hu64] at htables
    simp only [Bool.and_eq_true] at htables
    exact U64Contracts.ofLibraryWorld
      (u64LibraryWorld_of_check s (u8TablesMatch_of_check htables.1.1) htables.2)
      fc.toFieldCompatible
  · intro hu64
    rw [hu64] at htables
    simp only [Bool.and_eq_true] at htables
    exact TypedWorld.u32Contracts_of_check fc.toU32Compatible htables.1.1 htables.1.2
  · intro g hg
    obtain ⟨f, hfind, htp, hparams, hbody⟩ := checkFunction_sound (hall g hg)
    have hnoDollar : (Lower.qualified g.name).toList.head? ≠ some '$' := by
      simp [Lower.qualified, moduleName]
    have hwf := worldHasFn_of_findFunction? s hnoDollar hfind htp
    rwa [hparams, hbody] at hwf

/-- Discharge `TypedLoweredWorld` solely from `checkTypedWorld` when `lp.tier ≠ .u32`
(holds automatically for all `.none`, `.byte256`, and `.u64` programs). -/
theorem typedLoweredWorld_of_check_noU32 (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {profileRows : Std.HashMap String Nat}
    (hlow : TypedLower.lowerProgram P cert sched profileRows = .ok lp)
    (hne32 : lp.tier ≠ .u32)
    (s : Generic.Source F)
    (hchk : checkTypedWorld s lp = true) :
    TypedLoweredWorld P cert sched lp s.world :=
  typedLoweredWorld_of_check fc hlow s hchk (fun h => False.elim (hne32 h))

/-! ### Unpacking `TypedLower.lowerProgram` and Helper Membership -/

/-- Exact structural unpacking of `TypedLower.lowerProgram P cert sched profileRows = .ok lp`
(for any PGO `profileRows`; the wrapper plan is the one pruned by that profile). -/
theorem typedLowerProgram_inv {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {profileRows : Std.HashMap String Nat}
    {lp : LoweredProgram} (h : TypedLower.lowerProgram P cert sched profileRows = .ok lp) :
    let feat := scanFeatures P
    let ptrEqPlan := discoverPtrEqPlan P cert feat sched profileRows
    let cx : TCx := { P, cert, feat, sched }
    (P.ctors.map (·.key)).Nodup ∧
    (objCtorNames P).Nodup ∧
    ∃ (stDatas stFuns stFinal : TState) (fnGroups : List (List Fn)) (entries : List (Fn × Rep)),
      stDatas.lifted = [] ∧
      P.funList.mapM (m := TLowerM)
        (fun (f, fd) => tFunE cx f fd (ptrEqPlan.wraps.find? (·.fid == f))) stDatas = .ok (fnGroups, stFuns) ∧
      ((List.range P.exports.length).zip P.exports).mapM (m := TLowerM) (fun (i, f) => tEntryE cx i f) stFuns =
        .ok (entries, stFinal) ∧
      lp.demand = stFinal.demand ∧
      lp.cert = cert ∧
      lp.exportReps = entries.map Prod.snd ∧
      (let d := stFinal.demand
       let usesRangeCheck :=
         d.needCheckU56 || d.needCheckU16 || d.needCheckU24 || d.needSubBorrow56 ||
         d.needMul56 || d.needDivMod56
       lp.tier =
         (if !sched.demandLink then .u64
          else if d.needU64Bitwise then .u64
          else tableTier feat sched usesRangeCheck)) ∧
      lp.program.functions =
        entries.map Prod.fst ++
        fnGroups.flatten.map IxCC.AiurBackend.Peephole.rewriteFn ++
        (demandedHelpers stFinal.demand (lp.tier == .u32 || lp.tier == .u64) ++
          demandedDataCoerceFns cx stFinal.demand) := by
  have hStep :
      ∀ (fMark : Rep → TLowerM Unit),
        (∀ r s, ∃ s', fMark r s = .ok ((), s') ∧ s'.lifted = s.lifted) →
        (do
          unless allDistinct (P.ctors.map (·.key)) do
            throw "duplicate constructor key in constructor table"
          unless allDistinct (objCtorNames P) do
            throw "duplicate constructor name in constructor table"
          let feat := scanFeatures P
          let ptrEqPlan := discoverPtrEqPlan P cert feat sched profileRows
          let cx : TCx := { P, cert, feat, sched }
          let ((fns, entriesWithReps), st) ← (do
            for entry in cx.cert.datas.zipIdx do
              let D : IxCC.Shape.DataDecl CtorKey := entry.1
              let d : Nat := entry.2
              if validData cx.P cx.cert d then
                for (_, fl) in D.ctors do
                  for sh in fl do
                    fMark (cx.rep sh)
            let fnGroups ← P.funList.mapM fun (f, fd) =>
              tFunE cx f fd (ptrEqPlan.wraps.find? (·.fid == f))
            let entries ← ((List.range P.exports.length).zip P.exports).mapM fun (i, f) => tEntryE cx i f
            pure (fnGroups.flatten, entries) : TLowerM _).run {}
          let d := st.demand
          let usesRangeCheck :=
            d.needCheckU56 || d.needCheckU16 || d.needCheckU24 || d.needSubBorrow56 ||
            d.needMul56 || d.needDivMod56
          let tier :=
            if !sched.demandLink then .u64
            else if d.needU64Bitwise then .u64
            else tableTier feat sched usesRangeCheck
          let usePair := tier == .u32 || tier == .u64
          let helpers := demandedHelpers d usePair ++ demandedDataCoerceFns cx d
          let enums :=
            enumDecls cx ++
            dataDecls cx ++
            (if d.needBytes || d.needObj then [Lower.bytesEnumDecl] else []) ++
            (if d.needObj then [Lower.objEnumDecl P] else [])
          let fns := fns.map IxCC.AiurBackend.Peephole.rewriteFn
          return {
            program := { functions := entriesWithReps.map Prod.fst ++ fns ++ helpers, enums }
            tier
            exportReps := entriesWithReps.map Prod.snd
            demand := d
            cert
          } : Except String LoweredProgram) = .ok lp →
        let feat := scanFeatures P
        let ptrEqPlan := discoverPtrEqPlan P cert feat sched profileRows
        let cx : TCx := { P, cert, feat, sched }
        (P.ctors.map (·.key)).Nodup ∧
        (objCtorNames P).Nodup ∧
        ∃ (stDatas stFuns stFinal : TState) (fnGroups : List (List Fn)) (entries : List (Fn × Rep)),
          stDatas.lifted = [] ∧
          P.funList.mapM (m := TLowerM)
            (fun (f, fd) => tFunE cx f fd (ptrEqPlan.wraps.find? (·.fid == f))) stDatas = .ok (fnGroups, stFuns) ∧
          ((List.range P.exports.length).zip P.exports).mapM (m := TLowerM) (fun (i, f) => tEntryE cx i f) stFuns =
            .ok (entries, stFinal) ∧
          lp.demand = stFinal.demand ∧
          lp.cert = cert ∧
          lp.exportReps = entries.map Prod.snd ∧
          (let d := stFinal.demand
           let usesRangeCheck :=
             d.needCheckU56 || d.needCheckU16 || d.needCheckU24 || d.needSubBorrow56 ||
             d.needMul56 || d.needDivMod56
           lp.tier =
             (if !sched.demandLink then .u64
              else if d.needU64Bitwise then .u64
              else tableTier feat sched usesRangeCheck)) ∧
          lp.program.functions =
            entries.map Prod.fst ++
            fnGroups.flatten.map IxCC.AiurBackend.Peephole.rewriteFn ++
            (demandedHelpers stFinal.demand (lp.tier == .u32 || lp.tier == .u64) ++
              demandedDataCoerceFns cx stFinal.demand) := by
    intro fMark hMark hrun
    by_cases hk : allDistinct (P.ctors.map (·.key)) = true
    · simp only [hk, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hrun
      by_cases hn : allDistinct (objCtorNames P) = true
      · simp only [hn, ↓reduceIte] at hrun
        set feat := scanFeatures P
        set cx : TCx := { P, cert, feat, sched }
        set ptrEqPlan := discoverPtrEqPlan P cert feat sched profileRows
        have hDatas : ∃ stDatas : TState,
            (forIn (cert.datas.zipIdx) PUnit.unit fun entry _ =>
              if validData P cert entry.2 = true then
                StateT.bind
                  (forIn entry.1.ctors PUnit.unit fun x _ =>
                    StateT.bind
                      (forIn x.2 PUnit.unit fun sh _ =>
                        StateT.bind (fMark (cx.rep sh)) fun _ =>
                          StateT.pure (ForInStep.yield PUnit.unit))
                      fun _ => StateT.pure (ForInStep.yield PUnit.unit))
                  fun _ => StateT.pure (ForInStep.yield PUnit.unit)
              else StateT.pure (ForInStep.yield PUnit.unit) : TLowerM PUnit) {} =
              .ok (PUnit.unit, stDatas) ∧
            stDatas.lifted = [] := by
          have hForS : ∀ {α : Type} (xs : List α) (body : α → TLowerM (ForInStep PUnit)),
              (∀ a s, ∃ s', body a s = .ok (ForInStep.yield PUnit.unit, s') ∧ s'.lifted = s.lifted) →
              ∀ s, ∃ s', (forIn xs PUnit.unit (fun a _ => body a) : TLowerM PUnit) s =
                .ok (PUnit.unit, s') ∧ s'.lifted = s.lifted := by
            intro α xs body hbody
            induction xs with
            | nil => intro s; exact ⟨s, rfl, rfl⟩
            | cons a tl ih =>
              intro s
              obtain ⟨s1, h1, hlf1⟩ := hbody a s
              obtain ⟨s2, h2, hlf2⟩ := ih s1
              refine ⟨s2, ?_, hlf2.trans hlf1⟩
              simp only [forIn, List.forIn'_cons, bind, StateT.bind, Except.bind, h1]
              exact h2
          apply hForS (cert.datas.zipIdx)
          intro entry s
          by_cases hv : validData P cert entry.2 = true
          · simp only [hv, ↓reduceIte]
            have h1 := hForS entry.1.ctors
              (fun x => StateT.bind
                (forIn x.2 PUnit.unit fun sh _ =>
                  StateT.bind (fMark (cx.rep sh)) fun _ =>
                    StateT.pure (ForInStep.yield PUnit.unit))
                fun _ => StateT.pure (ForInStep.yield PUnit.unit))
              (fun x s0 => by
                have h2 := hForS x.2
                  (fun sh => StateT.bind (fMark (cx.rep sh)) fun _ =>
                    StateT.pure (ForInStep.yield PUnit.unit))
                  (fun sh s1 => by
                    obtain ⟨s2, hm, hlf⟩ := hMark (cx.rep sh) s1
                    exact ⟨s2, by simp [StateT.bind, StateT.pure, hm], hlf⟩) s0
                obtain ⟨s2, h2eq, hlf⟩ := h2
                exact ⟨s2, by simp [StateT.bind, StateT.pure, h2eq], hlf⟩) s
            obtain ⟨s2, h2eq, hlf⟩ := h1
            exact ⟨s2, by simp [StateT.bind, StateT.pure, h2eq], hlf⟩
          · simp only [hv]
            exact ⟨s, rfl, rfl⟩
        obtain ⟨stDatas, hDatasEq, hDatasLifted⟩ := hDatas
        simp only [StateT.run, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure] at hrun
        rw [hDatasEq] at hrun
        simp only at hrun
        cases hfg : P.funList.mapM (m := TLowerM)
            (fun (f, fd) => tFunE cx f fd (ptrEqPlan.wraps.find? (·.fid == f))) stDatas with
        | error err => simp [hfg] at hrun
        | ok res1 =>
          rcases res1 with ⟨fnGroups, stFuns⟩
          simp only [hfg] at hrun
          cases hen : ((List.range P.exports.length).zip P.exports).mapM (m := TLowerM) (fun (i, f) => tEntryE cx i f) stFuns with
          | error err => simp [hen] at hrun
          | ok res2 =>
            rcases res2 with ⟨entries, stFinal⟩
            simp only [hen, Except.ok.injEq] at hrun
            subst hrun
            exact ⟨(Lower.allDistinct_iff_nodup _).mp hk, (Lower.allDistinct_iff_nodup _).mp hn,
              stDatas, stFuns, stFinal, fnGroups, entries, hDatasLifted, hfg, hen,
              rfl, rfl, rfl, rfl, rfl⟩
      · have hnf : allDistinct (objCtorNames P) = false := Bool.eq_false_iff.mpr hn
        simp [hnf, throw, throwThe, MonadExceptOf.throw] at hrun
    · have hkf : allDistinct (P.ctors.map (·.key)) = false := Bool.eq_false_iff.mpr hk
      simp [hkf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hrun
  exact hStep _ (fun r s => by cases r <;> exact ⟨_, rfl, rfl⟩) h

/-- Whenever any 56-bit/16-bit/24-bit range-check or subtraction/mul/divmod bit is
set in `lp.demand`, `lp.tier ≠ .none`. -/
theorem tier_ne_none_of_usesRangeCheck {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram}
    (h : ∃ profileRows : Std.HashMap String Nat,
      TypedLower.lowerProgram P cert sched profileRows = .ok lp)
    (hrc : (lp.demand.needCheckU56 || lp.demand.needCheckU16 || lp.demand.needCheckU24 ||
            lp.demand.needSubBorrow56 || lp.demand.needMul56 || lp.demand.needDivMod56) = true) :
    lp.tier ≠ .none := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hdem, _, _, htier, _⟩ := typedLowerProgram_inv h
  rw [htier, ← hdem, hrc]
  by_cases hdl : sched.demandLink = true
  · simp only [hdl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hu64 : lp.demand.needU64Bitwise = true
    · simp [hu64]
    · simp only [hu64, Bool.false_eq_true, ↓reduceIte, tableTier]
      split
      · simp
      · split
        · simp
        · simp only [Bool.or_true, ↓reduceIte]
          cases sched.rangeCheck <;> simp
  · have hdlf : sched.demandLink = false := Bool.eq_false_iff.mpr hdl
    simp [hdlf]

/-- Whenever `lp.demand.needU64Bitwise = true`, `lp.tier = .u64`. -/
theorem tier_eq_u64_of_needU64Bitwise {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram}
    (h : ∃ profileRows : Std.HashMap String Nat,
      TypedLower.lowerProgram P cert sched profileRows = .ok lp)
    (hu64 : lp.demand.needU64Bitwise = true) :
    lp.tier = .u64 := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hdem, _, _, htier, _⟩ := typedLowerProgram_inv h
  rw [htier, ← hdem, hu64]
  cases sched.demandLink <;> simp

/-- Helper: `lp.tier ≠ .u32` whenever `(scanFeatures P).usesW32 = false`. -/
theorem tier_ne_u32_of_not_usesW32 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram}
    {profileRows : Std.HashMap String Nat}
    (h : TypedLower.lowerProgram P cert sched profileRows = .ok lp)
    (hw32 : (scanFeatures P).usesW32 = false) :
    lp.tier ≠ .u32 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, htier, _⟩ := typedLowerProgram_inv h
  rw [htier]
  cases sched.demandLink
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · simp
    · unfold tableTier
      simp only [hw32, Bool.false_eq_true, ↓reduceIte]
      split
      · simp
      · split
        · cases sched.rangeCheck <;> simp
        · simp

/-! ### Helper Membership in `demandedHelpers` & `TypedLoweredWorld` -/

private theorem mem_demandedHelpers_of_flag {d : Demand} {usePair : Bool} {g : Fn}
    (h : g ∈ demandedHelpers d usePair) :
    ∀ {P cert sched lp} {world : World F},
      TypedLoweredWorld P cert sched lp world →
      lp.demand = d → (lp.tier == .u32 || lp.tier == .u64) = usePair →
      WorldHasFn world (Lower.qualified g.name) (g.params.map Prod.fst) (qualifyExprF F g.body) := by
  intro P cert sched lp world lw hdem hpair
  obtain ⟨_, hlowE⟩ := lw.lowered
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hdem', _, _, _, hfuncs⟩ := typedLowerProgram_inv hlowE
  apply lw.hasFn g
  rw [hfuncs]
  apply List.mem_append_right
  apply List.mem_append_left
  rw [← hdem', hdem, hpair]
  exact h

theorem TypedLoweredWorld.hasCheckU8 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needCheckU56 = true ∨ lp.demand.needMul56 = true ∨ lp.demand.needDivMod56 = true) :
    WorldHasFn world (Lower.qualified "check_u8") ["x"]
      (qualifyExprF F (checkU8Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  have hcond : (lp.demand.needCheckU56 || lp.demand.needMul56 || lp.demand.needDivMod56) = true := by
    rcases hd with h | h | h <;> simp [h]
  have hmem : checkU8Fn (lp.tier == .u32 || lp.tier == .u64) ∈
      demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers
    simp [hcond]
  simpa [checkU8Fn] using mem_demandedHelpers_of_flag hmem lw rfl rfl

theorem TypedLoweredWorld.hasCheckU56 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needCheckU56 = true ∨ lp.demand.needMul56 = true ∨ lp.demand.needDivMod56 = true) :
    WorldHasFn world (Lower.qualified "check_u56") ["x"]
      (qualifyExprF F (checkU56Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  have hcond : (lp.demand.needCheckU56 || lp.demand.needMul56 || lp.demand.needDivMod56) = true := by
    rcases hd with h | h | h <;> simp [h]
  have hmem : checkU56Fn (lp.tier == .u32 || lp.tier == .u64) ∈
      demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers
    simp [hcond]
  simpa [checkU56Fn] using mem_demandedHelpers_of_flag hmem lw rfl rfl

theorem TypedLoweredWorld.hasCheckU16 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world) (hd : lp.demand.needCheckU16 = true) :
    WorldHasFn world (Lower.qualified "check_u16") ["x"]
      (qualifyExprF F (checkU16Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  have hmem : checkU16Fn (lp.tier == .u32 || lp.tier == .u64) ∈
      demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers
    simp [hd]
  simpa [checkU16Fn] using mem_demandedHelpers_of_flag hmem lw rfl rfl

theorem TypedLoweredWorld.hasCheckU24 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needCheckU24 = true ∨ lp.demand.needMul56 = true) :
    WorldHasFn world (Lower.qualified "check_u24") ["x"]
      (qualifyExprF F (checkU24Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  have hcond : (lp.demand.needCheckU24 || lp.demand.needMul56) = true := by
    rcases hd with h | h <;> simp [h]
  have hmem : checkU24Fn (lp.tier == .u32 || lp.tier == .u64) ∈
      demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers
    simp [hcond]
  simpa [checkU24Fn] using mem_demandedHelpers_of_flag hmem lw rfl rfl

theorem TypedLoweredWorld.hasSubBorrow56 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world) (hd : lp.demand.needSubBorrow56 = true) :
    WorldHasFn world (Lower.qualified "sub_borrow_56") ["x", "y"]
      (qualifyExprF F (subBorrow56Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  have hmem : subBorrow56Fn (lp.tier == .u32 || lp.tier == .u64) ∈
      demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers
    simp [hd]
  simpa [subBorrow56Fn] using mem_demandedHelpers_of_flag hmem lw rfl rfl

theorem TypedLoweredWorld.hasSubBorrowU8 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world) (hd : lp.demand.needSubBorrow56 = true) :
    WorldHasFn world (Lower.qualified "sub_borrow_u8") ["x", "y"]
      (qualifyExprF F (subBorrowU8Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  have hmem : subBorrowU8Fn (lp.tier == .u32 || lp.tier == .u64) ∈
      demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers
    simp [hd]
  simpa [subBorrowU8Fn] using mem_demandedHelpers_of_flag hmem lw rfl rfl

theorem TypedLoweredWorld.hasSubBorrowU16 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world) (hd : lp.demand.needSubBorrow56 = true) :
    WorldHasFn world (Lower.qualified "sub_borrow_u16") ["x", "y"]
      (qualifyExprF F (subBorrowU16Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  have hmem : subBorrowU16Fn (lp.tier == .u32 || lp.tier == .u64) ∈
      demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers
    simp [hd]
  simpa [subBorrowU16Fn] using mem_demandedHelpers_of_flag hmem lw rfl rfl

theorem TypedLoweredWorld.hasSubBorrowU32 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world) (hd : lp.demand.needSubBorrow56 = true) :
    WorldHasFn world (Lower.qualified "sub_borrow_u32") ["x", "y"]
      (qualifyExprF F (subBorrowU32Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  have hmem : subBorrowU32Fn (lp.tier == .u32 || lp.tier == .u64) ∈
      demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers
    simp [hd]
  simpa [subBorrowU32Fn] using mem_demandedHelpers_of_flag hmem lw rfl rfl

theorem TypedLoweredWorld.hasSplit32_24 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world) (hd : lp.demand.needMul56 = true) :
    WorldHasFn world (Lower.qualified "split_32_24") ["x"]
      (qualifyExprF F (split32_24Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  have hmem : split32_24Fn (lp.tier == .u32 || lp.tier == .u64) ∈
      demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers
    simp [hd]
  simpa [split32_24Fn] using mem_demandedHelpers_of_flag hmem lw rfl rfl

theorem TypedLoweredWorld.hasMul56 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world) (hd : lp.demand.needMul56 = true) :
    WorldHasFn world (Lower.qualified "mul_56") ["x", "y"] (qualifyExprF F mul56Fn.body) := by
  have hmem : mul56Fn ∈ demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers; simp [hd]
  simpa [mul56Fn] using mem_demandedHelpers_of_flag hmem lw rfl rfl

theorem TypedLoweredWorld.hasDivMod56 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world) (hd : lp.demand.needDivMod56 = true) :
    WorldHasFn world (Lower.qualified "divmod_56") ["x", "y"] (qualifyExprF F divmod56Fn.body) := by
  have hmem : divmod56Fn ∈ demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers; simp [hd]
  simpa [divmod56Fn] using mem_demandedHelpers_of_flag hmem lw rfl rfl

theorem TypedLoweredWorld.hasDivModU8 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world) (hd : lp.demand.needDivMod56 = true) :
    WorldHasFn world (Lower.qualified "divmod_u8") ["x", "y"]
      (qualifyExprF F (divmodU8Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  have hmem : divmodU8Fn (lp.tier == .u32 || lp.tier == .u64) ∈
      demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers; simp [hd]
  simpa [divmodU8Fn] using mem_demandedHelpers_of_flag hmem lw rfl rfl

theorem TypedLoweredWorld.hasDivMod256_56 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world) (hd : lp.demand.needDivMod56 = true) :
    WorldHasFn world (Lower.qualified "divmod_256_56") ["x"]
      (qualifyExprF F (divmod256_56Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  have hmem : divmod256_56Fn (lp.tier == .u32 || lp.tier == .u64) ∈
      demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers; simp [hd]
  simpa [divmod256_56Fn] using mem_demandedHelpers_of_flag hmem lw rfl rfl

theorem TypedLoweredWorld.hasDivModSmall56 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world) (hd : lp.demand.needDivMod56 = true) :
    WorldHasFn world (Lower.qualified "divmod_small_56") ["x", "y"]
      (qualifyExprF F (divmodSmall56Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  have hmem : divmodSmall56Fn (lp.tier == .u32 || lp.tier == .u64) ∈
      demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers; simp [hd]
  simpa [divmodSmall56Fn] using mem_demandedHelpers_of_flag hmem lw rfl rfl

theorem TypedLoweredWorld.hasPow56Loop {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world) (hd : lp.demand.needPow56 = true) :
    WorldHasFn world (Lower.qualified "pow_56_loop") ["base", "exp", "acc"]
      (qualifyExprF F pow56LoopFn.body) := by
  have hmem : pow56LoopFn ∈ demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers; simp [hd]
  simpa [pow56LoopFn] using mem_demandedHelpers_of_flag hmem lw rfl rfl

theorem TypedLoweredWorld.hasPow56 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world) (hd : lp.demand.needPow56 = true) :
    WorldHasFn world (Lower.qualified "pow_56") ["base", "exp"] (qualifyExprF F pow56Fn.body) := by
  have hmem : pow56Fn ∈ demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers; simp [hd]
  simpa [pow56Fn] using mem_demandedHelpers_of_flag hmem lw rfl rfl

theorem TypedLoweredWorld.hasGcd56 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world) (hd : lp.demand.needGcd56 = true) :
    WorldHasFn world (Lower.qualified "gcd_56") ["a", "b"] (qualifyExprF F gcd56Fn.body) := by
  have hmem : gcd56Fn ∈ demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers; simp [hd]
  simpa [gcd56Fn] using mem_demandedHelpers_of_flag hmem lw rfl rfl

theorem TypedLoweredWorld.hasShl56 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world) (hd : lp.demand.needShl56 = true) :
    WorldHasFn world (Lower.qualified "shl_56") ["x", "k"] (qualifyExprF F shl56Fn.body) := by
  have hmem : shl56Fn ∈ demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers; simp [hd]
  simpa [shl56Fn] using mem_demandedHelpers_of_flag hmem lw rfl rfl

theorem TypedLoweredWorld.hasShr56 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world) (hd : lp.demand.needShr56 = true) :
    WorldHasFn world (Lower.qualified "shr_56") ["x", "k"] (qualifyExprF F shr56Fn.body) := by
  have hmem : shr56Fn ∈ demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers; simp [hd]
  simpa [shr56Fn] using mem_demandedHelpers_of_flag hmem lw rfl rfl

theorem TypedLoweredWorld.hasDataToObj {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world) (hd : lp.demand.needDataCoerce = true)
    {d : Nat} {D : DataDecl CtorKey}
    (hD : cert.data? d = some D) (hv : validData P cert d = true) :
    WorldHasFn world (Lower.qualified (dataToObjFnName d)) ["x"]
      (qualifyExprF F (dataToObjFn { P, cert, feat := scanFeatures P, sched } d D).body) := by
  obtain ⟨_, hlowE⟩ := lw.lowered
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hdem', _, _, _, hfuncs⟩ := typedLowerProgram_inv hlowE
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  have hmemZip : (D, d) ∈ cert.datas.zipIdx := by
    have hget : (cert.datas.zipIdx)[d]? = some (D, d) := by
      rw [List.getElem?_zipIdx]
      change (cert.data? d).map (fun x => (x, 0 + d)) = some (D, d)
      rw [hD]
      simp
    exact List.mem_of_getElem? hget
  have hmem : dataToObjFn cx d D ∈ demandedDataCoerceFns cx lp.demand := by
    unfold demandedDataCoerceFns
    simp only [hd, ↓reduceIte, List.mem_flatten]
    refine ⟨[dataToObjFn cx d D, objToDataFn cx d D], ?_, List.mem_cons_self⟩
    rw [List.mem_filterMap]
    exact ⟨(D, d), hmemZip, by simp [cx, hv]⟩
  have hwf := lw.hasFn (dataToObjFn cx d D) (by
    rw [hfuncs]
    apply List.mem_append_right
    apply List.mem_append_right
    rw [← hdem']
    exact hmem)
  simpa [dataToObjFn] using hwf

theorem TypedLoweredWorld.hasObjToData {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world) (hd : lp.demand.needDataCoerce = true)
    {d : Nat} {D : DataDecl CtorKey}
    (hD : cert.data? d = some D) (hv : validData P cert d = true) :
    WorldHasFn world (Lower.qualified (objToDataFnName d)) ["x"]
      (qualifyExprF F (objToDataFn { P, cert, feat := scanFeatures P, sched } d D).body) := by
  obtain ⟨_, hlowE⟩ := lw.lowered
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hdem', _, _, _, hfuncs⟩ := typedLowerProgram_inv hlowE
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  have hmemZip : (D, d) ∈ cert.datas.zipIdx := by
    have hget : (cert.datas.zipIdx)[d]? = some (D, d) := by
      rw [List.getElem?_zipIdx]
      change (cert.data? d).map (fun x => (x, 0 + d)) = some (D, d)
      rw [hD]
      simp
    exact List.mem_of_getElem? hget
  have hmem : objToDataFn cx d D ∈ demandedDataCoerceFns cx lp.demand := by
    unfold demandedDataCoerceFns
    simp only [hd, ↓reduceIte, List.mem_flatten]
    refine ⟨[dataToObjFn cx d D, objToDataFn cx d D], ?_, List.mem_cons_of_mem _ List.mem_cons_self⟩
    rw [List.mem_filterMap]
    exact ⟨(D, d), hmemZip, by simp [cx, hv]⟩
  have hwf := lw.hasFn (objToDataFn cx d D) (by
    rw [hfuncs]
    apply List.mem_append_right
    apply List.mem_append_right
    rw [← hdem']
    exact hmem)
  simpa [objToDataFn] using hwf

end WorldAndDemand

/-! ## Section 4: `Peephole.rewriteExpr` Backward Simulation on `noU32Calls` Expressions -/

section PeepholeSim

/-- Names of `UInt32` helpers inspected by `IxCC.AiurBackend.Peephole`. -/
def isPeepholeU32Name (nm : String) : Bool :=
  nm == "UInt32::add" || nm == "UInt32::sub" || nm == "UInt32::or" || nm == "UInt32::xor" ||
  nm == "UInt32::from_field" || nm == "UInt32::from_fields" ||
  nm == "u32_of_field" || nm == "Prog::u32_of_field" ||
  nm == "u32_shr" || nm == "Prog::u32_shr" ||
  nm == "u32_shl" || nm == "Prog::u32_shl"

private theorem isPeepholeU32Name_of_head_c {s : String} (h : s.toList.head? = some 'c') :
    isPeepholeU32Name s = false := by
  have hne : ∀ t : String, t.toList.head? ≠ some 'c' → (s == t) = false := by
    intro t ht
    apply beq_false_of_ne
    intro heq
    subst heq
    exact ht h
  unfold isPeepholeU32Name
  rw [hne "UInt32::add" (by decide), hne "UInt32::sub" (by decide),
      hne "UInt32::or" (by decide), hne "UInt32::xor" (by decide),
      hne "UInt32::from_field" (by decide), hne "UInt32::from_fields" (by decide),
      hne "u32_of_field" (by decide), hne "Prog::u32_of_field" (by decide),
      hne "u32_shr" (by decide), hne "Prog::u32_shr" (by decide),
      hne "u32_shl" (by decide), hne "Prog::u32_shl" (by decide)]
  rfl

private theorem isPeepholeU32Name_dataToObj (d : Nat) :
    isPeepholeU32Name (dataToObjFnName d) = false :=
  isPeepholeU32Name_of_head_c (by simp [dataToObjFnName])

private theorem isPeepholeU32Name_objToData (d : Nat) :
    isPeepholeU32Name (objToDataFnName d) = false :=
  isPeepholeU32Name_of_head_c (by simp [objToDataFnName])

private theorem isPeepholeU32Name_slowFunName (fid : FunId) :
    isPeepholeU32Name (slowFunName fid) = false := by
  have h : (slowFunName fid).toList.head? = some 'f' := by
    simp [slowFunName]
  have hne : ∀ t : String, t.toList.head? ≠ some 'f' → (slowFunName fid == t) = false := by
    intro t ht
    apply beq_false_of_ne
    intro heq
    rw [heq] at h
    exact ht h
  unfold isPeepholeU32Name
  rw [hne "UInt32::add" (by decide), hne "UInt32::sub" (by decide),
      hne "UInt32::or" (by decide), hne "UInt32::xor" (by decide),
      hne "UInt32::from_field" (by decide), hne "UInt32::from_fields" (by decide),
      hne "u32_of_field" (by decide), hne "Prog::u32_of_field" (by decide),
      hne "u32_shr" (by decide), hne "Prog::u32_shr" (by decide),
      hne "u32_shl" (by decide), hne "Prog::u32_shl" (by decide)]
  rfl

mutual

/-- Patterns emitted by `TypedLower` (no `.global`, `.orElse`, `.load`, `.repeat`, `.record`, `.constructAs`). -/
def isSimplePat : Lower.Pat → Bool
  | .literal _ | .wildcard | .bind _ => true
  | .tuple ps | .array ps | .construct _ _ ps => isSimplePatList ps
  | _ => false

def isSimplePatList : List Lower.Pat → Bool
  | [] => true
  | p :: ps => isSimplePat p && isSimplePatList ps

end

mutual

/-- Expressions that are plain (`isPlainExpr`), use only simple patterns, and contain
no `UInt32` calls inspected by `Peephole`. -/
def isCleanNoU32 : Lower.Expr → Bool
  | .control .. | .global .. => false
  | .literal _ | .var _ => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => isCleanNoU32List xs
  | .call nm _ xs => !isPeepholeU32Name nm && isCleanNoU32List xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => isCleanNoU32 x
  | .binary _ l r => isCleanNoU32 l && isCleanNoU32 r
  | .letValue p v b => isSimplePat p && isCleanNoU32 v && isCleanNoU32 b
  | .matchValue s arms => isCleanNoU32 s && isCleanNoU32Arms arms

def isCleanNoU32List : List Lower.Expr → Bool
  | [] => true
  | x :: xs => isCleanNoU32 x && isCleanNoU32List xs

def isCleanNoU32Arms : List (Lower.Pat × Lower.Expr) → Bool
  | [] => true
  | (p, b) :: rest => isSimplePat p && isCleanNoU32 b && isCleanNoU32Arms rest

end

theorem isSimplePatList_iff {ps : List Lower.Pat} :
    isSimplePatList ps = true ↔ ∀ p ∈ ps, isSimplePat p = true := by
  induction ps with
  | nil => simp [isSimplePatList]
  | cons p tl ih =>
    simp only [isSimplePatList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, ih]

theorem isCleanNoU32List_iff {xs : List Lower.Expr} :
    isCleanNoU32List xs = true ↔ ∀ x ∈ xs, isCleanNoU32 x = true := by
  induction xs with
  | nil => simp [isCleanNoU32List]
  | cons x tl ih =>
    simp only [isCleanNoU32List, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, ih]

theorem isCleanNoU32Arms_iff {arms : List (Lower.Pat × Lower.Expr)} :
    isCleanNoU32Arms arms = true ↔ ∀ a ∈ arms, isSimplePat a.1 = true ∧ isCleanNoU32 a.2 = true := by
  induction arms with
  | nil => simp [isCleanNoU32Arms]
  | cons a tl ih =>
    rcases a with ⟨p, b⟩
    simp only [isCleanNoU32Arms, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, ih]

theorem isCleanNoU32List_map_vE : ∀ xs : List String, isCleanNoU32List (xs.map vE) = true
  | [] => rfl
  | _ :: tl => by simp [isCleanNoU32List, vE, isCleanNoU32, isCleanNoU32List_map_vE tl]

theorem isCleanNoU32_ptrEqWrapperBody (w : PtrEqWrapSpec) (allParams : List String)
    (p0 p1 : String) :
    isCleanNoU32 (ptrEqWrapperBody w allParams p0 p1) = true := by
  simp [ptrEqWrapperBody, matchE, callE, vE, isCleanNoU32, isCleanNoU32List, isCleanNoU32Arms,
    isSimplePat, isPeepholeU32Name_slowFunName, isCleanNoU32List_map_vE]

theorem isPeepholeU32Name_subBorrowFnName (ra rb : Rep) :
    isPeepholeU32Name (subBorrowFnName ra rb) = false := by
  unfold subBorrowFnName
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

mutual

theorem isPlainExpr_of_isCleanNoU32 : ∀ {e : Lower.Expr}, isCleanNoU32 e = true → isPlainExpr e = true
  | .control .., h | .global .., h => by simp [isCleanNoU32] at h
  | .literal _, _ | .var _, _ => rfl
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h =>
    isPlainList_of_isCleanNoU32List h
  | .call _ _ xs, h => by
    simp only [isCleanNoU32, Bool.and_eq_true] at h
    exact isPlainList_of_isCleanNoU32List h.2
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h =>
    isPlainExpr_of_isCleanNoU32 (e := x) h
  | .binary _ l r, h => by
    simp only [isCleanNoU32, Bool.and_eq_true] at h
    simp [isPlainExpr, isPlainExpr_of_isCleanNoU32 h.1, isPlainExpr_of_isCleanNoU32 h.2]
  | .letValue _ v b, h => by
    simp only [isCleanNoU32, Bool.and_eq_true] at h
    simp [isPlainExpr, isPlainExpr_of_isCleanNoU32 h.1.2, isPlainExpr_of_isCleanNoU32 h.2]
  | .matchValue s arms, h => by
    simp only [isCleanNoU32, Bool.and_eq_true] at h
    simp [isPlainExpr, isPlainExpr_of_isCleanNoU32 h.1, isPlainArms_of_isCleanNoU32Arms h.2]

theorem isPlainList_of_isCleanNoU32List :
    ∀ {xs : List Lower.Expr}, isCleanNoU32List xs = true → isPlainList xs = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isCleanNoU32List, Bool.and_eq_true] at h
    simp [isPlainList, isPlainExpr_of_isCleanNoU32 h.1, isPlainList_of_isCleanNoU32List h.2]

theorem isPlainArms_of_isCleanNoU32Arms :
    ∀ {arms : List (Lower.Pat × Lower.Expr)}, isCleanNoU32Arms arms = true → isPlainArms arms = true
  | [], _ => rfl
  | (_, b) :: rest, h => by
    simp only [isCleanNoU32Arms, Bool.and_eq_true] at h
    simp [isPlainArms, isPlainExpr_of_isCleanNoU32 h.1.2, isPlainArms_of_isCleanNoU32Arms h.2]

end

private theorem extractU32Const?_of_clean {env : Peephole.ConstEnv} {e : Lower.Expr} {k : Nat}
    (hc : isCleanNoU32 e = true) (h : Peephole.extractU32Const? env e = some k) :
    (∃ c, e = .literal c) ∨ (∃ nm, e = .var nm ∧ env.lookup nm = some k) := by
  unfold Peephole.extractU32Const? at h
  split at h
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl, h⟩
  · next nm c =>
    simp only [isCleanNoU32, Bool.and_eq_true, Bool.not_eq_true'] at hc
    split at h
    · next hnm =>
      simp only [Peephole.isU32OfFieldName, Bool.or_eq_true, beq_iff_eq] at hnm
      rcases hnm with (rfl | rfl) | rfl <;> simp [isPeepholeU32Name] at hc
    · cases h
  · simp [isCleanNoU32, isPeepholeU32Name] at hc
  · simp [isCleanNoU32, isPeepholeU32Name] at hc
  · cases h

private theorem matchAdd_eq_none_of_clean {e : Lower.Expr} (hc : isCleanNoU32 e = true) :
    Peephole.matchAdd e = none := by
  unfold Peephole.matchAdd
  split
  · simp [isCleanNoU32, isPeepholeU32Name] at hc
  · rfl

private theorem matchXor_eq_none_of_clean {e : Lower.Expr} (hc : isCleanNoU32 e = true) :
    Peephole.matchXor e = none := by
  unfold Peephole.matchXor
  split
  · simp [isCleanNoU32, isPeepholeU32Name] at hc
  · rfl

private theorem matchShiftConst_eq_none_of_clean {env : Peephole.ConstEnv} {e : Lower.Expr}
    (hc : isCleanNoU32 e = true) :
    Peephole.matchShiftConst env e = none := by
  unfold Peephole.matchShiftConst
  split
  · next nm _ _ =>
    simp only [isCleanNoU32, Bool.and_eq_true, Bool.not_eq_true'] at hc
    by_cases h1 : Peephole.isShrName nm = true
    · simp only [Peephole.isShrName, Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with rfl | rfl <;> simp [isPeepholeU32Name] at hc
    · by_cases h2 : Peephole.isShlName nm = true
      · simp only [Peephole.isShlName, Bool.or_eq_true, beq_iff_eq] at h2
        rcases h2 with rfl | rfl <;> simp [isPeepholeU32Name] at hc
      · simp [h1, h2]
  · rfl

private theorem tryFuseCall_eq_none_of_clean {env : Peephole.ConstEnv} {nm : String}
    {ts : Option (List Lower.Ty)} {xs : List Lower.Expr}
    (hnm : isPeepholeU32Name nm = false) :
    Peephole.tryFuseCall env nm ts xs = none := by
  unfold Peephole.tryFuseCall
  split
  · have hadd : (nm == "UInt32::add") = false := by
      cases h : nm == "UInt32::add"
      · rfl
      · exfalso; rw [beq_iff_eq] at h; subst h; simp [isPeepholeU32Name] at hnm
    have hor : (nm == "UInt32::or") = false := by
      cases h : nm == "UInt32::or"
      · rfl
      · exfalso; rw [beq_iff_eq] at h; subst h; simp [isPeepholeU32Name] at hnm
    have hsh : (Peephole.isShrName nm || Peephole.isShlName nm) = false := by
      cases h : Peephole.isShrName nm || Peephole.isShlName nm
      · rfl
      · exfalso
        simp only [Bool.or_eq_true, Peephole.isShrName, Peephole.isShlName, beq_iff_eq] at h
        rcases h with (rfl | rfl) | (rfl | rfl) <;> simp [isPeepholeU32Name] at hnm
    simp [hadd, hor, hsh]
  · rfl

private theorem tryLowerByteShift_eq_none_of_clean {env : Peephole.ConstEnv} {nm : String}
    {ts : Option (List Lower.Ty)} {xs : List Lower.Expr}
    (hnm : isPeepholeU32Name nm = false) :
    Peephole.tryLowerByteShift env nm ts xs = none := by
  unfold Peephole.tryLowerByteShift
  split
  · have h1 : Peephole.isShrName nm = false := by
      cases h : Peephole.isShrName nm
      · rfl
      · exfalso; simp only [Peephole.isShrName, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with rfl | rfl <;> simp [isPeepholeU32Name] at hnm
    have h2 : Peephole.isShlName nm = false := by
      cases h : Peephole.isShlName nm
      · rfl
      · exfalso; simp only [Peephole.isShlName, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with rfl | rfl <;> simp [isPeepholeU32Name] at hnm
    simp [h1, h2]
  · rfl

private theorem tryFuseLet_of_clean {env : Peephole.ConstEnv} {nm : String} {v b : Lower.Expr}
    (hv : isCleanNoU32 v = true) :
    Peephole.tryFuseLet env nm v b = Peephole.tryDropDeadConst env nm v b := by
  unfold Peephole.tryFuseLet
  cases hd : Peephole.tryDropDeadConst env nm v b with
  | some e => rfl
  | none =>
    have hadd : Peephole.tryFuseLetAdd3 nm v b = none := by
      unfold Peephole.tryFuseLetAdd3; rw [matchAdd_eq_none_of_clean hv]
    have hrot : Peephole.tryFuseLetRotr env nm v b = none := by
      unfold Peephole.tryFuseLetRotr; rw [matchShiftConst_eq_none_of_clean hv]
    have hxr4 : Peephole.tryFuseLetXorRotr4 env nm v b = none := by
      unfold Peephole.tryFuseLetXorRotr4; rw [matchXor_eq_none_of_clean hv]
    have hxrh : Peephole.tryFuseLetXorRotrHalf env nm v b = none := by
      unfold Peephole.tryFuseLetXorRotrHalf; rw [matchXor_eq_none_of_clean hv]
    simp [hadd, hrot, hxr4, hxrh]

mutual

theorem isCleanNoU32_fuseExpr (env : Peephole.ConstEnv) :
    ∀ {e : Lower.Expr}, isCleanNoU32 e = true → isCleanNoU32 (Peephole.fuseExpr env e) = true
  | .control .., h | .global .., h => by simp [isCleanNoU32] at h
  | .literal _, _ | .var _, _ => rfl
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h =>
    isCleanNoU32List_fuseList env h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h =>
    isCleanNoU32_fuseExpr env (e := x) h
  | .binary _ l r, h => by
    simp only [isCleanNoU32, Bool.and_eq_true] at h
    simp [Peephole.fuseExpr, isCleanNoU32,
      isCleanNoU32_fuseExpr env h.1, isCleanNoU32_fuseExpr env h.2]
  | .call nm ts xs, h => by
    simp only [isCleanNoU32, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [Peephole.fuseExpr, tryFuseCall_eq_none_of_clean h.1, Option.getD_none,
      isCleanNoU32, h.1, Bool.not_false, Bool.true_and]
    exact isCleanNoU32List_fuseList env h.2
  | .letValue p v b, h => by
    simp only [isCleanNoU32, Bool.and_eq_true] at h
    obtain ⟨⟨hp, hv⟩, hb⟩ := h
    have hv' := isCleanNoU32_fuseExpr env hv
    cases p with
    | bind nm =>
      simp only [Peephole.fuseExpr]
      rw [tryFuseLet_of_clean hv']
      unfold Peephole.tryDropDeadConst
      cases hce : Peephole.extractU32Const? env (Peephole.fuseExpr env v) with
      | none =>
        have hb' := isCleanNoU32_fuseExpr (Peephole.envRemove [nm] env) hb
        simp [isCleanNoU32, isSimplePat, hv', hb']
      | some k0 =>
        have hb' := isCleanNoU32_fuseExpr ((nm, k0) :: Peephole.envRemove [nm] env) hb
        dsimp only
        split
        · exact hb'
        · simp [isCleanNoU32, isSimplePat, hv', hb']
    | literal _ | wildcard | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp only [Peephole.fuseExpr, isCleanNoU32, hp, hv', Bool.true_and]
      exact isCleanNoU32_fuseExpr _ hb
  | .matchValue s arms, h => by
    simp only [isCleanNoU32, Bool.and_eq_true] at h
    simp [Peephole.fuseExpr, isCleanNoU32,
      isCleanNoU32_fuseExpr env h.1, isCleanNoU32Arms_fuseArms env h.2]

theorem isCleanNoU32List_fuseList (env : Peephole.ConstEnv) :
    ∀ {xs : List Lower.Expr},
      isCleanNoU32List xs = true → isCleanNoU32List (Peephole.fuseList env xs) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isCleanNoU32List, Bool.and_eq_true] at h
    simp [Peephole.fuseList, isCleanNoU32List,
      isCleanNoU32_fuseExpr env h.1, isCleanNoU32List_fuseList env h.2]

theorem isCleanNoU32Arms_fuseArms (env : Peephole.ConstEnv) :
    ∀ {arms : List (Lower.Pat × Lower.Expr)},
      isCleanNoU32Arms arms = true → isCleanNoU32Arms (Peephole.fuseArms env arms) = true
  | [], _ => rfl
  | (p, b) :: rest, h => by
    simp only [isCleanNoU32Arms, Bool.and_eq_true] at h
    simp [Peephole.fuseArms, isCleanNoU32Arms, h.1.1,
      isCleanNoU32_fuseExpr _ h.1.2, isCleanNoU32Arms_fuseArms env h.2]

end

mutual

theorem lowerByteShifts_eq_self_of_clean (env : Peephole.ConstEnv) :
    ∀ {e : Lower.Expr}, isCleanNoU32 e = true → Peephole.lowerByteShifts env e = e
  | .control .., h | .global .., h => by simp [isCleanNoU32] at h
  | .literal _, _ | .var _, _ => rfl
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h => by
    simp [Peephole.lowerByteShifts, lowerByteShiftsList_eq_self_of_clean env h]
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h => by
    simp [Peephole.lowerByteShifts, lowerByteShifts_eq_self_of_clean env (e := x) h]
  | .binary _ l r, h => by
    simp only [isCleanNoU32, Bool.and_eq_true] at h
    simp [Peephole.lowerByteShifts,
      lowerByteShifts_eq_self_of_clean env h.1, lowerByteShifts_eq_self_of_clean env h.2]
  | .call nm ts xs, h => by
    simp only [isCleanNoU32, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [Peephole.lowerByteShifts, tryLowerByteShift_eq_none_of_clean h.1,
      lowerByteShiftsList_eq_self_of_clean env h.2]
  | .letValue p v b, h => by
    simp only [isCleanNoU32, Bool.and_eq_true] at h
    have hv := lowerByteShifts_eq_self_of_clean env h.1.2
    cases p with
    | bind nm =>
      simp only [Peephole.lowerByteShifts, hv]
      rw [lowerByteShifts_eq_self_of_clean _ h.2]
    | literal _ | wildcard | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp only [Peephole.lowerByteShifts, hv]
      rw [lowerByteShifts_eq_self_of_clean _ h.2]
  | .matchValue s arms, h => by
    simp only [isCleanNoU32, Bool.and_eq_true] at h
    simp [Peephole.lowerByteShifts,
      lowerByteShifts_eq_self_of_clean env h.1, lowerByteShiftsArms_eq_self_of_clean env h.2]

theorem lowerByteShiftsList_eq_self_of_clean (env : Peephole.ConstEnv) :
    ∀ {xs : List Lower.Expr},
      isCleanNoU32List xs = true → Peephole.lowerByteShiftsList env xs = xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isCleanNoU32List, Bool.and_eq_true] at h
    simp [Peephole.lowerByteShiftsList,
      lowerByteShifts_eq_self_of_clean env h.1, lowerByteShiftsList_eq_self_of_clean env h.2]

theorem lowerByteShiftsArms_eq_self_of_clean (env : Peephole.ConstEnv) :
    ∀ {arms : List (Lower.Pat × Lower.Expr)},
      isCleanNoU32Arms arms = true → Peephole.lowerByteShiftsArms env arms = arms
  | [], _ => rfl
  | (p, b) :: rest, h => by
    simp only [isCleanNoU32Arms, Bool.and_eq_true] at h
    simp [Peephole.lowerByteShiftsArms,
      lowerByteShifts_eq_self_of_clean _ h.1.2, lowerByteShiftsArms_eq_self_of_clean env h.2]

end

section EvalPeephole

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
private theorem matchListWith_map {α β : Type}
    (f : β → SourceValue F → Except EvalError (Option (Environment F Nat))) (g : α → β) :
    ∀ (l : List α) (vs : List (SourceValue F)),
      matchListWith f (l.map g) vs = matchListWith (fun a v => f (g a) v) l vs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: tl, v :: vt => by
    simp only [List.map_cons, matchListWith, bind, Except.bind]
    cases f (g a) v with
    | error _ => rfl
    | ok o => cases o <;> simp [matchListWith_map]

omit [Field F] [DecidableEq F] in
private theorem matchListWith_attach {α : Type}
    (f : α → SourceValue F → Except EvalError (Option (Environment F Nat))) :
    ∀ (l : List α) (vs : List (SourceValue F)),
      matchListWith (fun p val => f p.val val) l.attach vs = matchListWith f l vs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: tl, v :: vt => by
    simp only [List.attach_cons, matchListWith, bind, Except.bind]
    cases f a v with
    | error _ => rfl
    | ok o =>
      cases o with
      | none => rfl
      | some b1 =>
        rw [matchListWith_map]
        rw [matchListWith_attach f tl vt]

mutual

/-- Every simple pattern binds the exact list of variable names reported by `Peephole.patBoundNames`. -/
private theorem matchPattern_names_of_simple {world : World F} {h : Heap F} :
    ∀ {p : Lower.Pat} {v : SourceValue F} {bs : Environment F Nat},
      isSimplePat p = true →
      world.matchPattern [] h (qualifyPatF F p) v = .ok (some bs) →
      bs.map Prod.fst = Peephole.patBoundNames p
  | .literal c, v, bs, _, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
    cases v with
    | field x =>
      by_cases hx : (c : F) = x
      · subst hx
        simp [Aiur.Pattern.bindings] at hm
        subst hm; rfl
      · simp [Aiur.Pattern.bindings, hx] at hm
    | tuple _ | ptr _ _ | construct _ _ _ => simp [Aiur.Pattern.bindings] at hm
  | .wildcard, _, bs, _, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; rfl
  | .bind x, _, bs, _, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; rfl
  | .tuple ps, v, bs, hs, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm
    | tuple vals =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, List.length_map] at hm
      by_cases hlen : (ps.length != vals.length) = true
      · simp [hlen, pure, Except.pure] at hm
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hm
        rw [matchListWith_attach, matchListWith_map, matchListWith_map] at hm
        exact matchPatternList_names_of_simple hs hm
  | .array ps, v, bs, hs, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm
    | tuple vals =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, List.length_map] at hm
      by_cases hlen : (ps.length != vals.length) = true
      · simp [hlen, pure, Except.pure] at hm
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hm
        rw [matchListWith_attach, matchListWith_map, matchListWith_map] at hm
        exact matchPatternList_names_of_simple hs hm
  | .construct ty ctor ps, v, bs, hs, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ =>
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm
    | construct nm c vals =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, List.length_map] at hm
      by_cases htest : (nm != constructorName [] (qualifyTy ty) || c != ctor || (ps.length != vals.length)) = true
      · simp [htest, pure, Except.pure] at hm
      · simp only [htest, Bool.false_eq_true, ↓reduceIte] at hm
        rw [matchListWith_attach, matchListWith_map, matchListWith_map] at hm
        exact matchPatternList_names_of_simple hs hm
  | .global .., _, _, hs, _ | .load _, _, _, hs, _ | .orElse .., _, _, hs, _
  | .repeat .., _, _, hs, _ | .record .., _, _, hs, _ | .constructAs .., _, _, hs, _ => by
    simp [isSimplePat] at hs

private theorem matchPatternList_names_of_simple {world : World F} {h : Heap F} :
    ∀ {qs : List Lower.Pat} {vs : List (SourceValue F)} {bs : Environment F Nat},
      isSimplePatList qs = true →
      matchListWith (fun q val => world.matchPattern [] h (qualifyPatF F q) val) qs vs = .ok (some bs) →
      bs.map Prod.fst = Peephole.patBoundNamesList qs
  | [], [], bs, _, hml => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hml
    subst hml; rfl
  | [], _ :: _, _, _, hml | _ :: _, [], _, _, hml => by
    simp [matchListWith, pure, Except.pure] at hml
  | q :: qt, v :: vt, bs, hsp, hml => by
    simp only [isSimplePatList, Bool.and_eq_true] at hsp
    simp only [matchListWith, bind, Except.bind] at hml
    cases h1 : world.matchPattern [] h (qualifyPatF F q) v with
    | error _ => simp [h1] at hml
    | ok o1 =>
      cases o1 with
      | none => simp [h1, pure, Except.pure] at hml
      | some b1 =>
        simp only [h1] at hml
        cases h2 : matchListWith (fun q val => world.matchPattern [] h (qualifyPatF F q) val) qt vt with
        | error _ => simp [h2] at hml
        | ok o2 =>
          cases o2 with
          | none => simp [h2, pure, Except.pure] at hml
          | some b2 =>
            simp only [h2, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hml
            subst hml
            simp [Peephole.patBoundNamesList,
              matchPattern_names_of_simple hsp.1 h1,
              matchPatternList_names_of_simple hsp.2 h2]

end

private theorem selectArm_map_inv {world : World F} {h : Heap F} {v : SourceValue F} :
    ∀ {arms : List (Lower.Pat × Lower.Expr)} {bs : Environment F Nat} {bodyF : Aiur.Generic.Expr F},
      SourceSemantics.selectArm world [] h v
        (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) = .ok (some (bs, bodyF)) →
      ∃ p b, (p, b) ∈ arms ∧ bodyF = qualifyExprF F b ∧
        world.matchPattern [] h (qualifyPatF F p) v = .ok (some bs)
  | [], _, _, hsel => by simp [SourceSemantics.selectArm, pure, Except.pure] at hsel
  | (p, b) :: rest, bs, bodyF, hsel => by
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hsel
    cases hm : world.matchPattern [] h (qualifyPatF F p) v with
    | error _ => simp [hm] at hsel
    | ok o =>
      cases o with
      | some bs' =>
        simp only [hm, pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨p, b, List.mem_cons_self, rfl, hm⟩
      | none =>
        simp only [hm] at hsel
        obtain ⟨p', b', hmem, heq, hm'⟩ := selectArm_map_inv hsel
        exact ⟨p', b', List.mem_cons_of_mem _ hmem, heq, hm'⟩

omit [Field F] [DecidableEq F] in
private theorem find?_append_agree {bs loc1 loc2 : Environment F Nat} {x : String}
    (h : x ∉ bs.map Prod.fst → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) :
    (bs ++ loc1).find? (·.1 == x) = (bs ++ loc2).find? (·.1 == x) := by
  rw [List.find?_append, List.find?_append]
  cases hf : bs.find? (·.1 == x) with
  | some p => rfl
  | none =>
    simp only [Option.none_or]
    apply h
    intro hmem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
    have hnone := List.find?_eq_none.mp hf p hp
    simp at hnone

omit [DecidableEq F] in
private theorem map_qualifyExprF (xs : List Lower.Expr) :
    List.map (Aiur.Generic.Expr.map (Nat.cast : Nat → F)) (List.map qualifyExpr xs) =
      xs.map (qualifyExprF F) := by
  simp [qualifyExprF, List.map_map, Function.comp_def]

omit [DecidableEq F] in
private theorem map_qualifyArmsF (arms : List (Lower.Pat × Lower.Expr)) :
    List.map (fun arm => (Aiur.Generic.Pattern.map (Nat.cast : Nat → F) arm.1,
        Aiur.Generic.Expr.map (Nat.cast : Nat → F) arm.2))
      (List.map (fun arm => (qualifyPat arm.1, qualifyExpr arm.2)) arms) =
    arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2) := by
  simp [qualifyPatF, qualifyExprF, List.map_map, Function.comp_def]

mutual

/-- Local-environment congruence for `EvalExprN`: if `loc1` and `loc2` agree on all
free variables of a clean expression `e`, any derivation in `loc1` transfers to `loc2`. -/
theorem evalExprN_localsAgree {world : World F} {d : Nat} :
    ∀ {e : Lower.Expr} {loc1 loc2 : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      isCleanNoU32 e = true →
      (∀ x, Peephole.occursFree x e = true → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) →
      EvalExprN world d [] loc1 (qualifyExprF F e) h r h' →
      EvalExprN world d [] loc2 (qualifyExprF F e) h r h'
  | .control .., _, _, _, _, _, hc, _, _ | .global .., _, _, _, _, _, hc, _, _ => by
    simp [isCleanNoU32] at hc
  | .literal _, _, _, _, _, _, _, _, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev
    exact .literal
  | .var nm, _, _, _, _, _, _, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    obtain ⟨hl, rfl⟩ := evalExprN_var_inv ev
    exact .var (by rw [← hag nm (by simp [Peephole.occursFree])]; exact hl)
  | .tuple xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple items => exact .tuple (evalArgsN_localsAgree hc (fun x hx => hag x hx) items)
  | .array xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array items => exact .array (evalArgsN_localsAgree hc (fun x hx => hag x hx) items)
  | .repeat x n, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .repeat (evalExprN_localsAgree hc hag item)
  | .index x i, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp => exact .index (evalExprN_localsAgree hc hag item) hp
  | .slice x s t, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs => exact .slice (evalExprN_localsAgree hc hag item) hs
  | .builtin op xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin items ha => exact .builtin (evalArgsN_localsAgree hc (fun x hx => hag x hx) items) ha
  | .update ps xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update items ha => exact .update (evalArgsN_localsAgree hc (fun x hx => hag x hx) items) ha
  | .record hd xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record items => exact .record (evalArgsN_localsAgree hc (fun x hx => hag x hx) items)
  | .member x f, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp => exact .member (evalExprN_localsAgree hc hag item) hp
  | .construct n ts c xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct items => exact .construct (evalArgsN_localsAgree hc (fun x hx => hag x hx) items)
  | .constructAs ps t c xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items => exact .constructAs (evalArgsN_localsAgree hc (fun x hx => hag x hx) items)
  | .project x i, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp => exact .project (evalExprN_localsAgree hc hag item) hp
  | .store x, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (evalExprN_localsAgree hc hag item)
  | .load x, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl => exact .load (evalExprN_localsAgree hc hag item) hl
  | .hint t x ch, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht => exact .hint (evalExprN_localsAgree hc hag item) ht
  | .neg x, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop => exact .neg (evalExprN_localsAgree hc hag item) hop
  | .binary op l r, _, _, _, _, _, hc, hag, ev => by
    simp only [isCleanNoU32, Bool.and_eq_true] at hc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary el er hop =>
      exact .binary
        (evalExprN_localsAgree hc.1 (fun x hx => hag x (by simp [Peephole.occursFree, hx])) el)
        (evalExprN_localsAgree hc.2 (fun x hx => hag x (by simp [Peephole.occursFree, hx])) er) hop
  | .call nm ts xs, _, _, _, _, _, hc, hag, ev => by
    simp only [isCleanNoU32, Bool.and_eq_true] at hc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | call hlt items hcal => exact .call hlt (evalArgsN_localsAgree hc.2 (fun x hx => hag x hx) items) hcal
  | .letValue p v b, _, _, _, _, _, hc, hag, ev => by
    simp only [isCleanNoU32, Bool.and_eq_true] at hc
    obtain ⟨⟨hp, hv⟩, hb⟩ := hc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evV hm evB =>
      have hnames := matchPattern_names_of_simple hp hm
      refine .letValue
        (evalExprN_localsAgree hv (fun x hx => hag x (by simp [Peephole.occursFree, hx])) evV) hm ?_
      apply evalExprN_localsAgree hb _ evB
      intro x hx
      apply find?_append_agree
      intro hnotmem
      rw [hnames] at hnotmem
      exact hag x (by simp [Peephole.occursFree, hnotmem, hx])
  | .matchValue s arms, _, _, _, _, _, hc, hag, ev => by
    simp only [isCleanNoU32, Bool.and_eq_true] at hc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      have hsel' := hsel
      rw [map_qualifyArmsF] at hsel'
      obtain ⟨p, b, hmem, rfl, hm⟩ := selectArm_map_inv hsel'
      have hpa := (isCleanNoU32Arms_iff.mp hc.2) (p, b) hmem
      have hnames := matchPattern_names_of_simple hpa.1 hm
      refine .matchValue
        (evalExprN_localsAgree hc.1 (fun x hx => hag x (by simp [Peephole.occursFree, hx])) evS)
        hsel ?_
      apply evalExprN_localsAgree hpa.2 _ evB
      intro x hx
      apply find?_append_agree
      intro hnotmem
      rw [hnames] at hnotmem
      have hmemArm : Peephole.occursFreeArms x arms = true := by
        clear evS hsel hsel' evB hm hnames hc hag
        induction arms with
        | nil => cases hmem
        | cons hd tl ih =>
          rcases List.mem_cons.mp hmem with rfl | htl
          · simp [Peephole.occursFreeArms, hnotmem, hx]
          · simp [Peephole.occursFreeArms, ih htl]
      exact hag x (by simp [Peephole.occursFree, hmemArm])
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hmem; simp only [Prod.mk.sizeOf_spec] at this; omega)

theorem evalArgsN_localsAgree {world : World F} {d : Nat} :
    ∀ {xs : List Lower.Expr} {loc1 loc2 : Environment F Nat} {h h' : Heap F} {ws : List (SourceValue F)},
      isCleanNoU32List xs = true →
      (∀ x, Peephole.occursFreeList x xs = true → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) →
      EvalArgsN world d [] loc1 (xs.map (qualifyExprF F)) h ws h' →
      EvalArgsN world d [] loc2 (xs.map (qualifyExprF F)) h ws h'
  | [], _, _, _, _, _, _, _, ev => by cases ev; exact .nil
  | a :: tl, _, _, _, _, _, hc, hag, ev => by
    simp only [isCleanNoU32List, Bool.and_eq_true] at hc
    cases ev with
    | cons hd rest =>
      exact .cons
        (evalExprN_localsAgree hc.1 (fun x hx => hag x (by simp [Peephole.occursFreeList, hx])) hd)
        (evalArgsN_localsAgree hc.2 (fun x hx => hag x (by simp [Peephole.occursFreeList, hx])) rest)
termination_by xs => sizeOf xs

end

/-- Every variable tracked in `Peephole.ConstEnv` is bound in `locals`. -/
def PeepEnvBound (env : Peephole.ConstEnv) (locals : Environment F Nat) : Prop :=
  ∀ nm k, env.lookup nm = some k → ∃ v, locals.find? (·.1 == nm) = some (nm, v)

private theorem lookup_envRemove {names : List String} {env : Peephole.ConstEnv} {nm : String} {k : Nat}
    (h : (Peephole.envRemove names env).lookup nm = some k) :
    nm ∉ names ∧ env.lookup nm = some k := by
  induction env with
  | nil => simp [Peephole.envRemove] at h
  | cons p tl ih =>
    rcases p with ⟨a, va⟩
    simp only [Peephole.envRemove, List.filter_cons] at h
    by_cases ha : names.contains a = true
    · simp only [ha, Bool.not_true] at h
      obtain ⟨hnm, htl⟩ := ih h
      have hne : nm ≠ a := fun heq => hnm (heq ▸ List.contains_iff_mem.mp ha)
      exact ⟨hnm, by simp [List.lookup, beq_false_of_ne hne, htl]⟩
    · have haf : names.contains a = false := Bool.eq_false_iff.mpr ha
      simp only [haf, Bool.not_false, ite_true, List.lookup] at h
      by_cases heq : nm = a
      · subst heq
        simp only [beq_self_eq_true, Option.some.injEq] at h
        subst h
        exact ⟨fun hm => ha (List.contains_iff_mem.mpr hm), by simp [List.lookup]⟩
      · simp only [beq_false_of_ne heq] at h
        obtain ⟨hnm, htl⟩ := ih h
        exact ⟨hnm, by simp [List.lookup, beq_false_of_ne heq, htl]⟩

omit [Field F] [DecidableEq F] in
private theorem peepEnvBound_append_remove {env : Peephole.ConstEnv} {bs locals : Environment F Nat}
    {names : List String} (hb : PeepEnvBound env locals) (hnames : bs.map Prod.fst = names) :
    PeepEnvBound (Peephole.envRemove names env) (bs ++ locals) := by
  intro nm k hlook
  obtain ⟨hni, hlook'⟩ := lookup_envRemove hlook
  obtain ⟨v, hv⟩ := hb nm k hlook'
  refine ⟨v, ?_⟩
  rw [List.find?_append]
  have hnone : bs.find? (·.1 == nm) = none := by
    rw [List.find?_eq_none]
    intro p hp
    simp only [beq_iff_eq]
    intro heq
    exact hni (hnames ▸ List.mem_map.mpr ⟨p, hp, heq⟩)
  rw [hnone]; exact hv

mutual

/-- Backward simulation of `Peephole.fuseExpr` on clean non-`UInt32` expressions:
any `EvalExprN` derivation of `fuseExpr env e` lifts to an `EvalExprN` derivation of `e`
at the exact same call depth `d` and final heap `h'`. -/
theorem evalExprN_of_fuseExpr_clean {world : World F} {d : Nat} :
    ∀ {env : Peephole.ConstEnv} {e : Lower.Expr} {locals : Environment F Nat}
      {h h' : Heap F} {r : SourceValue F},
      isCleanNoU32 e = true →
      PeepEnvBound env locals →
      EvalExprN world d [] locals (qualifyExprF F (Peephole.fuseExpr env e)) h r h' →
      EvalExprN world d [] locals (qualifyExprF F e) h r h'
  | _, .control .., _, _, _, _, hc, _, _ | _, .global .., _, _, _, _, hc, _, _ => by
    simp [isCleanNoU32] at hc
  | _, .literal _, _, _, _, _, _, _, ev => ev
  | _, .var _, _, _, _, _, _, _, ev => ev
  | _, .tuple xs, _, _, _, _, hc, hb, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple items => exact .tuple (evalArgsN_of_fuseList_clean hc hb items)
  | _, .array xs, _, _, _, _, hc, hb, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array items => exact .array (evalArgsN_of_fuseList_clean hc hb items)
  | _, .repeat x n, _, _, _, _, hc, hb, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .repeat (evalExprN_of_fuseExpr_clean hc hb item)
  | _, .index x i, _, _, _, _, hc, hb, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp => exact .index (evalExprN_of_fuseExpr_clean hc hb item) hp
  | _, .slice x s t, _, _, _, _, hc, hb, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs => exact .slice (evalExprN_of_fuseExpr_clean hc hb item) hs
  | _, .builtin op xs, _, _, _, _, hc, hb, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin items ha => exact .builtin (evalArgsN_of_fuseList_clean hc hb items) ha
  | _, .update ps xs, _, _, _, _, hc, hb, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update items ha => exact .update (evalArgsN_of_fuseList_clean hc hb items) ha
  | _, .record hd xs, _, _, _, _, hc, hb, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record items => exact .record (evalArgsN_of_fuseList_clean hc hb items)
  | _, .member x f, _, _, _, _, hc, hb, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp => exact .member (evalExprN_of_fuseExpr_clean hc hb item) hp
  | _, .construct n ts c xs, _, _, _, _, hc, hb, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct items => exact .construct (evalArgsN_of_fuseList_clean hc hb items)
  | _, .constructAs ps t c xs, _, _, _, _, hc, hb, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items => exact .constructAs (evalArgsN_of_fuseList_clean hc hb items)
  | _, .project x i, _, _, _, _, hc, hb, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp => exact .project (evalExprN_of_fuseExpr_clean hc hb item) hp
  | _, .store x, _, _, _, _, hc, hb, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (evalExprN_of_fuseExpr_clean hc hb item)
  | _, .load x, _, _, _, _, hc, hb, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl => exact .load (evalExprN_of_fuseExpr_clean hc hb item) hl
  | _, .hint t x ch, _, _, _, _, hc, hb, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht => exact .hint (evalExprN_of_fuseExpr_clean hc hb item) ht
  | _, .neg x, _, _, _, _, hc, hb, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop => exact .neg (evalExprN_of_fuseExpr_clean hc hb item) hop
  | _, .binary op l r, _, _, _, _, hc, hb, ev => by
    simp only [isCleanNoU32, Bool.and_eq_true] at hc
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary el er hop =>
      exact .binary (evalExprN_of_fuseExpr_clean hc.1 hb el)
        (evalExprN_of_fuseExpr_clean hc.2 hb er) hop
  | _, .call nm ts xs, _, _, _, _, hc, hb, ev => by
    simp only [isCleanNoU32, Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [Peephole.fuseExpr, tryFuseCall_eq_none_of_clean hc.1, Option.getD_none,
      qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | call hlt items hcal => exact .call hlt (evalArgsN_of_fuseList_clean hc.2 hb items) hcal
  | env, .letValue p v b, locals, h, h', r, hc, hb, ev => by
    simp only [isCleanNoU32, Bool.and_eq_true] at hc
    obtain ⟨⟨hp, hv⟩, hcb⟩ := hc
    have hv' : isCleanNoU32 (Peephole.fuseExpr env v) = true := isCleanNoU32_fuseExpr env hv
    cases p with
    | bind nm =>
      simp only [Peephole.fuseExpr] at ev
      rw [tryFuseLet_of_clean hv'] at ev
      unfold Peephole.tryDropDeadConst at ev
      cases hce : Peephole.extractU32Const? env (Peephole.fuseExpr env v) with
      | none =>
        simp only [hce, Option.getD_none, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
          qualifyPat, Aiur.Generic.Pattern.map] at ev ⊢
        obtain ⟨w1, hm, evV, evB⟩ := evalExprN_let_bind_inv ev
        have hbEnv' : PeepEnvBound (Peephole.envRemove [nm] env) ((nm, w1) :: locals) :=
          peepEnvBound_append_remove (bs := [(nm, w1)]) hb rfl
        exact .letValue (bindings := [(nm, w1)]) (evalExprN_of_fuseExpr_clean hv hb evV)
          (by simp [World.matchPattern, matchPatternWith])
          (evalExprN_of_fuseExpr_clean hcb hbEnv' evB)
      | some k0 =>
        have hcb' : isCleanNoU32 (Peephole.fuseExpr ((nm, k0) :: Peephole.envRemove [nm] env) b) = true :=
          isCleanNoU32_fuseExpr _ hcb
        have hbEnv' : ∀ w1, PeepEnvBound ((nm, k0) :: Peephole.envRemove [nm] env) ((nm, w1) :: locals) := by
          intro w1 y ky hly
          by_cases hyn : y = nm
          · subst hyn; exact ⟨w1, by simp⟩
          · simp only [List.lookup, beq_false_of_ne hyn] at hly
            exact peepEnvBound_append_remove (bs := [(nm, w1)]) hb rfl y ky hly
        simp only [hce] at ev
        by_cases hfree : Peephole.occursFree nm (Peephole.fuseExpr ((nm, k0) :: Peephole.envRemove [nm] env) b) = false
        · simp only [hfree, Bool.not_false, ↓reduceIte, Option.getD_some] at ev
          have hvPure : ∃ w1, EvalExprN world d [] locals (qualifyExprF F (Peephole.fuseExpr env v)) h w1 h := by
            rcases extractU32Const?_of_clean hv' hce with ⟨c, hveq⟩ | ⟨y, hveq, hly⟩
            · rw [hveq]; exact ⟨.field (c : F), by simp [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .literal⟩
            · obtain ⟨vy, hvy⟩ := hb y k0 hly
              rw [hveq]; exact ⟨vy, by simp [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var hvy⟩
          obtain ⟨w1, evV'⟩ := hvPure
          have evV : EvalExprN world d [] locals (qualifyExprF F v) h w1 h :=
            evalExprN_of_fuseExpr_clean hv hb evV'
          have evB' : EvalExprN world d [] ((nm, w1) :: locals)
              (qualifyExprF F (Peephole.fuseExpr ((nm, k0) :: Peephole.envRemove [nm] env) b)) h r h' := by
            apply evalExprN_localsAgree hcb' _ ev
            intro x hx
            have hne : nm ≠ x := fun heq => by subst heq; rw [hx] at hfree; cases hfree
            simp [beq_false_of_ne hne]
          have evB : EvalExprN world d [] ((nm, w1) :: locals) (qualifyExprF F b) h r h' :=
            evalExprN_of_fuseExpr_clean hcb (hbEnv' w1) evB'
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            qualifyPat, Aiur.Generic.Pattern.map]
          exact .letValue (bindings := [(nm, w1)]) evV
            (by simp [World.matchPattern, matchPatternWith]) evB
        · have hft : Peephole.occursFree nm (Peephole.fuseExpr ((nm, k0) :: Peephole.envRemove [nm] env) b) = true :=
            Bool.eq_true_of_not_eq_false hfree
          simp only [hft, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_none,
            qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyPat, Aiur.Generic.Pattern.map] at ev ⊢
          obtain ⟨w1, hm, evV, evB⟩ := evalExprN_let_bind_inv ev
          exact .letValue (bindings := [(nm, w1)]) (evalExprN_of_fuseExpr_clean hv hb evV)
            (by simp [World.matchPattern, matchPatternWith])
            (evalExprN_of_fuseExpr_clean hcb (hbEnv' w1) evB)
    | literal _ | wildcard | tuple _ | array _ | construct _ _ _ =>
      simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with
      | letValue evV hm evB =>
        have hnames := matchPattern_names_of_simple hp hm
        exact .letValue (evalExprN_of_fuseExpr_clean hv hb evV) hm
          (evalExprN_of_fuseExpr_clean hcb (peepEnvBound_append_remove hb hnames) evB)
    | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _ | constructAs _ _ _ _ =>
      simp [isSimplePat] at hp
  | env, .matchValue s arms, locals, h, h', r, hc, hb, ev => by
    simp only [isCleanNoU32, Bool.and_eq_true] at hc
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      have evS' := evalExprN_of_fuseExpr_clean hc.1 hb evS
      have hselMap :
          ∀ (as : List (Lower.Pat × Lower.Expr)) (v : SourceValue F) (hm : Heap F)
            (bs : Environment F Nat) (bodyF : Aiur.Generic.Expr F),
            isCleanNoU32Arms as = true →
            SourceSemantics.selectArm world [] hm v
              ((Peephole.fuseArms env as).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
              .ok (some (bs, bodyF)) →
            ∃ p b, (p, b) ∈ as ∧
              bodyF = qualifyExprF F (Peephole.fuseExpr (Peephole.envRemove (Peephole.patBoundNames p) env) b) ∧
              world.matchPattern [] hm (qualifyPatF F p) v = .ok (some bs) ∧
              SourceSemantics.selectArm world [] hm v
                (as.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
                .ok (some (bs, qualifyExprF F b)) := by
        intro as v hm bs bodyF hca hsel0
        induction as with
        | nil => simp [Peephole.fuseArms, SourceSemantics.selectArm, pure, Except.pure] at hsel0
        | cons hd tl ih =>
          rcases hd with ⟨p, b⟩
          simp only [isCleanNoU32Arms, Bool.and_eq_true] at hca
          simp only [Peephole.fuseArms, List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hsel0 ⊢
          cases hmp : world.matchPattern [] hm (qualifyPatF F p) v with
          | error _ => simp [hmp] at hsel0
          | ok o =>
            cases o with
            | some bs' =>
              simp only [hmp, pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel0 ⊢
              obtain ⟨rfl, rfl⟩ := hsel0
              exact ⟨p, b, List.mem_cons_self, rfl, hmp, rfl, rfl⟩
            | none =>
              simp only [hmp] at hsel0 ⊢
              obtain ⟨p', b', hm', hbf, hmp', hs'⟩ := ih hca.2 hsel0
              exact ⟨p', b', List.mem_cons_of_mem _ hm', hbf, hmp', hs'⟩
      have hsel0 := hsel
      rw [map_qualifyArmsF] at hsel0
      obtain ⟨p, b, hmem, rfl, hmp, hselOrig⟩ := hselMap arms _ _ _ _ hc.2 hsel0
      have hpa := (isCleanNoU32Arms_iff.mp hc.2) (p, b) hmem
      have hnames := matchPattern_names_of_simple hpa.1 hmp
      have evB' := evalExprN_of_fuseExpr_clean hpa.2 (peepEnvBound_append_remove hb hnames) evB
      refine .matchValue evS' ?_ evB'
      rw [map_qualifyArmsF]
      exact hselOrig
termination_by _ e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hmem; simp only [Prod.mk.sizeOf_spec] at this; omega)

theorem evalArgsN_of_fuseList_clean {world : World F} {d : Nat} :
    ∀ {env : Peephole.ConstEnv} {xs : List Lower.Expr} {locals : Environment F Nat}
      {h h' : Heap F} {ws : List (SourceValue F)},
      isCleanNoU32List xs = true →
      PeepEnvBound env locals →
      EvalArgsN world d [] locals ((Peephole.fuseList env xs).map (qualifyExprF F)) h ws h' →
      EvalArgsN world d [] locals (xs.map (qualifyExprF F)) h ws h'
  | _, [], _, _, _, _, _, _, ev => by cases ev; exact .nil
  | env, a :: tl, _, _, _, _, hc, hb, ev => by
    simp only [isCleanNoU32List, Bool.and_eq_true] at hc
    simp only [Peephole.fuseList, List.map_cons] at ev
    cases ev with
    | cons hd rest =>
      exact .cons (evalExprN_of_fuseExpr_clean hc.1 hb hd)
        (evalArgsN_of_fuseList_clean hc.2 hb rest)
termination_by _ xs => sizeOf xs

end

/-- **Main Peephole Backward Simulation Theorem (`noU32Calls`)**:
for any clean non-`UInt32` expression `e`, an `EvalExprN` derivation of
`Peephole.rewriteExpr e` lifts to `EvalExprN` of `e` at identical depth `d` and heap `h'`. -/
theorem evalExprN_of_rewriteExpr_clean {world : World F} {d : Nat} {e : Lower.Expr}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hc : isCleanNoU32 e = true)
    (ev : EvalExprN world d [] locals (qualifyExprF F (Peephole.rewriteExpr e)) h r h') :
    EvalExprN world d [] locals (qualifyExprF F e) h r h' := by
  unfold Peephole.rewriteExpr at ev
  rw [lowerByteShifts_eq_self_of_clean [] (isCleanNoU32_fuseExpr [] hc)] at ev
  exact evalExprN_of_fuseExpr_clean hc (fun _ _ hl => by cases hl) ev

end EvalPeephole

end PeepholeSim

/-! ## Section 5: Certified `Nat`-Core Fragment, `ValOk`↔`Rep`, `TLowerM` Inversions & Cleanliness -/

section NatCoreAndInversions

/-- Canonical array reader used when invoking `Fir.Proof.Shape` soundness. -/
abbrev dummyEnc : Fir.Shape.ArrEnc := Fir.Shape.arrEnc

/-- Representations belonging to the certified `Nat`/enum/data/obj core fragment
(everything except multi-limb `.w32` and `.w64` words). -/
def isNatCoreRep : Rep → Bool
  | .irr | .nat _ | .w8 | .w16 | .enum _ | .data _ | .obj => true
  | .w32 | .w64 => false

/-- Every exported function's parameters accept arbitrary `< 2^56` naturals under `cert`. -/
def exportParamsOk (P : Program) (cert : ShapeCert) : Bool :=
  P.exports.all fun f =>
    match P.fun? f with
    | some fd => (fd.params.map Prod.fst).all fun p =>
        (Shape.natLt natLimit).le ((cert.fn f).var p)
    | none => true

mutual

def codeParamsNodup : Code → Bool
  | .bind _ _ k => codeParamsNodup k
  | .jp _ ps _ b k => allDistinct ps && codeParamsNodup b && codeParamsNodup k
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => true
  | .case _ alts d => altsParamsNodup alts && optParamsNodup d

def altsParamsNodup : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => codeParamsNodup b && altsParamsNodup rest

def optParamsNodup : Option Code → Bool
  | none => true
  | some c => codeParamsNodup c

end

/-- Every function and join point in `P` has pairwise-distinct parameter names. -/
def paramsNodup (P : Program) : Bool :=
  P.funList.all fun (_, fd) =>
    allDistinct (fd.params.map Prod.fst) && codeParamsNodup fd.body

/-- If both `Nat.zero` and `Nat.succ` are pinned in `P`, they have distinct keys. -/
def natPinsDistinct (P : Program) : Bool :=
  match P.known.natZero, P.known.natSucc with
  | some kz, some ks => kz != ks
  | _, _ => true

mutual

def codeNoWordPrims : Code → Bool
  | .bind _ r k =>
    (match r with | .prim op _ => !op.isWord | _ => true) && codeNoWordPrims k
  | .jp _ _ _ b k => codeNoWordPrims b && codeNoWordPrims k
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => true
  | .case _ alts d => altsNoWordPrims alts && optNoWordPrims d

def altsNoWordPrims : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => codeNoWordPrims b && altsNoWordPrims rest

def optNoWordPrims : Option Code → Bool
  | none => true
  | some c => codeNoWordPrims c

end

/-- No function in `P` invokes a fixed-width word primitive (`UInt8/16/32/64`). -/
def noWordPrims (P : Program) : Bool :=
  P.funList.all fun (_, fd) => codeNoWordPrims fd.body

mutual

def codeNatCoreReps (P : Program) (cert : ShapeCert) (feat : Features) (fsh : FunShapes) :
    Code → Bool
  | .bind x _ k =>
    isNatCoreRep (repOf P cert feat (fsh.var x)) && codeNatCoreReps P cert feat fsh k
  | .jp _ ps _ b k =>
    ps.all (fun p => isNatCoreRep (repOf P cert feat (fsh.var p))) &&
    codeNatCoreReps P cert feat fsh b &&
    codeNatCoreReps P cert feat fsh k
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => true
  | .case _ alts d =>
    altsNatCoreReps P cert feat fsh alts && optNatCoreReps P cert feat fsh d

def altsNatCoreReps (P : Program) (cert : ShapeCert) (feat : Features) (fsh : FunShapes) :
    List Alt → Bool
  | [] => true
  | .mk _ b :: rest =>
    codeNatCoreReps P cert feat fsh b && altsNatCoreReps P cert feat fsh rest

def optNatCoreReps (P : Program) (cert : ShapeCert) (feat : Features) (fsh : FunShapes) :
    Option Code → Bool
  | none => true
  | some c => codeNatCoreReps P cert feat fsh c

end

/-- Every constructor field in `cert.datas` lowers to a core representation. -/
def datasNatCoreReps (P : Program) (cert : ShapeCert) (feat : Features) : Bool :=
  cert.datas.all fun D =>
    D.ctors.all fun (_, fl) =>
      fl.all fun sh => isNatCoreRep (repOf P cert feat sh)

/-- Every function signature, binding, join parameter, and data field uses a core rep. -/
def natCoreRepsOk (P : Program) (cert : ShapeCert) : Bool :=
  let feat := scanFeatures P
  datasNatCoreReps P cert feat &&
  P.funList.all fun (f, fd) =>
    let fsh := cert.fn f
    isNatCoreRep (repOf P cert feat fsh.ret) &&
    (fd.params.map Prod.fst).all (fun p => isNatCoreRep (repOf P cert feat (fsh.var p))) &&
    codeNatCoreReps P cert feat fsh fd.body

/-- A binding `r` followed by `k` needs no branch narrowing: unless it is a `Nat` comparison
against a literal followed by a `case`, its arms and default check under the enclosing shapes
`fsh` (`Fir.Shape.CodeOk.caseNatBound` would otherwise check the matching arm under
`fsh.refineVar`, which the typed lowering does not use). -/
def bindNarrowFree (P : Program) (cert : ShapeCert) (fsh : FunShapes) : Rhs → Code → Bool
  | .prim op args, .case _ alts d =>
    (Fir.Shape.natBoundOfPrim op args).isNone ||
      (Fir.Shape.altsOk P cert fsh alts && Fir.Shape.optOk P cert fsh d)
  | _, _ => true

mutual

/-- Every binding of the code needs no branch narrowing (`bindNarrowFree`). -/
def codeNarrowFree (P : Program) (cert : ShapeCert) (fsh : FunShapes) : Code → Bool
  | .bind _ r k => bindNarrowFree P cert fsh r k && codeNarrowFree P cert fsh k
  | .jp _ _ _ b k => codeNarrowFree P cert fsh b && codeNarrowFree P cert fsh k
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => true
  | .case _ alts d => altsNarrowFree P cert fsh alts && optNarrowFree P cert fsh d

def altsNarrowFree (P : Program) (cert : ShapeCert) (fsh : FunShapes) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => codeNarrowFree P cert fsh b && altsNarrowFree P cert fsh rest

def optNarrowFree (P : Program) (cert : ShapeCert) (fsh : FunShapes) : Option Code → Bool
  | none => true
  | some c => codeNarrowFree P cert fsh c

end

/-- **The typed lowering refuses branch narrowing.** No function body needs
`Fir.Shape.CodeOk.caseNatBound`: every arm of a `Nat` comparison against a literal checks under
the function's own shapes. -/
def noNatBoundNarrowing (P : Program) (cert : ShapeCert) : Bool :=
  P.funList.all fun (f, fd) => codeNarrowFree P cert (cert.fn f) fd.body

/-- Under `codeNarrowFree`, a checked binding is checked by `CodeOk.bind`'s premises. -/
theorem codeOk_bind_inv_of_narrowFree {P : Program} {cert : ShapeCert} {fsh : FunShapes}
    {x : Var} {r : Rhs} {k : Code} (h : CodeOk P cert fsh (.bind x r k))
    (hn : codeNarrowFree P cert fsh (.bind x r k) = true) :
    RhsOk P cert fsh r (fsh.var x) ∧ CodeOk P cert fsh k := by
  cases h with
  | bind hr hk => exact ⟨hr, hk⟩
  | caseNatBound hfact _ _ hr _ _ =>
    simp only [codeNarrowFree, bindNarrowFree, hfact, Option.isNone_some, Bool.false_or,
      Bool.and_eq_true] at hn
    exact ⟨hr, .case (Fir.Proof.Shape.altsOk_sound P cert fsh _ hn.1.1)
      (Fir.Proof.Shape.optOk_sound P cert fsh _ hn.1.2)⟩

theorem codeNarrowFree_bind {P : Program} {cert : ShapeCert} {fsh : FunShapes}
    {x : Var} {r : Rhs} {k : Code} (h : codeNarrowFree P cert fsh (.bind x r k) = true) :
    codeNarrowFree P cert fsh k = true := by
  simp only [codeNarrowFree, Bool.and_eq_true] at h
  exact h.2

theorem codeNarrowFree_jp {P : Program} {cert : ShapeCert} {fsh : FunShapes}
    {j : JoinId} {ps : List Var} {isRec : Bool} {b k : Code}
    (h : codeNarrowFree P cert fsh (.jp j ps isRec b k) = true) :
    codeNarrowFree P cert fsh b = true ∧ codeNarrowFree P cert fsh k = true := by
  simpa only [codeNarrowFree, Bool.and_eq_true] using h

theorem codeNarrowFree_case {P : Program} {cert : ShapeCert} {fsh : FunShapes}
    {x : Var} {alts : List Alt} {d : Option Code}
    (h : codeNarrowFree P cert fsh (.case x alts d) = true) :
    altsNarrowFree P cert fsh alts = true ∧ optNarrowFree P cert fsh d = true := by
  simpa only [codeNarrowFree, Bool.and_eq_true] using h

/-- **Checkable predicate for the certified typed `Nat`/enum/data/obj core fragment**
(without the flat `Nat`-only export-parameter requirement `exportParamsOk`, so structured
entrypoints share the full internal-function backward simulation). -/
def coreProgram (P : Program) (cert : ShapeCert) : Bool :=
  Fir.Shape.check P cert &&
  paramsNodup P &&
  natPinsDistinct P &&
  noWordPrims P &&
  !(scanFeatures P).usesW32 &&
  natCoreRepsOk P cert &&
  noNatBoundNarrowing P cert

/-- **Checkable predicate for the certified typed `Nat`/enum/data/obj core fragment
with flat `Nat` export parameters.**
Satisfied by every K1 benchmark (`fib`, `sum-loop`, `ackermann`, `tak`, `gcd`,
`collatz`, `prime-count`, `even-odd`, `sfib`) and `P2Test.entry` under
`TypedRep.inferCheckedShapes`. -/
def natCoreProgram (P : Program) (cert : ShapeCert) : Bool :=
  coreProgram P cert &&
  exportParamsOk P cert

/-! ### Projections from `coreProgram` and `natCoreProgram` -/

theorem coreProgram_checked {P : Program} {cert : ShapeCert}
    (h : coreProgram P cert = true) : Checked P cert := by
  simp only [coreProgram, Bool.and_eq_true] at h
  exact Fir.Proof.Shape.check_checked h.1.1.1.1.1.1

theorem coreProgram_paramsNodup {P : Program} {cert : ShapeCert}
    (h : coreProgram P cert = true) : paramsNodup P = true := by
  simp only [coreProgram, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.2

theorem coreProgram_natPinsDistinct {P : Program} {cert : ShapeCert}
    (h : coreProgram P cert = true) : natPinsDistinct P = true := by
  simp only [coreProgram, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

theorem coreProgram_noWordPrims {P : Program} {cert : ShapeCert}
    (h : coreProgram P cert = true) : noWordPrims P = true := by
  simp only [coreProgram, Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem coreProgram_not_usesW32 {P : Program} {cert : ShapeCert}
    (h : coreProgram P cert = true) : (scanFeatures P).usesW32 = false := by
  simp only [coreProgram, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.2

theorem coreProgram_natCoreRepsOk {P : Program} {cert : ShapeCert}
    (h : coreProgram P cert = true) : natCoreRepsOk P cert = true := by
  simp only [coreProgram, Bool.and_eq_true] at h
  exact h.1.2

theorem coreProgram_datasNatCoreReps {P : Program} {cert : ShapeCert}
    (h : coreProgram P cert = true) :
    datasNatCoreReps P cert (scanFeatures P) = true := by
  have hr := coreProgram_natCoreRepsOk h
  simp only [natCoreRepsOk, Bool.and_eq_true] at hr
  exact hr.1

theorem natCoreProgram_coreProgram {P : Program} {cert : ShapeCert}
    (h : natCoreProgram P cert = true) : coreProgram P cert = true := by
  simp only [natCoreProgram, Bool.and_eq_true] at h
  exact h.1

theorem coreProgram_noNatBoundNarrowing {P : Program} {cert : ShapeCert}
    (h : coreProgram P cert = true) : noNatBoundNarrowing P cert = true := by
  simp only [coreProgram, Bool.and_eq_true] at h
  exact h.2

theorem natCoreProgram_checked {P : Program} {cert : ShapeCert}
    (h : natCoreProgram P cert = true) : Checked P cert :=
  coreProgram_checked (natCoreProgram_coreProgram h)

theorem natCoreProgram_exportParamsOk {P : Program} {cert : ShapeCert}
    (h : natCoreProgram P cert = true) : exportParamsOk P cert = true := by
  simp only [natCoreProgram, Bool.and_eq_true] at h
  exact h.2

theorem natCoreProgram_paramsNodup {P : Program} {cert : ShapeCert}
    (h : natCoreProgram P cert = true) : paramsNodup P = true :=
  coreProgram_paramsNodup (natCoreProgram_coreProgram h)

theorem natCoreProgram_natPinsDistinct {P : Program} {cert : ShapeCert}
    (h : natCoreProgram P cert = true) : natPinsDistinct P = true :=
  coreProgram_natPinsDistinct (natCoreProgram_coreProgram h)

theorem natCoreProgram_noWordPrims {P : Program} {cert : ShapeCert}
    (h : natCoreProgram P cert = true) : noWordPrims P = true :=
  coreProgram_noWordPrims (natCoreProgram_coreProgram h)

theorem natCoreProgram_not_usesW32 {P : Program} {cert : ShapeCert}
    (h : natCoreProgram P cert = true) : (scanFeatures P).usesW32 = false :=
  coreProgram_not_usesW32 (natCoreProgram_coreProgram h)

theorem natCoreProgram_natCoreRepsOk {P : Program} {cert : ShapeCert}
    (h : natCoreProgram P cert = true) : natCoreRepsOk P cert = true :=
  coreProgram_natCoreRepsOk (natCoreProgram_coreProgram h)

theorem natCoreProgram_datasNatCoreReps {P : Program} {cert : ShapeCert}
    (h : natCoreProgram P cert = true) :
    datasNatCoreReps P cert (scanFeatures P) = true :=
  coreProgram_datasNatCoreReps (natCoreProgram_coreProgram h)

theorem datasNatCoreReps_field {P : Program} {cert : ShapeCert} {feat : Features}
    (h : datasNatCoreReps P cert feat = true) {d : Nat} {D : DataDecl CtorKey}
    (hD : cert.data? d = some D) {c : CtorKey} {fl : List Shape}
    (hc : (c, fl) ∈ D.ctors) {sh : Shape} (hsh : sh ∈ fl) :
    isNatCoreRep (repOf P cert feat sh) = true := by
  have hmemD : D ∈ cert.datas := List.mem_of_getElem? hD
  have h1 := List.all_eq_true.mp h D hmemD
  have h2 := List.all_eq_true.mp h1 (c, fl) hc
  exact List.all_eq_true.mp h2 sh hsh

theorem funList_mem_of_fun? {P : Program} {f : FunId} {fd : Fun}
    (hfun : P.fun? f = some fd) (hsz : f < P.size) : (f, fd) ∈ P.funList := by
  simp only [Fir.Program.funList, List.mem_filterMap, List.mem_range]
  exact ⟨f, hsz, by simp [hfun]⟩

theorem coreProgram_funInfo {P : Program} {cert : ShapeCert}
    (h : coreProgram P cert = true) {f : FunId} {fd : Fun}
    (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    (fd.params.map Prod.fst).Nodup ∧
    codeParamsNodup fd.body = true ∧
    codeNoWordPrims fd.body = true ∧
    isNatCoreRep (repOf P cert (scanFeatures P) (cert.fn f).ret) = true ∧
    (∀ p ∈ fd.params.map Prod.fst,
      isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn f).var p)) = true) ∧
    codeNatCoreReps P cert (scanFeatures P) (cert.fn f) fd.body = true := by
  have hmem := funList_mem_of_fun? hfun hsz
  have hpn := List.all_eq_true.mp (coreProgram_paramsNodup h) (f, fd) hmem
  simp only [Bool.and_eq_true] at hpn
  have hnw := List.all_eq_true.mp (coreProgram_noWordPrims h) (f, fd) hmem
  have hr := coreProgram_natCoreRepsOk h
  simp only [natCoreRepsOk, Bool.and_eq_true] at hr
  have hfr := List.all_eq_true.mp hr.2 (f, fd) hmem
  simp only [Bool.and_eq_true] at hfr
  exact ⟨(Lower.allDistinct_iff_nodup _).mp hpn.1, hpn.2, hnw,
    hfr.1.1, fun p hp => List.all_eq_true.mp hfr.1.2 p hp, hfr.2⟩

theorem natCoreProgram_funInfo {P : Program} {cert : ShapeCert}
    (h : natCoreProgram P cert = true) {f : FunId} {fd : Fun}
    (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    (fd.params.map Prod.fst).Nodup ∧
    codeParamsNodup fd.body = true ∧
    codeNoWordPrims fd.body = true ∧
    isNatCoreRep (repOf P cert (scanFeatures P) (cert.fn f).ret) = true ∧
    (∀ p ∈ fd.params.map Prod.fst,
      isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn f).var p)) = true) ∧
    codeNatCoreReps P cert (scanFeatures P) (cert.fn f) fd.body = true :=
  coreProgram_funInfo (natCoreProgram_coreProgram h) hfun hsz

theorem coreProgram_codeNarrowFree {P : Program} {cert : ShapeCert}
    (h : coreProgram P cert = true) {f : FunId} {fd : Fun}
    (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    codeNarrowFree P cert (cert.fn f) fd.body = true :=
  List.all_eq_true.mp (coreProgram_noNatBoundNarrowing h) (f, fd) (funList_mem_of_fun? hfun hsz)

theorem natCoreProgram_exportParam_le {P : Program} {cert : ShapeCert}
    (h : natCoreProgram P cert = true) {i : Nat} {f : FunId} {fd : Fun}
    (hexp : P.exports[i]? = some f) (hfun : P.fun? f = some fd) :
    ∀ p ∈ fd.params.map Prod.fst, (Shape.natLt natLimit).le ((cert.fn f).var p) = true := by
  have hmem : f ∈ P.exports := List.mem_of_getElem? hexp
  have hall := List.all_eq_true.mp (natCoreProgram_exportParamsOk h) f hmem
  simp only [hfun] at hall
  intro p hp
  exact List.all_eq_true.mp hall p hp

/-! ### `ValOk` ↔ `repOf` Bridge Lemmas -/

theorem valOk_nat_bound {P : Program} {cert : ShapeCert} {feat : Features}
    {s : Shape} {b n : Nat}
    (hrep : repOf P cert feat s = .nat b)
    (hok : ValOk cert dummyEnc s (.lit (.nat n)))
    (hlt : n < natLimit) :
    n < min b natLimit := by
  cases s with
  | nat =>
    simp only [repOf, Rep.nat.injEq] at hrep
    subst hrep; omega
  | natLt a =>
    simp only [repOf] at hrep
    split at hrep
    · cases hrep
    · split at hrep
      · cases hrep
      · split at hrep
        · cases hrep
          obtain ⟨m, heq, hm⟩ := Fir.Proof.Shape.valOk_natLt_inv hok
          cases heq; omega
        · cases hrep; omega
  | «enum» ind => simp only [repOf] at hrep; split at hrep <;> cases hrep
  | data d => simp only [repOf] at hrep; split at hrep <;> cases hrep
  | word w => cases w <;> simp [repOf] at hrep
  | irr | any | «fn» _ _ | inter _ _ | arr _ _ => simp [repOf] at hrep

theorem valOk_w8_bound {P : Program} {cert : ShapeCert} {feat : Features}
    {s : Shape} {v : Fir.Val}
    (hrep : repOf P cert feat s = .w8)
    (hok : ValOk cert dummyEnc s v) :
    ∃ n < 256, v = .lit (.nat n) := by
  cases s with
  | word w =>
    cases w <;> simp [repOf] at hrep
    obtain ⟨n, rfl, hn⟩ := Fir.Proof.Shape.valOk_word_inv hok
    exact ⟨n, hn, rfl⟩
  | natLt a =>
    simp only [repOf] at hrep
    split at hrep
    · cases hrep
    · split at hrep
      · cases hrep
      · split at hrep <;> cases hrep
  | «enum» ind => simp only [repOf] at hrep; split at hrep <;> cases hrep
  | data d => simp only [repOf] at hrep; split at hrep <;> cases hrep
  | irr | nat | any | «fn» _ _ | inter _ _ | arr _ _ => simp [repOf] at hrep

theorem valOk_w16_bound {P : Program} {cert : ShapeCert} {feat : Features}
    {s : Shape} {v : Fir.Val}
    (hrep : repOf P cert feat s = .w16)
    (hok : ValOk cert dummyEnc s v) :
    ∃ n < 65536, v = .lit (.nat n) := by
  cases s with
  | word w =>
    cases w <;> simp [repOf] at hrep
    obtain ⟨n, rfl, hn⟩ := Fir.Proof.Shape.valOk_word_inv hok
    exact ⟨n, hn, rfl⟩
  | natLt a =>
    simp only [repOf] at hrep
    split at hrep
    · cases hrep
    · split at hrep
      · cases hrep
      · split at hrep <;> cases hrep
  | «enum» ind => simp only [repOf] at hrep; split at hrep <;> cases hrep
  | data d => simp only [repOf] at hrep; split at hrep <;> cases hrep
  | irr | nat | any | «fn» _ _ | inter _ _ | arr _ _ => simp [repOf] at hrep

theorem valOk_irr_inv {P : Program} {cert : ShapeCert} {feat : Features}
    {s : Shape} {v : Fir.Val}
    (hrep : repOf P cert feat s = .irr)
    (hok : ValOk cert dummyEnc s v) :
    v = .erased := by
  cases s with
  | irr => cases hok; rfl
  | natLt a =>
    simp only [repOf] at hrep
    split at hrep
    · cases hrep
    · split at hrep
      · cases hrep
      · split at hrep <;> cases hrep
  | «enum» ind => simp only [repOf] at hrep; split at hrep <;> cases hrep
  | data d => simp only [repOf] at hrep; split at hrep <;> cases hrep
  | word w => cases w <;> simp [repOf] at hrep
  | nat | any | «fn» _ _ | inter _ _ | arr _ _ => simp [repOf] at hrep

theorem valOk_enum_inv {P : Program} {cert : ShapeCert} {feat : Features}
    {s : Shape} {ind : Src.CId} {v : Fir.Val}
    (hrep : repOf P cert feat s = .enum ind)
    (hok : ValOk cert dummyEnc s v) :
    validEnum P cert ind = true ∧
    ∃ ks c, cert.enum? ind = some ks ∧ c.key ∈ ks ∧ v = .ctor c [] := by
  cases s with
  | «enum» ind' =>
    simp only [repOf] at hrep
    split at hrep
    · rename_i hval
      cases hrep
      cases hok with
      | «enum» he hmem => exact ⟨hval, _, _, he, hmem, rfl⟩
    · cases hrep
  | natLt a =>
    simp only [repOf] at hrep
    split at hrep
    · cases hrep
    · split at hrep
      · cases hrep
      · split at hrep <;> cases hrep
  | data d => simp only [repOf] at hrep; split at hrep <;> cases hrep
  | word w => cases w <;> simp [repOf] at hrep
  | irr | nat | any | «fn» _ _ | inter _ _ | arr _ _ => simp [repOf] at hrep

theorem valOk_data_inv {P : Program} {cert : ShapeCert} {feat : Features}
    {s : Shape} {d : Nat} {v : Fir.Val}
    (hrep : repOf P cert feat s = .data d)
    (hok : ValOk cert dummyEnc s v) :
    validData P cert d = true ∧
    ∃ D c fl fs, cert.data? d = some D ∧ (c.key, fl) ∈ D.ctors ∧
      ValsOk cert dummyEnc fl fs ∧ v = .ctor c fs := by
  cases s with
  | data d' =>
    simp only [repOf] at hrep
    split at hrep
    · rename_i hval
      cases hrep
      cases hok with
      | data hD hmem hfs => exact ⟨hval, _, _, _, _, hD, hmem, hfs, rfl⟩
    · cases hrep
  | natLt a =>
    simp only [repOf] at hrep
    split at hrep
    · cases hrep
    · split at hrep
      · cases hrep
      · split at hrep <;> cases hrep
  | «enum» ind => simp only [repOf] at hrep; split at hrep <;> cases hrep
  | word w => cases w <;> simp [repOf] at hrep
  | irr | nat | any | «fn» _ _ | inter _ _ | arr _ _ => simp [repOf] at hrep

theorem valOk_fieldNat_bound {P : Program} {cert : ShapeCert} {feat : Features}
    {s : Shape} {n : Nat}
    (hfn : (repOf P cert feat s).isFieldNat = true)
    (hok : ValOk cert dummyEnc s (.lit (.nat n)))
    (hlt : n < natLimit) :
    n < (repOf P cert feat s).fieldBound := by
  cases hrep : repOf P cert feat s with
  | nat b => exact valOk_nat_bound hrep hok hlt
  | w8 =>
    obtain ⟨m, hm, heq⟩ := valOk_w8_bound hrep hok
    cases heq; exact hm
  | w16 =>
    obtain ⟨m, hm, heq⟩ := valOk_w16_bound hrep hok
    cases heq; exact hm
  | irr | w32 | w64 | «enum» _ | data _ | obj => simp [hrep, Rep.isFieldNat] at hfn

/-! ### `TState` Monotonicity and Public Mirrors of Private `TypedLower` Helpers -/

/-- State monotonicity for non-lifting `TLowerM` steps (`lifted` unchanged). -/
structure TStateLe (s₁ s₂ : TState) : Prop where
  nextLocal : s₁.nextLocal ≤ s₂.nextLocal
  nextJp : s₁.nextJp ≤ s₂.nextJp
  lifted : s₂.lifted = s₁.lifted
  demand : DemandLe s₁.demand s₂.demand

theorem TStateLe.refl (s : TState) : TStateLe s s where
  nextLocal := Nat.le_refl _
  nextJp := Nat.le_refl _
  lifted := rfl
  demand := DemandLe.refl _

theorem TStateLe.trans {s₁ s₂ s₃ : TState} (h1 : TStateLe s₁ s₂) (h2 : TStateLe s₂ s₃) :
    TStateLe s₁ s₃ where
  nextLocal := Nat.le_trans h1.nextLocal h2.nextLocal
  nextJp := Nat.le_trans h1.nextJp h2.nextJp
  lifted := h2.lifted.trans h1.lifted
  demand := h1.demand.trans h2.demand

/-- General state monotonicity for `tCodeE`/`tAltsE`/`tOptE` (`lifted` grows monotonically). -/
structure TCodeStateLe (s₁ s₂ : TState) : Prop where
  nextLocal : s₁.nextLocal ≤ s₂.nextLocal
  nextJp : s₁.nextJp ≤ s₂.nextJp
  lifted : ∀ g ∈ s₁.lifted, g ∈ s₂.lifted
  demand : DemandLe s₁.demand s₂.demand

theorem TCodeStateLe.refl (s : TState) : TCodeStateLe s s where
  nextLocal := Nat.le_refl _
  nextJp := Nat.le_refl _
  lifted _ h := h
  demand := DemandLe.refl _

theorem TCodeStateLe.trans {s₁ s₂ s₃ : TState} (h1 : TCodeStateLe s₁ s₂) (h2 : TCodeStateLe s₂ s₃) :
    TCodeStateLe s₁ s₃ where
  nextLocal := Nat.le_trans h1.nextLocal h2.nextLocal
  nextJp := Nat.le_trans h1.nextJp h2.nextJp
  lifted g hg := h2.lifted g (h1.lifted g hg)
  demand := h1.demand.trans h2.demand

theorem TStateLe.toCodeLe {s₁ s₂ : TState} (h : TStateLe s₁ s₂) : TCodeStateLe s₁ s₂ where
  nextLocal := h.nextLocal
  nextJp := h.nextJp
  lifted _ hg := h.lifted ▸ hg
  demand := h.demand

/-- Public mirror of `TypedLower.tBindVm`. -/
def bindTVm (vm : TVarMap) : List Var → List (String × Rep) → TVarMap
  | x :: xs, nr :: nrs => bindTVm ((x, nr) :: vm) xs nrs
  | _, _ => vm

/-- Public mirror of `TypedLower.constSubMatch`. -/
def constSubMatchE (xExpr : Lower.Expr) (k : Nat) : Lower.Expr :=
  let zeroArms := (List.range k).map fun i => (.literal i, litE 0)
  matchE xExpr (zeroArms ++ [(.wildcard, subE xExpr (litE k))])

/-- An expression of the unsatisfiable trap shape `let _ = assertEq 0 1; dv`. -/
def isTrapExpr (e : Lower.Expr) : Prop :=
  ∃ msg dv, e = seqE (.builtin (.assertEq (assertion msg)) [litE 0, litE 1]) dv

theorem evalExprN_of_isTrapExpr {F : Type} [Field F] [DecidableEq F]
    {world : World F} {d : Nat} {locals : Environment F Nat}
    {e : Lower.Expr} {h h' : Heap F} {r : SourceValue F}
    (ht : isTrapExpr e)
    (ev : EvalExprN world d [] locals (qualifyExprF F e) h r h') : False := by
  obtain ⟨msg, dv, rfl⟩ := ht
  exact evalExprN_assert01_elim ev

theorem mem_mapM_stateT {α β : Type} {f : α → TLowerM β} :
    ∀ {xs : List α} {st st' : TState} {ys : List β},
      (∀ a ∈ xs, ∀ s b s', f a s = .ok (b, s') → TStateLe s s') →
      xs.mapM (m := TLowerM) f st = .ok (ys, st') →
      TStateLe st st' ∧ ys.length = xs.length ∧
      ∀ a ∈ xs, ∃ b st1 st2, b ∈ ys ∧ f a st1 = .ok (b, st2) ∧
        TStateLe st st1 ∧ TStateLe st2 st'
  | [], st, st', ys, _, h => by
    simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨TStateLe.refl _, rfl, fun _ hm => by cases hm⟩
  | a :: tl, st, st', ys, hle, h => by
    have hcons : (a :: tl).mapM (m := TLowerM) f st =
        (do let b ← f a; let bs ← tl.mapM (m := TLowerM) f; pure (b :: bs)) st := by
      simp [List.mapM_cons]
    rw [hcons] at h
    simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure] at h
    cases h1 : f a st with
    | error _ => simp [h1] at h
    | ok r1 =>
      rcases r1 with ⟨b, st1⟩
      simp only [h1] at h
      cases h2 : tl.mapM (m := TLowerM) f st1 with
      | error _ => simp [h2] at h
      | ok r2 =>
        rcases r2 with ⟨bs, st2⟩
        simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hle1 := hle a List.mem_cons_self st b st1 h1
        obtain ⟨hle2, hlen, hall⟩ :=
          mem_mapM_stateT (fun x hx => hle x (List.mem_cons_of_mem _ hx)) h2
        refine ⟨hle1.trans hle2, by simp [hlen], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact ⟨b, st, st1, List.mem_cons_self, h1, TStateLe.refl _, hle2⟩
        · obtain ⟨y, s1, s2, hym, hfy, hs1, hs2⟩ := hall x htl
          exact ⟨y, s1, s2, List.mem_cons_of_mem _ hym, hfy, hle1.trans hs1, hs2⟩

private theorem getElem?_mapM_stateT {α β : Type} {f : α → TLowerM β} :
    ∀ {xs : List α} {st st' : TState} {ys : List β},
      (∀ a ∈ xs, ∀ s b s', f a s = .ok (b, s') → TStateLe s s') →
      xs.mapM (m := TLowerM) f st = .ok (ys, st') →
      ∀ (i : Nat) (a : α), xs[i]? = some a →
        ∃ b st1 st2, ys[i]? = some b ∧ f a st1 = .ok (b, st2) ∧
          TStateLe st st1 ∧ TStateLe st2 st'
  | [], _, _, _, _, _, _, _, hx => by simp at hx
  | a :: tl, st, st', ys, hle, h, i, x, hx => by
    have hcons : (a :: tl).mapM (m := TLowerM) f st =
        (do let b ← f a; let bs ← tl.mapM (m := TLowerM) f; pure (b :: bs)) st := by
      simp [List.mapM_cons]
    rw [hcons] at h
    simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure] at h
    cases h1 : f a st with
    | error _ => simp [h1] at h
    | ok r1 =>
      rcases r1 with ⟨b, st1⟩
      simp only [h1] at h
      cases h2 : tl.mapM (m := TLowerM) f st1 with
      | error _ => simp [h2] at h
      | ok r2 =>
        rcases r2 with ⟨bs, st2⟩
        simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hle1 := hle a List.mem_cons_self st b st1 h1
        have hleTl := fun x hx => hle x (List.mem_cons_of_mem _ hx)
        obtain ⟨hle2, _, _⟩ := mem_mapM_stateT hleTl h2
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx
          exact ⟨b, st, st1, rfl, h1, TStateLe.refl _, hle2⟩
        | succ i' =>
          simp only [List.getElem?_cons_succ] at hx ⊢
          obtain ⟨y, s1, s2, hy, hfy, hs1, hs2⟩ := getElem?_mapM_stateT hleTl h2 i' x hx
          exact ⟨y, s1, s2, hy, hfy, hle1.trans hs1, hs2⟩

/-! ### Reusable Polymorphic Unlock Lemmas for Private `TypedLower` Helpers -/

private theorem freshLocals_poly
    (fFL : Nat → TLowerM (List String))
    (h0 : ∀ st, fFL 0 st = .ok ([], st))
    (hS : ∀ n st, fFL (n + 1) st =
      (fFL n { st with nextLocal := st.nextLocal + 1 }).bind fun (t, s') =>
        .ok (localName st.nextLocal :: t, s')) :
    ∀ n st, fFL n st =
      .ok ((List.range n).map (fun i => localName (st.nextLocal + i)),
        { st with nextLocal := st.nextLocal + n }) := by
  intro n
  induction n with
  | zero => intro st; simpa using h0 st
  | succ n ih =>
    intro st
    rw [hS, ih]
    simp only [Except.bind, Except.ok.injEq, Prod.mk.injEq, TState.mk.injEq, and_true]
    constructor
    · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp [Nat.add_assoc, Nat.add_comm 1 i]
    · omega

private theorem bindTVm_poly
    (fBV : TVarMap → List Var → List (String × Rep) → TVarMap)
    (hCons : ∀ vm x xs nr nrs, fBV vm (x :: xs) (nr :: nrs) = fBV ((x, nr) :: vm) xs nrs)
    (hNil1 : ∀ vm nrs, fBV vm [] nrs = vm)
    (hNil2 : ∀ vm x xs, fBV vm (x :: xs) [] = vm) :
    ∀ vm ps nrs, fBV vm ps nrs = bindTVm vm ps nrs := by
  intro vm ps
  induction ps generalizing vm with
  | nil => intro nrs; exact hNil1 vm nrs
  | cons x xs ih =>
    intro nrs
    cases nrs with
    | nil => exact hNil2 vm x xs
    | cons nr nrs =>
      rw [hCons, ih]
      rfl

private theorem markRep_poly
    (fMR : Rep → TLowerM Unit)
    (hObj : ∀ st, fMR .obj st = .ok ((), { st with demand := { st.demand with needObj := true } }))
    (hW64 : ∀ st, fMR .w64 st = .ok ((), { st with demand := { st.demand with needU64Bitwise := true } }))
    (hOther : ∀ r st, r ≠ .obj → r ≠ .w64 → fMR r st = .ok ((), st)) :
    ∀ r st, ∃ st', fMR r st = .ok ((), st') ∧
      st'.nextLocal = st.nextLocal ∧ st'.nextJp = st.nextJp ∧
      st'.lifted = st.lifted ∧ DemandLe st.demand st'.demand := by
  intro r st
  cases r with
  | obj =>
    exact ⟨_, hObj st, rfl, rfl, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩
  | w64 =>
    exact ⟨_, hW64 st, rfl, rfl, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩
  | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ =>
    exact ⟨st, hOther _ st (by simp) (by simp), rfl, rfl, rfl, DemandLe.refl _⟩

private theorem forIn_markRep_poly {α : Type} (g : α → Rep)
    (fMR : Rep → TLowerM Unit)
    (hMR : ∀ r st, ∃ st', fMR r st = .ok ((), st') ∧
      st'.nextLocal = st.nextLocal ∧ st'.nextJp = st.nextJp ∧
      st'.lifted = st.lifted ∧ DemandLe st.demand st'.demand) :
    ∀ (xs : List α) (st : TState),
      ∃ st',
        (forIn xs PUnit.unit (fun x _ => StateT.bind (fMR (g x)) fun _ =>
          StateT.pure (ForInStep.yield PUnit.unit)) : TLowerM PUnit) st = .ok (PUnit.unit, st') ∧
        st'.nextLocal = st.nextLocal ∧ st'.nextJp = st.nextJp ∧
        st'.lifted = st.lifted ∧ DemandLe st.demand st'.demand
  | [], st => ⟨st, rfl, rfl, rfl, rfl, DemandLe.refl _⟩
  | x :: xs, st => by
    obtain ⟨st1, h1, hnl1, hnj1, hlf1, hd1⟩ := hMR (g x) st
    obtain ⟨st2, h2, hnl2, hnj2, hlf2, hd2⟩ := forIn_markRep_poly g fMR hMR xs st1
    refine ⟨st2, ?_, hnl2.trans hnl1, hnj2.trans hnj1, hlf2.trans hlf1, hd1.trans hd2⟩
    simp only [forIn, List.forIn'_cons, bind, StateT.bind, StateT.pure, Except.bind, h1]
    exact h2

private theorem dedupByFst_spec :
    ∀ (xs acc : List (String × Rep)),
      (acc.map Prod.fst).Nodup →
      let res := xs.foldl (init := acc) fun a p => if a.any (·.1 == p.1) then a else a ++ [p]
      (res.map Prod.fst).Nodup ∧ (∀ p ∈ res, p ∈ acc ∨ p ∈ xs)
  | [], acc, hnd => ⟨hnd, fun _ hp => Or.inl hp⟩
  | p :: xs, acc, hnd => by
    simp only [List.foldl_cons]
    by_cases hany : acc.any (·.1 == p.1) = true
    · simp only [hany, ↓reduceIte]
      obtain ⟨hnd', hmem⟩ := dedupByFst_spec xs acc hnd
      exact ⟨hnd', fun q hq => (hmem q hq).imp id (List.mem_cons_of_mem p)⟩
    · simp only [hany, Bool.false_eq_true, ↓reduceIte]
      have hni : p.1 ∉ acc.map Prod.fst := by
        intro hm
        obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hm
        exact hany (List.any_eq_true.mpr ⟨q, hq, by simp [hqp]⟩)
      have hnd1 : ((acc ++ [p]).map Prod.fst).Nodup := by
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hnd, List.nodup_singleton _, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        intro heq; subst heq; exact hni ha
      obtain ⟨hnd', hmem⟩ := dedupByFst_spec xs (acc ++ [p]) hnd1
      refine ⟨hnd', fun q hq => ?_⟩
      rcases hmem q hq with h1 | h2
      · rcases List.mem_append.mp h1 with ha | hp'
        · exact Or.inl ha
        · simp only [List.mem_singleton] at hp'; subst hp'; exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem p h2)

private theorem collectJpCaptures_poly
    (fCap : TVarMap → List TJEntry → List Var → JoinId → Bool → Code → Bool → List (String × Rep))
    (fFree : TVarMap → List Var → List (JoinId × List String) → Code → List String)
    (hDef : ∀ (vm : TVarMap) (jenv : List TJEntry) (ps : List Var) (j : JoinId)
        (isRec : Bool) (body : Code) (fc : Bool),
      fCap vm jenv ps j isRec body fc =
        let allScope : List (String × Rep) :=
          ((vm.map fun (p : Var × String × Rep) => p.2) ++ jenv.flatMap TJEntry.capVars).foldl (init := [])
            fun (acc : List (String × Rep)) (p : String × Rep) => if acc.any (·.1 == p.1) then acc else acc ++ [p]
        if !fc then allScope
        else
          let initJmap :=
            let base := jenv.map fun (je : TJEntry) => (je.id, je.capVars.map Prod.fst)
            if isRec then (j, []) :: base else base
          let needed := fFree vm ps initJmap body
          allScope.filter fun (p : String × Rep) => needed.contains p.1) :
    ∀ vm jenv ps j isRec body fc,
      ((fCap vm jenv ps j isRec body fc).map Prod.fst).Nodup ∧
      ∀ p ∈ fCap vm jenv ps j isRec body fc,
        p ∈ (vm.map fun (q : Var × String × Rep) => q.2) ++ jenv.flatMap TJEntry.capVars := by
  intro vm jenv ps j isRec body fc
  rw [hDef]
  set src := (vm.map fun (q : Var × String × Rep) => q.2) ++ jenv.flatMap TJEntry.capVars
  obtain ⟨hnd, hmem⟩ := dedupByFst_spec src [] List.nodup_nil
  have hmem' : ∀ p ∈ src.foldl (init := [])
      (fun a p => if a.any (·.1 == p.1) then a else a ++ [p]), p ∈ src := by
    intro p hp; rcases hmem p hp with h1 | h2
    · cases h1
    · exact h2
  cases fc
  · exact ⟨hnd, hmem'⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    constructor
    · exact List.Nodup.sublist (List.Sublist.map Prod.fst (List.filter_sublist)) hnd
    · intro p hp
      exact hmem' p (List.mem_of_mem_filter hp)

/-! ### `isCleanNoU32` Combinator Lemmas -/

private theorem isCleanNoU32_bytesE : ∀ bs, isCleanNoU32 (bytesE bs) = true
  | [] => rfl
  | _ :: rest => by
    simp [bytesE, Lower.bytesConsE, isCleanNoU32, isCleanNoU32List, isCleanNoU32_bytesE rest]

private theorem isCleanNoU32_strE (s : String) : isCleanNoU32 (strE s) = true := by
  simpa [strE, mk, isCleanNoU32, isCleanNoU32List] using isCleanNoU32_bytesE s.toUTF8.toList

private theorem isCleanNoU32_trapE (msg : String) : isCleanNoU32 (trapE msg) = true := by
  simp [trapE, seqE, erasedE, mk, litE, isCleanNoU32, isCleanNoU32List, isSimplePat]

private theorem isCleanNoU32Arms_append {a b : List (Lower.Pat × Lower.Expr)}
    (ha : isCleanNoU32Arms a = true) (hb : isCleanNoU32Arms b = true) :
    isCleanNoU32Arms (a ++ b) = true := by
  rw [isCleanNoU32Arms_iff] at ha hb ⊢
  intro x hx
  rcases List.mem_append.mp hx with h1 | h2
  · exact ha x h1
  · exact hb x h2

private theorem isCleanNoU32_projE (cx : Lower.Cx) (nx : String) (c : CtorKey) (i : Nat) :
    isCleanNoU32 (Lower.projE cx nx c i) = true := by
  unfold Lower.projE
  have hsp : ∀ (l : List Nat), isSimplePatList (l.map fun j =>
      if j = i then .bind "q" else .wildcard) = true := by
    intro l; induction l with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons, isSimplePatList, ih, Bool.and_true]
      split <;> rfl
  have htab : isCleanNoU32Arms (match cx.ctorEntry? c with
      | some (idx, entry) =>
        if i < entry.arity then
          [(pC (ctorNameOf idx entry.key)
              ((List.range entry.arity).map fun j => if j = i then .bind "q" else .wildcard),
            .load (vE "q"))]
        else []
      | none => []) = true := by
    cases cx.ctorEntry? c with
    | none => rfl
    | some ie =>
      rcases ie with ⟨idx, entry⟩
      by_cases hlt : i < entry.arity
      · simp [hlt, isCleanNoU32Arms, pC, isSimplePat, hsp, isCleanNoU32, vE]
      · simp [hlt]; rfl
  have hnat : isCleanNoU32Arms (if cx.P.known.natSucc == some c && i == 0 then
      [(pN (.bind "q"),
        matchE (vE "q")
          [(.literal 0, trapE "Nat.zero has no field"),
           (.wildcard, natE (subE (vE "q") (litE 1)))])]
      else []) = true := by
    by_cases hns : (cx.P.known.natSucc == some c && i == 0) = true
    · simp [hns, isCleanNoU32Arms, pN, matchE, natE, mk, subE, vE, litE, isSimplePat,
        isSimplePatList, isCleanNoU32, isCleanNoU32List, isCleanNoU32_trapE]
    · simp [hns]; rfl
  set tableArm : List (Lower.Pat × Lower.Expr) := match cx.ctorEntry? c with
    | some (idx, entry) =>
      if i < entry.arity then
        [(pC (ctorNameOf idx entry.key)
            ((List.range entry.arity).map fun j => if j = i then .bind "q" else .wildcard),
          .load (vE "q"))]
      else []
    | none => []
  set natArm : List (Lower.Pat × Lower.Expr) :=
    if cx.P.known.natSucc == some c && i == 0 then
      [(pN (.bind "q"),
        matchE (vE "q")
          [(.literal 0, trapE "Nat.zero has no field"),
           (.wildcard, natE (subE (vE "q") (litE 1)))])]
    else []
  have harms : isCleanNoU32Arms (tableArm ++ natArm) = true := isCleanNoU32Arms_append htab hnat
  change isCleanNoU32 (if (tableArm ++ natArm).isEmpty then trapE "projection of a missing field"
    else matchE (vE nx) (tableArm ++ natArm)) = true
  by_cases hemp : (tableArm ++ natArm).isEmpty = true
  · simp only [hemp, ↓reduceIte]; exact isCleanNoU32_trapE _
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, matchE, vE, isCleanNoU32, Bool.true_and]
    exact harms

private theorem isCleanNoU32Arms_ctorArms (cx : Lower.Cx) :
    ∀ {alts : List (CtorKey × Lower.Expr)},
      (∀ p ∈ alts, isCleanNoU32 p.2 = true) →
      isCleanNoU32Arms (Lower.ctorArms cx alts) = true
  | [], _ => rfl
  | (k, b) :: rest, hall => by
    have hb : isCleanNoU32 b = true := hall (k, b) List.mem_cons_self
    have hr : isCleanNoU32Arms (Lower.ctorArms cx rest) = true :=
      isCleanNoU32Arms_ctorArms cx fun p hp => hall p (List.mem_cons_of_mem _ hp)
    unfold Lower.ctorArms
    cases hce : cx.ctorEntry? k with
    | none => simpa using hr
    | some ie =>
      have hrep : ∀ n, isSimplePatList (List.replicate n (.wildcard : Lower.Pat)) = true := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => simp [List.replicate_succ, isSimplePatList, isSimplePat, ih]
      simp [isCleanNoU32Arms, pC, isSimplePat, hrep, hb, hr]

private theorem isCleanNoU32_constSubMatchE {e : Lower.Expr} (he : isCleanNoU32 e = true) (k : Nat) :
    isCleanNoU32 (constSubMatchE e k) = true := by
  unfold constSubMatchE
  simp only [matchE, isCleanNoU32, he, Bool.true_and]
  have hzero : ∀ l : List Nat,
      isCleanNoU32Arms (l.map (fun i => (Aiur.Generic.Pattern.literal i, litE 0)) ++
        [(Aiur.Generic.Pattern.wildcard, subE e (litE k))]) = true := by
    intro l
    induction l with
    | nil => simp [isCleanNoU32Arms, isSimplePat, subE, litE, isCleanNoU32, he]
    | cons hd tl ih =>
      simp only [List.map_cons, List.cons_append, isCleanNoU32Arms, isSimplePat, ih,
        Bool.true_and, Bool.and_true]
      rfl
  exact hzero (List.range k)

private theorem isCleanNoU32_constCmpExpr {e hitE missE : Lower.Expr}
    (he : isCleanNoU32 e = true) (hh : isCleanNoU32 hitE = true)
    (hm : isCleanNoU32 missE = true) (bound : Nat) :
    isCleanNoU32 (constCmpExpr e bound hitE missE) = true := by
  unfold constCmpExpr
  split
  · simp [seqE, isCleanNoU32, isSimplePat, he, hm]
  · simp only [matchE, isCleanNoU32, he, Bool.true_and]
    have harms : ∀ l : List Nat,
        isCleanNoU32Arms (l.map (fun i => (Aiur.Generic.Pattern.literal i, hitE)) ++
          [(Aiur.Generic.Pattern.wildcard, missE)]) = true := by
      intro l
      induction l with
      | nil => simp [isCleanNoU32Arms, isSimplePat, hm]
      | cons hd tl ih =>
        simp [List.map_cons, List.cons_append, isCleanNoU32Arms, isSimplePat, hh, ih]
    exact harms (List.range bound)

private theorem isCleanNoU32_mk {nm : String} {xs : List Lower.Expr}
    (h : isCleanNoU32List xs = true) : isCleanNoU32 (mk nm xs) = true := by
  simpa [mk, isCleanNoU32] using h

private theorem isCleanNoU32_letE {nm : String} {v b : Lower.Expr}
    (hv : isCleanNoU32 v = true) (hb : isCleanNoU32 b = true) :
    isCleanNoU32 (letE nm v b) = true := by
  simp [letE, isCleanNoU32, isSimplePat, hv, hb]

private theorem isCleanNoU32_seqE {a b : Lower.Expr}
    (ha : isCleanNoU32 a = true) (hb : isCleanNoU32 b = true) :
    isCleanNoU32 (seqE a b) = true := by
  simp [seqE, isCleanNoU32, isSimplePat, ha, hb]

private theorem isCleanNoU32_callE {nm : String} {xs : List Lower.Expr}
    (hnm : isPeepholeU32Name nm = false) (hxs : isCleanNoU32List xs = true) :
    isCleanNoU32 (callE nm xs) = true := by
  simp [callE, isCleanNoU32, hnm, hxs]

private theorem isPeepholeU32Name_false_of_head {s : String}
    (hU : s.toList.head? ≠ some 'U') (hu : s.toList.head? ≠ some 'u')
    (hP : s.toList.head? ≠ some 'P') : isPeepholeU32Name s = false := by
  have hne : ∀ t : String,
      (t.toList.head? = some 'U' ∨ t.toList.head? = some 'u' ∨ t.toList.head? = some 'P') →
      s ≠ t := by
    intro t ht heq; subst heq; rcases ht with h | h | h
    · exact hU h
    · exact hu h
    · exact hP h
  unfold isPeepholeU32Name
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact hne _ (by decide)

private theorem isPeepholeU32Name_funName (f : FunId) :
    isPeepholeU32Name (funName f) = false :=
  isPeepholeU32Name_false_of_head (by simp [funName]) (by simp [funName]) (by simp [funName])

private theorem isPeepholeU32Name_jpFunName (f : FunId) (uid : Nat) :
    isPeepholeU32Name (jpFunName f uid) = false :=
  isPeepholeU32Name_false_of_head (by simp [jpFunName]) (by simp [jpFunName]) (by simp [jpFunName])

/-! ### `dummyOfRepAux` / `tTrapE` Polymorphic Spec -/

private theorem dummySpec_poly
    (fDummy : Nat → TCx → Rep → TLowerM Lower.Expr)
    (hDef : ∀ fuel cx r, fDummy fuel cx r =
      match r with
      | .irr => pure (.tuple [])
      | .nat _ | .w8 | .w16 => pure (litE 0)
      | .w32 => pure (callE "UInt32::from_field" [litE 0])
      | .w64 => fun st => .ok (callE "UInt64::from_field" [litE 0],
          { st with demand := { st.demand with needU64Bitwise := true } })
      | .enum ind => fun st =>
        match cx.cert.enum? ind with
        | some (k :: _) =>
          match cx.ctorEntry? k with
          | some (idx, e) => .ok (.construct (enumName ind) (some []) (ctorNameOf idx e.key) [], st)
          | none => .error "dummy: missing enum ctor"
        | _ => .error s!"dummy: empty enum {ind}"
      | .data d =>
        match fuel with
        | 0 => fun _ => .error s!"dummy: data {d} exceeded depth"
        | fuel' + 1 => fun st =>
          match cx.cert.data? d with
          | none => .error s!"dummy: missing data {d}"
          | some D =>
            match D.ctors.find? (fun (_, fl) => fl.all fun s => cx.rep s != .data d) with
            | none => .error s!"dummy: data {d} has no base constructor"
            | some (k, fl) =>
              match cx.ctorEntry? k with
              | none => .error "dummy: missing data ctor"
              | some (idx, e) =>
                match (fl.mapM (m := TLowerM) fun s => do
                  let fr := cx.rep s
                  let dv ← fDummy fuel' cx fr
                  return if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then .store dv else dv) st with
                | .error err => .error err
                | .ok (args, st') =>
                  let node : Lower.Expr := .construct (dataName d) (some []) (ctorNameOf idx e.key) args
                  .ok (if dataIsPtr cx.P cx.cert cx.feat d then Aiur.Generic.Expr.store node else node, st')
      | .obj => fun st => .ok (erasedE, { st with demand := { st.demand with needObj := true } })) :
    ∀ fuel cx r st e st',
      fDummy fuel cx r st = .ok (e, st') →
      TStateLe st st' ∧
      (isNatCoreRep r = true → datasNatCoreReps cx.P cx.cert cx.feat = true →
        isCleanNoU32 e = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cx r st e st' h
    rw [hDef] at h
    cases r with
    | irr | nat _ | w8 | w16 =>
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨TStateLe.refl _, fun _ _ => rfl⟩
    | w32 =>
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨TStateLe.refl _, fun hr _ => by simp [isNatCoreRep] at hr⟩
    | w64 =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, fun hr _ => by simp [isNatCoreRep] at hr⟩
      exact ⟨Nat.le_refl _, Nat.le_refl _, rfl,
        by constructor <;> first | exact id | (intro _; rfl)⟩
    | «enum» ind =>
      cases he : cx.cert.enum? ind with
      | none => simp [he] at h
      | some ks =>
        cases ks with
        | nil => simp [he] at h
        | cons k _ =>
          simp only [he] at h
          cases hc : cx.ctorEntry? k with
          | none => simp [hc] at h
          | some ie =>
            simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨TStateLe.refl _, fun _ _ => rfl⟩
    | data d => cases h
    | obj =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, fun _ _ => rfl⟩
      exact ⟨Nat.le_refl _, Nat.le_refl _, rfl,
        by constructor <;> first | exact id | (intro _; rfl)⟩
  | succ fuel' ih =>
    intro cx r st e st' h
    rw [hDef] at h
    cases r with
    | irr | nat _ | w8 | w16 =>
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨TStateLe.refl _, fun _ _ => rfl⟩
    | w32 =>
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨TStateLe.refl _, fun hr _ => by simp [isNatCoreRep] at hr⟩
    | w64 =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, fun hr _ => by simp [isNatCoreRep] at hr⟩
      exact ⟨Nat.le_refl _, Nat.le_refl _, rfl,
        by constructor <;> first | exact id | (intro _; rfl)⟩
    | «enum» ind =>
      cases he : cx.cert.enum? ind with
      | none => simp [he] at h
      | some ks =>
        cases ks with
        | nil => simp [he] at h
        | cons k _ =>
          simp only [he] at h
          cases hc : cx.ctorEntry? k with
          | none => simp [hc] at h
          | some ie =>
            simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨TStateLe.refl _, fun _ _ => rfl⟩
    | obj =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, fun _ _ => rfl⟩
      exact ⟨Nat.le_refl _, Nat.le_refl _, rfl,
        by constructor <;> first | exact id | (intro _; rfl)⟩
    | data d =>
      cases hD : cx.cert.data? d with
      | none => simp [hD] at h
      | some D =>
        simp only [hD] at h
        cases hfind : D.ctors.find? (fun (_, fl) => fl.all fun s => cx.rep s != .data d) with
        | none => simp [hfind] at h
        | some kfl =>
          rcases kfl with ⟨k, fl⟩
          simp only [hfind] at h
          cases hce : cx.ctorEntry? k with
          | none => simp [hce] at h
          | some ie =>
            simp only [hce] at h
            let stepFn : Shape → TLowerM Lower.Expr := fun s => do
              let fr := cx.rep s
              let dv ← fDummy fuel' cx fr
              return if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.store dv else dv
            have hstep : ∀ s st1 a st2, stepFn s st1 = .ok (a, st2) →
                TStateLe st1 st2 ∧
                (datasNatCoreReps cx.P cx.cert cx.feat = true → s ∈ fl → isCleanNoU32 a = true) := by
              intro s st1 a st2 hs
              simp only [stepFn, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure] at hs
              cases hdum : fDummy fuel' cx (cx.rep s) st1 with
              | error _ => simp [hdum] at hs
              | ok res =>
                rcases res with ⟨dv, st1'⟩
                simp only [hdum, Except.ok.injEq, Prod.mk.injEq] at hs
                obtain ⟨rfl, rfl⟩ := hs
                obtain ⟨hle1, hcl1⟩ := ih cx (cx.rep s) st1 dv st1' hdum
                refine ⟨hle1, fun hdatas hms => ?_⟩
                have hcore : isNatCoreRep (cx.rep s) = true :=
                  datasNatCoreReps_field hdatas hD (List.mem_of_find?_eq_some hfind) hms
                have hdv := hcl1 hcore hdatas
                split <;> simpa [isCleanNoU32] using hdv
            change (match (fl.mapM (m := TLowerM) stepFn) st with
              | Except.error err => Except.error err
              | Except.ok (args, st') =>
                let node : Lower.Expr := Aiur.Generic.Expr.construct (dataName d) (some []) (ctorNameOf ie.1 ie.2.key) args
                Except.ok (if dataIsPtr cx.P cx.cert cx.feat d then Aiur.Generic.Expr.store node else node, st')) =
                Except.ok (e, st') at h
            cases hmap : (fl.mapM (m := TLowerM) stepFn) st with
            | error _ => rw [hmap] at h; cases h
            | ok res =>
              rcases res with ⟨args, st1⟩
              rw [hmap] at h
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hlist : ∀ (ls : List Shape) (s0 s1 : TState) (as : List Lower.Expr),
                  (∀ s ∈ ls, s ∈ fl) →
                  (ls.mapM (m := TLowerM) stepFn) s0 = .ok (as, s1) →
                  TStateLe s0 s1 ∧ (datasNatCoreReps cx.P cx.cert cx.feat = true →
                    isCleanNoU32List as = true) := by
                intro ls
                induction ls with
                | nil =>
                  intro s0 s1 as _ hm
                  simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                    Except.ok.injEq, Prod.mk.injEq] at hm
                  obtain ⟨rfl, rfl⟩ := hm
                  exact ⟨TStateLe.refl _, fun _ => rfl⟩
                | cons s0' tl ihtl =>
                  intro s0 s1 as hsub hm
                  have hcons : (s0' :: tl).mapM (m := TLowerM) stepFn s0 =
                      (do let a1 ← stepFn s0'; let as2 ← tl.mapM (m := TLowerM) stepFn; pure (a1 :: as2)) s0 := by
                    simp [List.mapM_cons]
                  rw [hcons] at hm
                  simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure] at hm
                  cases h1 : stepFn s0' s0 with
                  | error _ => simp [h1] at hm
                  | ok r1 =>
                    rcases r1 with ⟨a1, sa⟩
                    simp only [h1] at hm
                    cases h2 : (tl.mapM (m := TLowerM) stepFn) sa with
                    | error _ => simp [h2] at hm
                    | ok r2 =>
                      rcases r2 with ⟨as2, sb⟩
                      simp only [h2, Except.ok.injEq, Prod.mk.injEq] at hm
                      obtain ⟨rfl, rfl⟩ := hm
                      obtain ⟨hle1, hcl1⟩ := hstep s0' s0 a1 sa h1
                      obtain ⟨hle2, hcl2⟩ := ihtl sa sb as2
                        (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) h2
                      exact ⟨hle1.trans hle2, fun hdatas => by
                        simp [isCleanNoU32List, hcl1 hdatas (hsub s0' List.mem_cons_self),
                          hcl2 hdatas]⟩
              obtain ⟨hle, hcl⟩ := hlist fl st st1 args (fun _ hx => hx) hmap
              exact ⟨hle, fun _ hdatas => by split <;> simpa [isCleanNoU32] using hcl hdatas⟩

private theorem trapSpec_poly
    (fTrap : TCx → Rep → String → TLowerM Lower.Expr)
    (fDummy : Nat → TCx → Rep → TLowerM Lower.Expr)
    (hTrap : ∀ cx r msg st, fTrap cx r msg st =
      match fDummy (cx.cert.datas.length + 2) cx r st with
      | .error err => .error err
      | .ok (dv, st') =>
        .ok (seqE (.builtin (.assertEq (assertion msg)) [litE 0, litE 1]) dv, st'))
    (hDummy : ∀ fuel cx r st e st', fDummy fuel cx r st = .ok (e, st') →
      TStateLe st st' ∧
      (isNatCoreRep r = true → datasNatCoreReps cx.P cx.cert cx.feat = true →
        isCleanNoU32 e = true)) :
    ∀ cx r msg st e st', fTrap cx r msg st = .ok (e, st') →
      isTrapExpr e ∧ TStateLe st st' ∧
      (isNatCoreRep r = true → datasNatCoreReps cx.P cx.cert cx.feat = true →
        isCleanNoU32 e = true) := by
  intro cx r msg st e st' h
  rw [hTrap] at h
  cases hd : fDummy (cx.cert.datas.length + 2) cx r st with
  | error _ => simp [hd] at h
  | ok res =>
    rcases res with ⟨dv, st1⟩
    simp only [hd, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hle, hcl⟩ := hDummy _ cx r st dv st1 hd
    refine ⟨⟨msg, dv, rfl⟩, hle, fun hr hdatas => ?_⟩
    simp [seqE, litE, isCleanNoU32, isCleanNoU32List, isSimplePat, hcl hr hdatas]

/-! ### `TStateLe` + `isCleanNoU32` for `coerceEAux`, `tArgRaw`, `tArgE`, `tPrimE`, `tRhsE`, `tCaseE`, `tCodeE` -/

theorem tBind_step_inv {α β : Type} {m : TLowerM α} {f : α → TLowerM β}
    {st st' : TState} {b : β} (h : (m >>= f) st = .ok (b, st')) :
    ∃ a st1, m st = .ok (a, st1) ∧ f a st1 = .ok (b, st') := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases h1 : m st with
  | error _ => simp [h1] at h
  | ok r1 => rcases r1 with ⟨a, st1⟩; simp only [h1] at h; exact ⟨a, st1, rfl, h⟩

theorem coerceE_spec {cx : TCx} {fromR toR : Rep} {e : Lower.Expr}
    {st st' : TState} {res : Lower.Expr}
    (h : coerceE cx fromR toR e st = .ok (res, st')) :
    TStateLe st st' ∧
    (isNatCoreRep fromR = true → isNatCoreRep toR = true →
      datasNatCoreReps cx.P cx.cert cx.feat = true →
      isCleanNoU32 e = true → isCleanNoU32 res = true) := by
  unfold coerceE at h
  by_cases heq : (fromR == toR) = true
  · simp only [heq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨TStateLe.refl _, fun _ _ _ he => he⟩
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
    have go : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α)
        (fF : TLowerM String) (fM : (Demand → Demand) → TLowerM Unit),
        (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error err => .error err) →
        (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        (match fromR, toR with
        | .nat a, .nat b => (if a ≤ b then pure e else pure e : TLowerM Lower.Expr)
        | .w8, .nat _ | .w8, .w16 => pure e
        | .w16, .nat _ => pure e
        | .nat a, .w8 =>
          if a ≤ 256 then pure e
          else do fM fun d => { d with needCheckU56 := true }
                  let tmp ← fF
                  return letE tmp e (seqE (callE "check_u8" [vE tmp]) (vE tmp))
        | .nat a, .w16 =>
          if a ≤ 65536 then pure e
          else do fM fun d => { d with needCheckU16 := true }
                  let tmp ← fF
                  return letE tmp e (seqE (callE "check_u16" [vE tmp]) (vE tmp))
        | .nat _, .w32 | .w8, .w32 | .w16, .w32 => do
          fM fun d => { d with needU32OfField := true }
          return callE "u32_of_field" [e]
          | .w32, .nat _ | .w32, .w8 | .w32, .w16 =>
            pure (callE "UInt32::compact_field" [callE "UInt32::compact" [e]])
          | .nat _, .w64 | .w8, .w64 | .w16, .w64 => do
            fM fun d => { d with needU64Bitwise := true }
            return callE "UInt64::from_field" [e]
          | .w64, .nat _ | .w64, .w8 | .w64, .w16 => do
            fM fun d => { d with needU64Bitwise := true }
            return callE "UInt64::to_field" [e]
          | .w32, .w64 => do
            fM fun d => { d with needU64Bitwise := true }
            return callE "UInt64::from_field" [callE "UInt32::compact_field" [callE "UInt32::compact" [e]]]
          | .w64, .w32 => do
            fM fun d => { d with needU64Bitwise := true }
            let tmp ← fF
            return letE tmp e <| callE "UInt32::from_bytes"
              [.array [.index (vE tmp) 0, .index (vE tmp) 1, .index (vE tmp) 2, .index (vE tmp) 3]]
          | .irr, .obj => do fM fun d => { d with needObj := true }; return seqE e erasedE
          | .nat _, .obj | .w8, .obj | .w16, .obj => do
            fM fun d => { d with needObj := true }; return natE e
          | .w32, .obj => do
            fM fun d => { d with needObj := true }
            return natE (callE "UInt32::compact_field" [callE "UInt32::compact" [e]])
          | .w64, .obj => do
            fM fun d => { d with needObj := true, needU64Bitwise := true }
            return natE (callE "UInt64::to_field" [e])
          | .enum ind, .obj => do
            fM fun d => { d with needObj := true }
            let some ks := cx.cert.enum? ind | fL (throw s!"coerce: unknown enum {ind}")
            let arms ← ks.mapM fun k => do
              let some (idx, entry) := cx.ctorEntry? k | fL (throw "coerce enum: missing ctor")
              let nm := ctorNameOf idx entry.key
              return (Aiur.Generic.Pattern.construct (.named (enumName ind) []) nm [], mk nm [])
            return matchE e arms
          | .data d, .obj =>
            if validData cx.P cx.cert d then do
              fM fun d0 => { d0 with needObj := true, needDataCoerce := true, needU32OfField := d0.needU32OfField || datasHasW32 cx }
              return callE (dataToObjFnName d) [e]
            else fL (throw s!"coerce: invalid data {d}")
          | .obj, .irr => do
            fM fun d => { d with needObj := true }; return matchE e [(pC "E" [], .tuple [])]
          | .obj, .nat _ | .obj, .w8 | .obj, .w16 => do
            fM fun d => { d with needObj := true }
            let tmp ← fF; return matchE e [(pN (.bind tmp), vE tmp)]
          | .obj, .w32 => do
            fM fun d => { d with needObj := true, needU32OfField := true }
            let tmp ← fF; return matchE e [(pN (.bind tmp), callE "u32_of_field" [vE tmp])]
          | .obj, .w64 => do
            fM fun d => { d with needObj := true, needU64Bitwise := true }
            let tmp ← fF; return matchE e [(pN (.bind tmp), callE "UInt64::from_field" [vE tmp])]
          | .obj, .enum ind => do
            fM fun d => { d with needObj := true }
            let some ks := cx.cert.enum? ind | fL (throw s!"coerce: unknown enum {ind}")
            let arms ← ks.mapM fun k => do
              let some (idx, entry) := cx.ctorEntry? k | fL (throw "coerce obj→enum: missing ctor")
              let nm := ctorNameOf idx entry.key
              return (pC nm [], Aiur.Generic.Expr.construct (enumName ind) (some []) nm [])
            return matchE e arms
          | .obj, .data d =>
            if validData cx.P cx.cert d then do
              fM fun d0 => { d0 with needObj := true, needDataCoerce := true, needU32OfField := d0.needU32OfField || datasHasW32 cx }
              return callE (objToDataFnName d) [e]
            else fL (throw s!"coerce: invalid data {d}")
          | _, _ => fL (throw s!"unsupported coercion from {reprStr fromR} to {reprStr toR}")) st =
            .ok (res, st') →
          TStateLe st st' ∧
          (isNatCoreRep fromR = true → isNatCoreRep toR = true →
            datasNatCoreReps cx.P cx.cert cx.feat = true →
            isCleanNoU32 e = true → isCleanNoU32 res = true) := by
        intro fL fF fM hfL hfF hfM h0
        cases fromR <;> cases toR
        all_goals
          try simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
            throw, throwThe, MonadExceptOf.throw, hfL, hfF, hfM] at h0
        all_goals try (cases h0; done)
        all_goals try (
          simp only [Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          refine ⟨⟨by first | exact Nat.le_refl _ | exact Nat.le_succ _, Nat.le_refl _, rfl,
            by constructor <;> first | exact id | (intro _; rfl)⟩, ?_⟩
          intro hcf hct _ he
          first
          | exact absurd hcf (by decide)
          | exact absurd hct (by decide)
          | exact he
          | exact (show isCleanNoU32 _ = true by
              simp [seqE, erasedE, natE, mk, matchE, pC, pN, vE, isCleanNoU32, isCleanNoU32Arms,
                isCleanNoU32List, isSimplePat, isSimplePatList, he]))
        · -- .nat a, .nat b
          split at h0 <;> simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0 <;>
            obtain ⟨rfl, rfl⟩ := h0 <;> exact ⟨TStateLe.refl _, fun _ _ _ he => he⟩
        · -- .nat a, .w8
          split at h0
          · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0; exact ⟨TStateLe.refl _, fun _ _ _ he => he⟩
          · simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
              hfM, hfF, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            refine ⟨⟨by dsimp; omega, Nat.le_refl _, rfl,
              by constructor <;> first | exact id | (intro _; rfl)⟩, fun _ _ _ he => ?_⟩
            simp [letE, seqE, callE, vE, isCleanNoU32, isCleanNoU32List, isSimplePat,
              isPeepholeU32Name, he]
        · -- .nat a, .w16
          split at h0
          · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0; exact ⟨TStateLe.refl _, fun _ _ _ he => he⟩
          · simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
              hfM, hfF, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            refine ⟨⟨by dsimp; omega, Nat.le_refl _, rfl,
              by constructor <;> first | exact id | (intro _; rfl)⟩, fun _ _ _ he => ?_⟩
            simp [letE, seqE, callE, vE, isCleanNoU32, isCleanNoU32List, isSimplePat,
              isPeepholeU32Name, he]
        · -- .enum ind, .obj
          rename_i ind
          cases henum : cx.cert.enum? ind with
          | none => simp only [henum, hfL] at h0; cases h0
          | some ks =>
            simp only [henum] at h0
            have hstep : ∀ (ls : List CtorKey) (s0 s1 : TState) (arms : List (Lower.Pat × Lower.Expr)),
                (ls.mapM (m := TLowerM) fun k =>
                  match cx.ctorEntry? k with
                  | some (idx, entry) =>
                    StateT.pure (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [],
                      mk (ctorNameOf idx entry.key) [])
                  | _ => fL (Except.error "coerce enum: missing ctor")) s0 = .ok (arms, s1) →
                s1 = s0 ∧ isCleanNoU32Arms arms = true := by
              intro ls; induction ls with
              | nil =>
                intro s0 s1 arms hm
                simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                  Except.ok.injEq, Prod.mk.injEq] at hm
                obtain ⟨rfl, rfl⟩ := hm; exact ⟨rfl, rfl⟩
              | cons k kt ihk =>
                intro s0 s1 arms hm
                rw [List.mapM_cons] at hm
                obtain ⟨arm1, sa, h1, hm⟩ := tBind_step_inv hm
                obtain ⟨at_, s2, htl, hm⟩ := tBind_step_inv hm
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
                obtain ⟨rfl, rfl⟩ := hm
                cases hce : cx.ctorEntry? k with
                | none => simp [hce, hfL] at h1
                | some ie =>
                  simp only [hce, StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
                  obtain ⟨rfl, rfl⟩ := h1
                  obtain ⟨rfl, hcl⟩ := ihk s0 s2 at_ htl
                  exact ⟨rfl, by simp [isCleanNoU32Arms, isSimplePat, isSimplePatList, mk,
                    isCleanNoU32, isCleanNoU32List, hcl]⟩
            obtain ⟨arms, s1, hm, h0⟩ := tBind_step_inv h0
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            obtain ⟨rfl, hcl⟩ := hstep ks _ s1 arms hm
            refine ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl,
              by constructor <;> first | exact id | (intro _; rfl)⟩, fun _ _ _ he => ?_⟩
            simp [matchE, isCleanNoU32, he, hcl]
        · -- .data d, .obj
          rename_i d
          split at h0
          · simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
              hfM, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            refine ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl,
              by constructor <;> first | exact id | (intro _; rfl) | (intro h'; simp [h'])⟩,
              fun _ _ _ he => ?_⟩
            simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name_dataToObj, he]
          · rw [hfL] at h0; cases h0
        · -- .obj, .enum ind
          rename_i ind
          cases henum : cx.cert.enum? ind with
          | none => simp only [henum, hfL] at h0; cases h0
          | some ks =>
            simp only [henum] at h0
            have hstep : ∀ (ls : List CtorKey) (s0 s1 : TState) (arms : List (Lower.Pat × Lower.Expr)),
                (ls.mapM (m := TLowerM) fun k =>
                  match cx.ctorEntry? k with
                  | some (idx, entry) =>
                    StateT.pure (pC (ctorNameOf idx entry.key) [],
                      Aiur.Generic.Expr.construct (enumName ind) (some []) (ctorNameOf idx entry.key) [])
                  | _ => fL (Except.error "coerce obj→enum: missing ctor")) s0 = .ok (arms, s1) →
                s1 = s0 ∧ isCleanNoU32Arms arms = true := by
              intro ls; induction ls with
              | nil =>
                intro s0 s1 arms hm
                simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                  Except.ok.injEq, Prod.mk.injEq] at hm
                obtain ⟨rfl, rfl⟩ := hm; exact ⟨rfl, rfl⟩
              | cons k kt ihk =>
                intro s0 s1 arms hm
                rw [List.mapM_cons] at hm
                obtain ⟨arm1, sa, h1, hm⟩ := tBind_step_inv hm
                obtain ⟨at_, s2, htl, hm⟩ := tBind_step_inv hm
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
                obtain ⟨rfl, rfl⟩ := hm
                cases hce : cx.ctorEntry? k with
                | none => simp [hce, hfL] at h1
                | some ie =>
                  simp only [hce, StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
                  obtain ⟨rfl, rfl⟩ := h1
                  obtain ⟨rfl, hcl⟩ := ihk s0 s2 at_ htl
                  exact ⟨rfl, by simp [isCleanNoU32Arms, pC, isSimplePat, isSimplePatList,
                    isCleanNoU32, isCleanNoU32List, hcl]⟩
            obtain ⟨arms, s1, hm, h0⟩ := tBind_step_inv h0
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            obtain ⟨rfl, hcl⟩ := hstep ks _ s1 arms hm
            refine ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl,
              by constructor <;> first | exact id | (intro _; rfl)⟩, fun _ _ _ he => ?_⟩
            simp [matchE, isCleanNoU32, he, hcl]
        · -- .obj, .data d
          rename_i d
          split at h0
          · simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
              hfM, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            refine ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl,
              by constructor <;> first | exact id | (intro _; rfl) | (intro h'; simp [h'])⟩,
              fun _ _ _ he => ?_⟩
            simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name_objToData, he]
          · rw [hfL] at h0; cases h0
    exact go _ _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) h

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp at h
  | (a, b) :: tl, k, v, h => by
    simp only [List.lookup_cons] at h
    by_cases hka : k = a
    · subst hka
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · have hb : (k == a) = false := beq_false_of_ne hka
      simp only [hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

theorem tArgRaw_spec {cx : TCx} {vm : TVarMap} {a : Arg} {st st' : TState}
    {e : Lower.Expr} {r : Rep}
    (h : tArgRaw cx vm a st = .ok ((e, r), st')) :
    TStateLe st st' ∧ isCleanNoU32 e = true ∧
    ((∀ p ∈ vm, isNatCoreRep p.2.2 = true) → isNatCoreRep r = true) := by
  unfold tArgRaw at h
  have go : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α)
      (fM : (Demand → Demand) → TLowerM Unit),
      (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error err => .error err) →
      (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
      (match a with
       | .var x => match vm.lookup x with
         | some (nx, r) => pure (vE nx, r)
         | none => fL (throw s!"unbound variable {x}")
       | .lit (.nat n) => if n < natLimit then pure (litE n, .nat (n + 1)) else fL (throw s!"literal {n} ≥ 2^56")
       | .lit (.str s) => do fM fun d => { d with needObj := true, needBytes := true }; return (strE s, .obj)
       | .erased => pure (.tuple [], .irr)) st = .ok ((e, r), st') →
      TStateLe st st' ∧ isCleanNoU32 e = true ∧
      ((∀ p ∈ vm, isNatCoreRep p.2.2 = true) → isNatCoreRep r = true) := by
    intro fL fM hfL hfM h0
    cases a with
    | var x =>
      cases hl : vm.lookup x with
      | none => simp [hl, hfL, throw, throwThe, MonadExceptOf.throw] at h0
      | some nr =>
        rcases nr with ⟨nx, rx⟩
        simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h0
        refine ⟨TStateLe.refl _, rfl, fun hvm => ?_⟩
        exact hvm (x, nx, rx) (mem_of_lookup_eq_some hl)
    | lit l =>
      cases l with
      | nat n =>
        by_cases hn : n < natLimit
        · simp only [hn, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h0
          exact ⟨TStateLe.refl _, rfl, fun _ => rfl⟩
        · simp [hn, hfL, throw, throwThe, MonadExceptOf.throw] at h0
      | str s =>
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h0
        refine ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl,
          by constructor <;> first | exact id | (intro _; rfl)⟩,
          isCleanNoU32_strE s, fun _ => rfl⟩
    | erased =>
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h0
      exact ⟨TStateLe.refl _, rfl, fun _ => rfl⟩
  exact go _ _ (fun _ _ => rfl) (fun _ _ => rfl) h

private theorem argIsW64Var_eq_false {vm : TVarMap} (hvm : ∀ p ∈ vm, isNatCoreRep p.2.2 = true)
    (a : Arg) : argIsW64Var vm a = false := by
  cases a with
  | var x =>
    unfold argIsW64Var
    cases hl : vm.lookup x with
    | none => simp [hl]
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      have hcore := hvm (x, nx, rx) (mem_of_lookup_eq_some hl)
      simp only [hl]
      cases rx <;> first | rfl | cases hcore
  | lit _ | erased => rfl

theorem tArgE_spec {cx : TCx} {vm : TVarMap} {a : Arg} {target : Rep}
    {st st' : TState} {e : Lower.Expr}
    (h : tArgE cx vm a target st = .ok (e, st')) :
    TStateLe st st' ∧
    ((∀ p ∈ vm, isNatCoreRep p.2.2 = true) → isNatCoreRep target = true →
      datasNatCoreReps cx.P cx.cert cx.feat = true → isCleanNoU32 e = true) := by
  unfold tArgE at h
  have hFallback : (tArgRaw cx vm a >>= fun (ea, ra) => coerceE cx ra target ea) st = .ok (e, st') →
      TStateLe st st' ∧
      ((∀ p ∈ vm, isNatCoreRep p.2.2 = true) → isNatCoreRep target = true →
        datasNatCoreReps cx.P cx.cert cx.feat = true → isCleanNoU32 e = true) := by
    intro hf
    simp only [bind, StateT.bind, Except.bind] at hf
    cases hr : tArgRaw cx vm a st with
    | error _ => simp [hr] at hf
    | ok r1 =>
      rcases r1 with ⟨⟨ea, ra⟩, st1⟩
      simp only [hr] at hf
      obtain ⟨hle1, hcl1, hcore1⟩ := tArgRaw_spec hr
      obtain ⟨hle2, hcl2⟩ := coerceE_spec hf
      exact ⟨hle1.trans hle2, fun hvm ht hdatas => hcl2 (hcore1 hvm) ht hdatas hcl1⟩
  cases a with
  | var _ | erased => exact hFallback h
  | lit l =>
    cases l with
    | str _ => exact hFallback h
    | nat n =>
      cases target with
      | w64 =>
        have goW64 : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α)
            (fM : (Demand → Demand) → TLowerM Unit),
            (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error err => .error err) →
            (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
            (if n < 2 ^ 64 then do fM fun d => { d with needU64Bitwise := true }; return u64LitExpr n
             else fL (throw s!"UInt64 literal {n} ≥ 2^64")) st = .ok (e, st') →
            TStateLe st st' := by
          intro fL fM hfL hfM h0
          split at h0
          · simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
              hfM, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨_, rfl⟩ := h0
            exact ⟨Nat.le_refl _, Nat.le_refl _, rfl,
              by constructor <;> first | exact id | (intro _; rfl)⟩
          · simp only [hfL, throw, throwThe, MonadExceptOf.throw] at h0
            cases h0
        exact ⟨goW64 _ _ (fun _ _ => rfl) (fun _ _ => rfl) h, fun _ ht _ => by cases ht⟩
      | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ | obj =>
        exact hFallback h

private def TLowerLe {α : Type} (m : TLowerM α) : Prop :=
  ∀ st a st', m st = .ok (a, st') → TStateLe st st'

private theorem TLowerLe.pure_le {α : Type} (a : α) : TLowerLe (pure a) := by
  intro st b st' h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h; exact TStateLe.refl _

private theorem TLowerLe.bind_le {α β : Type} {m : TLowerM α} {f : α → TLowerM β}
    (hm : TLowerLe m) (hf : ∀ a, TLowerLe (f a)) : TLowerLe (m >>= f) := by
  intro st b st' h
  simp only [bind, StateT.bind, Except.bind] at h
  cases h1 : m st with
  | error _ => simp [h1] at h
  | ok r1 =>
    rcases r1 with ⟨a, st1⟩
    simp only [h1] at h
    exact (hm st a st1 h1).trans (hf a st1 b st' h)

private theorem TLowerLe.fresh_eq {m : TLowerM String}
    (heq : ∀ s, m s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) :
    TLowerLe m := by
  intro st a st' h; rw [heq] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  exact ⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩

private theorem TLowerLe.mark_fn {fM : (Demand → Demand) → TLowerM Unit}
    (heq : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand }))
    {u : Demand → Demand} (hu : ∀ d, DemandLe d (u d)) : TLowerLe (fM u) := by
  intro st a st' h; rw [heq] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, hu st.demand⟩

private theorem TLowerLe.lift_throw {α : Type} {fL : Except String α → TLowerM α}
    (heq : ∀ r s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e)
    {msg : String} : TLowerLe (fL (throw msg)) := by
  intro st a st' h
  rw [heq] at h
  simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem TLowerLe.tArgRaw_le (cx : TCx) (vm : TVarMap) (a : Arg) :
    TLowerLe (tArgRaw cx vm a) := fun _ _ _ h => (tArgRaw_spec h).1

private theorem TLowerLe.tArgE_le (cx : TCx) (vm : TVarMap) (a : Arg) (r : Rep) :
    TLowerLe (tArgE cx vm a r) := fun _ _ _ h => (tArgE_spec h).1

private theorem TLowerLe.coerceE_le (cx : TCx) (r1 r2 : Rep) (e : Lower.Expr) :
    TLowerLe (coerceE cx r1 r2 e) := fun _ _ _ h => (coerceE_spec h).1

private theorem tPrimE_w32_le (cx : TCx) (vm : TVarMap) (wop : Src.WordOp)
    (as : List Arg) (target : Rep) : TLowerLe (tPrimE cx vm (.word .w32 wop) as target) := by
  unfold tPrimE; dsimp only
  cases wop <;>
    repeat any_goals (
      try dsimp only
      first
        | refine TLowerLe.bind_le ?_ (fun _ => ?_)
        | apply TLowerLe.tArgE_le
        | apply TLowerLe.coerceE_le
        | apply TLowerLe.pure_le
        | split
        | (apply TLowerLe.fresh_eq; intro _; rfl)
        | (apply TLowerLe.mark_fn <;> [ (intro _ _; rfl); (intro _; constructor <;> first | exact id | (intro _; rfl)) ])
        | (apply TLowerLe.lift_throw; intro _ _; rfl))

set_option maxHeartbeats 400000 in
private theorem tPrimE_w64_le (cx : TCx) (vm : TVarMap) (wop : Src.WordOp)
    (as : List Arg) (target : Rep) : TLowerLe (tPrimE cx vm (.word .w64 wop) as target) := by
  unfold tPrimE; dsimp only
  apply TLowerLe.bind_le
  · apply TLowerLe.mark_fn
    · intro _ _; rfl
    · intro _; constructor <;> first | exact id | (intro _; rfl)
  · intro _
    cases wop <;>
      repeat any_goals (
        try dsimp only
        first
          | refine TLowerLe.bind_le ?_ (fun _ => ?_)
          | apply TLowerLe.tArgE_le
          | apply TLowerLe.coerceE_le
          | apply TLowerLe.pure_le
          | split
          | (apply TLowerLe.fresh_eq; intro _; rfl)
          | (apply TLowerLe.mark_fn <;> [ (intro _ _; rfl); (intro _; constructor <;> first | exact id | (intro _; rfl)) ])
          | (apply TLowerLe.lift_throw; intro _ _; rfl))

private theorem tPrimE_w8_le (cx : TCx) (vm : TVarMap) (wop : Src.WordOp)
    (as : List Arg) (target : Rep) : TLowerLe (tPrimE cx vm (.word .w8 wop) as target) := by
  unfold tPrimE; dsimp only
  cases wop <;> rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
    repeat any_goals (
      try dsimp only
      first
        | refine TLowerLe.bind_le ?_ (fun _ => ?_)
        | apply TLowerLe.tArgRaw_le
        | apply TLowerLe.tArgE_le
        | apply TLowerLe.coerceE_le
        | apply TLowerLe.pure_le
        | split
        | (apply TLowerLe.fresh_eq; intro _; rfl)
        | (apply TLowerLe.mark_fn <;> [ (intro _ _; rfl); (intro _; constructor <;> first | exact id | (intro _; rfl)) ])
        | (apply TLowerLe.lift_throw; intro _ _; rfl))

private theorem tPrimE_w16_le (cx : TCx) (vm : TVarMap) (wop : Src.WordOp)
    (as : List Arg) (target : Rep) : TLowerLe (tPrimE cx vm (.word .w16 wop) as target) := by
  unfold tPrimE; dsimp only
  cases wop <;> rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
    repeat any_goals (
      try dsimp only
      first
        | refine TLowerLe.bind_le ?_ (fun _ => ?_)
        | apply TLowerLe.tArgRaw_le
        | apply TLowerLe.tArgE_le
        | apply TLowerLe.coerceE_le
        | apply TLowerLe.pure_le
        | split
        | (apply TLowerLe.fresh_eq; intro _; rfl)
        | (apply TLowerLe.mark_fn <;> [ (intro _ _; rfl); (intro _; constructor <;> first | exact id | (intro _; rfl)) ])
        | (apply TLowerLe.lift_throw; intro _ _; rfl))

private theorem tPrimE_word_le (cx : TCx) (vm : TVarMap) (w : Src.Width) (wop : Src.WordOp)
    (as : List Arg) (target : Rep) : TLowerLe (tPrimE cx vm (.word w wop) as target) := by
  cases w with
  | w32 => exact tPrimE_w32_le cx vm wop as target
  | w64 => exact tPrimE_w64_le cx vm wop as target
  | w8 => exact tPrimE_w8_le cx vm wop as target
  | w16 => exact tPrimE_w16_le cx vm wop as target

theorem tMark_step_inv {fM : (Demand → Demand) → TLowerM Unit} {u : Demand → Demand}
    {α : Type} {f : Unit → TLowerM α} {st st' : TState} {a : α}
    (h : (fM u >>= f) st = .ok (a, st'))
    (heq : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand }))
    (hu : ∀ d, DemandLe d (u d)) :
    ∃ s1, TStateLe st s1 ∧ s1 = { st with demand := u st.demand } ∧ f () s1 = .ok (a, st') := by
  simp only [bind, StateT.bind, Except.bind, heq] at h
  exact ⟨{ st with demand := u st.demand },
    ⟨Nat.le_refl _, Nat.le_refl _, rfl, hu st.demand⟩, rfl, h⟩

private theorem tFreshLocal_step_inv {m : TLowerM String}
    {α : Type} {f : String → TLowerM α} {st st' : TState} {a : α}
    (h : (m >>= f) st = .ok (a, st'))
    (heq : ∀ s, m s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) :
    TStateLe st { st with nextLocal := st.nextLocal + 1 } ∧
    f (localName st.nextLocal) { st with nextLocal := st.nextLocal + 1 } = .ok (a, st') := by
  simp only [bind, StateT.bind, Except.bind, heq] at h
  exact ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, h⟩

theorem tLift_throw_elim {α : Type} {fL : Except String α → TLowerM α}
    {msg : String} {st st' : TState} {a : α}
    (h : fL (throw msg) st = .ok (a, st'))
    (heq : ∀ r s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) : False := by
  rw [heq] at h
  simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem boolPairExpr_spec {cx : TCx} {target : Rep} {st st' : TState}
    {ttE ffE : Lower.Expr}
    (h : boolPairExpr cx target st = .ok ((ttE, ffE), st')) :
    TStateLe st st' ∧ isCleanNoU32 ttE = true ∧ isCleanNoU32 ffE = true := by
  unfold boolPairExpr at h
  cases target with
  | «enum» ind =>
    cases hbe : cx.boolEnum? with
    | none =>
      simp only [hbe] at h
      exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    | some p =>
      rcases p with ⟨bind_, tt, ff⟩
      simp only [hbe] at h
      by_cases hbi : (bind_ == ind) = true
      · simp only [hbi, ↓reduceIte, pure, StateT.pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨TStateLe.refl _, rfl, rfl⟩
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at h
        exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
  | obj =>
    obtain ⟨s1, hle1, _, h⟩ := tMark_step_inv h (fun _ _ => rfl)
      (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    cases hbn : (Lower.Cx.mk cx.P).boolNames with
    | none =>
      simp only [hbn] at h
      exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    | some p =>
      rcases p with ⟨tt, ff⟩
      simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨hle1, by simp [mk, isCleanNoU32, isCleanNoU32List],
        by simp [mk, isCleanNoU32, isCleanNoU32List]⟩
  | irr | nat _ | w8 | w16 | w32 | w64 | data _ =>
    dsimp only at h
    exact False.elim (tLift_throw_elim h (fun _ _ => rfl))

theorem tDivModE_spec {isMod : Bool} {cx : TCx} {vm : TVarMap} {a b : Arg} {target : Rep}
    {st st' : TState} {e : Lower.Expr}
    (h : tDivModE isMod cx vm a b target st = .ok (e, st')) :
    TStateLe st st' ∧
    ((∀ p ∈ vm, isNatCoreRep p.2.2 = true) →
      isNatCoreRep target = true → datasNatCoreReps cx.P cx.cert cx.feat = true →
      isCleanNoU32 e = true) := by
  unfold tDivModE at h
  obtain ⟨⟨ea, ra⟩, st1, h1, h⟩ := tBind_step_inv h
  obtain ⟨xa, st2, h2, h⟩ := tBind_step_inv h
  obtain ⟨hle1, hcl1, hcore1⟩ := tArgRaw_spec h1
  obtain ⟨hle2, hcl2⟩ := coerceE_spec h2
  have hDyn :
      ∀ (fM : (Demand → Demand) → TLowerM Unit) (fF : TLowerM String)
        (dmName : String) (outBound : Nat),
      (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
      (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
      isPeepholeU32Name dmName = false →
      (do let (eb, rb) ← tArgRaw cx vm b
          let xb ← coerceE cx rb (.nat natLimit) eb
          fM fun d => { d with needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                               needCheckU24 := true, needSubBorrow56 := true }
          let tx ← fF
          let ty ← fF
          let res := letE tx xa <| letE ty xb <|
            matchE (vE ty)
              [(.literal 0, if isMod then vE tx else litE 0),
               (.wildcard, .project (callE dmName [vE tx, vE ty]) (if isMod then 1 else 0))]
          coerceE cx (.nat outBound) target res) st2 = .ok (e, st') →
      TStateLe st st' ∧
      ((∀ p ∈ vm, isNatCoreRep p.2.2 = true) →
        isNatCoreRep target = true → datasNatCoreReps cx.P cx.cert cx.feat = true →
        isCleanNoU32 e = true) := by
    intro fM fF dmName outBound hfM hfF hnm h0
    obtain ⟨⟨eb, rb⟩, st3, h3, h0⟩ := tBind_step_inv h0
    obtain ⟨xb, st4, h4, h0⟩ := tBind_step_inv h0
    obtain ⟨s5, hle5, _, h0⟩ := tMark_step_inv h0 hfM
      (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    obtain ⟨hle6, h0⟩ := tFreshLocal_step_inv h0 hfF
    obtain ⟨hle7, h0⟩ := tFreshLocal_step_inv h0 hfF
    obtain ⟨hle3, hcl3, hcore3⟩ := tArgRaw_spec h3
    obtain ⟨hle4, hcl4⟩ := coerceE_spec h4
    obtain ⟨hle8, hcl8⟩ := coerceE_spec h0
    refine ⟨((((((hle1.trans hle2).trans hle3).trans hle4).trans hle5).trans hle6).trans hle7).trans hle8,
      fun hvm ht hdatas => ?_⟩
    have hxa := hcl2 (hcore1 hvm) rfl hdatas hcl1
    have hxb := hcl4 (hcore3 hvm) rfl hdatas hcl3
    apply hcl8 rfl ht hdatas
    cases isMod <;> simp [letE, matchE, callE, vE, litE, isCleanNoU32, isCleanNoU32List,
      isCleanNoU32Arms, isSimplePat, hnm, hxa, hxb]
  have hDynPoly :
      ∀ (fM : (Demand → Demand) → TLowerM Unit) (fF : TLowerM String),
      (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
      (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
      (do let (eb, rb) ← tArgRaw cx vm b
          let xb ← coerceE cx rb (.nat natLimit) eb
          fM fun d => { d with needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                               needCheckU24 := true, needSubBorrow56 := true }
          let tx ← fF
          let ty ← fF
          let dmName :=
            if ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256 then "divmod_u8"
            else if rb.isFieldNat && rb.fieldBound ≤ 256 then "divmod_small_56"
            else "divmod_56"
          let outBound := if ra.isFieldNat && ra.fieldBound ≤ 256 then 256 else natLimit
          let res := letE tx xa <| letE ty xb <|
            matchE (vE ty)
              [(.literal 0, if isMod then vE tx else litE 0),
               (.wildcard, .project (callE dmName [vE tx, vE ty]) (if isMod then 1 else 0))]
          coerceE cx (.nat outBound) target res) st2 = .ok (e, st') →
      TStateLe st st' ∧
      ((∀ p ∈ vm, isNatCoreRep p.2.2 = true) →
        isNatCoreRep target = true → datasNatCoreReps cx.P cx.cert cx.feat = true →
        isCleanNoU32 e = true) := by
    intro fM fF hfM hfF h0
    obtain ⟨⟨eb, rb⟩, st3, h3, h0⟩ := tBind_step_inv h0
    obtain ⟨xb, st4, h4, h0⟩ := tBind_step_inv h0
    obtain ⟨s5, hle5, _, h0⟩ := tMark_step_inv h0 hfM
      (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    obtain ⟨hle6, h0⟩ := tFreshLocal_step_inv h0 hfF
    obtain ⟨hle7, h0⟩ := tFreshLocal_step_inv h0 hfF
    obtain ⟨hle3, hcl3, hcore3⟩ := tArgRaw_spec h3
    obtain ⟨hle4, hcl4⟩ := coerceE_spec h4
    obtain ⟨hle8, hcl8⟩ := coerceE_spec h0
    refine ⟨((((((hle1.trans hle2).trans hle3).trans hle4).trans hle5).trans hle6).trans hle7).trans hle8,
      fun hvm ht hdatas => ?_⟩
    have hxa := hcl2 (hcore1 hvm) rfl hdatas hcl1
    have hxb := hcl4 (hcore3 hvm) rfl hdatas hcl3
    apply hcl8 rfl ht hdatas
    cases isMod <;> (
      simp only [letE, matchE, callE, vE, litE, isCleanNoU32, isCleanNoU32List,
        isCleanNoU32Arms, isSimplePat, hxa, hxb, Bool.and_true, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte]
      split
      · rfl
      · split <;> rfl)
  cases b with
  | lit l =>
    cases l with
    | nat k =>
      dsimp only at h
      split at h
      · split at h
        · cases isMod <;> simp only [↓reduceIte, Bool.false_eq_true] at h
          · obtain ⟨hle3, hcl3⟩ := coerceE_spec h
            exact ⟨(hle1.trans hle2).trans hle3, fun hvm ht hdatas =>
              hcl3 rfl ht hdatas (hcl2 (hcore1 hvm) rfl hdatas hcl1)⟩
          · obtain ⟨hle3, hcl3⟩ := coerceE_spec h
            refine ⟨(hle1.trans hle2).trans hle3, fun hvm ht hdatas => ?_⟩
            have hxa := hcl2 (hcore1 hvm) rfl hdatas hcl1
            exact hcl3 rfl ht hdatas (by simp [seqE, litE, isCleanNoU32, isSimplePat, hxa])
        · split at h
          · obtain ⟨s3, hle3, _, h⟩ := tMark_step_inv h (fun _ _ => rfl)
              (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            obtain ⟨hle4, hcl4⟩ := coerceE_spec h
            refine ⟨((hle1.trans hle2).trans hle3).trans hle4, fun hvm ht hdatas => ?_⟩
            have hxa := hcl2 (hcore1 hvm) rfl hdatas hcl1
            exact hcl4 rfl ht hdatas (by simp [callE, litE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name, hxa])
          · split at h
            · obtain ⟨s3, hle3, _, h⟩ := tMark_step_inv h (fun _ _ => rfl)
                (fun _ => by constructor <;> first | exact id | (intro _; rfl))
              obtain ⟨hle4, hcl4⟩ := coerceE_spec h
              refine ⟨((hle1.trans hle2).trans hle3).trans hle4, fun hvm ht hdatas => ?_⟩
              have hxa := hcl2 (hcore1 hvm) rfl hdatas hcl1
              exact hcl4 rfl ht hdatas (by simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name, hxa])
            · split at h
              · obtain ⟨s3, hle3, _, h⟩ := tMark_step_inv h (fun _ _ => rfl)
                  (fun _ => by constructor <;> first | exact id | (intro _; rfl))
                obtain ⟨hle4, hcl4⟩ := coerceE_spec h
                refine ⟨((hle1.trans hle2).trans hle3).trans hle4, fun hvm ht hdatas => ?_⟩
                have hxa := hcl2 (hcore1 hvm) rfl hdatas hcl1
                exact hcl4 rfl ht hdatas (by simp [callE, litE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name, hxa])
              · obtain ⟨s3, hle3, _, h⟩ := tMark_step_inv h (fun _ _ => rfl)
                  (fun _ => by constructor <;> first | exact id | (intro _; rfl))
                obtain ⟨hle4, hcl4⟩ := coerceE_spec h
                refine ⟨((hle1.trans hle2).trans hle3).trans hle4, fun hvm ht hdatas => ?_⟩
                have hxa := hcl2 (hcore1 hvm) rfl hdatas hcl1
                exact hcl4 rfl ht hdatas (by simp [callE, litE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name, hxa])
      · exact hDyn _ _ "divmod_56" natLimit (fun _ _ => rfl) (fun _ => rfl) rfl h
    | str _ => exact hDynPoly _ _ (fun _ _ => rfl) (fun _ => rfl) h
  | var _ | erased => exact hDynPoly _ _ (fun _ _ => rfl) (fun _ => rfl) h

theorem tPrimE_spec {cx : TCx} {vm : TVarMap} {op : Prim} {as : List Arg} {target : Rep}
    {st st' : TState} {e : Lower.Expr}
    (h : tPrimE cx vm op as target st = .ok (e, st')) :
    TStateLe st st' ∧
    (op.isWord = false → (∀ p ∈ vm, isNatCoreRep p.2.2 = true) →
      isNatCoreRep target = true → datasNatCoreReps cx.P cx.cert cx.feat = true →
      isCleanNoU32 e = true) := by
  have hwrap : ∀ {fW : TCx → Lower.Expr → Rep → TLowerM Lower.Expr}
      {cx' : TCx} {ce : Lower.Expr} {tgt : Rep} {s0 s1 : TState} {res : Lower.Expr},
      fW cx' ce tgt s0 = .ok (res, s1) →
      ∀ {fL : {α : Type} → Except String α → TLowerM α}
        {fM : (Demand → Demand) → TLowerM Unit},
      (∀ cx' ce tgt, fW cx' ce tgt =
        match tgt with
        | .enum ind =>
          match cx'.boolEnum? with
          | some (bind, tt, ff) =>
            if bind == ind then
              pure (matchE ce [(.literal 0, .construct (enumName ind) (some []) ff []),
                               (.wildcard, .construct (enumName ind) (some []) tt [])])
            else fL (throw "wrapBool: enum mismatch")
          | none => fL (throw "wrapBool: Bool enum missing")
        | .obj => do
          fM fun d => { d with needObj := true }
          let some (tt, ff) := (Lower.Cx.mk cx'.P).boolNames
            | fL (throw "wrapBool: Bool pins missing")
          pure (matchE ce [(.literal 0, mk ff []), (.wildcard, mk tt [])])
        | _ => fL (throw s!"wrapBool: unexpected target rep {reprStr tgt}")) →
      (∀ {α : Type} (x : Except String α) s, fL x s = match x with | .ok a => .ok (a, s) | .error e => .error e) →
      (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
      TStateLe s0 s1 ∧ (isCleanNoU32 ce = true → isCleanNoU32 res = true) := by
    intro fW cx' ce tgt s0 s1 res hw fL fM hW hfL hfM
    rw [hW] at hw
    cases tgt with
    | «enum» ind =>
      cases hb : cx'.boolEnum? with
      | none => simp [hb, hfL, throw, throwThe, MonadExceptOf.throw] at hw
      | some b =>
        rcases b with ⟨bind, tt, ff⟩
        simp only [hb] at hw
        split at hw
        · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          exact ⟨TStateLe.refl _, fun hce => by
            simp [matchE, isCleanNoU32, isCleanNoU32Arms, isSimplePat, isCleanNoU32List, hce]⟩
        · simp [hfL, throw, throwThe, MonadExceptOf.throw] at hw
    | obj =>
      simp only [bind, StateT.bind, Except.bind, hfM] at hw
      cases hb : (Lower.Cx.mk cx'.P).boolNames with
      | none => simp [hb, hfL, throw, throwThe, MonadExceptOf.throw] at hw
      | some tf =>
        rcases tf with ⟨tt, ff⟩
        simp only [hb, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        refine ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl,
          by constructor <;> first | exact id | (intro _; rfl)⟩, fun hce => ?_⟩
        simp [matchE, mk, isCleanNoU32, isCleanNoU32Arms, isSimplePat, isCleanNoU32List, hce]
    | irr | nat _ | w8 | w16 | w32 | w64 | data _ =>
      simp [hfL, throw, throwThe, MonadExceptOf.throw] at hw
  cases op with
  | word w wop =>
    exact ⟨tPrimE_word_le cx vm w wop as target st e st' h, fun hnw => by simp [Lam.Prim.isWord] at hnw⟩
  | arr _ =>
    unfold tPrimE at h
    dsimp only at h
    exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
  | natPred =>
    unfold tPrimE at h
    rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> dsimp only at h
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · obtain ⟨⟨ea, ra⟩, st1, h1, h⟩ := tBind_step_inv h
      obtain ⟨xf, st2, h2, h⟩ := tBind_step_inv h
      obtain ⟨hle3, h⟩ := tFreshLocal_step_inv h (fun _ => rfl)
      obtain ⟨hle1, hcl1, hcore1⟩ := tArgRaw_spec h1
      obtain ⟨hle2, hcl2⟩ := coerceE_spec h2
      obtain ⟨hle4, hcl4⟩ := coerceE_spec h
      refine ⟨((hle1.trans hle2).trans hle3).trans hle4, fun _ hvm ht hdatas => ?_⟩
      have hxf := hcl2 (hcore1 hvm) rfl hdatas hcl1
      apply hcl4 rfl ht hdatas
      simp [letE, matchE, subE, vE, litE, isCleanNoU32, isCleanNoU32Arms, isSimplePat, hxf]
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
  | natAdd =>
    unfold tPrimE at h
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at h
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · obtain ⟨⟨ea, ra⟩, st1, h1, h⟩ := tBind_step_inv h
      obtain ⟨⟨eb, rb⟩, st2, h2, h⟩ := tBind_step_inv h
      obtain ⟨xa, st3, h3, h⟩ := tBind_step_inv h
      obtain ⟨xb, st4, h4, h⟩ := tBind_step_inv h
      obtain ⟨hle1, hcl1, hcore1⟩ := tArgRaw_spec h1
      obtain ⟨hle2, hcl2, hcore2⟩ := tArgRaw_spec h2
      obtain ⟨hle3, hcl3⟩ := coerceE_spec h3
      obtain ⟨hle4, hcl4⟩ := coerceE_spec h4
      by_cases hfast : (ra.isFieldNat && rb.isFieldNat && ra.fieldBound + rb.fieldBound ≤ natLimit) = true
      · simp only [hfast, ↓reduceIte] at h
        obtain ⟨hle5, hcl5⟩ := coerceE_spec h
        refine ⟨(((hle1.trans hle2).trans hle3).trans hle4).trans hle5, fun _ hvm ht hdatas => ?_⟩
        have hxa := hcl3 (hcore1 hvm) rfl hdatas hcl1
        have hxb := hcl4 (hcore2 hvm) rfl hdatas hcl2
        exact hcl5 rfl ht hdatas (by simp [addE, isCleanNoU32, hxa, hxb])
      · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlit0 : (isLitNat 0 a || isLitNat 0 b) = true
        · simp only [hlit0, ↓reduceIte] at h
          obtain ⟨hle5, hcl5⟩ := coerceE_spec h
          refine ⟨(((hle1.trans hle2).trans hle3).trans hle4).trans hle5, fun _ hvm ht hdatas => ?_⟩
          have hxa := hcl3 (hcore1 hvm) rfl hdatas hcl1
          have hxb := hcl4 (hcore2 hvm) rfl hdatas hcl2
          exact hcl5 rfl ht hdatas (by simp [addE, isCleanNoU32, hxa, hxb])
        · simp only [hlit0, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hlit1 : (isLitNat 1 a || isLitNat 1 b) = true
          · simp only [hlit1, ↓reduceIte] at h
            obtain ⟨hle5, h⟩ := tFreshLocal_step_inv h (fun _ => rfl)
            obtain ⟨hle6, hcl6⟩ := coerceE_spec h
            refine ⟨((((hle1.trans hle2).trans hle3).trans hle4).trans hle5).trans hle6,
              fun _ hvm ht hdatas => ?_⟩
            have hxa := hcl3 (hcore1 hvm) rfl hdatas hcl1
            have hxb := hcl4 (hcore2 hvm) rfl hdatas hcl2
            apply hcl6 rfl ht hdatas
            simp [letE, seqE, addE, subE, vE, litE, isCleanNoU32, isSimplePat, hxa, hxb]
          · simp only [hlit1, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨s5, hle5, _, h⟩ := tMark_step_inv h (fun _ _ => rfl)
              (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            obtain ⟨hle6, h⟩ := tFreshLocal_step_inv h (fun _ => rfl)
            obtain ⟨hle7, hcl7⟩ := coerceE_spec h
            refine ⟨(((((hle1.trans hle2).trans hle3).trans hle4).trans hle5).trans hle6).trans hle7,
              fun _ hvm ht hdatas => ?_⟩
            have hxa := hcl3 (hcore1 hvm) rfl hdatas hcl1
            have hxb := hcl4 (hcore2 hvm) rfl hdatas hcl2
            apply hcl7 rfl ht hdatas
            simp [letE, seqE, addE, callE, vE, isCleanNoU32, isCleanNoU32List, isSimplePat,
              isPeepholeU32Name, hxa, hxb]
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
  | natSub =>
    unfold tPrimE at h
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at h
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · obtain ⟨⟨ea, ra⟩, st1, h1, h⟩ := tBind_step_inv h
      obtain ⟨xa, st2, h2, h⟩ := tBind_step_inv h
      obtain ⟨hle1, hcl1, hcore1⟩ := tArgRaw_spec h1
      obtain ⟨hle2, hcl2⟩ := coerceE_spec h2
      have hFallback : ∀ (fM : (Demand → Demand) → TLowerM Unit),
          (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
          (do let (eb, rb) ← tArgRaw cx vm b
              let xb ← coerceE cx rb (.nat natLimit) eb
              fM fun d => { d with needSubBorrow56 := true }
              let sbName := subBorrowFnName ra rb
              coerceE cx (.nat ra.fieldBound) target (.project (callE sbName [xa, xb]) 0)) st2 =
            .ok (e, st') →
          TStateLe st2 st' ∧
          ((∀ p ∈ vm, isNatCoreRep p.2.2 = true) → isNatCoreRep target = true →
            datasNatCoreReps cx.P cx.cert cx.feat = true → isCleanNoU32 xa = true →
            isCleanNoU32 e = true) := by
        intro fM hfM h0
        obtain ⟨⟨eb, rb⟩, st3, h3, h0⟩ := tBind_step_inv h0
        obtain ⟨xb, st4, h4, h0⟩ := tBind_step_inv h0
        obtain ⟨s5, hle5, _, h0⟩ := tMark_step_inv h0 hfM
          (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        obtain ⟨hle3, hcl3, hcore3⟩ := tArgRaw_spec h3
        obtain ⟨hle4, hcl4⟩ := coerceE_spec h4
        obtain ⟨hle6, hcl6⟩ := coerceE_spec h0
        refine ⟨((hle3.trans hle4).trans hle5).trans hle6, fun hvm ht hdatas hxa => ?_⟩
        have hxb := hcl4 (hcore3 hvm) rfl hdatas hcl3
        apply hcl6 rfl ht hdatas
        simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name_subBorrowFnName, hxa, hxb]
      cases b with
      | lit l =>
        cases l with
        | nat k =>
          cases k with
          | zero =>
            obtain ⟨hle3, hcl3⟩ := coerceE_spec h
            exact ⟨(hle1.trans hle2).trans hle3, fun _ hvm ht hdatas =>
              hcl3 rfl ht hdatas (hcl2 (hcore1 hvm) rfl hdatas hcl1)⟩
          | succ k' =>
            by_cases hk : k' + 1 ≤ 4
            · simp only [hk, ↓reduceIte] at h
              obtain ⟨hle3, h⟩ := tFreshLocal_step_inv h (fun _ => rfl)
              obtain ⟨hle4, hcl4⟩ := coerceE_spec h
              have hcs : ∀ (fC : Lower.Expr → Nat → Lower.Expr),
                  (∀ x n, fC x n = constSubMatchE x n) →
                  isCleanNoU32 (fC (vE (localName st2.nextLocal)) (k' + 1)) = true := by
                intro fC hfC; rw [hfC]; exact isCleanNoU32_constSubMatchE rfl _
              refine ⟨((hle1.trans hle2).trans hle3).trans hle4, fun _ hvm ht hdatas => ?_⟩
              have hxa := hcl2 (hcore1 hvm) rfl hdatas hcl1
              apply hcl4 rfl ht hdatas
              exact isCleanNoU32_letE hxa (hcs _ (fun _ _ => rfl))
            · simp only [hk, ↓reduceIte] at h
              obtain ⟨hle3, hcl3⟩ := hFallback _ (fun _ _ => rfl) h
              exact ⟨(hle1.trans hle2).trans hle3, fun _ hvm ht hdatas =>
                hcl3 hvm ht hdatas (hcl2 (hcore1 hvm) rfl hdatas hcl1)⟩
        | str s =>
          obtain ⟨hle3, hcl3⟩ := hFallback _ (fun _ _ => rfl) h
          exact ⟨(hle1.trans hle2).trans hle3, fun _ hvm ht hdatas =>
            hcl3 hvm ht hdatas (hcl2 (hcore1 hvm) rfl hdatas hcl1)⟩
      | var _ | erased =>
        obtain ⟨hle3, hcl3⟩ := hFallback _ (fun _ _ => rfl) h
        exact ⟨(hle1.trans hle2).trans hle3, fun _ hvm ht hdatas =>
          hcl3 hvm ht hdatas (hcl2 (hcore1 hvm) rfl hdatas hcl1)⟩
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
  | natMul =>
    unfold tPrimE at h
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at h
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · obtain ⟨⟨ea, ra⟩, st1, h1, h⟩ := tBind_step_inv h
      obtain ⟨⟨eb, rb⟩, st2, h2, h⟩ := tBind_step_inv h
      obtain ⟨xa, st3, h3, h⟩ := tBind_step_inv h
      obtain ⟨xb, st4, h4, h⟩ := tBind_step_inv h
      obtain ⟨hle1, hcl1, hcore1⟩ := tArgRaw_spec h1
      obtain ⟨hle2, hcl2, hcore2⟩ := tArgRaw_spec h2
      obtain ⟨hle3, hcl3⟩ := coerceE_spec h3
      obtain ⟨hle4, hcl4⟩ := coerceE_spec h4
      by_cases hfast : (ra.isFieldNat && rb.isFieldNat && ra.fieldBound * rb.fieldBound ≤ natLimit) = true
      · simp only [hfast, ↓reduceIte] at h
        obtain ⟨hle5, hcl5⟩ := coerceE_spec h
        refine ⟨(((hle1.trans hle2).trans hle3).trans hle4).trans hle5, fun _ hvm ht hdatas => ?_⟩
        have hxa := hcl3 (hcore1 hvm) rfl hdatas hcl1
        have hxb := hcl4 (hcore2 hvm) rfl hdatas hcl2
        exact hcl5 rfl ht hdatas (by simp [mulE, isCleanNoU32, hxa, hxb])
      · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨s5, hle5, _, h⟩ := tMark_step_inv h (fun _ _ => rfl)
          (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        obtain ⟨hle6, hcl6⟩ := coerceE_spec h
        refine ⟨((((hle1.trans hle2).trans hle3).trans hle4).trans hle5).trans hle6,
          fun _ hvm ht hdatas => ?_⟩
        have hxa := hcl3 (hcore1 hvm) rfl hdatas hcl1
        have hxb := hcl4 (hcore2 hvm) rfl hdatas hcl2
        apply hcl6 rfl ht hdatas
        simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name, hxa, hxb]
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
  | natDiv =>
    unfold tPrimE at h
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at h
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · obtain ⟨hle, hcl⟩ := tDivModE_spec h
      exact ⟨hle, fun _ hvm ht hdatas => hcl hvm ht hdatas⟩
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
  | natMod =>
    unfold tPrimE at h
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at h
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · obtain ⟨hle, hcl⟩ := tDivModE_spec h
      exact ⟨hle, fun _ hvm ht hdatas => hcl hvm ht hdatas⟩
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
  | natPow | natGcd | natShl | natShr =>
    unfold tPrimE at h
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at h
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · obtain ⟨xa, st1, h1, h⟩ := tBind_step_inv h
      obtain ⟨xb, st2, h2, h⟩ := tBind_step_inv h
      obtain ⟨s3, hle3, _, h⟩ := tMark_step_inv h (fun _ _ => rfl)
        (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨hle1, hcl1⟩ := tArgE_spec h1
      obtain ⟨hle2, hcl2⟩ := tArgE_spec h2
      obtain ⟨hle4, hcl4⟩ := coerceE_spec h
      refine ⟨((hle1.trans hle2).trans hle3).trans hle4, fun _ hvm ht hdatas => ?_⟩
      have hxa := hcl1 hvm rfl hdatas
      have hxb := hcl2 hvm rfl hdatas
      apply hcl4 rfl ht hdatas
      simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name, hxa, hxb]
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
  | natBeq =>
    unfold tPrimE at h
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at h
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · by_cases hw64 : (argIsW64Var vm a || argIsW64Var vm b) = true
      · simp only [hw64, ↓reduceIte] at h
        obtain ⟨xa, st1, h1, h⟩ := tBind_step_inv h
        obtain ⟨xb, st2, h2, h⟩ := tBind_step_inv h
        obtain ⟨s3, hle3, _, h⟩ := tMark_step_inv h (fun _ _ => rfl)
          (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        obtain ⟨hle1, _⟩ := tArgE_spec h1
        obtain ⟨hle2, _⟩ := tArgE_spec h2
        obtain ⟨hle4, _⟩ := hwrap h (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        refine ⟨((hle1.trans hle2).trans hle3).trans hle4, fun _ hvm _ _ => ?_⟩
        simp [argIsW64Var_eq_false hvm] at hw64
      · simp only [hw64, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨xa, st1, h1, h⟩ := tBind_step_inv h
        obtain ⟨xb, st2, h2, h⟩ := tBind_step_inv h
        obtain ⟨hle1, hcl1⟩ := tArgE_spec h1
        obtain ⟨hle2, hcl2⟩ := tArgE_spec h2
        obtain ⟨hle3, hcl3⟩ := hwrap h (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        refine ⟨(hle1.trans hle2).trans hle3, fun _ hvm _ hdatas => ?_⟩
        have hxa := hcl1 hvm rfl hdatas
        have hxb := hcl2 hvm rfl hdatas
        apply hcl3
        simp [matchE, subE, litE, isCleanNoU32, isCleanNoU32Arms, isSimplePat, hxa, hxb]
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
  | natBle =>
    unfold tPrimE at h
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at h
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · by_cases hw64 : (argIsW64Var vm a || argIsW64Var vm b) = true
      · simp only [hw64, ↓reduceIte] at h
        obtain ⟨xa, st1, h1, h⟩ := tBind_step_inv h
        obtain ⟨xb, st2, h2, h⟩ := tBind_step_inv h
        obtain ⟨s3, hle3, _, h⟩ := tMark_step_inv h (fun _ _ => rfl)
          (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        obtain ⟨hle1, _⟩ := tArgE_spec h1
        obtain ⟨hle2, _⟩ := tArgE_spec h2
        obtain ⟨hle4, _⟩ := hwrap h (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        refine ⟨((hle1.trans hle2).trans hle3).trans hle4, fun _ hvm _ _ => ?_⟩
        simp [argIsW64Var_eq_false hvm] at hw64
      · simp only [hw64, Bool.false_eq_true, ↓reduceIte] at h
        cases hkb : smallLitNat? 3 b with
        | some k =>
          simp only [hkb] at h
          obtain ⟨⟨ea, ra⟩, st1, h1, h⟩ := tBind_step_inv h
          obtain ⟨xa, st2, h2, h⟩ := tBind_step_inv h
          obtain ⟨⟨ttE, ffE⟩, st3, h3, h⟩ := tBind_step_inv h
          dsimp only at h
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hle1, hcl1, hcore1⟩ := tArgRaw_spec h1
          obtain ⟨hle2, hcl2⟩ := coerceE_spec h2
          obtain ⟨hle3, htt, hff⟩ := boolPairExpr_spec h3
          refine ⟨(hle1.trans hle2).trans hle3, fun _ hvm _ hdatas => ?_⟩
          exact isCleanNoU32_constCmpExpr (hcl2 (hcore1 hvm) rfl hdatas hcl1) htt hff (k + 1)
        | none =>
          simp only [hkb] at h
          cases hka : smallLitNat? 3 a with
          | some k =>
            simp only [hka] at h
            obtain ⟨⟨eb, rb⟩, st1, h1, h⟩ := tBind_step_inv h
            obtain ⟨xb, st2, h2, h⟩ := tBind_step_inv h
            obtain ⟨⟨ttE, ffE⟩, st3, h3, h⟩ := tBind_step_inv h
            dsimp only at h
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hle1, hcl1, hcore1⟩ := tArgRaw_spec h1
            obtain ⟨hle2, hcl2⟩ := coerceE_spec h2
            obtain ⟨hle3, htt, hff⟩ := boolPairExpr_spec h3
            refine ⟨(hle1.trans hle2).trans hle3, fun _ hvm _ hdatas => ?_⟩
            exact isCleanNoU32_constCmpExpr (hcl2 (hcore1 hvm) rfl hdatas hcl1) hff htt k
          | none =>
            simp only [hka] at h
            obtain ⟨⟨ea, ra⟩, st1, h1, h⟩ := tBind_step_inv h
            obtain ⟨⟨eb, rb⟩, st2, h2, h⟩ := tBind_step_inv h
            obtain ⟨xa, st3, h3, h⟩ := tBind_step_inv h
            obtain ⟨xb, st4, h4, h⟩ := tBind_step_inv h
            obtain ⟨s5, hle5, _, h⟩ := tMark_step_inv h (fun _ _ => rfl)
              (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            obtain ⟨hle1, hcl1, hcore1⟩ := tArgRaw_spec h1
            obtain ⟨hle2, hcl2, hcore2⟩ := tArgRaw_spec h2
            obtain ⟨hle3, hcl3⟩ := coerceE_spec h3
            obtain ⟨hle4, hcl4⟩ := coerceE_spec h4
            obtain ⟨hle6, hcl6⟩ := hwrap h (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            refine ⟨((((hle1.trans hle2).trans hle3).trans hle4).trans hle5).trans hle6,
              fun _ hvm _ hdatas => ?_⟩
            have hxa := hcl3 (hcore1 hvm) rfl hdatas hcl1
            have hxb := hcl4 (hcore2 hvm) rfl hdatas hcl2
            apply hcl6
            simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name_subBorrowFnName, hxa, hxb]
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
  | natBlt =>
    unfold tPrimE at h
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at h
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · by_cases hw64 : (argIsW64Var vm a || argIsW64Var vm b) = true
      · simp only [hw64, ↓reduceIte] at h
        obtain ⟨xa, st1, h1, h⟩ := tBind_step_inv h
        obtain ⟨xb, st2, h2, h⟩ := tBind_step_inv h
        obtain ⟨s3, hle3, _, h⟩ := tMark_step_inv h (fun _ _ => rfl)
          (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        obtain ⟨hle1, _⟩ := tArgE_spec h1
        obtain ⟨hle2, _⟩ := tArgE_spec h2
        obtain ⟨hle4, _⟩ := hwrap h (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        refine ⟨((hle1.trans hle2).trans hle3).trans hle4, fun _ hvm _ _ => ?_⟩
        simp [argIsW64Var_eq_false hvm] at hw64
      · simp only [hw64, Bool.false_eq_true, ↓reduceIte] at h
        cases hkb : smallLitNat? 4 b with
        | some k =>
          simp only [hkb] at h
          obtain ⟨⟨ea, ra⟩, st1, h1, h⟩ := tBind_step_inv h
          obtain ⟨xa, st2, h2, h⟩ := tBind_step_inv h
          obtain ⟨⟨ttE, ffE⟩, st3, h3, h⟩ := tBind_step_inv h
          dsimp only at h
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hle1, hcl1, hcore1⟩ := tArgRaw_spec h1
          obtain ⟨hle2, hcl2⟩ := coerceE_spec h2
          obtain ⟨hle3, htt, hff⟩ := boolPairExpr_spec h3
          refine ⟨(hle1.trans hle2).trans hle3, fun _ hvm _ hdatas => ?_⟩
          exact isCleanNoU32_constCmpExpr (hcl2 (hcore1 hvm) rfl hdatas hcl1) htt hff k
        | none =>
          simp only [hkb] at h
          cases hka : smallLitNat? 3 a with
          | some k =>
            simp only [hka] at h
            obtain ⟨⟨eb, rb⟩, st1, h1, h⟩ := tBind_step_inv h
            obtain ⟨xb, st2, h2, h⟩ := tBind_step_inv h
            obtain ⟨⟨ttE, ffE⟩, st3, h3, h⟩ := tBind_step_inv h
            dsimp only at h
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hle1, hcl1, hcore1⟩ := tArgRaw_spec h1
            obtain ⟨hle2, hcl2⟩ := coerceE_spec h2
            obtain ⟨hle3, htt, hff⟩ := boolPairExpr_spec h3
            refine ⟨(hle1.trans hle2).trans hle3, fun _ hvm _ hdatas => ?_⟩
            exact isCleanNoU32_constCmpExpr (hcl2 (hcore1 hvm) rfl hdatas hcl1) hff htt (k + 1)
          | none =>
            simp only [hka] at h
            obtain ⟨⟨ea, ra⟩, st1, h1, h⟩ := tBind_step_inv h
            obtain ⟨⟨eb, rb⟩, st2, h2, h⟩ := tBind_step_inv h
            obtain ⟨xa, st3, h3, h⟩ := tBind_step_inv h
            obtain ⟨xb, st4, h4, h⟩ := tBind_step_inv h
            obtain ⟨s5, hle5, _, h⟩ := tMark_step_inv h (fun _ _ => rfl)
              (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            obtain ⟨hle1, hcl1, hcore1⟩ := tArgRaw_spec h1
            obtain ⟨hle2, hcl2, hcore2⟩ := tArgRaw_spec h2
            obtain ⟨hle3, hcl3⟩ := coerceE_spec h3
            obtain ⟨hle4, hcl4⟩ := coerceE_spec h4
            obtain ⟨hle6, hcl6⟩ := hwrap h (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            refine ⟨((((hle1.trans hle2).trans hle3).trans hle4).trans hle5).trans hle6,
              fun _ hvm _ hdatas => ?_⟩
            have hxa := hcl3 (hcore1 hvm) rfl hdatas hcl1
            have hxb := hcl4 (hcore2 hvm) rfl hdatas hcl2
            apply hcl6
            simp [subE, callE, litE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name_subBorrowFnName, hxa, hxb]
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
  | natLand | natLor | natXor =>
    unfold tPrimE at h
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at h
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    · obtain ⟨⟨ea, ra⟩, st1, h1, h⟩ := tBind_step_inv h
      obtain ⟨⟨eb, rb⟩, st2, h2, h⟩ := tBind_step_inv h
      obtain ⟨xa, st3, h3, h⟩ := tBind_step_inv h
      obtain ⟨xb, st4, h4, h⟩ := tBind_step_inv h
      obtain ⟨s5, hle5, _, h⟩ := tMark_step_inv h (fun _ _ => rfl)
        (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨hle1, hcl1, hcore1⟩ := tArgRaw_spec h1
      obtain ⟨hle2, hcl2, hcore2⟩ := tArgRaw_spec h2
      obtain ⟨hle3, hcl3⟩ := coerceE_spec h3
      obtain ⟨hle4, hcl4⟩ := coerceE_spec h4
      split at h
      · obtain ⟨hle6, hcl6⟩ := coerceE_spec h
        refine ⟨((((hle1.trans hle2).trans hle3).trans hle4).trans hle5).trans hle6,
          fun _ hvm ht hdatas => ?_⟩
        have hxa := hcl3 (hcore1 hvm) rfl hdatas hcl1
        have hxb := hcl4 (hcore2 hvm) rfl hdatas hcl2
        apply hcl6 rfl ht hdatas
        simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name, hxa, hxb]
      · obtain ⟨hle6, hcl6⟩ := coerceE_spec h
        refine ⟨((((hle1.trans hle2).trans hle3).trans hle4).trans hle5).trans hle6,
          fun _ hvm ht hdatas => ?_⟩
        have hxa := hcl3 (hcore1 hvm) rfl hdatas hcl1
        have hxb := hcl4 (hcore2 hvm) rfl hdatas hcl2
        apply hcl6 rfl ht hdatas
        simp [callE, wordE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name, hxa, hxb]
    · exact False.elim (tLift_throw_elim h (fun _ _ => rfl))

/-! ### `tTrapE`, `stepDownNat`, `tRhsE`, `tCaseE`, `tCodeE`, `tFunE`, `tEntryE` Specs -/

private theorem tTrapE_ok_inv
    {fTrap : TCx → Rep → String → TLowerM Lower.Expr}
    {cx : TCx} {r : Rep} {msg : String} {st st' : TState} {e : Lower.Expr}
    (h : fTrap cx r msg st = .ok (e, st'))
    {fDummy : Nat → TCx → Rep → TLowerM Lower.Expr}
    {fL : {α : Type} → Except String α → TLowerM α}
    {fM : (Demand → Demand) → TLowerM Unit}
    (hTrap : ∀ cx r msg, fTrap cx r msg =
      (fDummy (cx.cert.datas.length + 2) cx r >>= fun dv =>
        pure (seqE (.builtin (.assertEq (assertion msg)) [litE 0, litE 1]) dv)))
    (hDef : ∀ fuel cx r, fDummy fuel cx r =
      match r with
      | .irr => pure (.tuple [])
      | .nat _ | .w8 | .w16 => pure (litE 0)
      | .w32 => pure (callE "UInt32::from_field" [litE 0])
      | .w64 => do fM fun d => { d with needU64Bitwise := true }; pure (callE "UInt64::from_field" [litE 0])
      | .enum ind => do
        let some (k :: _) := cx.cert.enum? ind | fL (throw s!"dummy: empty enum {ind}")
        let some (idx, e) := cx.ctorEntry? k | fL (throw "dummy: missing enum ctor")
        pure (.construct (enumName ind) (some []) (ctorNameOf idx e.key) [])
      | .data d =>
        match fuel with
        | 0 => fL (throw s!"dummy: data {d} exceeded depth")
        | fuel' + 1 => do
          let some D := cx.cert.data? d | fL (throw s!"dummy: missing data {d}")
          let some (k, fl) := D.ctors.find? (fun (_, fl) => fl.all fun s => cx.rep s != .data d)
            | fL (throw s!"dummy: data {d} has no base constructor")
          let some (idx, e) := cx.ctorEntry? k | fL (throw "dummy: missing data ctor")
          let args ← fl.mapM fun s => do
            let fr := cx.rep s
            let dv ← fDummy fuel' cx fr
            pure (if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.store dv else dv)
          let node : Lower.Expr := .construct (dataName d) (some []) (ctorNameOf idx e.key) args
          pure (if dataIsPtr cx.P cx.cert cx.feat d then Aiur.Generic.Expr.store node else node)
      | .obj => do fM fun d => { d with needObj := true }; pure erasedE)
    (hfL : ∀ {α : Type} (x : Except String α) s, fL x s = match x with | .ok a => .ok (a, s) | .error e => .error e)
    (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) :
    isTrapExpr e ∧ TStateLe st st' ∧
    (isNatCoreRep r = true → datasNatCoreReps cx.P cx.cert cx.feat = true →
      isCleanNoU32 e = true) := by
  have hDef' : ∀ fuel cx r, fDummy fuel cx r =
      match r with
      | .irr => pure (.tuple [])
      | .nat _ | .w8 | .w16 => pure (litE 0)
      | .w32 => pure (callE "UInt32::from_field" [litE 0])
      | .w64 => fun st => .ok (callE "UInt64::from_field" [litE 0],
          { st with demand := { st.demand with needU64Bitwise := true } })
      | .enum ind => fun st =>
        match cx.cert.enum? ind with
        | some (k :: _) =>
          match cx.ctorEntry? k with
          | some (idx, e) => .ok (.construct (enumName ind) (some []) (ctorNameOf idx e.key) [], st)
          | none => .error "dummy: missing enum ctor"
        | _ => .error s!"dummy: empty enum {ind}"
      | .data d =>
        match fuel with
        | 0 => fun _ => .error s!"dummy: data {d} exceeded depth"
        | fuel' + 1 => fun st =>
          match cx.cert.data? d with
          | none => .error s!"dummy: missing data {d}"
          | some D =>
            match D.ctors.find? (fun (_, fl) => fl.all fun s => cx.rep s != .data d) with
            | none => .error s!"dummy: data {d} has no base constructor"
            | some (k, fl) =>
              match cx.ctorEntry? k with
              | none => .error "dummy: missing data ctor"
              | some (idx, e) =>
                match (fl.mapM (m := TLowerM) fun s => do
                  let fr := cx.rep s
                  let dv ← fDummy fuel' cx fr
                  return if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then .store dv else dv) st with
                | .error err => .error err
                | .ok (args, st') =>
                  let node : Lower.Expr := .construct (dataName d) (some []) (ctorNameOf idx e.key) args
                  .ok (if dataIsPtr cx.P cx.cert cx.feat d then Aiur.Generic.Expr.store node else node, st')
      | .obj => fun st => .ok (erasedE, { st with demand := { st.demand with needObj := true } }) := by
    intro fuel cx' r'
    funext s
    rw [hDef]
    cases r' with
    | irr | nat _ | w8 | w16 | w32 => rfl
    | w64 => simp [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM]
    | obj => simp [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM]
    | «enum» ind =>
      cases he : cx'.cert.enum? ind with
      | none => simp [he, hfL, throw, throwThe, MonadExceptOf.throw]
      | some ks =>
        cases ks with
        | nil => simp [he, hfL, throw, throwThe, MonadExceptOf.throw]
        | cons k _ =>
          cases hc : cx'.ctorEntry? k with
          | none => simp [he, hc, hfL, throw, throwThe, MonadExceptOf.throw]
          | some _ => simp [he, hc, pure, StateT.pure, Except.pure]
    | data d =>
      cases fuel with
      | zero => simp [hfL, throw, throwThe, MonadExceptOf.throw]
      | succ fuel' =>
        cases hD : cx'.cert.data? d with
        | none => simp [hD, hfL, throw, throwThe, MonadExceptOf.throw]
        | some D =>
          cases hfind : D.ctors.find? (fun (_, fl) => fl.all fun s => cx'.rep s != .data d) with
          | none => simp [hD, hfind, hfL, throw, throwThe, MonadExceptOf.throw]
          | some kfl =>
            cases hc : cx'.ctorEntry? kfl.1 with
            | none => simp [hD, hfind, hc, hfL, throw, throwThe, MonadExceptOf.throw]
            | some _ =>
              simp only [hD, hfind, hc, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
              cases (List.mapM (m := TLowerM) _ kfl.2) s <;> rfl
  have hTrap' : ∀ cx r msg st, fTrap cx r msg st =
      match fDummy (cx.cert.datas.length + 2) cx r st with
      | .error err => .error err
      | .ok (dv, st') =>
        .ok (seqE (.builtin (.assertEq (assertion msg)) [litE 0, litE 1]) dv, st') := by
    intro cx' r' msg' s
    rw [hTrap]
    simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
    cases fDummy (cx'.cert.datas.length + 2) cx' r' s <;> rfl
  exact trapSpec_poly fTrap fDummy hTrap' (dummySpec_poly fDummy hDef') cx r msg st e st' h

private theorem stepDownNat_ok_inv
    {fS : TCx → OffMap → Var → String → Rep → Rep → TLowerM (Lower.Expr × Option (String × Nat))}
    {cx : TCx} {offs : OffMap} {x : Var} {nx : String} {rx target : Rep}
    {st st' : TState} {e : Lower.Expr} {off? : Option (String × Nat)}
    (h : fS cx offs x nx rx target st = .ok ((e, off?), st'))
    (heq : ∀ cx offs x nx rx target s, fS cx offs x nx rx target s =
      (match offs.lookup x with
       | some (baseNm, d) =>
         if d < 256 then do
           let e ← coerceE cx (.nat rx.fieldBound) target (subE (vE baseNm) (litE (d + 1)))
           let off? := match target with | .nat _ => some (baseNm, d + 1) | _ => none
           pure (e, off?)
         else do
           let e ← coerceE cx (.nat rx.fieldBound) target (subE (vE nx) (litE 1))
           let off? := match target with | .nat _ => some (nx, 1) | _ => none
           pure (e, off?)
       | none => do
         let e ← coerceE cx (.nat rx.fieldBound) target (subE (vE nx) (litE 1))
         let off? := match target with | .nat _ => some (nx, 1) | _ => none
         pure (e, off?)) s) :
    TStateLe st st' ∧
    (isNatCoreRep target = true → datasNatCoreReps cx.P cx.cert cx.feat = true →
      isCleanNoU32 e = true) ∧
    (∀ baseNm d, off? = some (baseNm, d) →
      baseNm = nx ∨ baseNm ∈ offs.map (fun p => p.2.1)) := by
  rw [heq] at h
  cases hl : offs.lookup x with
  | none =>
    simp only [hl] at h
    obtain ⟨e1, st1, h1, h2⟩ := tBind_step_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
    obtain ⟨hle, hcl⟩ := coerceE_spec h1
    refine ⟨hle, fun ht hdatas => hcl rfl ht hdatas (by simp [subE, vE, litE, isCleanNoU32]), ?_⟩
    intro baseNm d ho
    cases target <;> simp at ho
    exact Or.inl ho.1.symm
  | some bd =>
    rcases bd with ⟨base0, d0⟩
    simp only [hl] at h
    by_cases hlt : d0 < 256
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨e1, st1, h1, h2⟩ := tBind_step_inv h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
      obtain ⟨hle, hcl⟩ := coerceE_spec h1
      refine ⟨hle, fun ht hdatas => hcl rfl ht hdatas (by simp [subE, vE, litE, isCleanNoU32]), ?_⟩
      intro baseNm d ho
      cases target <;> simp at ho
      have hm := mem_of_lookup_eq_some hl
      exact Or.inr (List.mem_map.mpr ⟨(x, (base0, d0)), hm, ho.1⟩)
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨e1, st1, h1, h2⟩ := tBind_step_inv h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
      obtain ⟨hle, hcl⟩ := coerceE_spec h1
      refine ⟨hle, fun ht hdatas => hcl rfl ht hdatas (by simp [subE, vE, litE, isCleanNoU32]), ?_⟩
      intro baseNm d ho
      cases target <;> simp at ho
      exact Or.inl ho.1.symm

/-- Predicate asserting that every function in `cx.P` uses core representations for
its return value and parameters. -/
def FunCoreRepsOk (cx : TCx) : Prop :=
  ∀ f fd, cx.P.fun? f = some fd → f < cx.P.size →
    isNatCoreRep (cx.rep (cx.funShapes f).ret) = true ∧
    ∀ p ∈ fd.params.map Prod.fst, isNatCoreRep (cx.rep ((cx.funShapes f).var p)) = true

theorem funCoreRepsOk_of_coreProgram {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} (h : coreProgram P cert = true) :
    FunCoreRepsOk { P, cert, feat := scanFeatures P, sched } := by
  intro f fd hfun hsz
  obtain ⟨_, _, _, hret, hparams, _⟩ := coreProgram_funInfo h hfun hsz
  exact ⟨hret, hparams⟩

theorem funCoreRepsOk_of_natCoreProgram {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} (h : natCoreProgram P cert = true) :
    FunCoreRepsOk { P, cert, feat := scanFeatures P, sched } :=
  funCoreRepsOk_of_coreProgram (natCoreProgram_coreProgram h)

theorem tRhsE_spec {cx : TCx} {vm : TVarMap} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {r : Rhs} {target : Rep} {st st' : TState} {e : Lower.Expr} {off? : Option (String × Nat)}
    (h : tRhsE cx vm nz offs loaded r target st = .ok ((e, off?), st')) :
    TStateLe st st' ∧
    ((match r with | .prim op _ => !op.isWord | _ => true) = true →
     (∀ p ∈ vm, isNatCoreRep p.2.2 = true) →
     isNatCoreRep target = true →
     datasNatCoreReps cx.P cx.cert cx.feat = true →
     FunCoreRepsOk cx →
     isCleanNoU32 e = true) ∧
    (∀ baseNm d, off? = some (baseNm, d) →
      baseNm ∈ vm.map (fun p => p.2.1) ∨ baseNm ∈ offs.map (fun p => p.2.1)) := by
  cases r with
  | arg a =>
    unfold tRhsE at h
    obtain ⟨e1, st1, h1, h2⟩ := tBind_step_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
    obtain ⟨hle, hcl⟩ := tArgE_spec h1
    refine ⟨hle, fun _ hvm ht hdatas _ => hcl hvm ht hdatas, ?_⟩
    intro baseNm d ho
    cases a <;> cases target <;> simp at ho
    exact Or.inr (List.mem_map.mpr ⟨(_, (baseNm, d)), mem_of_lookup_eq_some ho, rfl⟩)
  | ctor c as =>
    unfold tRhsE at h
    cases hce : cx.ctorEntry? c.key with
    | none =>
      simp only [hce] at h
      exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    | some ie =>
      rcases ie with ⟨idx, entry⟩
      simp only [hce] at h
      by_cases har : (as.length == entry.arity && c.arity == entry.arity) = true
      · simp only [har, ↓reduceIte] at h
        cases target with
        | «enum» ind =>
          obtain ⟨e1, s1, h1, h2⟩ := tBind_step_inv h
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1 h2
          obtain ⟨rfl, rfl⟩ := h1
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
          exact ⟨TStateLe.refl _, fun _ _ _ _ _ => rfl, fun _ _ ho => by cases ho⟩
        | data d =>
          cases hD : cx.cert.data? d with
          | none =>
            simp only [hD] at h
            obtain ⟨_, _, h1, _⟩ := tBind_step_inv h
            exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
          | some D =>
            simp only [hD] at h
            cases hf : D.ctors.find? (·.1 == c.key) with
            | none =>
              simp only [hf] at h
              obtain ⟨_, _, h1, _⟩ := tBind_step_inv h
              exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
            | some kfl =>
              rcases kfl with ⟨k', fl⟩
              simp only [hf] at h
              obtain ⟨fes, st1, hmap, h2⟩ := tBind_step_inv h
              obtain ⟨e1, st2, h2a, h2b⟩ := tBind_step_inv h2
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2a h2b
              obtain ⟨rfl, rfl⟩ := h2a
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2b
              have hlist : ∀ (ls : List (Arg × Shape)) (s0 s1 : TState) (es : List Lower.Expr),
                  (∀ p ∈ ls, p.2 ∈ fl) →
                  (ls.mapM (m := TLowerM) fun (a, sh) => do
                    let fr := cx.rep sh
                    let ae ← tArgE cx vm a fr
                    pure (if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.store ae else ae)) s0 =
                    .ok (es, s1) →
                  TStateLe s0 s1 ∧
                  ((∀ p ∈ vm, isNatCoreRep p.2.2 = true) → datasNatCoreReps cx.P cx.cert cx.feat = true →
                    isCleanNoU32List es = true) := by
                intro ls
                induction ls with
                | nil =>
                  intro s0 s1 es _ h0
                  simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                    Except.ok.injEq, Prod.mk.injEq] at h0
                  obtain ⟨rfl, rfl⟩ := h0; exact ⟨TStateLe.refl _, fun _ _ => rfl⟩
                | cons hd tl ih =>
                  intro s0 s1 es hsub h0
                  rw [List.mapM_cons] at h0
                  obtain ⟨e1, sa, h1, h0⟩ := tBind_step_inv h0
                  obtain ⟨es2, sb, h2, h0⟩ := tBind_step_inv h0
                  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
                  obtain ⟨rfl, rfl⟩ := h0
                  obtain ⟨ae, sa', hae, h1'⟩ := tBind_step_inv h1
                  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1'
                  obtain ⟨rfl, rfl⟩ := h1'
                  obtain ⟨hle1, hcl1⟩ := tArgE_spec hae
                  obtain ⟨hle2, hcl2⟩ := ih sa' sb es2 (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) h2
                  refine ⟨hle1.trans hle2, fun hvm hdatas => ?_⟩
                  have hcore : isNatCoreRep (cx.rep hd.2) = true :=
                    datasNatCoreReps_field hdatas hD (List.mem_of_find?_eq_some hf) (hsub hd List.mem_cons_self)
                  have haec := hcl1 hvm hcore hdatas
                  have hcl1' : isCleanNoU32 (if dataFieldNeedsPtr cx.P cx.cert cx.feat d (cx.rep hd.2)
                      then Aiur.Generic.Expr.store ae else ae) = true := by
                    split <;> simpa [isCleanNoU32] using haec
                  simp [isCleanNoU32List, hcl1', hcl2 hvm hdatas]
              obtain ⟨hle, hcl⟩ := hlist (as.zip fl) st st1 fes (fun p hp => (List.of_mem_zip hp).2) hmap
              refine ⟨hle, fun _ hvm _ hdatas _ => by split <;> simpa [isCleanNoU32] using hcl hvm hdatas,
                fun _ _ ho => by cases ho⟩
        | irr | nat _ | w8 | w16 | w32 | w64 | obj =>
          obtain ⟨s1, hle1, _, hm⟩ := tMark_step_inv h (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          obtain ⟨argEs, s2, hmap, hm⟩ := tBind_step_inv hm
          obtain ⟨e1, s3, h3, hm⟩ := tBind_step_inv hm
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
          obtain ⟨hle3, hcl3⟩ := coerceE_spec h3
          have hlist : ∀ (ls : List Arg) (s0 s1' : TState) (es : List Lower.Expr),
              (ls.mapM (m := TLowerM) fun a => do pure (Aiur.Generic.Expr.store (← tArgE cx vm a .obj))) s0 =
                .ok (es, s1') →
              TStateLe s0 s1' ∧
              ((∀ p ∈ vm, isNatCoreRep p.2.2 = true) → datasNatCoreReps cx.P cx.cert cx.feat = true →
                isCleanNoU32List es = true) := by
            intro ls
            induction ls with
            | nil =>
              intro s0 s1' es h0
              simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                Except.ok.injEq, Prod.mk.injEq] at h0
              obtain ⟨rfl, rfl⟩ := h0; exact ⟨TStateLe.refl _, fun _ _ => rfl⟩
            | cons a tl ih =>
              intro s0 s1' es h0
              rw [List.mapM_cons] at h0
              obtain ⟨e1, sa, h1, h0⟩ := tBind_step_inv h0
              obtain ⟨es2, sb, h2, h0⟩ := tBind_step_inv h0
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
              obtain ⟨rfl, rfl⟩ := h0
              obtain ⟨ae, sa', hae, h1'⟩ := tBind_step_inv h1
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1'
              obtain ⟨rfl, rfl⟩ := h1'
              obtain ⟨hleA, hclA⟩ := tArgE_spec hae
              obtain ⟨hleB, hclB⟩ := ih sa' sb es2 h2
              exact ⟨hleA.trans hleB, fun hvm hdatas => by
                simp [isCleanNoU32List, isCleanNoU32, hclA hvm rfl hdatas, hclB hvm hdatas]⟩
          obtain ⟨hle2, hcl2⟩ := hlist as s1 s2 argEs hmap
          refine ⟨(hle1.trans hle2).trans hle3, fun _ hvm ht hdatas _ => ?_,
            fun _ _ ho => by cases ho⟩
          exact hcl3 rfl ht hdatas (isCleanNoU32_mk (hcl2 hvm hdatas))
      · have harf : (as.length == entry.arity && c.arity == entry.arity) = false :=
          Bool.eq_false_iff.mpr har
        simp only [harf, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, h1, _⟩ := tBind_step_inv h
        exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
  | proj x c i =>
    unfold tRhsE at h
    cases hlook : vm.lookup x with
    | none =>
      simp only [hlook] at h
      exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hlook] at h
      have hnxMem : nx ∈ vm.map (fun p => p.2.1) :=
        List.mem_map.mpr ⟨(x, (nx, rx)), mem_of_lookup_eq_some hlook, rfl⟩
      cases rx with
      | nat b | w8 | w16 =>
        by_cases hns : (cx.P.known.natSucc == some c && i == 0) = true
        · simp only [hns, ↓reduceIte] at h
          by_cases hnz : nz.contains x = true
          · simp only [hnz, ↓reduceIte] at h
            obtain ⟨hle, hcl, hoff⟩ := stepDownNat_ok_inv h
              (fun _ _ _ _ _ _ _ => rfl)
            exact ⟨hle, fun _ _ ht hdatas _ => hcl ht hdatas, fun bm d ho =>
              (hoff bm d ho).imp (fun h => by rw [h]; exact hnxMem) id⟩
          · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨tr, s1, h1, h⟩ := tBind_step_inv h
            obtain ⟨e2, s2, h2, h⟩ := tBind_step_inv h
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
            obtain ⟨_, hle1, hcl1⟩ := tTrapE_ok_inv h1 (fun _ _ _ => rfl)
              (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
              (fun _ _ => rfl) (fun _ _ => rfl)
            obtain ⟨hle2, hcl2⟩ := coerceE_spec h2
            refine ⟨hle1.trans hle2, fun _ _ ht hdatas _ => ?_, fun _ _ ho => by cases ho⟩
            have htr := hcl1 rfl hdatas
            apply hcl2 rfl ht hdatas
            simp [matchE, subE, vE, litE, isCleanNoU32, isCleanNoU32Arms, isSimplePat, htr]
        · simp only [hns, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨tr, s1, h1, h⟩ := tBind_step_inv h
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
          obtain ⟨_, hle1, hcl1⟩ := tTrapE_ok_inv h1 (fun _ _ _ => rfl)
            (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
            (fun _ _ => rfl) (fun _ _ => rfl)
          exact ⟨hle1, fun _ _ ht hdatas _ => hcl1 ht hdatas, fun _ _ ho => by cases ho⟩
      | data d =>
        cases hD : cx.cert.data? d with
        | none =>
          simp only [hD] at h
          exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
        | some D =>
          simp only [hD] at h
          cases hf : D.ctors.find? (·.1 == c) with
          | none =>
            simp only [hf] at h
            obtain ⟨tr, s1, h1, h⟩ := tBind_step_inv h
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
            obtain ⟨_, hle1, hcl1⟩ := tTrapE_ok_inv h1 (fun _ _ _ => rfl)
              (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
              (fun _ _ => rfl) (fun _ _ => rfl)
            exact ⟨hle1, fun _ _ ht hdatas _ => hcl1 ht hdatas, fun _ _ ho => by cases ho⟩
          | some kfl =>
            rcases kfl with ⟨k', fl⟩
            simp only [hf] at h
            cases hce : cx.ctorEntry? c with
            | none =>
              simp only [hce] at h
              obtain ⟨tr, s1, h1, h⟩ := tBind_step_inv h
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
              obtain ⟨_, hle1, hcl1⟩ := tTrapE_ok_inv h1 (fun _ _ _ => rfl)
                (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
                (fun _ _ => rfl) (fun _ _ => rfl)
              exact ⟨hle1, fun _ _ ht hdatas _ => hcl1 ht hdatas, fun _ _ ho => by cases ho⟩
            | some ie =>
              rcases ie with ⟨idx, entry⟩
              simp only [hce] at h
              cases hsh : fl[i]? with
              | none =>
                simp only [hsh] at h
                obtain ⟨tr, s1, h1, h⟩ := tBind_step_inv h
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
                obtain ⟨_, hle1, hcl1⟩ := tTrapE_ok_inv h1 (fun _ _ _ => rfl)
                  (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
                  (fun _ _ => rfl) (fun _ _ => rfl)
                exact ⟨hle1, fun _ _ ht hdatas _ => hcl1 ht hdatas, fun _ _ ho => by cases ho⟩
              | some sh =>
                simp only [hsh] at h
                obtain ⟨hle1, h⟩ := tFreshLocal_step_inv h (fun _ => rfl)
                obtain ⟨body, s2, h2, h⟩ := tBind_step_inv h
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
                obtain ⟨hle2, hcl2⟩ := coerceE_spec h2
                refine ⟨hle1.trans hle2, fun _ _ ht hdatas _ => ?_, fun _ _ ho => by cases ho⟩
                have hcore : isNatCoreRep (cx.rep sh) = true :=
                  datasNatCoreReps_field hdatas hD (List.mem_of_find?_eq_some hf) (List.mem_of_getElem? hsh)
                have hbody0 : isCleanNoU32 (if dataFieldNeedsPtr cx.P cx.cert cx.feat d (cx.rep sh)
                    then Aiur.Generic.Expr.load (vE (localName st.nextLocal))
                    else vE (localName st.nextLocal)) = true := by
                  split <;> rfl
                have hbody := hcl2 hcore ht hdatas hbody0
                have hsp : ∀ (l : List Nat), isSimplePatList (l.map fun j =>
                    if j = i then .bind (localName st.nextLocal) else .wildcard) = true := by
                  intro l; induction l with
                  | nil => rfl
                  | cons hd tl ih =>
                    simp only [List.map_cons, isSimplePatList, ih, Bool.and_true]
                    split <;> rfl
                have hscrut : isCleanNoU32 (if dataIsPtr cx.P cx.cert cx.feat d then
                    match lookupLoaded loaded x d with
                    | some vx => vE vx
                    | none => Aiur.Generic.Expr.load (vE nx)
                  else vE nx) = true := by
                  split
                  · cases lookupLoaded loaded x d <;> rfl
                  · rfl
                simp [matchE, isCleanNoU32, isCleanNoU32Arms, isSimplePat, hsp, hbody]
                exact hscrut
      | obj =>
        obtain ⟨s1, hle1, _, h⟩ := tMark_step_inv h (fun _ _ => rfl)
          (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        obtain ⟨e2, s2, h2, h⟩ := tBind_step_inv h
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        obtain ⟨hle2, hcl2⟩ := coerceE_spec h2
        exact ⟨hle1.trans hle2, fun _ _ ht hdatas _ =>
          hcl2 rfl ht hdatas (isCleanNoU32_projE ⟨cx.P⟩ nx c i), fun _ _ ho => by cases ho⟩
      | irr | w32 | w64 | «enum» _ =>
        obtain ⟨tr, s1, h1, h⟩ := tBind_step_inv h
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        obtain ⟨_, hle1, hcl1⟩ := tTrapE_ok_inv h1 (fun _ _ _ => rfl)
          (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
          (fun _ _ => rfl) (fun _ _ => rfl)
        exact ⟨hle1, fun _ _ ht hdatas _ => hcl1 ht hdatas, fun _ _ ho => by cases ho⟩
  | prim op as =>
    have hPrimFallback : ∀ (op' : Prim) (as' : List Arg),
        (tPrimE cx vm op' as' target >>= fun e1 => pure (e1, (none : Option (String × Nat)))) st =
          .ok ((e, off?), st') →
        TStateLe st st' ∧
        ((!op'.isWord) = true → (∀ p ∈ vm, isNatCoreRep p.2.2 = true) →
          isNatCoreRep target = true → datasNatCoreReps cx.P cx.cert cx.feat = true →
          FunCoreRepsOk cx → isCleanNoU32 e = true) ∧
        (∀ baseNm d, off? = some (baseNm, d) →
          baseNm ∈ vm.map (fun p => p.2.1) ∨ baseNm ∈ offs.map (fun p => p.2.1)) := by
      intro op' as' hp
      obtain ⟨e1, s1, h1, h2⟩ := tBind_step_inv hp
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
      obtain ⟨hle, hcl⟩ := tPrimE_spec h1
      exact ⟨hle, fun hnw hvm ht hdatas _ => hcl (Bool.eq_false_iff.mpr (by simpa using hnw)) hvm ht hdatas,
        fun _ _ ho => by cases ho⟩
    unfold tRhsE at h
    cases op with
    | natPred =>
      cases as with
      | nil => exact hPrimFallback _ _ h
      | cons a rest =>
        cases a with
        | lit _ | erased => exact hPrimFallback _ _ h
        | var x =>
          cases rest with
          | cons _ _ => exact hPrimFallback _ _ h
          | nil =>
            cases target with
            | nat b =>
              by_cases hnz : nz.contains x = true
              · simp only [hnz, ↓reduceIte] at h
                cases hlook : vm.lookup x with
                | none => simp only [hlook] at h; exact hPrimFallback _ _ h
                | some nr =>
                  rcases nr with ⟨nx, rx⟩
                  simp only [hlook] at h
                  by_cases hfn : rx.isFieldNat = true
                  · simp only [hfn, ↓reduceIte] at h
                    have hnxMem : nx ∈ vm.map (fun p => p.2.1) :=
                      List.mem_map.mpr ⟨(x, (nx, rx)), mem_of_lookup_eq_some hlook, rfl⟩
                    obtain ⟨hle, hcl, hoff⟩ := stepDownNat_ok_inv h
                      (fun _ _ _ _ _ _ _ => rfl)
                    exact ⟨hle, fun _ _ ht hdatas _ => hcl ht hdatas,
                      fun bm d ho => (hoff bm d ho).imp (fun h => by rw [h]; exact hnxMem) id⟩
                  · simp only [hfn, Bool.false_eq_true, ↓reduceIte] at h
                    exact hPrimFallback _ _ h
              · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h
                exact hPrimFallback _ _ h
            | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => exact hPrimFallback _ _ h
    | natSub =>
      cases target with
      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
        simp only [] at h; exact hPrimFallback _ _ h
      | nat b =>
        rcases as with _ | ⟨a, _ | ⟨b', _ | ⟨_, _⟩⟩⟩
        · simp only [] at h; exact hPrimFallback _ _ h
        · simp only [] at h; exact hPrimFallback _ _ h
        · cases a with
          | lit _ | erased => simp only [] at h; exact hPrimFallback _ _ h
          | var x =>
            cases b' with
            | var _ | erased => simp only [] at h; exact hPrimFallback _ _ h
            | lit l =>
              cases l with
              | str _ => simp only [] at h; exact hPrimFallback _ _ h
              | nat k =>
                cases k with
                | zero => simp only [] at h; exact hPrimFallback _ _ h
                | succ k' =>
                  cases k' with
                  | succ _ => simp only [] at h; exact hPrimFallback _ _ h
                  | zero =>
                    simp only [] at h
                    by_cases hnz : nz.contains x = true
                    · simp only [hnz, ↓reduceIte] at h
                      cases hlook : vm.lookup x with
                      | none => simp only [hlook] at h; exact hPrimFallback _ _ h
                      | some nr =>
                        rcases nr with ⟨nx, rx⟩
                        simp only [hlook] at h
                        by_cases hfn : rx.isFieldNat = true
                        · simp only [hfn, ↓reduceIte] at h
                          have hnxMem : nx ∈ vm.map (fun p => p.2.1) :=
                            List.mem_map.mpr ⟨(x, (nx, rx)), mem_of_lookup_eq_some hlook, rfl⟩
                          obtain ⟨hle, hcl, hoff⟩ := stepDownNat_ok_inv h
                            (fun _ _ _ _ _ _ _ => rfl)
                          exact ⟨hle, fun _ _ ht hdatas _ => hcl ht hdatas,
                            fun bm d ho => (hoff bm d ho).imp (fun h => by rw [h]; exact hnxMem) id⟩
                        · simp only [hfn, Bool.false_eq_true, ↓reduceIte] at h
                          exact hPrimFallback _ _ h
                    · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h
                      exact hPrimFallback _ _ h
        · simp only [] at h; exact hPrimFallback _ _ h
    | natAdd =>
      have hAddOff : ∀ (as' : List Arg) (x : Var) (k : Nat),
          (match offs.lookup x with
           | some (baseNm, d) =>
             if k ≤ d then
               if k == d then pure (vE baseNm, some (baseNm, 0))
               else pure (subE (vE baseNm) (litE (d - k)), some (baseNm, d - k))
             else do return (← tPrimE cx vm .natAdd as' target, none)
           | none => do return (← tPrimE cx vm .natAdd as' target, none)) st = .ok ((e, off?), st') →
          TStateLe st st' ∧
          ((!Prim.natAdd.isWord) = true → (∀ p ∈ vm, isNatCoreRep p.2.2 = true) →
            isNatCoreRep target = true → datasNatCoreReps cx.P cx.cert cx.feat = true →
            FunCoreRepsOk cx → isCleanNoU32 e = true) ∧
          (∀ baseNm d, off? = some (baseNm, d) →
            baseNm ∈ vm.map (fun p => p.2.1) ∨ baseNm ∈ offs.map (fun p => p.2.1)) := by
        intro as' x k ha
        cases hl : offs.lookup x with
        | none => simp only [hl] at ha; exact hPrimFallback _ _ ha
        | some bd =>
          rcases bd with ⟨base0, d0⟩
          simp only [hl] at ha
          by_cases hle : k ≤ d0
          · simp only [hle, ↓reduceIte] at ha
            have hm : base0 ∈ offs.map (fun p => p.2.1) :=
              List.mem_map.mpr ⟨(x, (base0, d0)), mem_of_lookup_eq_some hl, rfl⟩
            by_cases heq : (k == d0) = true
            · simp only [heq, ↓reduceIte, pure, StateT.pure, Except.pure,
                Except.ok.injEq, Prod.mk.injEq] at ha
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
              exact ⟨TStateLe.refl _, fun _ _ _ _ _ => rfl,
                fun bm _ ho => by cases ho; exact Or.inr hm⟩
            · simp only [heq, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
                Except.ok.injEq, Prod.mk.injEq] at ha
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
              exact ⟨TStateLe.refl _, fun _ _ _ _ _ => rfl,
                fun bm _ ho => by cases ho; exact Or.inr hm⟩
          · simp only [hle, ↓reduceIte] at ha; exact hPrimFallback _ _ ha
      cases target with
      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
        simp only [] at h; exact hPrimFallback _ _ h
      | nat _ =>
        rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · simp only [] at h; exact hPrimFallback _ _ h
        · simp only [] at h; exact hPrimFallback _ _ h
        · cases a with
          | var x =>
            cases b with
            | lit l =>
              cases l with
              | nat k => simp only [] at h; exact hAddOff _ x k h
              | str _ => simp only [] at h; exact hPrimFallback _ _ h
            | var _ | erased => simp only [] at h; exact hPrimFallback _ _ h
          | lit l =>
            cases l with
            | nat k =>
              cases b with
              | var x => simp only [] at h; exact hAddOff _ x k h
              | lit _ | erased => simp only [] at h; exact hPrimFallback _ _ h
            | str _ => simp only [] at h; exact hPrimFallback _ _ h
          | erased => simp only [] at h; exact hPrimFallback _ _ h
        · simp only [] at h; exact hPrimFallback _ _ h
    | natMul | natDiv | natMod | natPow | natGcd | natShl | natShr
    | natBeq | natBle | natBlt | natLand | natLor | natXor | word _ _ | arr _ =>
      exact hPrimFallback _ _ h
  | call f as =>
    unfold tRhsE at h
    cases hfun : cx.P.fun? f with
    | none => simp only [hfun] at h; exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    | some fd =>
      simp only [hfun] at h
      by_cases hsz : f < cx.P.size
      · simp only [hsz, ↓reduceIte] at h
        by_cases har : (as.length == fd.params.length) = true
        · simp only [har, ↓reduceIte] at h
          obtain ⟨argEs, s1, hmap, h⟩ := tBind_step_inv h
          obtain ⟨e1, s2, h2, h⟩ := tBind_step_inv h
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
          obtain ⟨hle2, hcl2⟩ := coerceE_spec h2
          have hlist : ∀ (ls : List (Arg × Rep)) (s0 s1' : TState) (es : List Lower.Expr),
              (ls.mapM (m := TLowerM) fun x => tArgE cx vm x.1 x.2) s0 = .ok (es, s1') →
              TStateLe s0 s1' ∧
              ((∀ p ∈ vm, isNatCoreRep p.2.2 = true) →
               (∀ q ∈ ls, isNatCoreRep q.2 = true) →
               datasNatCoreReps cx.P cx.cert cx.feat = true →
               isCleanNoU32List es = true) := by
            intro ls
            induction ls with
            | nil =>
              intro s0 s1' es h0
              simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                Except.ok.injEq, Prod.mk.injEq] at h0
              obtain ⟨rfl, rfl⟩ := h0; exact ⟨TStateLe.refl _, fun _ _ _ => rfl⟩
            | cons hd tl ih =>
              intro s0 s1' es h0
              rw [List.mapM_cons] at h0
              obtain ⟨e1', sa, h1, h0⟩ := tBind_step_inv h0
              obtain ⟨es2, sb, h2', h0⟩ := tBind_step_inv h0
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
              obtain ⟨rfl, rfl⟩ := h0
              obtain ⟨hleA, hclA⟩ := tArgE_spec h1
              obtain ⟨hleB, hclB⟩ := ih sa sb es2 h2'
              exact ⟨hleA.trans hleB, fun hvm hls hdatas => by
                simp [isCleanNoU32List, hclA hvm (hls hd List.mem_cons_self) hdatas,
                  hclB hvm (fun q hq => hls q (List.mem_cons_of_mem _ hq)) hdatas]⟩
          obtain ⟨hle1, hcl1⟩ := hlist _ st s1 argEs hmap
          refine ⟨hle1.trans hle2, fun _ hvm ht hdatas hfc => ?_, fun _ _ ho => by cases ho⟩
          obtain ⟨hretCore, hparamCore⟩ := hfc f fd hfun hsz
          have hargsClean : isCleanNoU32List argEs = true := by
            apply hcl1 hvm _ hdatas
            intro q hq
            have hq2 := (List.of_mem_zip hq).2
            obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hq2
            rw [← hpeq]; exact hparamCore p hp
          exact hcl2 hretCore ht hdatas (isCleanNoU32_callE (isPeepholeU32Name_funName f) hargsClean)
        · have harf : (as.length == fd.params.length) = false := Bool.eq_false_iff.mpr har
          simp only [harf, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, _, h1, _⟩ := tBind_step_inv h
          exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
      · simp only [hsz, ↓reduceIte] at h
        obtain ⟨_, _, h1, _⟩ := tBind_step_inv h
        exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))

private theorem filterMapM_pure_stateT {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (st : TState),
      (xs.filterMapM (m := TLowerM) fun a => pure (f a)) st = .ok (xs.filterMap f, st) := by
  intro xs
  have hloop : ∀ (l : List α) (bacc : List β) (st : TState),
      (List.filterMapM.loop (m := TLowerM) (fun a => pure (f a)) l bacc) st =
        .ok (bacc.reverse ++ l.filterMap f, st) := by
    intro l
    induction l with
    | nil =>
      intro bacc st
      simp [List.filterMapM.loop, pure, StateT.pure, Except.pure]
    | cons a tl ih =>
      intro bacc st
      rw [List.filterMapM.loop]
      simp only [bind, StateT.bind, Except.bind, List.filterMap_cons]
      have hp : (pure (f a) : TLowerM (Option β)) st = .ok (f a, st) := rfl
      rw [hp]
      cases hfa : f a with
      | none => exact ih bacc st
      | some b =>
        dsimp only
        rw [ih (b :: bacc) st]
        simp [List.reverse_cons, List.append_assoc]
  intro st
  simpa [List.filterMapM] using hloop xs [] st

private theorem firstPerKey_mem : ∀ (acc alts : List (CtorKey × Lower.Expr)) (p : CtorKey × Lower.Expr),
    p ∈ Lower.firstPerKey acc alts → p ∈ acc ∨ p ∈ alts
  | acc, [], p, hm => by
    simp only [Lower.firstPerKey, List.mem_reverse] at hm
    exact Or.inl hm
  | acc, (k, e) :: rest, p, hm => by
    unfold Lower.firstPerKey at hm
    split at hm
    · exact (firstPerKey_mem acc rest p hm).imp id (List.mem_cons_of_mem _)
    · rcases firstPerKey_mem ((k, e) :: acc) rest p hm with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | hacc
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hacc
      · exact Or.inr (List.mem_cons_of_mem _ h2)

theorem tCaseE_spec {cx : TCx} {nx : String} {rx retR : Rep}
    {alts : List (CtorKey × Lower.Expr)} {d : Option Lower.Expr}
    {st st' : TState} {e : Lower.Expr}
    (h : tCaseE cx nx rx retR alts d st = .ok (e, st')) :
    TStateLe st st' ∧
    (isNatCoreRep retR = true → datasNatCoreReps cx.P cx.cert cx.feat = true →
     (∀ p ∈ alts, isCleanNoU32 p.2 = true) →
     (∀ de, d = some de → isCleanNoU32 de = true) →
     isCleanNoU32 e = true) := by
  unfold tCaseE at h
  have hcont : ∀ {fTrap : TCx → Rep → String → TLowerM Lower.Expr}
      {fL : {α : Type} → Except String α → TLowerM α}
      {fM : (Demand → Demand) → TLowerM Unit}
      {fF : TLowerM String}
      {fU32 : Lower.Expr → Lower.Expr}
      (fb : Lower.Expr) (s1 : TState),
      (let firsts : List (CtorKey × Lower.Expr) := Lower.firstPerKey [] alts
       let pick (ok : Option CtorKey) : TLowerM Lower.Expr :=
         match ok with
         | some k => pure (((firsts.find? (fun (p : CtorKey × Lower.Expr) => p.1 == k)).map (fun (p : CtorKey × Lower.Expr) => p.2)).getD fb)
         | none => fTrap cx retR "unpinned Nat literal under case"
       match rx with
       | .nat _ | .w8 | .w16 => do
         let zBody ← pick cx.P.known.natZero
         let sBody ← pick cx.P.known.natSucc
         return matchE (vE nx) [(.literal 0, zBody), (.wildcard, sBody)]
       | .enum ind => do
         let some ks := cx.cert.enum? ind | fL (throw s!"case: unknown enum {ind}")
         let arms ← firsts.filterMapM (m := TLowerM) fun ((k, body) : CtorKey × Lower.Expr) =>
           if ks.contains k then
             match cx.ctorEntry? k with
             | some (idx, entry) =>
               pure (some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body))
             | none => pure none
           else pure none
         let dfltArm : List (Lower.Pat × Lower.Expr) := Option.rec [] (fun de => [(Aiur.Generic.Pattern.wildcard, de)]) d
         let allArms := arms ++ dfltArm
         if allArms.isEmpty then fTrap cx retR "empty enum case"
         else return matchE (vE nx) allArms
       | .data did => do
         let some D := cx.cert.data? did | fL (throw s!"case: unknown data {did}")
         let arms ← firsts.filterMapM (m := TLowerM) fun ((k, body) : CtorKey × Lower.Expr) =>
           if D.ctors.any (·.1 == k) then
             match cx.ctorEntry? k with
             | some (idx, entry) =>
               pure (some (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx entry.key)
                 (List.replicate entry.arity Aiur.Generic.Pattern.wildcard), body))
             | none => pure none
           else pure none
         let dfltArm : List (Lower.Pat × Lower.Expr) := Option.rec [] (fun de => [(Aiur.Generic.Pattern.wildcard, de)]) d
         let allArms := arms ++ dfltArm
         if allArms.isEmpty then fTrap cx retR "empty data case"
         else return matchE (vE nx) allArms
       | .obj => do
         fM fun dm => { dm with needObj := true }
         let arms := Lower.ctorArms ⟨cx.P⟩ firsts
         let erasedArm : Lower.Pat × Lower.Expr := (pC "E" [], ← fTrap cx retR "case on an erased value")
         let strArm : Lower.Pat × Lower.Expr := (pC "S" [.wildcard], ← fTrap cx retR "case on a string literal")
         let dfltArm : List (Lower.Pat × Lower.Expr) := Option.rec [] (fun de => [(Aiur.Generic.Pattern.wildcard, de)]) d
         if skipObjNatArm cx.P firsts then
           return matchE (vE nx) (arms ++ [erasedArm, strArm] ++ dfltArm)
         else do
           let q ← fF
           let zBody ← pick cx.P.known.natZero
           let sBody ← pick cx.P.known.natSucc
           let natArm : Lower.Pat × Lower.Expr :=
             (pN (.bind q), matchE (vE q) [(.literal 0, zBody), (.wildcard, sBody)])
           return matchE (vE nx) (arms ++ [natArm, erasedArm, strArm] ++ dfltArm)
       | .irr => fTrap cx retR "case on erased value"
       | .w32 => do
         let zBody ← pick cx.P.known.natZero
         let sBody ← pick cx.P.known.natSucc
         return matchE (fU32 (vE nx)) [(.literal 0, zBody), (.wildcard, sBody)]
       | .w64 => do
         fM fun dm => { dm with needU64Bitwise := true }
         let zBody ← pick cx.P.known.natZero
         let sBody ← pick cx.P.known.natSucc
         return matchE (callE "UInt64::is_zero" [vE nx]) [(.literal 1, zBody), (.wildcard, sBody)]) s1 = .ok (e, st') →
      (∀ cx r msg st e st', fTrap cx r msg st = .ok (e, st') →
        TStateLe st st' ∧ (isNatCoreRep r = true → datasNatCoreReps cx.P cx.cert cx.feat = true → isCleanNoU32 e = true)) →
      (∀ {α : Type} (x : Except String α) s, fL x s = match x with | .ok a => .ok (a, s) | .error e => .error e) →
      (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
      (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
      (∀ x, fU32 x = callE "UInt32::compact_field" [callE "UInt32::compact" [x]]) →
      TStateLe st s1 →
      (isNatCoreRep retR = true → datasNatCoreReps cx.P cx.cert cx.feat = true →
       (∀ de, d = some de → isCleanNoU32 de = true) → isCleanNoU32 fb = true) →
      TStateLe st st' ∧
      (isNatCoreRep retR = true → datasNatCoreReps cx.P cx.cert cx.feat = true →
       (∀ p ∈ alts, isCleanNoU32 p.2 = true) →
       (∀ de, d = some de → isCleanNoU32 de = true) →
       isCleanNoU32 e = true) := by
    intro fTrap fL fM fF fU32 fb s1 hc hTrap hfL hfM hfF hfU32 hleFb hclFb
    have hpick : ∀ (ok : Option CtorKey) (sa sb : TState) (pe : Lower.Expr),
        (match ok with
         | some k => pure ((((Lower.firstPerKey [] alts).find? (fun (p : CtorKey × Lower.Expr) => p.1 == k)).map (fun (p : CtorKey × Lower.Expr) => p.2)).getD fb)
         | none => fTrap cx retR "unpinned Nat literal under case") sa = .ok (pe, sb) →
        TStateLe sa sb ∧
        (isNatCoreRep retR = true → datasNatCoreReps cx.P cx.cert cx.feat = true →
         (∀ p ∈ alts, isCleanNoU32 p.2 = true) → isCleanNoU32 fb = true → isCleanNoU32 pe = true) := by
      intro ok sa sb pe hp
      cases ok with
      | none =>
        obtain ⟨hle, hcl⟩ := hTrap cx retR "unpinned Nat literal under case" sa pe sb hp
        exact ⟨hle, fun hr hdatas _ _ => hcl hr hdatas⟩
      | some k =>
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        refine ⟨TStateLe.refl _, fun _ _ halts hfbClean => ?_⟩
        cases hf : (Lower.firstPerKey [] alts).find? (·.1 == k) with
        | none => simpa [hf] using hfbClean
        | some p =>
          simp only [Option.map_some, Option.getD_some]
          rcases firstPerKey_mem [] alts p (List.mem_of_find?_eq_some hf) with hnil | hm'
          · cases hnil
          · exact halts p hm'
    have hdfltClean : ∀ (hd : ∀ de, d = some de → isCleanNoU32 de = true),
        isCleanNoU32Arms (Option.rec [] (fun de => [(.wildcard, de)]) d) = true := by
      intro hd; cases d with
      | none => rfl
      | some de => simp [isCleanNoU32Arms, isSimplePat, hd de rfl]
    cases rx with
    | nat b | w8 | w16 =>
      obtain ⟨zBody, s2, hz, hc⟩ := tBind_step_inv hc
      obtain ⟨sBody, s3, hs, hc⟩ := tBind_step_inv hc
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨hle2, hcl2⟩ := hpick cx.P.known.natZero s1 s2 zBody hz
      obtain ⟨hle3, hcl3⟩ := hpick cx.P.known.natSucc s2 s3 sBody hs
      refine ⟨(hleFb.trans hle2).trans hle3, fun hr hdatas halts hd => ?_⟩
      have hfbc := hclFb hr hdatas hd
      simp [matchE, vE, isCleanNoU32, isCleanNoU32Arms, isSimplePat,
        hcl2 hr hdatas halts hfbc, hcl3 hr hdatas halts hfbc]
    | «enum» ind =>
      cases he : cx.cert.enum? ind with
      | none => simp [he, hfL, throw, throwThe, MonadExceptOf.throw] at hc
      | some ks =>
        simp only [he] at hc
        let armFn : CtorKey × Lower.Expr → Option (Lower.Pat × Lower.Expr) := fun (k, body) =>
          if ks.contains k then
            match cx.ctorEntry? k with
            | some (idx, entry) =>
              some (.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body)
            | none => none
          else none
        have hfm : (List.filterMapM (m := TLowerM) (fun x =>
            if ks.contains x.1 then
              match cx.ctorEntry? x.1 with
              | some (idx, entry) =>
                pure (some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], x.2))
              | none => pure none
            else pure none) (Lower.firstPerKey [] alts)) s1 =
            .ok ((Lower.firstPerKey [] alts).filterMap armFn, s1) := by
          have heqFn : (fun x : CtorKey × Lower.Expr =>
              if ks.contains x.1 then
                match cx.ctorEntry? x.1 with
                | some (idx, entry) =>
                  pure (f := TLowerM) (some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], x.2))
                | none => pure none
              else pure none) = (fun x => pure (armFn x)) := by
            funext ⟨k, body⟩; dsimp only [armFn]
            split
            · cases cx.ctorEntry? k <;> rfl
            · rfl
          rw [heqFn]
          exact filterMapM_pure_stateT armFn _ s1
        obtain ⟨arms, s2, hmap, hc⟩ := tBind_step_inv hc
        rw [hfm, Except.ok.injEq, Prod.mk.injEq] at hmap
        obtain ⟨rfl, rfl⟩ := hmap
        split at hc
        · obtain ⟨hleT, hclT⟩ := hTrap cx retR "empty enum case" s1 e st' hc
          exact ⟨hleFb.trans hleT, fun hr hdatas _ _ => hclT hr hdatas⟩
        · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          refine ⟨hleFb, fun _ _ halts hd => ?_⟩
          have harms : isCleanNoU32Arms ((Lower.firstPerKey [] alts).filterMap armFn) = true := by
            rw [isCleanNoU32Arms_iff]
            intro a ha
            obtain ⟨⟨k, body⟩, hmem, hfa⟩ := List.mem_filterMap.mp ha
            have hbClean : isCleanNoU32 body = true := by
              rcases firstPerKey_mem [] alts (k, body) hmem with hnil | hm'
              · cases hnil
              · exact halts (k, body) hm'
            dsimp only [armFn] at hfa
            split at hfa
            · cases hce : cx.ctorEntry? k with
              | none => simp [hce] at hfa
              | some ie =>
                simp only [hce, Option.some.injEq] at hfa
                subst hfa
                exact ⟨rfl, hbClean⟩
            · cases hfa
          simp [matchE, vE, isCleanNoU32, isCleanNoU32Arms_append harms (hdfltClean hd)]
    | data did =>
      cases hD : cx.cert.data? did with
      | none => simp [hD, hfL, throw, throwThe, MonadExceptOf.throw] at hc
      | some D =>
        simp only [hD] at hc
        let armFn : CtorKey × Lower.Expr → Option (Lower.Pat × Lower.Expr) := fun (k, body) =>
          if D.ctors.any (·.1 == k) then
            match cx.ctorEntry? k with
            | some (idx, entry) =>
              some (.construct (.named (dataName did) []) (ctorNameOf idx entry.key)
                (List.replicate entry.arity .wildcard), body)
            | none => none
          else none
        have hfm : (List.filterMapM (m := TLowerM) (fun x =>
            if D.ctors.any (·.1 == x.1) then
              match cx.ctorEntry? x.1 with
              | some (idx, entry) =>
                pure (some (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx entry.key)
                  (List.replicate entry.arity .wildcard), x.2))
              | none => pure none
            else pure none) (Lower.firstPerKey [] alts)) s1 =
            .ok ((Lower.firstPerKey [] alts).filterMap armFn, s1) := by
          have heqFn : (fun x : CtorKey × Lower.Expr =>
              if D.ctors.any (·.1 == x.1) then
                match cx.ctorEntry? x.1 with
                | some (idx, entry) =>
                  pure (f := TLowerM) (some (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx entry.key)
                    (List.replicate entry.arity .wildcard), x.2))
                | none => pure none
              else pure none) = (fun x => pure (armFn x)) := by
            funext ⟨k, body⟩; dsimp only [armFn]
            split
            · cases cx.ctorEntry? k <;> rfl
            · rfl
          rw [heqFn]
          exact filterMapM_pure_stateT armFn _ s1
        obtain ⟨arms, s2, hmap, hc⟩ := tBind_step_inv hc
        rw [hfm, Except.ok.injEq, Prod.mk.injEq] at hmap
        obtain ⟨rfl, rfl⟩ := hmap
        split at hc
        · obtain ⟨hleT, hclT⟩ := hTrap cx retR "empty data case" s1 e st' hc
          exact ⟨hleFb.trans hleT, fun hr hdatas _ _ => hclT hr hdatas⟩
        · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          refine ⟨hleFb, fun _ _ halts hd => ?_⟩
          have hrep : ∀ n, isSimplePatList (List.replicate n (.wildcard : Lower.Pat)) = true := by
            intro n; induction n with
            | zero => rfl
            | succ n ih => simp [List.replicate_succ, isSimplePatList, isSimplePat, ih]
          have harms : isCleanNoU32Arms ((Lower.firstPerKey [] alts).filterMap armFn) = true := by
            rw [isCleanNoU32Arms_iff]
            intro a ha
            obtain ⟨⟨k, body⟩, hmem, hfa⟩ := List.mem_filterMap.mp ha
            have hbClean : isCleanNoU32 body = true := by
              rcases firstPerKey_mem [] alts (k, body) hmem with hnil | hm'
              · cases hnil
              · exact halts (k, body) hm'
            dsimp only [armFn] at hfa
            split at hfa
            · cases hce : cx.ctorEntry? k with
              | none => simp [hce] at hfa
              | some ie =>
                simp only [hce, Option.some.injEq] at hfa
                subst hfa
                exact ⟨by simp [isSimplePat, hrep], hbClean⟩
            · cases hfa
          simp [matchE, vE, isCleanNoU32, isCleanNoU32Arms_append harms (hdfltClean hd)]
    | obj =>
      obtain ⟨s2, hle2, _, hc⟩ := tMark_step_inv hc hfM
        (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨eTr, s3, heTr, hc⟩ := tBind_step_inv hc
      obtain ⟨sTr, s4, hsTr, hc⟩ := tBind_step_inv hc
      obtain ⟨hle3, hcl3⟩ := hTrap cx retR "case on an erased value" s2 eTr s3 heTr
      obtain ⟨hle4, hcl4⟩ := hTrap cx retR "case on a string literal" s3 sTr s4 hsTr
      cases hskip : skipObjNatArm cx.P (Lower.firstPerKey [] alts) with
      | true =>
        simp only [hskip, ↓reduceIte] at hc
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        refine ⟨((hleFb.trans hle2).trans hle3).trans hle4,
          fun hr hdatas halts hd => ?_⟩
        have hca : isCleanNoU32Arms (Lower.ctorArms ⟨cx.P⟩ (Lower.firstPerKey [] alts)) = true := by
          apply isCleanNoU32Arms_ctorArms
          intro p hp
          rcases firstPerKey_mem [] alts p hp with hnil | hm'
          · cases hnil
          · exact halts p hm'
        have hmid : isCleanNoU32Arms [(pC "E" [], eTr), (pC "S" [.wildcard], sTr)] = true := by
          simp [isCleanNoU32Arms, pC, isSimplePat, isSimplePatList,
            hcl3 hr hdatas, hcl4 hr hdatas]
        simp only [matchE, vE, isCleanNoU32, Bool.true_and]
        exact isCleanNoU32Arms_append (isCleanNoU32Arms_append hca hmid) (hdfltClean hd)
      | false =>
        simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hc
        obtain ⟨hle5, hc⟩ := tFreshLocal_step_inv hc hfF
        obtain ⟨zBody, s6, hz, hc⟩ := tBind_step_inv hc
        obtain ⟨sBody, s7, hs, hc⟩ := tBind_step_inv hc
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        obtain ⟨hle6, hcl6⟩ := hpick cx.P.known.natZero _ s6 zBody hz
        obtain ⟨hle7, hcl7⟩ := hpick cx.P.known.natSucc s6 s7 sBody hs
        refine ⟨(((((hleFb.trans hle2).trans hle3).trans hle4).trans hle5).trans hle6).trans hle7,
          fun hr hdatas halts hd => ?_⟩
        have hfbc := hclFb hr hdatas hd
        have hca : isCleanNoU32Arms (Lower.ctorArms ⟨cx.P⟩ (Lower.firstPerKey [] alts)) = true := by
          apply isCleanNoU32Arms_ctorArms
          intro p hp
          rcases firstPerKey_mem [] alts p hp with hnil | hm'
          · cases hnil
          · exact halts p hm'
        have hmid : isCleanNoU32Arms
            [(pN (.bind (localName s4.nextLocal)),
                matchE (vE (localName s4.nextLocal)) [(.literal 0, zBody), (.wildcard, sBody)]),
             (pC "E" [], eTr),
             (pC "S" [.wildcard], sTr)] = true := by
          simp [isCleanNoU32Arms, pN, pC, matchE, vE, isSimplePat, isSimplePatList, isCleanNoU32,
            hcl6 hr hdatas halts hfbc, hcl7 hr hdatas halts hfbc,
            hcl3 hr hdatas, hcl4 hr hdatas]
        simp only [matchE, vE, isCleanNoU32, Bool.true_and]
        exact isCleanNoU32Arms_append (isCleanNoU32Arms_append hca hmid) (hdfltClean hd)
    | irr =>
      obtain ⟨hle, hcl⟩ := hTrap cx retR "case on erased value" s1 e st' hc
      exact ⟨hleFb.trans hle, fun hr hdatas _ _ => hcl hr hdatas⟩
    | w32 =>
      obtain ⟨zBody, s2, hz, hc⟩ := tBind_step_inv hc
      obtain ⟨sBody, s3, hs, hc⟩ := tBind_step_inv hc
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨hle2, hcl2⟩ := hpick cx.P.known.natZero s1 s2 zBody hz
      obtain ⟨hle3, hcl3⟩ := hpick cx.P.known.natSucc s2 s3 sBody hs
      refine ⟨(hleFb.trans hle2).trans hle3, fun hr hdatas halts hd => ?_⟩
      have hfbc := hclFb hr hdatas hd
      simp [hfU32, matchE, callE, vE, isCleanNoU32, isCleanNoU32List, isCleanNoU32Arms,
        isSimplePat, isPeepholeU32Name,
        hcl2 hr hdatas halts hfbc, hcl3 hr hdatas halts hfbc]
    | w64 =>
      obtain ⟨s2, hle2, _, hc⟩ := tMark_step_inv hc hfM
        (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨zBody, s3, hz, hc⟩ := tBind_step_inv hc
      obtain ⟨sBody, s4, hs, hc⟩ := tBind_step_inv hc
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨hle3, hcl3⟩ := hpick cx.P.known.natZero s2 s3 zBody hz
      obtain ⟨hle4, hcl4⟩ := hpick cx.P.known.natSucc s3 s4 sBody hs
      refine ⟨((hleFb.trans hle2).trans hle3).trans hle4, fun hr hdatas halts hd => ?_⟩
      have hfbc := hclFb hr hdatas hd
      simp [matchE, callE, vE, isCleanNoU32, isCleanNoU32List, isCleanNoU32Arms,
        isSimplePat, isPeepholeU32Name,
        hcl3 hr hdatas halts hfbc, hcl4 hr hdatas halts hfbc]
  cases d with
  | some de =>
    obtain ⟨fb, s1, hfb, hc⟩ := tBind_step_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfb
    obtain ⟨rfl, rfl⟩ := hfb
    refine hcont de st hc ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (TStateLe.refl _) (fun _ _ hd => hd de rfl)
    intro _ _ _ _ _ _ ht
    obtain ⟨_, hle, hcl⟩ := tTrapE_ok_inv ht (fun _ _ _ => rfl)
      (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
      (fun _ _ => rfl) (fun _ _ => rfl)
    exact ⟨hle, hcl⟩
  | none =>
    obtain ⟨fb, s1, hfb, hc⟩ := tBind_step_inv h
    obtain ⟨_, hle1, hcl1⟩ := tTrapE_ok_inv hfb (fun _ _ _ => rfl)
      (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
      (fun _ _ => rfl) (fun _ _ => rfl)
    refine hcont fb s1 hc ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hle1 (fun hr hdatas _ => hcl1 hr hdatas)
    intro _ _ _ _ _ _ ht
    obtain ⟨_, hle, hcl⟩ := tTrapE_ok_inv ht (fun _ _ _ => rfl)
      (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
      (fun _ _ => rfl) (fun _ _ => rfl)
    exact ⟨hle, hcl⟩

private theorem bindTVm_mem : ∀ {vm : TVarMap} {ps : List Var} {nrs : List (String × Rep)}
    {p : Var × String × Rep}, p ∈ bindTVm vm ps nrs →
    p ∈ vm ∨ ∃ x ∈ ps, ∃ nr ∈ nrs, p = (x, nr)
  | _, [], _, _, hm => Or.inl hm
  | _, _ :: _, [], _, hm => Or.inl hm
  | vm, x :: xs, nr :: nrs, p, hm => by
    rcases bindTVm_mem (vm := (x, nr) :: vm) hm with h1 | ⟨y, hy, q, hq, rfl⟩
    · rcases List.mem_cons.mp h1 with rfl | hvm
      · exact Or.inr ⟨x, List.mem_cons_self, nr, List.mem_cons_self, rfl⟩
      · exact Or.inl hvm
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, q, List.mem_cons_of_mem _ hq, rfl⟩

/-- Every join-point entry in `jenv` has a non-U32 function name and core parameter reps. -/
def JEnvCoreOk (jenv : List TJEntry) : Prop :=
  ∀ ji ∈ jenv, isPeepholeU32Name ji.fnName = false ∧ ∀ pr ∈ ji.paramReps, isNatCoreRep pr = true

private theorem markRep_step_inv {fMR : Rep → TLowerM Unit} {r : Rep}
    {α : Type} {f : Unit → TLowerM α} {st st' : TState} {a : α}
    (h : (fMR r >>= f) st = .ok (a, st'))
    (hObj : ∀ st, fMR .obj st = .ok ((), { st with demand := { st.demand with needObj := true } }))
    (hW64 : ∀ st, fMR .w64 st = .ok ((), { st with demand := { st.demand with needU64Bitwise := true } }))
    (hOther : ∀ r st, r ≠ .obj → r ≠ .w64 → fMR r st = .ok ((), st)) :
    ∃ s1, TStateLe st s1 ∧ s1.nextLocal = st.nextLocal ∧ s1.nextJp = st.nextJp ∧
      f () s1 = .ok (a, st') := by
  obtain ⟨s1, hm, hnl, hnj, hlf, hd⟩ := markRep_poly fMR hObj hW64 hOther r st
  simp only [bind, StateT.bind, Except.bind, hm] at h
  exact ⟨s1, ⟨hnl ▸ Nat.le_refl _, hnj ▸ Nat.le_refl _, hlf, hd⟩, hnl, hnj, h⟩

private theorem forIn_markRep_step_inv {β α : Type} {g : β → Rep} {xs : List β}
    {fMR : Rep → TLowerM Unit} {f : PUnit → TLowerM α} {st st' : TState} {a : α}
    (h : ((forIn xs PUnit.unit (fun x _ => StateT.bind (fMR (g x)) fun _ =>
        StateT.pure (ForInStep.yield PUnit.unit)) : TLowerM PUnit) >>= f) st = .ok (a, st'))
    (hObj : ∀ st, fMR .obj st = .ok ((), { st with demand := { st.demand with needObj := true } }))
    (hW64 : ∀ st, fMR .w64 st = .ok ((), { st with demand := { st.demand with needU64Bitwise := true } }))
    (hOther : ∀ r st, r ≠ .obj → r ≠ .w64 → fMR r st = .ok ((), st)) :
    ∃ s1, TStateLe st s1 ∧ s1.nextLocal = st.nextLocal ∧ s1.nextJp = st.nextJp ∧
      f PUnit.unit s1 = .ok (a, st') := by
  obtain ⟨s1, hm, hnl, hnj, hlf, hd⟩ :=
    forIn_markRep_poly g fMR (markRep_poly fMR hObj hW64 hOther) xs st
  simp only [bind, StateT.bind, Except.bind, hm] at h
  exact ⟨s1, ⟨hnl ▸ Nat.le_refl _, hnj ▸ Nat.le_refl _, hlf, hd⟩, hnl, hnj, h⟩

private theorem tFreshJp_step_inv {m : TLowerM Nat}
    {α : Type} {f : Nat → TLowerM α} {st st' : TState} {a : α}
    (h : (m >>= f) st = .ok (a, st'))
    (heq : ∀ s, m s = .ok (s.nextJp, { s with nextJp := s.nextJp + 1 })) :
    TStateLe st { st with nextJp := st.nextJp + 1 } ∧
    f st.nextJp { st with nextJp := st.nextJp + 1 } = .ok (a, st') := by
  simp only [bind, StateT.bind, Except.bind, heq] at h
  exact ⟨⟨Nat.le_refl _, Nat.le_succ _, rfl, DemandLe.refl _⟩, h⟩

private theorem tFreshLocals_step_inv {fFL : Nat → TLowerM (List String)} {n : Nat}
    {α : Type} {f : List String → TLowerM α} {st st' : TState} {a : α}
    (h : (fFL n >>= f) st = .ok (a, st'))
    (h0 : ∀ st, fFL 0 st = .ok ([], st))
    (hS : ∀ k st, fFL (k + 1) st =
      (fFL k { st with nextLocal := st.nextLocal + 1 }).bind fun (t, s') =>
        .ok (localName st.nextLocal :: t, s')) :
    TStateLe st { st with nextLocal := st.nextLocal + n } ∧
    f ((List.range n).map (fun i => localName (st.nextLocal + i)))
      { st with nextLocal := st.nextLocal + n } = .ok (a, st') := by
  have hfl := freshLocals_poly fFL h0 hS n st
  simp only [bind, StateT.bind, Except.bind, hfl] at h
  exact ⟨⟨Nat.le_add_right _ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, h⟩

private theorem tEmitLifted_step_inv {fE : Lower.Fn → TLowerM Unit} {g : Lower.Fn}
    {α : Type} {f : Unit → TLowerM α} {st st' : TState} {a : α}
    (h : (fE g >>= f) st = .ok (a, st'))
    (heq : ∀ g s, fE g s = .ok ((), { s with lifted := s.lifted ++ [g] })) :
    TCodeStateLe st { st with lifted := st.lifted ++ [g] } ∧
    f () { st with lifted := st.lifted ++ [g] } = .ok (a, st') := by
  simp only [bind, StateT.bind, Except.bind, heq] at h
  exact ⟨⟨Nat.le_refl _, Nat.le_refl _, fun _ hm => List.mem_append_left _ hm, DemandLe.refl _⟩, h⟩

private theorem mapM_tArgE_spec {cx : TCx} {vm : TVarMap} :
    ∀ {ls : List (Arg × Rep)} {s0 s1 : TState} {es : List Lower.Expr},
      (ls.mapM (m := TLowerM) fun x => tArgE cx vm x.1 x.2) s0 = .ok (es, s1) →
      TStateLe s0 s1 ∧
      ((∀ p ∈ vm, isNatCoreRep p.2.2 = true) →
       (∀ q ∈ ls, isNatCoreRep q.2 = true) →
       datasNatCoreReps cx.P cx.cert cx.feat = true →
       isCleanNoU32List es = true)
  | [], s0, s1, es, h => by
    simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨TStateLe.refl _, fun _ _ _ => rfl⟩
  | hd :: tl, s0, s1, es, h => by
    rw [List.mapM_cons] at h
    obtain ⟨e1, sa, h1, h⟩ := tBind_step_inv h
    obtain ⟨es2, sb, h2, h⟩ := tBind_step_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hle1, hcl1⟩ := tArgE_spec h1
    obtain ⟨hle2, hcl2⟩ := mapM_tArgE_spec h2
    exact ⟨hle1.trans hle2, fun hvm hls hdatas => by
      simp [isCleanNoU32List, hcl1 hvm (hls hd List.mem_cons_self) hdatas,
        hcl2 hvm (fun q hq => hls q (List.mem_cons_of_mem _ hq)) hdatas]⟩

private theorem isCleanNoU32List_append {a b : List Lower.Expr}
    (ha : isCleanNoU32List a = true) (hb : isCleanNoU32List b = true) :
    isCleanNoU32List (a ++ b) = true := by
  rw [isCleanNoU32List_iff] at ha hb ⊢
  intro x hx
  rcases List.mem_append.mp hx with h1 | h2
  · exact ha x h1
  · exact hb x h2

mutual

theorem tCodeE_spec {cx : TCx} {fid : FunId} {fsh : FunShapes} {retR : Rep} :
    ∀ {vm : TVarMap} {jenv : List TJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
      {c : Code} {st st' : TState} {e : Lower.Expr},
      tCodeE cx fid fsh retR vm jenv nz offs loaded c st = .ok (e, st') →
      TCodeStateLe st st' ∧
      (codeNoWordPrims c = true →
       codeNatCoreReps cx.P cx.cert cx.feat fsh c = true →
       (∀ p ∈ vm, isNatCoreRep p.2.2 = true) →
       JEnvCoreOk jenv →
       isNatCoreRep retR = true →
       datasNatCoreReps cx.P cx.cert cx.feat = true →
       FunCoreRepsOk cx →
       (∀ g ∈ st.lifted, isCleanNoU32 g.body = true) →
       isCleanNoU32 e = true ∧ ∀ g ∈ st'.lifted, isCleanNoU32 g.body = true)
  | vm, jenv, nz, offs, loaded, .bind x r k, st, st', e, h => by
    unfold tCodeE at h
    obtain ⟨s1, hle1, _, _, h⟩ := markRep_step_inv h
      (fun _ => rfl) (fun _ => rfl)
      (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    cases hpre : preloadProj? cx vm loaded x r k with
    | some znd =>
      rcases znd with ⟨z, nzNm, d⟩
      simp only [hpre] at h
      obtain ⟨hleVx, h⟩ := tFreshLocal_step_inv h (fun _ => rfl)
      obtain ⟨⟨re, xOff?⟩, s2, hr, h⟩ := tBind_step_inv h
      obtain ⟨hle3, h⟩ := tFreshLocal_step_inv h (fun _ => rfl)
      obtain ⟨ke, s4, hk, h⟩ := tBind_step_inv h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hle2, hcl2, _⟩ := tRhsE_spec hr
      obtain ⟨hle4, hcl4⟩ := tCodeE_spec hk
      refine ⟨(((hle1.trans hleVx).trans hle2).trans hle3).toCodeLe.trans hle4,
        fun hnw hcore hvm hj hret hdatas hfc hlift => ?_⟩
      simp only [codeNoWordPrims, codeNatCoreReps, Bool.and_eq_true] at hnw hcore
      have hre := hcl2 (by cases r <;> exact hnw.1) hvm hcore.1 hdatas hfc
      have hvm' : ∀ p ∈ ((x, localName s2.nextLocal, cx.rep (fsh.var x)) :: vm), isNatCoreRep p.2.2 = true := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | htl
        · exact hcore.1
        · exact hvm p htl
      have hlift3 : ∀ g ∈ ({ s2 with nextLocal := s2.nextLocal + 1 }).lifted, isCleanNoU32 g.body = true := by
        intro g hg
        have hg' : g ∈ st.lifted := by simpa [hle2.lifted, hleVx.lifted, hle1.lifted] using hg
        exact hlift g hg'
      obtain ⟨hke, hlift'⟩ := hcl4 hnw.2 hcore.2 hvm' hj hret hdatas hfc hlift3
      exact ⟨isCleanNoU32_letE rfl (isCleanNoU32_letE hre hke), hlift'⟩
    | none =>
      simp only [hpre] at h
      obtain ⟨⟨re, xOff?⟩, s2, hr, h⟩ := tBind_step_inv h
      obtain ⟨hle3, h⟩ := tFreshLocal_step_inv h (fun _ => rfl)
      obtain ⟨ke, s4, hk, h⟩ := tBind_step_inv h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hle2, hcl2, _⟩ := tRhsE_spec hr
      obtain ⟨hle4, hcl4⟩ := tCodeE_spec hk
      refine ⟨((hle1.trans hle2).trans hle3).toCodeLe.trans hle4,
        fun hnw hcore hvm hj hret hdatas hfc hlift => ?_⟩
      simp only [codeNoWordPrims, codeNatCoreReps, Bool.and_eq_true] at hnw hcore
      have hre := hcl2 (by cases r <;> exact hnw.1) hvm hcore.1 hdatas hfc
      have hvm' : ∀ p ∈ ((x, localName s2.nextLocal, cx.rep (fsh.var x)) :: vm), isNatCoreRep p.2.2 = true := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | htl
        · exact hcore.1
        · exact hvm p htl
      have hlift3 : ∀ g ∈ ({ s2 with nextLocal := s2.nextLocal + 1 }).lifted, isCleanNoU32 g.body = true := by
        intro g hg
        have hg' : g ∈ st.lifted := by simpa [hle2.lifted, hle1.lifted] using hg
        exact hlift g hg'
      obtain ⟨hke, hlift'⟩ := hcl4 hnw.2 hcore.2 hvm' hj hret hdatas hfc hlift3
      exact ⟨isCleanNoU32_letE hre hke, hlift'⟩
  | vm, jenv, nz, offs, loaded, .jp j ps isRec body k, st, st', e, h => by
    unfold tCodeE at h
    obtain ⟨hle1, h⟩ := tFreshJp_step_inv h (fun _ => rfl)
    obtain ⟨s2, hle2, _, _, h⟩ := forIn_markRep_step_inv (g := Prod.snd) h
      (fun _ => rfl) (fun _ => rfl)
      (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    obtain ⟨s3, hle3, _, _, h⟩ := forIn_markRep_step_inv (g := id) h
      (fun _ => rfl) (fun _ => rfl)
      (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    obtain ⟨s4, hle4, _, _, h⟩ := markRep_step_inv h
      (fun _ => rfl) (fun _ => rfl)
      (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    obtain ⟨hle5, h⟩ := tFreshLocals_step_inv h (fun _ => rfl) (fun _ _ => rfl)
    obtain ⟨bodyExpr, s6, hbody, h⟩ := tBind_step_inv h
    obtain ⟨hle7, h⟩ := tEmitLifted_step_inv h (fun _ _ => rfl)
    obtain ⟨hle6, hcl6⟩ := tCodeE_spec hbody
    obtain ⟨hle8, hcl8⟩ := tCodeE_spec h
    have hlePre : TStateLe st { s4 with nextLocal := s4.nextLocal + ps.length } :=
      (((hle1.trans hle2).trans hle3).trans hle4).trans hle5
    refine ⟨(hlePre.toCodeLe.trans hle6).trans (hle7.trans hle8),
      fun hnw hcore hvm hj hret hdatas hfc hlift => ?_⟩
    simp only [codeNoWordPrims, codeNatCoreReps, Bool.and_eq_true] at hnw hcore
    have hpsCore : ∀ p ∈ ps, isNatCoreRep (cx.rep (fsh.var p)) = true :=
      List.all_eq_true.mp hcore.1.1
    have hparamRepsCore : ∀ pr ∈ ps.map (fun p => cx.rep (fsh.var p)), isNatCoreRep pr = true := by
      intro pr hpr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpr
      exact hpsCore p hp
    have hBindEq : ∀ (fBV : TVarMap → List Var → List (String × Rep) → TVarMap),
        (∀ vm x xs nr nrs, fBV vm (x :: xs) (nr :: nrs) = fBV ((x, nr) :: vm) xs nrs) →
        (∀ vm nrs, fBV vm [] nrs = vm) →
        (∀ vm x xs, fBV vm (x :: xs) [] = vm) →
        ∀ p ∈ fBV vm ps (((List.range ps.length).map fun i => localName (s4.nextLocal + i)).zip
            (ps.map fun p => cx.rep (fsh.var p))),
          isNatCoreRep p.2.2 = true := by
      intro fBV hC hN1 hN2 p hp
      rw [bindTVm_poly fBV hC hN1 hN2] at hp
      rcases bindTVm_mem hp with h1 | ⟨_, _, nr, hnr, rfl⟩
      · exact hvm p h1
      · exact hparamRepsCore nr.2 (List.of_mem_zip hnr).2
    have hjiOk : isPeepholeU32Name (jpFunName fid st.nextJp) = false ∧
        ∀ pr ∈ ps.map (fun p => cx.rep (fsh.var p)), isNatCoreRep pr = true :=
      ⟨isPeepholeU32Name_jpFunName fid st.nextJp, hparamRepsCore⟩
    have hjCons : ∀ capVars, JEnvCoreOk (⟨j, jpFunName fid st.nextJp, capVars,
        ps.map (fun p => cx.rep (fsh.var p)), retR⟩ :: jenv) := by
      intro capVars ji hji
      rcases List.mem_cons.mp hji with rfl | htl
      · exact hjiOk
      · exact hj ji htl
    have hjBody : ∀ capVars, JEnvCoreOk (if isRec then
        ⟨j, jpFunName fid st.nextJp, capVars, ps.map (fun p => cx.rep (fsh.var p)), retR⟩ :: jenv
        else jenv) := by
      intro capVars; split
      · exact hjCons capVars
      · exact hj
    have hliftPre : ∀ g ∈ ({ s4 with nextLocal := s4.nextLocal + ps.length }).lifted,
        isCleanNoU32 g.body = true := by
      intro g hg
      have hg' : g ∈ st.lifted := by rw [← hlePre.lifted]; exact hg
      exact hlift g hg'
    obtain ⟨hbodyClean, hlift6⟩ := hcl6 hnw.1 hcore.1.2
      (hBindEq _ (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl))
      (hjBody _) hret hdatas hfc hliftPre
    apply hcl8 hnw.2 hcore.2 hvm (hjCons _) hret hdatas hfc
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact hlift6 g h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hbodyClean
  | vm, jenv, nz, offs, loaded, .jmp j as, st, st', e, h => by
    unfold tCodeE at h
    cases hf : jenv.find? (·.id == j) with
    | none => simp only [hf] at h; exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    | some ji =>
      simp only [hf] at h
      by_cases har : (as.length == ji.paramReps.length) = true
      · simp only [har, ↓reduceIte] at h
        obtain ⟨argExprs, s1, hmap, h⟩ := tBind_step_inv h
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hle1, hcl1⟩ := mapM_tArgE_spec hmap
        refine ⟨hle1.toCodeLe, fun _ _ hvm hj _ hdatas _ hlift => ?_⟩
        obtain ⟨hnm, hprs⟩ := hj ji (List.mem_of_find?_eq_some hf)
        have hcapsClean : isCleanNoU32List (ji.capVars.map fun x => vE x.1) = true := by
          rw [isCleanNoU32List_iff]
          intro x hx
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
          rfl
        have hargsClean : isCleanNoU32List argExprs = true :=
          hcl1 hvm (fun q hq => hprs q.2 (List.of_mem_zip hq).2) hdatas
        exact ⟨isCleanNoU32_callE hnm (isCleanNoU32List_append hcapsClean hargsClean),
          fun g hg => hlift g (hle1.lifted ▸ hg)⟩
      · have harf : (as.length == ji.paramReps.length) = false := Bool.eq_false_iff.mpr har
        simp only [harf, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, h1, _⟩ := tBind_step_inv h
        exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
  | vm, jenv, nz, offs, loaded, .case x alts d, st, st', e, h => by
    unfold tCodeE at h
    cases hlook : vm.lookup x with
    | none => simp only [hlook] at h; exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hlook] at h
      have hPlainCase : ∀ (scrutNm : String) (ld : LoadedMap) (s0 : TState) (e0 : Lower.Expr) (sOut : TState),
          (do let altExprs ← tAltsE cx fid fsh retR vm jenv nz offs ld x rx alts
              let dExpr ← tOptE cx fid fsh retR vm jenv nz offs ld d
              tCaseE cx scrutNm rx retR altExprs dExpr) s0 = .ok (e0, sOut) →
          TCodeStateLe s0 sOut ∧
          (codeNoWordPrims (.case x alts d) = true →
           codeNatCoreReps cx.P cx.cert cx.feat fsh (.case x alts d) = true →
           (∀ p ∈ vm, isNatCoreRep p.2.2 = true) →
           JEnvCoreOk jenv →
           isNatCoreRep retR = true →
           datasNatCoreReps cx.P cx.cert cx.feat = true →
           FunCoreRepsOk cx →
           (∀ g ∈ s0.lifted, isCleanNoU32 g.body = true) →
           isCleanNoU32 e0 = true ∧ ∀ g ∈ sOut.lifted, isCleanNoU32 g.body = true) := by
        intro scrutNm ld s0 e0 sOut hc
        obtain ⟨altExprs, s1, halts, hc⟩ := tBind_step_inv hc
        obtain ⟨dExpr, s2, hd, hc⟩ := tBind_step_inv hc
        obtain ⟨hle1, hcl1⟩ := tAltsE_spec halts
        obtain ⟨hle2, hcl2⟩ := tOptE_spec hd
        obtain ⟨hle3, hcl3⟩ := tCaseE_spec hc
        refine ⟨(hle1.trans hle2).trans hle3.toCodeLe,
          fun hnw hcore hvm hj hret hdatas hfc hlift => ?_⟩
        simp only [codeNoWordPrims, codeNatCoreReps, Bool.and_eq_true] at hnw hcore
        obtain ⟨haltsClean, hlift1⟩ := hcl1 hnw.1 hcore.1 hvm hj hret hdatas hfc hlift
        obtain ⟨hdClean, hlift2⟩ := hcl2 hnw.2 hcore.2 hvm hj hret hdatas hfc hlift1
        exact ⟨hcl3 hret hdatas haltsClean hdClean, fun g hg => hlift2 g (hle3.lifted ▸ hg)⟩
      cases rx with
      | data did =>
        by_cases hptr : dataIsPtr cx.P cx.cert cx.feat did = true
        · simp only [hptr, ↓reduceIte] at h
          cases hll : lookupLoaded loaded x did with
          | some vx =>
            simp only [hll] at h
            exact hPlainCase vx loaded st e st' h
          | none =>
            simp only [hll] at h
            obtain ⟨hleVx, h⟩ := tFreshLocal_step_inv h (fun _ => rfl)
            obtain ⟨altExprs, s1, halts, h⟩ := tBind_step_inv h
            obtain ⟨dExpr, s2, hd, h⟩ := tBind_step_inv h
            obtain ⟨ce, s3, hcase, h⟩ := tBind_step_inv h
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hle1, hcl1⟩ := tAltsE_spec halts
            obtain ⟨hle2, hcl2⟩ := tOptE_spec hd
            obtain ⟨hle3, hcl3⟩ := tCaseE_spec hcase
            refine ⟨((hleVx.toCodeLe.trans hle1).trans hle2).trans hle3.toCodeLe,
              fun hnw hcore hvm hj hret hdatas hfc hlift => ?_⟩
            simp only [codeNoWordPrims, codeNatCoreReps, Bool.and_eq_true] at hnw hcore
            have hliftVx : ∀ g ∈ ({ st with nextLocal := st.nextLocal + 1 }).lifted, isCleanNoU32 g.body = true :=
              fun g hg => hlift g (hleVx.lifted ▸ hg)
            obtain ⟨haltsClean, hlift1⟩ := hcl1 hnw.1 hcore.1 hvm hj hret hdatas hfc hliftVx
            obtain ⟨hdClean, hlift2⟩ := hcl2 hnw.2 hcore.2 hvm hj hret hdatas hfc hlift1
            exact ⟨isCleanNoU32_letE rfl (hcl3 hret hdatas haltsClean hdClean),
              fun g hg => hlift2 g (hle3.lifted ▸ hg)⟩
        · have hptrf : dataIsPtr cx.P cx.cert cx.feat did = false := Bool.eq_false_iff.mpr hptr
          simp only [hptrf, Bool.false_eq_true, ↓reduceIte] at h
          exact hPlainCase nx loaded st e st' h
      | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | obj =>
        exact hPlainCase nx loaded st e st' h
  | vm, jenv, nz, offs, loaded, .ret a, st, st', e, h => by
    unfold tCodeE at h
    obtain ⟨hle, hcl⟩ := tArgE_spec h
    exact ⟨hle.toCodeLe, fun _ _ hvm _ hret hdatas _ hlift =>
      ⟨hcl hvm hret hdatas, fun g hg => hlift g (hle.lifted ▸ hg)⟩⟩
  | vm, jenv, nz, offs, loaded, .tcall f as, st, st', e, h => by
    unfold tCodeE at h
    cases hfun : cx.P.fun? f with
    | none => simp only [hfun] at h; exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    | some fd =>
      simp only [hfun] at h
      by_cases hsz : f < cx.P.size
      · simp only [hsz, ↓reduceIte] at h
        by_cases har : (as.length == fd.params.length) = true
        · simp only [har, ↓reduceIte] at h
          obtain ⟨argEs, s1, hmap, h⟩ := tBind_step_inv h
          obtain ⟨hle1, hcl1⟩ := mapM_tArgE_spec hmap
          obtain ⟨hle2, hcl2⟩ := coerceE_spec h
          refine ⟨(hle1.trans hle2).toCodeLe, fun _ _ hvm _ hret hdatas hfc hlift => ?_⟩
          obtain ⟨hretCore, hparamCore⟩ := hfc f fd hfun hsz
          have hargsClean : isCleanNoU32List argEs = true := by
            apply hcl1 hvm _ hdatas
            intro q hq
            obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp (List.of_mem_zip hq).2
            rw [← hpeq]; exact hparamCore p hp
          exact ⟨hcl2 hretCore hret hdatas (isCleanNoU32_callE (isPeepholeU32Name_funName f) hargsClean),
            fun g hg => hlift g (hle1.lifted ▸ hle2.lifted ▸ hg)⟩
        · have harf : (as.length == fd.params.length) = false := Bool.eq_false_iff.mpr har
          simp only [harf, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, _, h1, _⟩ := tBind_step_inv h
          exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
      · simp only [hsz, ↓reduceIte] at h
        obtain ⟨_, _, h1, _⟩ := tBind_step_inv h
        exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
  | vm, jenv, nz, offs, loaded, .trap, st, st', e, h => by
    unfold tCodeE at h
    obtain ⟨_, hle, hcl⟩ := tTrapE_ok_inv h (fun _ _ _ => rfl)
      (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
      (fun _ _ => rfl) (fun _ _ => rfl)
    exact ⟨hle.toCodeLe, fun _ _ _ _ hret hdatas _ hlift =>
      ⟨hcl hret hdatas, fun g hg => hlift g (hle.lifted ▸ hg)⟩⟩

theorem tAltsE_spec {cx : TCx} {fid : FunId} {fsh : FunShapes} {retR : Rep} :
    ∀ {vm : TVarMap} {jenv : List TJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
      {scrut : Var} {scrutR : Rep} {alts : List Alt} {st st' : TState}
      {res : List (CtorKey × Lower.Expr)},
      tAltsE cx fid fsh retR vm jenv nz offs loaded scrut scrutR alts st = .ok (res, st') →
      TCodeStateLe st st' ∧
      (altsNoWordPrims alts = true →
       altsNatCoreReps cx.P cx.cert cx.feat fsh alts = true →
       (∀ p ∈ vm, isNatCoreRep p.2.2 = true) →
       JEnvCoreOk jenv →
       isNatCoreRep retR = true →
       datasNatCoreReps cx.P cx.cert cx.feat = true →
       FunCoreRepsOk cx →
       (∀ g ∈ st.lifted, isCleanNoU32 g.body = true) →
       (∀ p ∈ res, isCleanNoU32 p.2 = true) ∧ ∀ g ∈ st'.lifted, isCleanNoU32 g.body = true)
  | _, _, _, _, _, _, _, [], st, st', res, h => by
    simp only [tAltsE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨TCodeStateLe.refl _, fun _ _ _ _ _ _ _ hlift => ⟨(fun _ hm => by cases hm), hlift⟩⟩
  | vm, jenv, nz, offs, loaded, scrut, scrutR, .mk k b :: rest, st, st', res, h => by
    unfold tAltsE at h
    obtain ⟨be, s1, hb, h⟩ := tBind_step_inv h
    obtain ⟨re, s2, hr, h⟩ := tBind_step_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hle1, hcl1⟩ := tCodeE_spec hb
    obtain ⟨hle2, hcl2⟩ := tAltsE_spec hr
    refine ⟨hle1.trans hle2, fun hnw hcore hvm hj hret hdatas hfc hlift => ?_⟩
    simp only [altsNoWordPrims, altsNatCoreReps, Bool.and_eq_true] at hnw hcore
    obtain ⟨hbe, hlift1⟩ := hcl1 hnw.1 hcore.1 hvm hj hret hdatas hfc hlift
    obtain ⟨hre, hlift2⟩ := hcl2 hnw.2 hcore.2 hvm hj hret hdatas hfc hlift1
    refine ⟨fun p hp => ?_, hlift2⟩
    rcases List.mem_cons.mp hp with rfl | htl
    · exact hbe
    · exact hre p htl

theorem tOptE_spec {cx : TCx} {fid : FunId} {fsh : FunShapes} {retR : Rep} :
    ∀ {vm : TVarMap} {jenv : List TJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
      {d : Option Code} {st st' : TState} {res : Option Lower.Expr},
      tOptE cx fid fsh retR vm jenv nz offs loaded d st = .ok (res, st') →
      TCodeStateLe st st' ∧
      (optNoWordPrims d = true →
       optNatCoreReps cx.P cx.cert cx.feat fsh d = true →
       (∀ p ∈ vm, isNatCoreRep p.2.2 = true) →
       JEnvCoreOk jenv →
       isNatCoreRep retR = true →
       datasNatCoreReps cx.P cx.cert cx.feat = true →
       FunCoreRepsOk cx →
       (∀ g ∈ st.lifted, isCleanNoU32 g.body = true) →
       (∀ de, res = some de → isCleanNoU32 de = true) ∧ ∀ g ∈ st'.lifted, isCleanNoU32 g.body = true)
  | _, _, _, _, _, none, st, st', res, h => by
    simp only [tOptE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨TCodeStateLe.refl _, fun _ _ _ _ _ _ _ hlift => ⟨(fun _ hm => by cases hm), hlift⟩⟩
  | vm, jenv, nz, offs, loaded, some c, st, st', res, h => by
    unfold tOptE at h
    obtain ⟨ce, s1, hc, h⟩ := tBind_step_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hle, hcl⟩ := tCodeE_spec hc
    refine ⟨hle, fun hnw hcore hvm hj hret hdatas hfc hlift => ?_⟩
    obtain ⟨hce, hlift1⟩ := hcl hnw hcore hvm hj hret hdatas hfc hlift
    exact ⟨fun de hde => by cases hde; exact hce, hlift1⟩

end

/-! ### `tFunE_spec`, `tEntryE_spec`, and `TypedLoweredWorld.hasFun` / `hasEntry` -/

theorem tFunE_spec {cx : TCx} {fid : FunId} {fd : Fun}
    {ptrEqWrap? : Option PtrEqWrapSpec} {st st' : TState} {fns : List Lower.Fn}
    (h : tFunE cx fid fd ptrEqWrap? st = .ok (fns, st')) :
    TStateLe st st' ∧
    let fsh := cx.funShapes fid
    let paramReps := (fd.params.map Prod.fst).map fun p => cx.rep (fsh.var p)
    let retR := cx.rep fsh.ret
    let pns := (List.range fd.params.length).map (fun k => localName (st.nextLocal + k))
    let initOffs : OffMap :=
      ((fd.params.map Prod.fst).zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
        match r with | .nat _ => some (p, (nm, 0)) | _ => none
    ∃ stBodyIn stBodyOut body,
      stBodyIn.nextLocal = st.nextLocal + fd.params.length ∧
      stBodyIn.lifted = [] ∧
      DemandLe st.demand stBodyIn.demand ∧
      tCodeE cx fid fsh retR (bindTVm [] (fd.params.map Prod.fst) (pns.zip paramReps))
        [] [] initOffs [] fd.body stBodyIn = .ok (body, stBodyOut) ∧
      DemandLe stBodyOut.demand st'.demand ∧
      fns = tFunBuildFns cx fid fd ptrEqWrap? pns paramReps retR body stBodyOut.lifted ∧
      (coreProgram cx.P cx.cert = true → cx.feat = scanFeatures cx.P →
        cx.P.fun? fid = some fd → fid < cx.P.size →
        isCleanNoU32 body = true ∧ ∀ g ∈ stBodyOut.lifted, isCleanNoU32 g.body = true) := by
  unfold tFunE at h
  obtain ⟨s1, hle1, hnl1, _, h⟩ := forIn_markRep_step_inv (g := id) h
    (fun _ => rfl) (fun _ => rfl)
    (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
  obtain ⟨s2, hle2, hnl2, _, h⟩ := markRep_step_inv h
    (fun _ => rfl) (fun _ => rfl)
    (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
  obtain ⟨hle3, h⟩ := tFreshLocals_step_inv h (fun _ => rfl) (fun _ _ => rfl)
  obtain ⟨prevSt, s3, hget, h⟩ := tBind_step_inv h
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at hget
  obtain ⟨rfl, rfl⟩ := hget
  obtain ⟨_, s4, hmod, h⟩ := tBind_step_inv h
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at hmod
  obtain ⟨_, rfl⟩ := hmod
  have hnlEq : s2.nextLocal = st.nextLocal := hnl2.trans hnl1
  have hlifEq : s2.lifted = st.lifted := hle2.lifted.trans hle1.lifted
  rw [hnlEq, hlifEq] at h
  set pns := (List.range fd.params.length).map fun i => localName (st.nextLocal + i)
  set preps := (fd.params.map Prod.fst).map fun p => cx.rep ((cx.funShapes fid).var p)
  set initOffs : OffMap :=
    ((fd.params.map Prod.fst).zip (pns.zip preps)).filterMap
      fun (p, nm, r) => match r with | .nat _ => some (p, (nm, 0)) | _ => none
  have hCodeStep :
      ∀ {fBV : TVarMap → List Var → List (String × Rep) → TVarMap}
        {β : Type} {f : Lower.Expr → TLowerM β} {b : β} {sA sB : TState},
        (tCodeE cx fid (cx.funShapes fid) (cx.rep (cx.funShapes fid).ret)
          (fBV [] (fd.params.map Prod.fst) (pns.zip preps)) [] [] initOffs [] fd.body >>= f) sA = .ok (b, sB) →
        (∀ vm x xs nr nrs, fBV vm (x :: xs) (nr :: nrs) = fBV ((x, nr) :: vm) xs nrs) →
        (∀ vm nrs, fBV vm [] nrs = vm) →
        (∀ vm x xs, fBV vm (x :: xs) [] = vm) →
        ∃ body stOut,
          tCodeE cx fid (cx.funShapes fid) (cx.rep (cx.funShapes fid).ret)
            (bindTVm [] (fd.params.map Prod.fst) (pns.zip preps)) [] [] initOffs [] fd.body sA = .ok (body, stOut) ∧
          f body stOut = .ok (b, sB) := by
    intro fBV β f b sA sB hstep h1 h2 h3
    rw [bindTVm_poly fBV h1 h2 h3] at hstep
    exact tBind_step_inv hstep
  obtain ⟨body, stOut, hcode, h⟩ := hCodeStep h
    (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
  obtain ⟨_, s5, hget2, h⟩ := tBind_step_inv h
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at hget2
  obtain ⟨rfl, rfl⟩ := hget2
  obtain ⟨_, s6, hmod2, h⟩ := tBind_step_inv h
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at hmod2
  obtain ⟨_, rfl⟩ := hmod2
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨hfnsEq, rfl⟩ := h
  obtain ⟨hleCode, hclCode⟩ := tCodeE_spec hcode
  have hlePre : TStateLe st { s2 with nextLocal := st.nextLocal + fd.params.length } := by
    have h3' : TStateLe s2 { s2 with nextLocal := st.nextLocal + fd.params.length } := by
      simpa [hnlEq] using hle3
    exact (hle1.trans hle2).trans h3'
  refine ⟨⟨Nat.le_trans hlePre.nextLocal hleCode.nextLocal,
           Nat.le_trans hlePre.nextJp hleCode.nextJp,
           rfl,
           hlePre.demand.trans hleCode.demand⟩,
          { s2 with nextLocal := st.nextLocal + fd.params.length, lifted := [] },
          stOut, body, rfl, rfl, hlePre.demand, hcode, DemandLe.refl _, hfnsEq.symm, ?_⟩
  intro hcore hfeat hfun hsz
  obtain ⟨_, _, hnw, hretCore, hparamCore, hcodeCore⟩ := coreProgram_funInfo hcore hfun hsz
  have hdatas := coreProgram_datasNatCoreReps hcore
  have hfc : FunCoreRepsOk cx := by
    intro f' fd' hfun' hsz'
    obtain ⟨_, _, _, hr, hp, _⟩ := coreProgram_funInfo hcore hfun' hsz'
    simp only [TCx.rep, TCx.funShapes, hfeat]; exact ⟨hr, hp⟩
  have hvmCore : ∀ p ∈ bindTVm [] (fd.params.map Prod.fst)
      (((List.range fd.params.length).map fun i => localName (st.nextLocal + i)).zip
        ((fd.params.map Prod.fst).map fun p => cx.rep ((cx.funShapes fid).var p))),
      isNatCoreRep p.2.2 = true := by
    intro p hp
    rcases bindTVm_mem hp with hnil | ⟨_, _, nr, hnr, rfl⟩
    · cases hnil
    · obtain ⟨q, hq, hqr⟩ := List.mem_map.mp (List.of_mem_zip hnr).2
      rw [← hqr]; simp only [TCx.rep, TCx.funShapes, hfeat]; exact hparamCore q hq
  exact hclCode hnw (by simp only [TCx.funShapes, hfeat]; exact hcodeCore) hvmCore (fun _ hm => by cases hm)
    (by simp only [TCx.rep, TCx.funShapes, hfeat]; exact hretCore)
    (by rw [hfeat]; exact hdatas) hfc (fun _ hm => by cases hm)

theorem tFunBuildFns_mem_lifted (cx : TCx) (fid : FunId) (fd : Fun)
    (ptrEqWrap? : Option PtrEqWrapSpec) (pns : List String) (paramReps : List Rep)
    (retR : Rep) (body : Lower.Expr) (liftedHere : List Lower.Fn)
    {g : Lower.Fn} (hg : g ∈ liftedHere) :
    g ∈ tFunBuildFns cx fid fd ptrEqWrap? pns paramReps retR body liftedHere := by
  unfold tFunBuildFns
  cases ptrEqWrap? with
  | none => exact List.mem_cons_of_mem _ hg
  | some w =>
    dsimp only
    split
    · cases pns.drop w.prefixLen with
      | nil => exact List.mem_cons_of_mem _ hg
      | cons _ r0 =>
        cases r0 with
        | nil => exact List.mem_cons_of_mem _ hg
        | cons _ r1 =>
          cases r1 with
          | nil => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg)
          | cons _ _ => exact List.mem_cons_of_mem _ hg
    · exact List.mem_cons_of_mem _ hg

theorem tFunBuildFns_mem_main_or_wrap (cx : TCx) (fid : FunId) (fd : Fun)
    (ptrEqWrap? : Option PtrEqWrapSpec) (pns : List String) (paramReps : List Rep)
    (retR : Rep) (body : Lower.Expr) (liftedHere : List Lower.Fn) :
    ({ name := funName fid
       params := (pns.zip paramReps).map fun (nm, r) => (nm, cx.aiurTy r)
       result := cx.aiurTy retR
       body := body
       isInline := shouldInlineFun cx.P cx.sched fid fd } : Lower.Fn) ∈
        tFunBuildFns cx fid fd ptrEqWrap? pns paramReps retR body liftedHere ∨
    (∃ w p0 p1,
      ptrEqWrap? = some w ∧
      pns.length = w.prefixLen + 2 ∧
      pns.drop w.prefixLen = [p0, p1] ∧
      ({ name := funName fid
         params := (pns.zip paramReps).map fun (nm, r) => (nm, cx.aiurTy r)
         result := cx.aiurTy retR
         body := ptrEqWrapperBody w pns p0 p1
         isInline := false } : Lower.Fn) ∈
          tFunBuildFns cx fid fd ptrEqWrap? pns paramReps retR body liftedHere ∧
      ({ name := slowFunName fid
         params := (pns.zip paramReps).map fun (nm, r) => (nm, cx.aiurTy r)
         result := cx.aiurTy retR
         body := body
         isInline := false } : Lower.Fn) ∈
          tFunBuildFns cx fid fd ptrEqWrap? pns paramReps retR body liftedHere) := by
  unfold tFunBuildFns
  cases ptrEqWrap? with
  | none => exact Or.inl List.mem_cons_self
  | some w =>
    dsimp only
    split
    · rename_i hlen
      cases hdrop : pns.drop w.prefixLen with
      | nil => exact Or.inl List.mem_cons_self
      | cons p0 r0 =>
        cases r0 with
        | nil => exact Or.inl List.mem_cons_self
        | cons p1 r1 =>
          cases r1 with
          | nil =>
            exact Or.inr ⟨w, p0, p1, rfl, beq_iff_eq.mp hlen, hdrop, List.mem_cons_self,
              List.mem_cons_of_mem _ List.mem_cons_self⟩
          | cons _ _ => exact Or.inl List.mem_cons_self
    · exact Or.inl List.mem_cons_self

theorem tEntryE_spec {cx : TCx} {i : Nat} {f : FunId} {st st' : TState}
    {ef : Lower.Fn} {retR : Rep}
    (h : tEntryE cx i f st = .ok ((ef, retR), st')) :
    TStateLe st st' ∧
    ∃ fd st1 argEs,
      cx.P.fun? f = some fd ∧
      f < cx.P.size ∧
      retR = cx.rep (cx.funShapes f).ret ∧
      TStateLe st st1 ∧
      (fd.params.length > 0 → st1.demand.needCheckU56 = true) ∧
      ((List.range fd.params.length).zip
        ((fd.params.map Prod.fst).map fun p => cx.rep ((cx.funShapes f).var p))).mapM (m := TLowerM)
          (fun (j, pr) =>
            let pName := entryParamName j
            coerceE cx (.nat natLimit) pr (seqE (callE "check_u56" [vE pName]) (vE pName))) st1 =
        .ok (argEs, st') ∧
      ef = { name := entryName i
             params := (List.range fd.params.length).map fun j => (entryParamName j, (.field : Lower.Ty))
             result := cx.aiurTy retR
             body := callE (funName f) argEs
             isInline := false } := by
  unfold tEntryE at h
  cases hfun : cx.P.fun? f with
  | none => simp only [hfun] at h; exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
  | some fd =>
    simp only [hfun] at h
    by_cases hsz : f < cx.P.size
    · simp only [hsz, ↓reduceIte] at h
      have hlistLe : ∀ (ls : List (Nat × Rep)) (s0 s1 : TState) (es : List Lower.Expr),
          (ls.mapM (m := TLowerM) fun (j, pr) =>
            coerceE cx (.nat natLimit) pr (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))) s0 =
            .ok (es, s1) →
          TStateLe s0 s1 := by
        intro ls; induction ls with
        | nil =>
          intro s0 s1 es hm
          simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at hm
          obtain ⟨_, rfl⟩ := hm; exact TStateLe.refl _
        | cons hd tl ih =>
          intro s0 s1 es hm
          rw [List.mapM_cons] at hm
          obtain ⟨_, sa, h1, hm⟩ := tBind_step_inv hm
          obtain ⟨_, sb, h2, hm⟩ := tBind_step_inv hm
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
          obtain ⟨_, rfl⟩ := hm
          exact (coerceE_spec h1).1.trans (ih sa sb _ h2)
      by_cases hpos : fd.params.length > 0
      · simp only [hpos, ↓reduceIte] at h
        obtain ⟨s1, hle1, hs1Eq, h⟩ := tMark_step_inv h (fun _ _ => rfl)
          (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        obtain ⟨argEs, s2, hmap, h⟩ := tBind_step_inv h
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        have hle2 := hlistLe _ s1 s2 argEs hmap
        exact ⟨hle1.trans hle2, fd, s1, argEs, rfl, hsz, rfl, hle1,
          fun _ => by rw [hs1Eq], hmap, rfl⟩
      · simp only [hpos, ↓reduceIte] at h
        obtain ⟨argEs, s2, hmap, h⟩ := tBind_step_inv h
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        have hle2 := hlistLe _ st s2 argEs hmap
        exact ⟨hle2, fd, st, argEs, rfl, hsz, rfl, TStateLe.refl _,
          fun hp => absurd hp hpos, hmap, rfl⟩
    · simp only [hsz, ↓reduceIte] at h
      obtain ⟨_, _, h1, _⟩ := tBind_step_inv h
      exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))

theorem TypedLoweredWorld.ctors_keys_nodup {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {world : World F} (lw : TypedLoweredWorld P cert sched lp world) :
    (P.ctors.map (·.key)).Nodup :=
  lw.lowered.elim fun _ hlowE => (typedLowerProgram_inv hlowE).1

theorem TypedLoweredWorld.ctors_names_nodup {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {world : World F} (lw : TypedLoweredWorld P cert sched lp world) :
    (objCtorNames P).Nodup :=
  lw.lowered.elim fun _ hlowE => (typedLowerProgram_inv hlowE).2.1

/-- Extract lowered function body, lifted join points, cleanliness, and `WorldHasFn`
from `TypedLoweredWorld` for any function `f` in `P` (covering both direct lowering
and certified `ptrEq` wrapper splitting). -/
theorem TypedLoweredWorld.hasFun {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {world : World F} (lw : TypedLoweredWorld P cert sched lp world)
    (hcore : coreProgram P cert = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    let feat := scanFeatures P
    let ptrEqPlan := discoverPtrEqPlan P cert feat sched
    let cx : TCx := { P, cert, feat, sched }
    let fsh := cx.funShapes f
    let paramReps := (fd.params.map Prod.fst).map fun p => cx.rep (fsh.var p)
    let retR := cx.rep fsh.ret
    ∃ baseIdx stIn stOut body,
      let pns := (List.range fd.params.length).map (fun k => localName (baseIdx + k))
      let initOffs : OffMap :=
        ((fd.params.map Prod.fst).zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
          match r with | .nat _ => some (p, (nm, 0)) | _ => none
      stIn.nextLocal = baseIdx + fd.params.length ∧
      stIn.lifted = [] ∧
      tCodeE cx f fsh retR (bindTVm [] (fd.params.map Prod.fst) (pns.zip paramReps))
        [] [] initOffs [] fd.body stIn = .ok (body, stOut) ∧
      DemandLe stOut.demand lp.demand ∧
      isCleanNoU32 body = true ∧
      (WorldHasFn world (qualified (funName f)) pns
          (qualifyExprF F (Peephole.rewriteExpr body)) ∨
        ∃ w p0 p1,
          pns.length = w.prefixLen + 2 ∧
          pns.drop w.prefixLen = [p0, p1] ∧
          w ∈ ptrEqPlan.wraps ∧
          w.fid = f ∧
          WorldHasFn world (qualified (funName f)) pns
            (qualifyExprF F (Peephole.rewriteExpr (ptrEqWrapperBody w pns p0 p1))) ∧
          WorldHasFn world (qualified (slowFunName f)) pns
            (qualifyExprF F (Peephole.rewriteExpr body))) ∧
      (∀ g ∈ stOut.lifted,
        isCleanNoU32 g.body = true ∧
        WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
          (qualifyExprF F (Peephole.rewriteExpr g.body))) := by
  obtain ⟨profileRows, hlowE⟩ := lw.lowered
  obtain ⟨_, _, stDatas, stFuns, stFinal, fnGroups, entries, _, hfg, hen, hdem, _, _, _, hfuncs⟩ :=
    typedLowerProgram_inv hlowE
  have hmemFL := funList_mem_of_fun? hfun hsz
  obtain ⟨hleFuns, _, hallFuns⟩ := mem_mapM_stateT
    (fun (p : FunId × Fun) _ _ _ _ hf => (tFunE_spec hf).1) hfg
  obtain ⟨hleEnt, _, _⟩ := mem_mapM_stateT
    (fun (p : Nat × FunId) _ _ _ _ he => (tEntryE_spec he).1) hen
  obtain ⟨fns, st1, st2, hfnsMem, hfunE, _, hle2Funs⟩ := hallFuns (f, fd) hmemFL
  obtain ⟨_, stIn, stOut, body, hnl, hlf, _, hcode, hdOut2, hfnsEq, hclean⟩ := tFunE_spec hfunE
  obtain ⟨hbodyClean, hliftClean⟩ := hclean hcore rfl hfun hsz
  have hdemLp : DemandLe stOut.demand lp.demand := by
    rw [hdem]
    exact (hdOut2.trans hle2Funs.demand).trans hleEnt.demand
  set feat := scanFeatures P
  set ptrEqPlan := discoverPtrEqPlan P cert feat sched profileRows
  set cx : TCx := { P, cert, feat, sched }
  set fsh := cx.funShapes f
  set paramReps := (fd.params.map Prod.fst).map fun p => cx.rep (fsh.var p)
  set retR := cx.rep fsh.ret
  set pns := (List.range fd.params.length).map (fun k => localName (st1.nextLocal + k))
  have hlenPns : pns.length = paramReps.length := by simp [pns, paramReps]
  have hparamsFst : ((pns.zip paramReps).map fun (nm, r) => (nm, cx.aiurTy r)).map Prod.fst = pns := by
    rw [List.map_map]
    change (pns.zip paramReps).map Prod.fst = pns
    exact List.map_fst_zip (Nat.le_of_eq hlenPns)
  have hInProg : ∀ g : Lower.Fn, g ∈ fns → Peephole.rewriteFn g ∈ lp.program.functions := by
    intro g hg
    rw [hfuncs]
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_map_of_mem
    rw [List.mem_flatten]
    exact ⟨fns, hfnsMem, hg⟩
  refine ⟨st1.nextLocal, stIn, stOut, body, hnl, hlf, hcode, hdemLp, hbodyClean, ?_, ?_⟩
  · rcases tFunBuildFns_mem_main_or_wrap cx f fd (ptrEqPlan.wraps.find? (·.fid == f))
        pns paramReps retR body stOut.lifted with hMain | ⟨w, p0, p1, hfind, hpnsLen, hpnsDrop, hWrap, hSlow⟩
    · left
      have hIn := hInProg _ (by rw [hfnsEq]; exact hMain)
      simpa only [Peephole.rewriteFn, hparamsFst] using lw.hasFn _ hIn
    · right
      have hwMem : w ∈ (discoverPtrEqPlan P cert feat sched).wraps :=
        discoverPtrEqPlan_wraps_mem_of_profileRows (List.mem_of_find?_eq_some hfind)
      have hwFid : w.fid = f := beq_iff_eq.mp (by simpa using List.find?_some hfind)
      have hInW := hInProg _ (by rw [hfnsEq]; exact hWrap)
      have hInS := hInProg _ (by rw [hfnsEq]; exact hSlow)
      exact ⟨w, p0, p1, hpnsLen, hpnsDrop, hwMem, hwFid,
        by simpa only [Peephole.rewriteFn, hparamsFst] using lw.hasFn _ hInW,
        by simpa only [Peephole.rewriteFn, hparamsFst] using lw.hasFn _ hInS⟩
  · intro g hg
    have hgMem : g ∈ fns := by
      rw [hfnsEq]
      exact tFunBuildFns_mem_lifted cx f fd (ptrEqPlan.wraps.find? (·.fid == f))
        pns paramReps retR body stOut.lifted hg
    exact ⟨hliftClean g hg, lw.hasFn (Peephole.rewriteFn g) (hInProg g hgMem)⟩

/-- Extract lowered entry wrapper `Prog::main<i>`, its `exportReps[i]?`, `needCheckU56` demand,
and `WorldHasFn` from `TypedLoweredWorld` for export `i`. -/
theorem TypedLoweredWorld.hasEntry {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {world : World F} (lw : TypedLoweredWorld P cert sched lp world)
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f) :
    let feat := scanFeatures P
    let cx : TCx := { P, cert, feat, sched }
    ∃ fd st1 st2 argEs,
      P.fun? f = some fd ∧
      f < P.size ∧
      lp.exportReps[i]? = some (cx.rep (cx.funShapes f).ret) ∧
      (fd.params.length > 0 → lp.demand.needCheckU56 = true) ∧
      ((List.range fd.params.length).zip
        ((fd.params.map Prod.fst).map fun p => cx.rep ((cx.funShapes f).var p))).mapM (m := TLowerM)
          (fun (j, pr) =>
            let pName := entryParamName j
            coerceE cx (.nat natLimit) pr (seqE (callE "check_u56" [vE pName]) (vE pName))) st1 =
        .ok (argEs, st2) ∧
      DemandLe st2.demand lp.demand ∧
      WorldHasFn world (qualified (entryName i))
        ((List.range fd.params.length).map entryParamName)
        (qualifyExprF F (callE (funName f) argEs)) := by
  obtain ⟨_, hlowE⟩ := lw.lowered
  obtain ⟨_, _, _, stFuns, stFinal, _, entries, _, _, hen, hdem, _, hexpReps, _, hfuncs⟩ :=
    typedLowerProgram_inv hlowE
  have hiLt : i < P.exports.length := (List.getElem?_eq_some_iff.mp hexp).1
  have hget : P.exports[i] = f := (List.getElem?_eq_some_iff.mp hexp).2
  have hzipGet : ((List.range P.exports.length).zip P.exports)[i]? = some (i, f) :=
    List.getElem?_eq_some_iff.mpr ⟨by simp [hiLt], by simp [hget]⟩
  obtain ⟨⟨ef, retR⟩, s0, s2, hentGet, hentE, _, hle2Final⟩ :=
    getElem?_mapM_stateT (fun (p : Nat × FunId) _ _ _ _ he => (tEntryE_spec he).1) hen i (i, f) hzipGet
  obtain ⟨hleEntry, fd, st1, argEs, hfun, hsz, rfl, hle01, hchk56, hmap, hefEq⟩ := tEntryE_spec hentE
  have hrepGet : lp.exportReps[i]? = some ((({ P, cert, feat := scanFeatures P, sched } : TCx).rep
      (({ P, cert, feat := scanFeatures P, sched } : TCx).funShapes f).ret)) := by
    rw [hexpReps, List.getElem?_map, hentGet]; rfl
  have hdem2 : DemandLe s2.demand lp.demand := by rw [hdem]; exact hle2Final.demand
  have hchk56Lp : fd.params.length > 0 → lp.demand.needCheckU56 = true := by
    intro hpos
    have h1 := hchk56 hpos
    have hmapLe : TStateLe st1 s2 := by
      have aux : ∀ (ls : List (Nat × Rep)) (sa sb : TState) (es : List Lower.Expr),
          (ls.mapM (m := TLowerM) fun (j, pr) =>
            coerceE { P, cert, feat := scanFeatures P, sched } (.nat natLimit) pr
              (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))) sa =
            .ok (es, sb) →
          TStateLe sa sb := by
        intro ls; induction ls with
        | nil =>
          intro sa sb es hm
          simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at hm
          obtain ⟨_, rfl⟩ := hm; exact TStateLe.refl _
        | cons hd tl ih =>
          intro sa sb es hm
          rw [List.mapM_cons] at hm
          obtain ⟨_, s', h1', hm⟩ := tBind_step_inv hm
          obtain ⟨_, s'', h2', hm⟩ := tBind_step_inv hm
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
          obtain ⟨_, rfl⟩ := hm
          exact (coerceE_spec h1').1.trans (ih s' s'' _ h2')
      exact aux _ st1 s2 argEs hmap
    exact hdem2.needCheckU56 (hmapLe.demand.needCheckU56 h1)
  have hmemEf : ef ∈ lp.program.functions := by
    rw [hfuncs]
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨(ef, _), List.mem_of_getElem? hentGet, rfl⟩
  have hwf := lw.hasFn ef hmemEf
  rw [hefEq] at hwf
  refine ⟨fd, st1, s2, argEs, hfun, hsz, hrepGet, hchk56Lp, hmap, hdem2, ?_⟩
  simpa [List.map_map, Function.comp_def] using hwf

end NatCoreAndInversions

/-! ## Section 6: Typed Environments & Expression Backward Simulation -/

section TypedEnvsAndExprSim

variable {F : Type} [Field F] [DecidableEq F]

/-! ### `EvalExprN` Inversion & Pattern-Matching Helpers -/

theorem evalExprN_tuple0_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.tuple []) h r h') :
    r = .tuple [] ∧ h' = h := by
  cases ev with
  | tuple hargs =>
    cases hargs
    exact ⟨rfl, rfl⟩

theorem evalExprN_project_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F} {i : Nat}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.project e i) h r h') :
    ∃ vs, EvalExprN world d types locals e h (.tuple vs) h' ∧ vs[i]? = some r := by
  cases ev with
  | project he hget =>
    rename_i v
    cases v with
    | tuple vs =>
      simp only [projectValue] at hget
      cases hg : vs[i]? with
      | none => simp [hg] at hget
      | some x =>
        rw [hg] at hget
        simp only [pure, Except.pure, Except.ok.injEq] at hget
        subst hget
        exact ⟨vs, he, hg⟩
    | field _ | construct _ _ _ | ptr _ _ => simp [projectValue] at hget

theorem evalExprN_call1_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call name (some []) [e1]) h r h') :
    ∃ d' v1 hm, d' < d ∧
      EvalExprN world d [] locals e1 h v1 hm ∧
      EvalFnN world d' name [v1] hm r h' := by
  obtain ⟨d', vs, hm, hd', hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with
  | cons ev1 htl =>
    cases htl
    exact ⟨d', _, hm, hd', ev1, hcal⟩

theorem evalExprN_call2_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call name (some []) [e1, e2]) h r h') :
    ∃ d' v1 v2 h1 h2, d' < d ∧
      EvalExprN world d [] locals e1 h v1 h1 ∧
      EvalExprN world d [] locals e2 h1 v2 h2 ∧
      EvalFnN world d' name [v1, v2] h2 r h' := by
  obtain ⟨d', vs, hm, hd', hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with
  | cons ev1 htl1 =>
    cases htl1 with
    | cons ev2 htl2 =>
      cases htl2
      exact ⟨d', _, _, _, _, hd', ev1, ev2, hcal⟩

theorem evalExprN_match_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {scrut : Aiur.Generic.Expr F}
    {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.matchValue scrut arms) h r h') :
    ∃ v hm bs body,
      EvalExprN world d [] locals scrut h v hm ∧
      SourceSemantics.selectArm world [] hm v arms = .ok (some (bs, body)) ∧
      EvalExprN world d [] (bs ++ locals) body hm r h' := by
  cases ev with
  | matchValue evS hsel evB => exact ⟨_, _, _, _, evS, hsel, evB⟩

theorem evalExprN_match_lit_wild_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {scrut e1 e2 : Lower.Expr} {k : Nat} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals
      (qualifyExprF F (matchE scrut [(.literal k, e1), (.wildcard, e2)])) h r h') :
    ∃ v hm,
      EvalExprN world d [] locals (qualifyExprF F scrut) h v hm ∧
      ((v = .field (k : F) ∧ EvalExprN world d [] locals (qualifyExprF F e1) hm r h') ∨
       (v ≠ .field (k : F) ∧ EvalExprN world d [] locals (qualifyExprF F e2) hm r h')) := by
  simp only [matchE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at ev
  obtain ⟨v, hm, bs, body, evS, hsel, evB⟩ := evalExprN_match_inv ev
  cases v with
  | field x =>
    by_cases hx : x = (k : F)
    · subst hx
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact ⟨.field (k : F), hm, evS, Or.inl ⟨rfl, evB⟩⟩
    · have hkx : (k : F) ≠ x := Ne.symm hx
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hkx] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact ⟨.field x, hm, evS, Or.inr ⟨fun h => hx (Value.field.inj h), evB⟩⟩
  | tuple _ | construct _ _ _ | ptr _ _ =>
    simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings] at hsel
    obtain ⟨rfl, rfl⟩ := hsel
    exact ⟨_, hm, evS, Or.inr ⟨(fun h => by cases h), evB⟩⟩

omit [Field F] in
private theorem selectArm_append_inv_t {world : World F} {h : Heap F} {v : SourceValue F}
    {l1 l2 : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {b : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hsel : SourceSemantics.selectArm world [] h v (l1 ++ l2) = .ok (some (b, body))) :
    SourceSemantics.selectArm world [] h v l1 = .ok (some (b, body)) ∨
    (SourceSemantics.selectArm world [] h v l1 = .ok none ∧
     SourceSemantics.selectArm world [] h v l2 = .ok (some (b, body))) := by
  induction l1 with
  | nil => exact Or.inr ⟨rfl, hsel⟩
  | cons arm rest ih =>
    rcases arm with ⟨pat, armBody⟩
    simp only [List.cons_append, SourceSemantics.selectArm, bind, Except.bind] at hsel ⊢
    cases hm : world.matchPattern [] h pat v with
    | error e => simp [hm] at hsel
    | ok res =>
      cases res with
      | some bs =>
        simp only [hm, pure, Except.pure] at hsel ⊢
        exact Or.inl hsel
      | none =>
        simp only [hm] at hsel ⊢
        exact ih hsel

omit [Field F] in
theorem matchListWith_attach_eq_t {world : World F} {h : Heap F} :
    ∀ (ps : List (Aiur.Generic.Pattern F)) (vs : List (SourceValue F)),
      matchListWith (fun p => matchPatternWith world.constant world.constDepth [] h p.1) ps.attach vs =
      matchListWith (World.matchPattern world [] h) ps vs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, v :: vs => by
    simp only [List.attach_cons, matchListWith]
    cases hm : matchPatternWith world.constant world.constDepth [] h p v with
    | error _ => simp [World.matchPattern, hm, bind, Except.bind]
    | ok r =>
      cases r with
      | none => simp [World.matchPattern, hm, bind, Except.bind]
      | some b =>
        simp only [World.matchPattern, hm, bind, Except.bind]
        have hmap : ∀ {α β : Type} (f : α → β) (l : List α)
            (g : β → SourceValue F → Except EvalError (Option (Environment F Nat)))
            (ws : List (SourceValue F)),
            matchListWith g (l.map f) ws = matchListWith (fun a => g (f a)) l ws := by
          intro α β f l g
          induction l with
          | nil => intro ws; cases ws <;> rfl
          | cons a tl ih =>
            intro ws; cases ws with
            | nil => rfl
            | cons w wt =>
              simp only [List.map_cons, matchListWith]
              cases g (f a) w with
              | error _ => rfl
              | ok r' => cases r' with
                | none => rfl
                | some _ => simp only [bind, Except.bind, ih]
        rw [hmap]
        have ih := matchListWith_attach_eq_t (world := world) (h := h) ps vs
        simp only [World.matchPattern, ih]

omit [Field F] in
private theorem matchListWith_replicate_wildcard_t {world : World F} {h : Heap F} :
    ∀ (n : Nat) (ps : List (SourceValue F)),
      ps.length = n →
      matchListWith (World.matchPattern world [] h) (List.replicate n .wildcard) ps = .ok (some [])
  | 0, [], _ => rfl
  | 0, _ :: _, hlen => by simp at hlen
  | _ + 1, [], hlen => by simp at hlen
  | n + 1, _ :: ps, hlen => by
    have hlen' : ps.length = n := by simpa using hlen
    simp only [List.replicate_succ, matchListWith, bind, Except.bind, pure, Except.pure]
    have hw : world.matchPattern [] h .wildcard ‹_› = .ok (some []) := by
      simp [World.matchPattern, matchPatternWith, pure, Except.pure]
    rw [hw, matchListWith_replicate_wildcard_t n ps hlen']
    rfl

omit [Field F] in
theorem matchListWith_binds {world : World F} {h : Heap F} :
    ∀ (fvars : List String) (ws : List (SourceValue F)),
      ws.length = fvars.length →
      matchListWith (World.matchPattern world [] h)
        (fvars.map (Aiur.Generic.Pattern.bind : String → Aiur.Generic.Pattern F)) ws =
      .ok (some (fvars.zip ws))
  | [], [], _ => rfl
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen
  | fv :: fvt, w :: wt, hlen => by
    have hlen' : wt.length = fvt.length := by simpa using hlen
    simp only [List.map_cons, List.zip_cons_cons, matchListWith, bind, Except.bind,
      pure, Except.pure]
    have hb : world.matchPattern [] h (.bind fv) w = .ok (some [(fv, w)]) := by
      simp [World.matchPattern, matchPatternWith, pure, Except.pure]
    rw [hb, matchListWith_binds fvt wt hlen']
    rfl

omit [Field F] in
private theorem matchListWith_projPats_gen {world : World F} {h : Heap F} (q : String) :
    ∀ (len start i : Nat) (ps : List (SourceValue F)),
      ps.length = len →
      matchListWith (World.matchPattern world [] h)
        ((List.range len).map fun j =>
          if start + j = i then (Aiur.Generic.Pattern.bind q : Aiur.Generic.Pattern F)
          else .wildcard) ps =
      .ok (some (if start ≤ i ∧ i < start + len then
        match ps[i - start]? with
        | some p => [(q, p)]
        | none => []
      else []))
  | 0, start, i, [], _ => by simp [matchListWith, pure, Except.pure]
  | 0, _, _, _ :: _, hlen => by simp at hlen
  | _ + 1, _, _, [], hlen => by simp at hlen
  | len + 1, start, i, p :: pt, hlen => by
    have hlen' : pt.length = len := by simpa using hlen
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have htailEq :
        (List.range len).map ((fun j => if start + j = i then
          (Aiur.Generic.Pattern.bind q : Aiur.Generic.Pattern F) else .wildcard) ∘ (· + 1)) =
        (List.range len).map (fun j => if (start + 1) + j = i then
          (Aiur.Generic.Pattern.bind q : Aiur.Generic.Pattern F) else .wildcard) := by
      apply List.map_congr_left
      intro j _
      have hadd : start + (j + 1) = (start + 1) + j := by omega
      simp [Function.comp, hadd]
    rw [htailEq]
    have ih := matchListWith_projPats_gen (world := world) (h := h) q len (start + 1) i pt hlen'
    by_cases hsi : start = i
    · subst hsi
      have hnot : ¬ (start + 1 ≤ start ∧ start < start + 1 + len) := by omega
      have hcond : start ≤ start ∧ start < start + (len + 1) := by omega
      have hbind : world.matchPattern [] h (.bind q) p = .ok (some [(q, p)]) := by
        simp [World.matchPattern, matchPatternWith, pure, Except.pure]
      simp only [Nat.add_zero, ↓reduceIte, matchListWith, hbind, ih, hnot, hcond, Nat.sub_self,
        List.getElem?_cons_zero, List.append_nil, bind, Except.bind, pure, Except.pure, and_self]
    · have hne0 : start + 0 ≠ i := by omega
      have hiff : (start ≤ i ∧ i < start + (len + 1)) ↔ (start + 1 ≤ i ∧ i < start + 1 + len) := by
        omega
      have hwild : world.matchPattern [] h .wildcard p = .ok (some []) := by
        simp [World.matchPattern, matchPatternWith, pure, Except.pure]
      simp only [hne0, ↓reduceIte, matchListWith, hwild, ih, List.nil_append,
        bind, Except.bind, pure, Except.pure]
      by_cases hc : start + 1 ≤ i ∧ i < start + 1 + len
      · have hc' : start ≤ i ∧ i < start + (len + 1) := hiff.mpr hc
        have hsub : i - start = (i - (start + 1)) + 1 := by omega
        simp [hc, hc', hsub]
      · have hc' : ¬ (start ≤ i ∧ i < start + (len + 1)) := fun h => hc (hiff.mp h)
        simp only [hc, hc', ↓reduceIte]

/-- Backward soundness of `TypedLower.constSubMatch`: matching `tmp` (holding `n < natLimit`)
against `0 => 0, ..., (k-1) => 0, _ => tmp - k` yields `n - k` for any `k < natLimit`. -/
theorem evalExprN_constSubMatch (fc : FieldCompatible64 F) {world : World F} {d : Nat}
    {locals : Environment F Nat} {tmp : String} {n k : Nat}
    {h h' : Heap F} {r : SourceValue F}
    (hn : n < natLimit) (hk : k < natLimit)
    (hloc : locals.find? (·.1 == tmp) = some (tmp, .field (n : F)))
    (ev : EvalExprN world d [] locals
      (qualifyExprF F
        (matchE (vE tmp)
          (((List.range k).map fun i => (Aiur.Generic.Pattern.literal i, litE 0)) ++
           [(.wildcard, subE (vE tmp) (litE k))]))) h r h') :
    r = .field ((n - k : Nat) : F) ∧ h' = h := by
  simp only [matchE, vE, subE, litE, qualifyExprF, qualifyExpr, qualifyPat,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map_append, List.map_map,
    List.map_cons, List.map_nil] at ev
  obtain ⟨v, hm, bs, body, evS, hsel, evB⟩ := evalExprN_match_inv ev
  obtain ⟨hl, hmEq⟩ := evalExprN_var_inv evS
  cases hmEq
  rw [hloc, Option.some.injEq, Prod.mk.injEq] at hl
  obtain ⟨_, hvEq⟩ := hl
  cases hvEq
  have hzeroArms : ∀ (ls : List Nat) (bs : Environment F Nat) (body : Aiur.Generic.Expr F),
      (∀ i ∈ ls, i < k) →
      (SourceSemantics.selectArm world [] h (.field (n : F))
        (ls.map fun (i : Nat) => (Aiur.Generic.Pattern.literal (i : F), Aiur.Generic.Expr.literal (0 : F))) =
          .ok (some (bs, body)) →
        bs = [] ∧ body = .literal (0 : F) ∧ ∃ i ∈ ls, (n : F) = (i : F)) ∧
      (SourceSemantics.selectArm world [] h (.field (n : F))
        (ls.map fun (i : Nat) => (Aiur.Generic.Pattern.literal (i : F), Aiur.Generic.Expr.literal (0 : F))) =
          .ok none →
        ∀ i ∈ ls, (n : F) ≠ (i : F)) := by
    intro ls
    induction ls with
    | nil =>
      intro bs body _
      exact ⟨(fun h0 => by cases h0), (fun _ _ hm => by cases hm)⟩
    | cons a tl ih =>
      intro bs body hlt
      constructor
      · intro h0
        by_cases heq : (n : F) = (a : F)
        · simp [List.map_cons, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
            Aiur.Pattern.bindings, heq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          exact ⟨rfl, rfl, a, List.mem_cons_self, heq⟩
        · have hne' : (a : F) ≠ (n : F) := Ne.symm heq
          simp [List.map_cons, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
            Aiur.Pattern.bindings, hne'] at h0
          obtain ⟨hbs, hbd, i, hi, hieq⟩ :=
            (ih bs body (fun j hj => hlt j (List.mem_cons_of_mem _ hj))).1 h0
          exact ⟨hbs, hbd, i, List.mem_cons_of_mem _ hi, hieq⟩
      · intro h0 i hi
        by_cases heq : (n : F) = (a : F)
        · simp [List.map_cons, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
            Aiur.Pattern.bindings, heq] at h0
        · have hne' : (a : F) ≠ (n : F) := Ne.symm heq
          simp [List.map_cons, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
            Aiur.Pattern.bindings, hne'] at h0
          rcases List.mem_cons.mp hi with rfl | htl
          · exact heq
          · exact (ih [] (.literal 0) (fun j hj => hlt j (List.mem_cons_of_mem _ hj))).2 h0 i htl
  have hmapEq :
      List.map
        ((fun a => (Aiur.Generic.Pattern.map Nat.cast a.1, Aiur.Generic.Expr.map Nat.cast a.2)) ∘
          (fun a => (qualifyPat a.1, qualifyExpr a.2)) ∘
          fun i => (Aiur.Generic.Pattern.literal i, Aiur.Generic.Expr.literal (0 : Nat)))
        (List.range k) =
      (List.range k).map fun (i : Nat) => (Aiur.Generic.Pattern.literal (i : F), Aiur.Generic.Expr.literal (0 : F)) := by
    apply List.map_congr_left
    intro i _; simp [qualifyPat, qualifyExpr, Aiur.Generic.Pattern.map, Aiur.Generic.Expr.map]
  rw [hmapEq] at hsel
  rcases selectArm_append_inv_t hsel with hhit | ⟨hmiss, hwild⟩
  · obtain ⟨rfl, rfl, i, hiMem, hiEq⟩ :=
      (hzeroArms (List.range k) _ _ (fun j hj => List.mem_range.mp hj)).1 hhit
    have hiLt : i < k := List.mem_range.mp hiMem
    have hni : n = i := fc.natCast_inj56 hn (lt_trans hiLt hk) hiEq
    subst hni
    obtain ⟨rfl, hh'⟩ := evalExprN_literal_inv evB
    have hsub0 : n - k = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hiLt)
    exact ⟨by simp [hsub0], hh'⟩
  · have hneAll := (hzeroArms (List.range k) [] (.literal 0) (fun j hj => List.mem_range.mp hj)).2 hmiss
    have hkn : k ≤ n := by
      by_contra hlt
      have hnLt : n < k := Nat.lt_of_not_le hlt
      exact hneAll n (List.mem_range.mpr hnLt) rfl
    simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at hwild
    obtain ⟨rfl, rfl⟩ := hwild
    obtain ⟨vl, vr, hm1, evl, evr, hsub⟩ := evalExprN_binary_inv evB
    obtain ⟨hll, hm1Eq⟩ := evalExprN_var_inv evl
    cases hm1Eq
    simp only [List.nil_append, hloc, Option.some.injEq, Prod.mk.injEq] at hll
    obtain ⟨_, hvlEq⟩ := hll
    cases hvlEq
    obtain ⟨hvrEq, hh'Eq⟩ := evalExprN_literal_inv evr
    cases hvrEq; cases hh'Eq
    simp only [evalBinOp, Except.ok.injEq] at hsub
    rw [← hsub, Nat.cast_sub hkn]
    exact ⟨rfl, rfl⟩

private theorem smallLitNat?_eq_some {maxK : Nat} {a : Arg} {k : Nat}
    (h : smallLitNat? maxK a = some k) : a = .lit (.nat k) ∧ k ≤ maxK := by
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      simp only [smallLitNat?] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨rfl, ‹_›⟩
      · cases h
    | str _ => simp [smallLitNat?] at h
  | var _ | erased => simp [smallLitNat?] at h

/-- Backward soundness of `TypedLower.constCmpExpr`: evaluating `constCmpExpr xE bound hitE missE`
evaluates `xE` first, and whenever `xE` yields a field nat `n < natLimit`, evaluates `hitE`
when `n < bound` and `missE` when `bound ≤ n`. -/
theorem evalExprN_constCmpExpr (fc : FieldCompatible64 F) {world : World F} {d : Nat}
    {locals : Environment F Nat} {xE hitE missE : Lower.Expr} {bound : Nat}
    {h h' : Heap F} {r : SourceValue F}
    (hbound : bound < natLimit)
    (ev : EvalExprN world d [] locals (qualifyExprF F (constCmpExpr xE bound hitE missE)) h r h') :
    ∃ v hm, EvalExprN world d [] locals (qualifyExprF F xE) h v hm ∧
      (∀ n : Nat, n < natLimit → v = .field (n : F) →
        EvalExprN world d [] locals
          (qualifyExprF F (if decide (n < bound) then hitE else missE)) hm r h') := by
  unfold constCmpExpr at ev
  cases bound with
  | zero =>
    simp only [BEq.rfl, ↓reduceIte, seqE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev
    obtain ⟨v, hm, evX, evM⟩ := evalExprN_let_wildcard_inv ev
    refine ⟨v, hm, evX, fun _ _ _ => ?_⟩
    simp only [Nat.not_lt_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact evM
  | succ b0 =>
    have hne0 : (b0 + 1 == 0) = false := rfl
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, matchE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map_append, List.map_map,
      List.map_cons, List.map_nil] at ev
    obtain ⟨v, hm, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv ev
    refine ⟨v, hm, evX, fun n hn hvEq => ?_⟩
    subst hvEq
    set hitF : Aiur.Generic.Expr F := qualifyExprF F hitE
    have hlitArms : ∀ (ls : List Nat) (bs : Environment F Nat) (body : Aiur.Generic.Expr F),
        (∀ i ∈ ls, i < b0 + 1) →
        (SourceSemantics.selectArm world [] hm (.field (n : F))
          (ls.map fun (i : Nat) => (Aiur.Generic.Pattern.literal (i : F), hitF)) =
            .ok (some (bs, body)) →
          bs = [] ∧ body = hitF ∧ ∃ i ∈ ls, (n : F) = (i : F)) ∧
        (SourceSemantics.selectArm world [] hm (.field (n : F))
          (ls.map fun (i : Nat) => (Aiur.Generic.Pattern.literal (i : F), hitF)) =
            .ok none →
          ∀ i ∈ ls, (n : F) ≠ (i : F)) := by
      intro ls
      induction ls with
      | nil =>
        intro bs body _
        exact ⟨(fun h0 => by cases h0), (fun _ _ hmem => by cases hmem)⟩
      | cons a tl ih =>
        intro bs body hlt
        constructor
        · intro h0
          by_cases heq : (n : F) = (a : F)
          · simp [List.map_cons, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
              Aiur.Pattern.bindings, heq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            exact ⟨rfl, rfl, a, List.mem_cons_self, heq⟩
          · have hne' : (a : F) ≠ (n : F) := Ne.symm heq
            simp [List.map_cons, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
              Aiur.Pattern.bindings, hne'] at h0
            obtain ⟨hbs, hbd, i, hi, hieq⟩ :=
              (ih bs body (fun j hj => hlt j (List.mem_cons_of_mem _ hj))).1 h0
            exact ⟨hbs, hbd, i, List.mem_cons_of_mem _ hi, hieq⟩
        · intro h0 i hi
          by_cases heq : (n : F) = (a : F)
          · simp [List.map_cons, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
              Aiur.Pattern.bindings, heq] at h0
          · have hne' : (a : F) ≠ (n : F) := Ne.symm heq
            simp [List.map_cons, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
              Aiur.Pattern.bindings, hne'] at h0
            rcases List.mem_cons.mp hi with rfl | htl
            · exact heq
            · exact (ih [] hitF (fun j hj => hlt j (List.mem_cons_of_mem _ hj))).2 h0 i htl
    have hmapEq :
        List.map
          ((fun a => (Aiur.Generic.Pattern.map Nat.cast a.1, Aiur.Generic.Expr.map Nat.cast a.2)) ∘
            (fun a => (qualifyPat a.1, qualifyExpr a.2)) ∘
            fun i => (Aiur.Generic.Pattern.literal i, hitE))
          (List.range (b0 + 1)) =
        (List.range (b0 + 1)).map fun (i : Nat) => (Aiur.Generic.Pattern.literal (i : F), hitF) := by
      apply List.map_congr_left
      intro i _
      simp [hitF, qualifyExprF, qualifyPat, Aiur.Generic.Pattern.map]
    rw [hmapEq] at hsel
    rcases selectArm_append_inv_t hsel with hhit | ⟨hmiss, hwild⟩
    · obtain ⟨rfl, rfl, i, hiMem, hiEq⟩ :=
        (hlitArms (List.range (b0 + 1)) _ _ (fun j hj => List.mem_range.mp hj)).1 hhit
      have hiLt : i < b0 + 1 := List.mem_range.mp hiMem
      have hni : n = i := fc.natCast_inj56 hn (lt_trans hiLt hbound) hiEq
      subst hni
      simp only [List.nil_append] at evB
      simp only [hiLt, decide_true, ↓reduceIte]
      exact evB
    · have hneAll :=
        (hlitArms (List.range (b0 + 1)) [] hitF (fun j hj => List.mem_range.mp hj)).2 hmiss
      have hnotLt : ¬ n < b0 + 1 := fun hnLt => hneAll n (List.mem_range.mpr hnLt) rfl
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at hwild
      obtain ⟨rfl, rfl⟩ := hwild
      simp only [List.nil_append] at evB
      simp only [hnotLt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact evB

private theorem selectArm_ctorArms_miss_t {P : Program} {world : World F} {h : Heap F}
    {cname : String} {ps : List (SourceValue F)}
    (hmiss : ∀ idx k, ctorNameOf idx k ≠ cname) :
    ∀ (xs : List (CtorKey × Lower.Expr)),
      SourceSemantics.selectArm world [] h (.construct objQName cname ps)
        ((Lower.ctorArms ⟨P⟩ xs).map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none
  | [] => rfl
  | (k, body) :: rest => by
    unfold Lower.ctorArms
    cases hc : (Lower.Cx.mk P).ctorEntry? k with
    | none => exact selectArm_ctorArms_miss_t hmiss rest
    | some p =>
      rcases p with ⟨idx, entry⟩
      have hne : cname ≠ ctorNameOf idx entry.key := Ne.symm (hmiss idx entry.key)
      have hbne : (cname != ctorNameOf idx entry.key) = true := bne_iff_ne.mpr hne
      simp only [List.map_cons, pC, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
        qualifyTy, objTy, qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol, hbne,
        Bool.or_true, Bool.true_or, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      exact selectArm_ctorArms_miss_t hmiss rest

private theorem selectArm_ctorArms_ctor_t {P : Program} {world : World F} {h : Heap F}
    (hnd : (objCtorNames P).Nodup) (hkeys : (P.ctors.map (·.key)).Nodup)
    {idx : Nat} {entry : Lam.CtorInfo} {ps : List (SourceValue F)}
    (atIdx : P.ctors[idx]? = some entry) (hlen : ps.length = entry.arity) :
    ∀ (xs : List (CtorKey × Lower.Expr)),
      SourceSemantics.selectArm world [] h (.construct objQName (ctorNameOf idx entry.key) ps)
        ((Lower.ctorArms ⟨P⟩ xs).map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
      .ok ((xs.find? (·.1 == entry.key)).map fun p => ([], qualifyExprF F p.2))
  | [] => rfl
  | (k, body) :: rest => by
    unfold Lower.ctorArms
    by_cases hk : k = entry.key
    · subst hk
      have hc : (Lower.Cx.mk P).ctorEntry? entry.key = some (idx, entry) :=
        ctorEntry?_complete hkeys atIdx
      simp only [hc, List.map_cons, List.find?_cons, beq_self_eq_true, Option.map_some]
      have hrepMap :
          List.map (Aiur.Generic.Pattern.map Nat.cast)
            (List.map qualifyPat (List.replicate entry.arity (Aiur.Generic.Pattern.wildcard : Lower.Pat))) =
          List.replicate entry.arity (Aiur.Generic.Pattern.wildcard : Aiur.Generic.Pattern F) := by
        simp [List.map_replicate, qualifyPat, Aiur.Generic.Pattern.map]
      simp only [pC, SourceSemantics.selectArm, qualifyPatF, qualifyPat, qualifyTy, objTy,
        qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith,
        constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil,
        ↓reduceIte, hrepMap, List.length_replicate, hlen, bne_self_eq_false, Bool.or_self,
        Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
      rw [matchListWith_attach_eq_t, matchListWith_replicate_wildcard_t entry.arity ps hlen]
    · have hbeq : (k == entry.key) = false := beq_false_of_ne hk
      simp only [List.find?_cons, hbeq]
      cases hc : (Lower.Cx.mk P).ctorEntry? k with
      | none => exact selectArm_ctorArms_ctor_t hnd hkeys atIdx hlen rest
      | some p =>
        rcases p with ⟨idx', entry'⟩
        obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hc
        have hneName : ctorNameOf idx entry.key ≠ ctorNameOf idx' entry'.key := by
          intro heq
          obtain ⟨_, hentryEq⟩ := ctorNameOf_inj_of_nodup hnd atIdx hget' heq
          exact hk (hkey'.symm.trans (congrArg Lam.CtorInfo.key hentryEq.symm))
        have hbne : (ctorNameOf idx entry.key != ctorNameOf idx' entry'.key) = true :=
          bne_iff_ne.mpr hneName
        simp only [List.map_cons, pC, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
          qualifyTy, objTy, qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol, hbne,
          Bool.or_true, Bool.true_or, ↓reduceIte, bind, Except.bind, pure, Except.pure]
        exact selectArm_ctorArms_ctor_t hnd hkeys atIdx hlen rest

/-! ### `Shape` / `RhsOk` / `boolEnum?` / `ctorInfo?` Helpers -/

private theorem shape_le_data_inv {σ : Shape} {d : Nat} (hle : σ.le (.data d) = true) :
    σ = .data d := by
  cases σ <;> simp [Shape.le] at hle
  subst hle; rfl

private theorem shape_le_enum_inv {σ : Shape} {ind : Src.CId} (hle : σ.le (.enum ind) = true) :
    σ = .enum ind := by
  cases σ <;> simp [Shape.le] at hle
  subst hle; rfl

theorem repOf_eq_data_inv {P : Program} {cert : ShapeCert} {feat : Features}
    {σ : Shape} {d : Nat} (h : repOf P cert feat σ = .data d) :
    σ = .data d ∧ validData P cert d = true := by
  cases σ with
  | data d' =>
    simp only [repOf] at h
    split at h
    · cases h; exact ⟨rfl, ‹_›⟩
    · cases h
  | natLt _ =>
    simp only [repOf] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h
  | «enum» _ => simp only [repOf] at h; split at h <;> cases h
  | word w => cases w <;> cases h
  | any | irr | nat | «fn» _ _ | inter _ _ | arr _ _ => cases h

private theorem repOf_eq_enum_inv {P : Program} {cert : ShapeCert} {feat : Features}
    {σ : Shape} {ind : Src.CId} (h : repOf P cert feat σ = .enum ind) :
    σ = .enum ind ∧ validEnum P cert ind = true := by
  cases σ with
  | «enum» ind' =>
    simp only [repOf] at h
    split at h
    · cases h; exact ⟨rfl, ‹_›⟩
    · cases h
  | natLt _ =>
    simp only [repOf] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h
  | data _ => simp only [repOf] at h; split at h <;> cases h
  | word w => cases w <;> cases h
  | any | irr | nat | «fn» _ _ | inter _ _ | arr _ _ => cases h

private theorem rhsOk_ctor_data_inv {P : Program} {cert : ShapeCert} {fsh : FunShapes}
    {c : CtorInfo} {as : List Arg} {d : Nat}
    (h : Fir.Shape.RhsOk P cert fsh (.ctor c as) (.data d)) :
    ∃ D fl, cert.data? d = some D ∧ (c.key, fl) ∈ D.ctors ∧ Fir.Shape.ArgsOk fsh as fl := by
  generalize hr : Rhs.ctor c as = r at h
  generalize hτ : Shape.data d = τ at h
  induction h with
  | ctorData hD hmem hargs =>
    cases hr; cases hτ; exact ⟨_, _, hD, hmem, hargs⟩
  | weaken _ hle ih =>
    subst hτ
    have hσ := shape_le_data_inv hle
    exact ih hr hσ.symm
  | _ => cases hr <;> cases hτ

private theorem rhsOk_ctor_enum_inv {P : Program} {cert : ShapeCert} {fsh : FunShapes}
    {c : CtorInfo} {as : List Arg} {ind : Src.CId}
    (h : Fir.Shape.RhsOk P cert fsh (.ctor c as) (.enum ind)) :
    ∃ ks, as = [] ∧ cert.enum? ind = some ks ∧ c.key ∈ ks := by
  generalize hr : Rhs.ctor c as = r at h
  generalize hτ : Shape.enum ind = τ at h
  induction h with
  | ctorEnum hE hmem =>
    cases hr; cases hτ; exact ⟨_, rfl, hE, hmem⟩
  | weaken _ hle ih =>
    subst hτ
    have hσ := shape_le_enum_inv hle
    exact ih hr hσ.symm
  | _ => cases hr <;> cases hτ

private theorem paramsOk_eq_map {fsh : FunShapes} :
    ∀ {ps : List Var} {σs : List Shape},
      Fir.Shape.ParamsOk fsh ps σs → σs = ps.map fsh.var
  | _, _, .nil => rfl
  | _, _, .cons tl => congrArg (List.cons _) (paramsOk_eq_map tl)

private theorem ctorInfo?_of_ctorEntry? {P : Program}
    (hkeys : (P.ctors.map (·.key)).Nodup) {k : CtorKey} {idx : Nat} {entry : Lam.CtorInfo}
    (hc : Lower.ctorEntry? P k = some (idx, entry)) :
    ∃ c, P.ctorInfo? k = some c ∧ c.key = k ∧ c.nobj = entry.arity := by
  obtain ⟨hget, hkey⟩ := ctorEntry?_sound hc
  unfold Program.ctorInfo? Fir.CtorInfo.ofKey
  cases hf : P.ctors.find? (·.key == k) with
  | none =>
    have hmem := List.mem_of_getElem? hget
    have := List.find?_eq_none.mp hf entry hmem
    simp [hkey] at this
  | some e' =>
    have hmem' := List.mem_of_find?_eq_some hf
    have hk' : e'.key = k := beq_iff_eq.mp (by simpa using List.find?_some hf)
    obtain ⟨j, hjLt, hjEq⟩ := List.mem_iff_getElem.mp hmem'
    have hget' : P.ctors[j]? = some e' := List.getElem?_eq_some_iff.mpr ⟨hjLt, hjEq⟩
    have hiLt : idx < P.ctors.length := (List.getElem?_eq_some_iff.mp hget).1
    have hEqIdx : idx = j := by
      have h1 : (P.ctors.map (·.key))[idx]'(by simp [hiLt]) = k := by
        simp [(List.getElem?_eq_some_iff.mp hget).2, hkey]
      have h2 : (P.ctors.map (·.key))[j]'(by simp [hjLt]) = k := by
        simp [hjEq, hk']
      have hfin : (⟨idx, by simp [hiLt]⟩ : Fin (P.ctors.map (·.key)).length) = ⟨j, by simp [hjLt]⟩ :=
        (List.nodup_iff_injective_getElem.mp hkeys) (h1.trans h2.symm)
      exact congrArg Fin.val hfin
    subst hEqIdx
    rw [hget] at hget'; cases hget'
    exact ⟨_, rfl, rfl, rfl⟩

private theorem boolEnum?_sound {cx : TCx} {ind : Src.CId} {ttNm ffNm : String}
    (h : cx.boolEnum? = some (ind, ttNm, ffNm)) :
    ∃ tt ff it et if_ ef,
      cx.P.known.boolTrue = some tt ∧ cx.P.known.boolFalse = some ff ∧
      cx.ctorEntry? tt = some (it, et) ∧ cx.ctorEntry? ff = some (if_, ef) ∧
      et.arity = 0 ∧ ef.arity = 0 ∧
      ttNm = ctorNameOf it et.key ∧ ffNm = ctorNameOf if_ ef.key := by
  unfold TCx.boolEnum? at h
  cases htt : cx.P.known.boolTrue with
  | none => simp [htt] at h
  | some tt =>
    cases hff : cx.P.known.boolFalse with
    | none => simp [htt, hff] at h
    | some ff =>
      cases hct : cx.ctorEntry? tt with
      | none => simp [htt, hff, hct] at h
      | some pit =>
        rcases pit with ⟨it, et⟩
        cases hcf : cx.ctorEntry? ff with
        | none => simp [htt, hff, hcf] at h
        | some pif =>
          rcases pif with ⟨if_, ef⟩
          simp only [htt, hff, hct, hcf, bind, Option.bind] at h
          by_cases har : (et.arity == 0 && ef.arity == 0) = true
          · simp only [har, ↓reduceIte] at h
            cases hfind : cx.cert.enums.find? (fun e => validEnum cx.P cx.cert e.1 && e.2.contains tt && e.2.contains ff) with
            | none => rw [hfind] at h; cases h
            | some pk =>
              rw [hfind] at h
              simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              simp only [Bool.and_eq_true, beq_iff_eq] at har
              exact ⟨tt, ff, it, et, if_, ef, rfl, rfl, hct, hcf, har.1, har.2, rfl, rfl⟩
          · simp [har] at h

private theorem boolNames_sound {P : Program} {ttNm ffNm : String}
    (h : (Lower.Cx.mk P).boolNames = some (ttNm, ffNm)) :
    ∃ tt ff it et if_ ef,
      P.known.boolTrue = some tt ∧ P.known.boolFalse = some ff ∧
      Lower.ctorEntry? P tt = some (it, et) ∧ Lower.ctorEntry? P ff = some (if_, ef) ∧
      et.arity = 0 ∧ ef.arity = 0 ∧
      ttNm = ctorNameOf it et.key ∧ ffNm = ctorNameOf if_ ef.key := by
  unfold Lower.Cx.boolNames at h
  cases htt : P.known.boolTrue with
  | none => simp [htt] at h
  | some tt =>
    cases hff : P.known.boolFalse with
    | none => simp [htt, hff] at h
    | some ff =>
      cases hct : (Lower.Cx.mk P).ctorEntry? tt with
      | none => simp [htt, hff, hct] at h
      | some pit =>
        rcases pit with ⟨it, et⟩
        cases hcf : (Lower.Cx.mk P).ctorEntry? ff with
        | none => simp [htt, hff, hcf] at h
        | some pif =>
          rcases pif with ⟨if_, ef⟩
          simp only [htt, hff, hct, hcf, bind, Option.bind] at h
          by_cases har : (et.arity == 0 && ef.arity == 0) = true
          · simp only [har, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [Bool.and_eq_true, beq_iff_eq] at har
            exact ⟨tt, ff, it, et, if_, ef, rfl, rfl, hct, hcf, har.1, har.2, rfl, rfl⟩
          · simp [har] at h

end TypedEnvsAndExprSim

section TypedEnvsOnly

variable {F : Type} [Field F]

/-! ### Typed Environment, Offset, Non-Zero, and Join-Point Stack Invariants -/

/-- Parallel list of `TVR` judgments for parameter / argument lists. -/
inductive TVRs (P : Program) (cert : ShapeCert) (feat : Features) (h : Heap F) :
    List Rep → List Fir.Val → List (SourceValue F) → Prop where
  | nil : TVRs P cert feat h [] [] []
  | cons {r : Rep} {rs : List Rep} {v : Fir.Val} {vs : List Fir.Val}
      {w : SourceValue F} {ws : List (SourceValue F)} :
      TVR P cert feat h r v w → TVRs P cert feat h rs vs ws →
      TVRs P cert feat h (r :: rs) (v :: vs) (w :: ws)

theorem TVRs.extend {P : Program} {cert : ShapeCert} {feat : Features} {h h' : Heap F}
    (ext : Heap.Extends h h') :
    ∀ {rs : List Rep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      TVRs P cert feat h rs vs ws → TVRs P cert feat h' rs vs ws
  | _, _, _, .nil => .nil
  | _, _, _, .cons hd tl => .cons (hd.extend ext) (tl.extend ext)

theorem TVRs.length_eq {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F} :
    ∀ {rs : List Rep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      TVRs P cert feat h rs vs ws → rs.length = vs.length ∧ vs.length = ws.length
  | _, _, _, .nil => ⟨rfl, rfl⟩
  | _, _, _, .cons _ tl =>
    let ⟨h1, h2⟩ := tl.length_eq
    ⟨congrArg Nat.succ h1, congrArg Nat.succ h2⟩

theorem TVRs.drop {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F} :
    ∀ (n : Nat) {rs : List Rep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      TVRs P cert feat h rs vs ws → TVRs P cert feat h (rs.drop n) (vs.drop n) (ws.drop n)
  | 0, _, _, _, htv => htv
  | _ + 1, _, _, _, .nil => .nil
  | n + 1, _, _, _, .cons _ tl => tl.drop n

/-- Typed lexical environment relation: every variable in `vm` carries its exact
`repOf (fsh.var x)`, and whenever its Aiur local name is bound in `locals` (including
after capture filtering), `ρ` maps `x` to a `TVR`-related `Fir.Val`. -/
structure TEnvRel (P : Program) (cert : ShapeCert) (feat : Features) (h : Heap F)
    (fsh : FunShapes) (vm : TVarMap) (ρ : Env) (locals : Environment F Nat) : Prop where
  rep_eq : ∀ x nx r, vm.lookup x = some (nx, r) → r = repOf P cert feat (fsh.var x)
  rel : ∀ x nx r w, vm.lookup x = some (nx, r) →
    locals.find? (·.1 == nx) = some (nx, w) →
    ∃ v, ρ.get? x = some v ∧ TVR P cert feat h r v w

theorem TEnvRel.extend {P : Program} {cert : ShapeCert} {feat : Features} {h h' : Heap F}
    (ext : Heap.Extends h h') {fsh : FunShapes} {vm : TVarMap} {ρ : Env}
    {locals : Environment F Nat} (hr : TEnvRel P cert feat h fsh vm ρ locals) :
    TEnvRel P cert feat h' fsh vm ρ locals where
  rep_eq := hr.rep_eq
  rel x nx r w hlook hloc := by
    obtain ⟨v, hρ, htvr⟩ := hr.rel x nx r w hlook hloc
    exact ⟨v, hρ, htvr.extend ext⟩

private theorem tlookup_mem_names {vm : TVarMap} {x : Var} {nx : String} {r : Rep}
    (h : vm.lookup x = some (nx, r)) : nx ∈ vm.map (fun p => p.2.1) :=
  List.mem_map.mpr ⟨(x, (nx, r)), mem_of_lookup_eq_some h, rfl⟩

theorem TEnvRel.cons_fresh {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {x : Var} {nx : String} {rx : Rep} {v : Fir.Val} {w : SourceValue F}
    (hr : TEnvRel P cert feat h fsh vm ρ locals)
    (hfresh : nx ∉ vm.map (fun p => p.2.1))
    (hrep : rx = repOf P cert feat (fsh.var x))
    (htvr : TVR P cert feat h rx v w) :
    TEnvRel P cert feat h fsh ((x, nx, rx) :: vm) (ρ.insert x v) ((nx, w) :: locals) where
  rep_eq y ny r hlook := by
    by_cases hyx : y = x
    · subst hyx
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlook
      obtain ⟨_, rfl⟩ := hlook
      exact hrep
    · have hb : (y == x) = false := beq_false_of_ne hyx
      simp only [List.lookup, hb] at hlook
      exact hr.rep_eq y ny r hlook
  rel y ny r wy hlook hloc := by
    by_cases hyx : y = x
    · subst hyx
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlook
      obtain ⟨rfl, rfl⟩ := hlook
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hloc
      obtain ⟨_, rfl⟩ := hloc
      exact ⟨v, Src.NatMap.get?_insert_self ρ y v, htvr⟩
    · have hb : (y == x) = false := beq_false_of_ne hyx
      simp only [List.lookup, hb] at hlook
      have hne : nx ≠ ny := fun heq => hfresh (heq ▸ tlookup_mem_names hlook)
      have hneB : (nx == ny) = false := beq_false_of_ne hne
      simp only [List.find?_cons, hneB] at hloc
      obtain ⟨vy, hρ, htvry⟩ := hr.rel y ny r wy hlook hloc
      exact ⟨vy, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hyx)]; exact hρ, htvry⟩

theorem TEnvRel.cons_unused {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {nm : String} {w : SourceValue F}
    (hr : TEnvRel P cert feat h fsh vm ρ locals)
    (hfresh : nm ∉ vm.map (fun p => p.2.1)) :
    TEnvRel P cert feat h fsh vm ρ ((nm, w) :: locals) where
  rep_eq := hr.rep_eq
  rel y ny r wy hlook hloc := by
    have hne : nm ≠ ny := fun heq => hfresh (heq ▸ tlookup_mem_names hlook)
    have hneB : (nm == ny) = false := beq_false_of_ne hne
    simp only [List.find?_cons, hneB] at hloc
    exact hr.rel y ny r wy hlook hloc

theorem TEnvRel.of_capZip {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {localsDef : Environment F Nat}
    {capNames : List String} {capVals : List (SourceValue F)}
    (hr : TEnvRel P cert feat h fsh vm ρ localsDef)
    (hnd : capNames.Nodup) (hcap : EvalCapArgs localsDef capNames capVals) :
    TEnvRel P cert feat h fsh vm ρ (capNames.zip capVals) where
  rep_eq := hr.rep_eq
  rel y ny r wy hlook hloc := by
    have hmem : (ny, wy) ∈ capNames.zip capVals := List.mem_of_find?_eq_some hloc
    have hnyMem : ny ∈ capNames := (List.of_mem_zip hmem).1
    have heq := find?_eq_of_evalCapArgs hnd hcap hnyMem
    rw [heq] at hloc
    exact hr.rel y ny r wy hlook hloc

theorem TEnvRel.bindTVm_append {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {fsh : FunShapes} :
    ∀ {ps : List Var} {pns : List String} {vs : List Fir.Val} {ws : List (SourceValue F)}
      {vm : TVarMap} {ρ : Env} {base : Environment F Nat},
      ps.length = pns.length →
      pns.Nodup →
      (∀ p ∈ pns, p ∉ base.map Prod.fst) →
      (∀ p ∈ pns, p ∉ vm.map (fun q => q.2.1)) →
      TEnvRel P cert feat h fsh vm ρ base →
      TVRs P cert feat h (ps.map fun p => repOf P cert feat (fsh.var p)) vs ws →
      TEnvRel P cert feat h fsh
        (bindTVm vm ps (pns.zip (ps.map fun p => repOf P cert feat (fsh.var p))))
        (Fir.bindAll ρ ps vs) (base ++ pns.zip ws) := by
  intro ps
  induction ps with
  | nil =>
    intro pns vs ws vm ρ base hlen _ _ _ henv htvrs
    cases pns <;> cases htvrs <;> simp_all [bindTVm, Fir.bindAll]
  | cons x xs ih =>
    intro pns vs ws vm ρ base hlen hnd hdisjB hdisjV henv htvrs
    cases pns with
    | nil => simp at hlen
    | cons pn pnt =>
      cases htvrs with
      | @cons _ _ v vs' w ws' hvr htl =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.zip_cons_cons, bindTVm, Fir.bindAll]
        have hlen' : xs.length = pnt.length := by simpa using hlen
        have hpnDisjB : pn ∉ base.map Prod.fst := hdisjB pn List.mem_cons_self
        have hpnDisjV : pn ∉ vm.map (fun q => q.2.1) := hdisjV pn List.mem_cons_self
        have hnoneBase : base.find? (·.1 == pn) = none := by
          rw [List.find?_eq_none]
          intro p hp; simp only [beq_iff_eq]; intro heq
          exact hpnDisjB (List.mem_map.mpr ⟨p, hp, heq⟩)
        have henv1 : TEnvRel P cert feat h fsh
            ((x, pn, repOf P cert feat (fsh.var x)) :: vm) (ρ.insert x v) (base ++ [(pn, w)]) :=
          { rep_eq := fun y ny r hlook => by
              by_cases hyx : y = x
              · subst hyx
                simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlook
                obtain ⟨_, rfl⟩ := hlook; rfl
              · have hb : (y == x) = false := beq_false_of_ne hyx
                simp only [List.lookup, hb] at hlook
                exact henv.rep_eq y ny r hlook
            rel := fun y ny r wy hlook hloc => by
              by_cases hyx : y = x
              · subst hyx
                simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlook
                obtain ⟨rfl, rfl⟩ := hlook
                rw [List.find?_append, hnoneBase] at hloc
                simp only [Option.none_or, List.find?_cons, beq_self_eq_true, Option.some.injEq,
                  Prod.mk.injEq] at hloc
                obtain ⟨_, rfl⟩ := hloc
                exact ⟨v, Src.NatMap.get?_insert_self ρ y v, hvr⟩
              · have hb : (y == x) = false := beq_false_of_ne hyx
                simp only [List.lookup, hb] at hlook
                have hne : pn ≠ ny := fun heq => hpnDisjV (heq ▸ tlookup_mem_names hlook)
                have hneB : (pn == ny) = false := beq_false_of_ne hne
                rw [List.find?_append] at hloc
                cases hfb : base.find? (·.1 == ny) with
                | none =>
                  rw [hfb] at hloc
                  simp [hneB] at hloc
                | some p =>
                  rw [hfb] at hloc
                  simp only [Option.some_or, Option.some.injEq] at hloc
                  subst hloc
                  obtain ⟨vy, hρ, htvry⟩ := henv.rel y ny r wy hlook hfb
                  exact ⟨vy, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hyx)]; exact hρ, htvry⟩ }
        have hdisjB' : ∀ p ∈ pnt, p ∉ (base ++ [(pn, w)]).map Prod.fst := by
          intro p hp hmem
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at hmem
          rcases hmem with hb | rfl
          · exact hdisjB p (List.mem_cons_of_mem _ hp) hb
          · exact hnd.1 hp
        have hdisjV' : ∀ p ∈ pnt, p ∉ (((x, pn, repOf P cert feat (fsh.var x)) :: vm).map (fun q => q.2.1)) := by
          intro p hp hmem
          simp only [List.map_cons, List.mem_cons] at hmem
          rcases hmem with rfl | hv
          · exact hnd.1 hp
          · exact hdisjV p (List.mem_cons_of_mem _ hp) hv
        have hres := ih (base := base ++ [(pn, w)]) hlen' hnd.2 hdisjB' hdisjV' henv1 htl
        simpa [List.append_assoc] using hres

/-- Non-zero invariant for `nz : List Var`: every variable in `nz` holds a positive `Nat` literal. -/
def NzRel (ρ : Env) (nz : List Var) : Prop :=
  ∀ x ∈ nz, ∃ n, ρ.get? x = some (.lit (.nat n)) ∧ 0 < n

theorem NzRel.filter_ne {ρ : Env} {nz : List Var} (h : NzRel ρ nz) (x : Var) (v : Fir.Val) :
    NzRel (ρ.insert x v) (nz.filter (· != x)) := by
  intro y hy
  simp only [List.mem_filter, bne_iff_ne, ne_eq] at hy
  obtain ⟨n, hget, hpos⟩ := h y hy.1
  exact ⟨n, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hy.2)]; exact hget, hpos⟩

theorem NzRel.cons {ρ : Env} {nz : List Var} {x : Var} {n : Nat}
    (hget : ρ.get? x = some (.lit (.nat n))) (hpos : 0 < n) (h : NzRel ρ nz) :
    NzRel ρ (x :: nz) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | htl
  · exact ⟨n, hget, hpos⟩
  · exact h y htl

private theorem get?_bindAll_not_mem {ρ : Env} {y : Var} :
    ∀ {ps : List Var} {vs : List Fir.Val},
      y ∉ ps → (Fir.bindAll ρ ps vs).get? y = ρ.get? y
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: pt, v :: vt, hni => by
    simp only [List.mem_cons, not_or] at hni
    simp only [Fir.bindAll]
    rw [get?_bindAll_not_mem hni.2, FirFacts.get?_insert_ne ρ v (Ne.symm hni.1)]

theorem NzRel.filter_bindAll {ρ : Env} {nz : List Var} (h : NzRel ρ nz)
    (ps : List Var) (vs : List Fir.Val) :
    NzRel (Fir.bindAll ρ ps vs) (nz.filter fun v => !ps.contains v) := by
  intro y hy
  simp only [List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff] at hy
  have hni : y ∉ ps := fun hm => hy.2 (List.contains_iff_mem.mpr hm)
  obtain ⟨n, hget, hpos⟩ := h y hy.1
  exact ⟨n, by rw [get?_bindAll_not_mem hni]; exact hget, hpos⟩

/-- Countdown offset invariant for `offs : OffMap`: if `offs.lookup x = some (baseNm, d)`, then
`x` holds `n < natLimit` in `ρ` and whenever `baseNm` is bound in `locals`, it holds
`.field ((n + d : Nat) : F)` with `n + d < natLimit`. -/
def OffsRel (ρ : Env) (locals : Environment F Nat) (offs : OffMap) : Prop :=
  ∀ x baseNm d, offs.lookup x = some (baseNm, d) →
    ∃ n, ρ.get? x = some (.lit (.nat n)) ∧ n < natLimit ∧
      ∀ w, locals.find? (·.1 == baseNm) = some (baseNm, w) →
        n + d < natLimit ∧ w = .field ((n + d : Nat) : F)

theorem OffsRel.cons_unused {ρ : Env} {locals : Environment F Nat} {offs : OffMap}
    {nm : String} {w0 : SourceValue F}
    (h : OffsRel ρ locals offs) (hfresh : nm ∉ offs.map (fun p => p.2.1)) :
    OffsRel ρ ((nm, w0) :: locals) offs := by
  intro x baseNm d hl
  obtain ⟨n, hρ, hn, hbase⟩ := h x baseNm d hl
  have hmem : baseNm ∈ offs.map (fun p => p.2.1) :=
    List.mem_map.mpr ⟨(x, (baseNm, d)), mem_of_lookup_eq_some hl, rfl⟩
  have hne : nm ≠ baseNm := fun heq => hfresh (heq ▸ hmem)
  have hneB : (nm == baseNm) = false := beq_false_of_ne hne
  refine ⟨n, hρ, hn, fun w hloc => ?_⟩
  simp only [List.find?_cons, hneB] at hloc
  exact hbase w hloc

private theorem lookup_filter_ne_inv {α : Type} {offs : List (Var × α)} {x y : Var} {v : α}
    (h : (offs.filter (·.1 != x)).lookup y = some v) :
    y ≠ x ∧ offs.lookup y = some v := by
  induction offs with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨k, a⟩
    simp only [List.filter_cons] at h
    by_cases hkx : (k != x) = true
    · simp only [hkx, ↓reduceIte, List.lookup] at h ⊢
      by_cases hyk : (y == k) = true
      · simp only [hyk, Option.some.injEq] at h ⊢
        subst h
        have hyk' : y = k := beq_iff_eq.mp hyk
        have hkx' : k ≠ x := bne_iff_ne.mp hkx
        exact ⟨hyk' ▸ hkx', rfl⟩
      · have hykf : (y == k) = false := Bool.eq_false_iff.mpr hyk
        simp only [hykf] at h ⊢
        exact ih h
    · have hkxf : (k != x) = false := Bool.eq_false_iff.mpr hkx
      simp only [hkxf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hne, hl⟩ := ih h
      have hkx' : k = x := by simpa using hkxf
      have hykf : (y == k) = false := beq_false_of_ne (hkx' ▸ hne)
      exact ⟨hne, by simp [List.lookup, hykf, hl]⟩

theorem OffsRel.update {ρ : Env} {locals : Environment F Nat} {offs : OffMap}
    {x : Var} {nx : String} {v : Fir.Val} {w1 : SourceValue F} {xOff? : Option (String × Nat)}
    (h : OffsRel ρ locals offs)
    (hfreshOld : nx ∉ offs.map (fun p => p.2.1))
    (hnew : ∀ baseNm d, xOff? = some (baseNm, d) →
      nx ≠ baseNm ∧
      ∃ n, v = .lit (.nat n) ∧ n < natLimit ∧
        ∀ w, locals.find? (·.1 == baseNm) = some (baseNm, w) →
          n + d < natLimit ∧ w = .field ((n + d : Nat) : F)) :
    OffsRel (ρ.insert x v) ((nx, w1) :: locals)
      (match xOff? with
       | some off => (x, off) :: offs.filter (·.1 != x)
       | none => offs.filter (·.1 != x)) := by
  have hfilt : ∀ y baseNm d, (offs.filter (·.1 != x)).lookup y = some (baseNm, d) →
      ∃ n, (ρ.insert x v).get? y = some (.lit (.nat n)) ∧ n < natLimit ∧
        ∀ w, ((nx, w1) :: locals).find? (·.1 == baseNm) = some (baseNm, w) →
          n + d < natLimit ∧ w = .field ((n + d : Nat) : F) := by
    intro y baseNm d hl
    obtain ⟨hne, hlOld⟩ := lookup_filter_ne_inv hl
    obtain ⟨n, hρ, hn, hbase⟩ := h y baseNm d hlOld
    have hmem : baseNm ∈ offs.map (fun p => p.2.1) :=
      List.mem_map.mpr ⟨(y, (baseNm, d)), mem_of_lookup_eq_some hlOld, rfl⟩
    have hneNx : nx ≠ baseNm := fun heq => hfreshOld (heq ▸ hmem)
    have hneB : (nx == baseNm) = false := beq_false_of_ne hneNx
    refine ⟨n, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hne)]; exact hρ, hn, fun w hloc => ?_⟩
    simp only [List.find?_cons, hneB] at hloc
    exact hbase w hloc
  cases xOff? with
  | none => exact hfilt
  | some off =>
    rcases off with ⟨b0, d0⟩
    intro y baseNm d hl
    by_cases hyx : y = x
    · subst hyx
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      obtain ⟨hneNx, n, rfl, hn, hbase⟩ := hnew b0 d0 rfl
      have hneB : (nx == b0) = false := beq_false_of_ne hneNx
      refine ⟨n, Src.NatMap.get?_insert_self ρ y _, hn, fun w hloc => ?_⟩
      simp only [List.find?_cons, hneB] at hloc
      exact hbase w hloc
    · have hb : (y == x) = false := beq_false_of_ne hyx
      simp only [List.lookup, hb] at hl
      exact hfilt y baseNm d hl

theorem OffsRel.of_initOffs {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {fsh : FunShapes} :
    ∀ {ps : List Var} {pns : List String} {vs : List Fir.Val} {ws : List (SourceValue F)}
      {ρ : Env} {base : Environment F Nat},
      ps.Nodup →
      ps.length = pns.length →
      pns.Nodup →
      (∀ p ∈ pns, p ∉ base.map Prod.fst) →
      TVRs P cert feat h (ps.map fun p => repOf P cert feat (fsh.var p)) vs ws →
      OffsRel (Fir.bindAll ρ ps vs) (base ++ pns.zip ws)
        ((ps.zip (pns.zip (ps.map fun p => repOf P cert feat (fsh.var p)))).filterMap
          fun (p, nm, r) => match r with | .nat _ => some (p, (nm, 0)) | _ => none) := by
  intro ps
  induction ps with
  | nil =>
    intro pns vs ws ρ base _ _ _ _ _ x baseNm d hl
    cases hl
  | cons x xs ih =>
    intro pns vs ws ρ base hpsNd hlen hpnsNd hdisjB htvrs
    cases pns with
    | nil => simp at hlen
    | cons pn pnt =>
      cases htvrs with
      | @cons _ _ v vs' w ws' hvr htl =>
        rw [List.nodup_cons] at hpsNd hpnsNd
        have hlen' : xs.length = pnt.length := by simpa using hlen
        have hpnDisjB : pn ∉ base.map Prod.fst := hdisjB pn List.mem_cons_self
        have hnoneBase : base.find? (·.1 == pn) = none := by
          rw [List.find?_eq_none]
          intro p hp; simp only [beq_iff_eq]; intro heq
          exact hpnDisjB (List.mem_map.mpr ⟨p, hp, heq⟩)
        have hdisjB' : ∀ p ∈ pnt, p ∉ (base ++ [(pn, w)]).map Prod.fst := by
          intro p hp hmem
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at hmem
          rcases hmem with hb | rfl
          · exact hdisjB p (List.mem_cons_of_mem _ hp) hb
          · exact hpnsNd.1 hp
        have htail := ih (ρ := ρ.insert x v) (base := base ++ [(pn, w)])
          hpsNd.2 hlen' hpnsNd.2 hdisjB' htl
        have htail' : OffsRel (Fir.bindAll (ρ.insert x v) xs vs') (base ++ (pn, w) :: pnt.zip ws')
            ((xs.zip (pnt.zip (xs.map fun p => repOf P cert feat (fsh.var p)))).filterMap
              fun (p, nm, r) => match r with | .nat _ => some (p, (nm, 0)) | _ => none) := by
          simpa [List.append_assoc] using htail
        simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, Fir.bindAll]
        cases hr : repOf P cert feat (fsh.var x) with
        | nat b =>
          simp only []
          intro y baseNm d hl
          by_cases hyx : y = x
          · subst hyx
            simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
            obtain ⟨rfl, rfl⟩ := hl
            dsimp only at hvr
            rw [hr] at hvr
            obtain ⟨n, _, hn, rfl, rfl⟩ := TVR_nat_inv hvr
            refine ⟨n, ?_, hn, fun w' hloc => ?_⟩
            · rw [get?_bindAll_not_mem hpsNd.1, Src.NatMap.get?_insert_self]
            · rw [List.find?_append, hnoneBase] at hloc
              simp only [Option.none_or, List.find?_cons, beq_self_eq_true, Option.some.injEq,
                Prod.mk.injEq] at hloc
              obtain ⟨_, rfl⟩ := hloc
              exact ⟨by omega, by simp⟩
          · have hb : (y == x) = false := beq_false_of_ne hyx
            simp only [List.lookup, hb] at hl
            exact htail' y baseNm d hl
        | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
          exact htail'

theorem lookupLoaded_eq_some {loaded : LoadedMap} {x : Var} {d : Nat} {vx : String}
    (h : lookupLoaded loaded x d = some vx) :
    loaded.lookup x = some (vx, d) := by
  unfold lookupLoaded at h
  cases hl : loaded.lookup x with
  | none => simp [hl] at h
  | some p =>
    rcases p with ⟨vx', d'⟩
    simp only [hl] at h
    by_cases hd : (d' == d) = true
    · simp only [hd, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hdEq : d' = d := beq_iff_eq.mp hd
      subst hdEq
      rfl
    · simp [hd] at h

theorem preloadProj?_some {cx : TCx} {vm : TVarMap} {loaded : LoadedMap} {x : Var}
    {r : Rhs} {k : Code} {z : Var} {nzNm : String} {d : Nat}
    (h : preloadProj? cx vm loaded x r k = some (z, nzNm, d)) :
    vm.lookup z = some (nzNm, .data d) ∧ dataIsPtr cx.P cx.cert cx.feat d = true := by
  unfold preloadProj? at h
  cases r with
  | arg _ | ctor _ _ | prim _ _ | call _ _ => simp at h
  | proj z0 _ _ =>
    simp only at h
    split at h
    · cases hlook : vm.lookup z0 with
      | none => simp [hlook] at h
      | some nr =>
        rcases nr with ⟨nm, rep⟩
        cases rep with
        | data d0 =>
          simp only [hlook] at h
          split at h
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            simp only [Bool.and_eq_true] at hcond
            exact ⟨hlook, hcond.1⟩
          · cases h
        | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | obj => simp [hlook] at h
    · cases h

/-- Loaded-node cache invariant for `loaded : LoadedMap`: if `loaded.lookup x = some (vx, d)`,
then `x` is bound in `vm` to a pointer-boxed `.data d` value and local `vx` holds its
dereferenced unboxed `D<d>` constructor node satisfying `TVRDataNode`. -/
def LoadedRel (P : Program) (cert : ShapeCert) (feat : Features) (h : Heap F)
    (ρ : Env) (vm : TVarMap) (locals : Environment F Nat) (loaded : LoadedMap) : Prop :=
  ∀ x vx d, loaded.lookup x = some (vx, d) →
    ∃ nx v node,
      vm.lookup x = some (nx, .data d) ∧
      dataIsPtr P cert feat d = true ∧
      ρ.get? x = some v ∧
      locals.find? (·.1 == vx) = some (vx, node) ∧
      TVRDataNode P cert feat h d v node

theorem LoadedRel.nil {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {ρ : Env} {vm : TVarMap} {locals : Environment F Nat} :
    LoadedRel P cert feat h ρ vm locals [] :=
  fun _ _ _ hl => by cases hl

theorem LoadedRel.extend {P : Program} {cert : ShapeCert} {feat : Features}
    {h h' : Heap F} {ρ : Env} {vm : TVarMap} {locals : Environment F Nat} {loaded : LoadedMap}
    (hld : LoadedRel P cert feat h ρ vm locals loaded) (ext : Heap.Extends h h') :
    LoadedRel P cert feat h' ρ vm locals loaded := by
  intro x vx d hl
  obtain ⟨nx, v, node, hvm, hptr, hρ, hloc, hnode⟩ := hld x vx d hl
  exact ⟨nx, v, node, hvm, hptr, hρ, hloc, hnode.extend ext⟩

theorem LoadedRel.cons_unused {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {ρ : Env} {vm : TVarMap} {locals : Environment F Nat} {loaded : LoadedMap}
    {nm : String} {w0 : SourceValue F}
    (hld : LoadedRel P cert feat h ρ vm locals loaded)
    (hfresh : nm ∉ loaded.map (fun p => p.2.1)) :
    LoadedRel P cert feat h ρ vm ((nm, w0) :: locals) loaded := by
  intro x vx d hl
  obtain ⟨nx, v, node, hvm, hptr, hρ, hloc, hnode⟩ := hld x vx d hl
  have hmem : vx ∈ loaded.map (fun p => p.2.1) :=
    List.mem_map.mpr ⟨(x, (vx, d)), mem_of_lookup_eq_some hl, rfl⟩
  have hne : nm ≠ vx := fun heq => hfresh (heq ▸ hmem)
  have hneB : (nm == vx) = false := beq_false_of_ne hne
  refine ⟨nx, v, node, hvm, hptr, hρ, ?_, hnode⟩
  simp only [List.find?_cons, hneB]
  exact hloc

theorem LoadedRel.filter_bind {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {ρ : Env} {vm : TVarMap} {locals : Environment F Nat} {loaded : LoadedMap}
    {x : Var} {nx : String} {rx : Rep} {v : Fir.Val} {w1 : SourceValue F}
    (hld : LoadedRel P cert feat h ρ vm locals loaded)
    (hfresh : nx ∉ loaded.map (fun p => p.2.1)) :
    LoadedRel P cert feat h (ρ.insert x v) ((x, nx, rx) :: vm) ((nx, w1) :: locals)
      (loaded.filter (·.1 != x)) := by
  intro y vx d hl
  obtain ⟨hne, hlOld⟩ := lookup_filter_ne_inv hl
  obtain ⟨ny, vy, node, hvm, hptr, hρ, hloc, hnode⟩ := hld y vx d hlOld
  have hmem : vx ∈ loaded.map (fun p => p.2.1) :=
    List.mem_map.mpr ⟨(y, (vx, d)), mem_of_lookup_eq_some hlOld, rfl⟩
  have hneNx : nx ≠ vx := fun heq => hfresh (heq ▸ hmem)
  have hneNxB : (nx == vx) = false := beq_false_of_ne hneNx
  have hneYB : (y == x) = false := beq_false_of_ne hne
  refine ⟨ny, vy, node, ?_, hptr, ?_, ?_, hnode⟩
  · simp only [List.lookup, hneYB]; exact hvm
  · rw [FirFacts.get?_insert_ne ρ v (Ne.symm hne)]; exact hρ
  · simp only [List.find?_cons, hneNxB]; exact hloc

theorem LoadedRel.insert {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {ρ : Env} {vm : TVarMap} {locals : Environment F Nat} {loaded : LoadedMap}
    {x : Var} {nx vx : String} {d : Nat} {v : Fir.Val} {node : SourceValue F}
    (hld : LoadedRel P cert feat h ρ vm locals loaded)
    (hlook : vm.lookup x = some (nx, .data d))
    (hptr : dataIsPtr P cert feat d = true)
    (hρ : ρ.get? x = some v)
    (hnode : TVRDataNode P cert feat h d v node)
    (hfresh : vx ∉ loaded.map (fun p => p.2.1)) :
    LoadedRel P cert feat h ρ vm ((vx, node) :: locals)
      ((x, (vx, d)) :: loaded.filter (·.1 != x)) := by
  intro y vy d' hl
  by_cases hyx : y = x
  · subst hyx
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact ⟨nx, v, node, hlook, hptr, hρ, by simp, hnode⟩
  · have hneB : (y == x) = false := beq_false_of_ne hyx
    simp only [List.lookup, hneB] at hl
    obtain ⟨_, hlOld⟩ := lookup_filter_ne_inv hl
    obtain ⟨ny, vyVal, nd, hvm, hptrY, hρY, hloc, hnd⟩ := hld y vy d' hlOld
    have hmem : vy ∈ loaded.map (fun p => p.2.1) :=
      List.mem_map.mpr ⟨(y, (vy, d')), mem_of_lookup_eq_some hlOld, rfl⟩
    have hneVx : vx ≠ vy := fun heq => hfresh (heq ▸ hmem)
    have hneVxB : (vx == vy) = false := beq_false_of_ne hneVx
    refine ⟨ny, vyVal, nd, hvm, hptrY, hρY, ?_, hnd⟩
    simp only [List.find?_cons, hneVxB]
    exact hloc

/-- Capture agreement between a join point's definition environment `localsDef` and a current
environment `localsCur`: every captured name bound in `localsCur` maps to the same value as in
`localsDef`. Works identically for both unfiltered and `filterJpCaptures`-filtered join points! -/
def CapAgree (capNames : List String) (localsDef localsCur : Environment F Nat) : Prop :=
  ∀ nm ∈ capNames, ∀ w, localsCur.find? (·.1 == nm) = some (nm, w) →
    localsDef.find? (·.1 == nm) = some (nm, w)

omit [Field F] in
theorem CapAgree.refl (capNames : List String) (locals : Environment F Nat) :
    CapAgree capNames locals locals :=
  fun _ _ _ h => h

omit [Field F] in
theorem CapAgree.cons_unused {capNames : List String} {localsDef localsCur : Environment F Nat}
    {nx : String} {w0 : SourceValue F}
    (hfresh : nx ∉ capNames) (ha : CapAgree capNames localsDef localsCur) :
    CapAgree capNames localsDef ((nx, w0) :: localsCur) := by
  intro nm hnm w hloc
  have hne : nx ≠ nm := fun heq => hfresh (heq ▸ hnm)
  have hneB : (nx == nm) = false := beq_false_of_ne hne
  simp only [List.find?_cons, hneB] at hloc
  exact ha nm hnm w hloc

omit [Field F] in
theorem CapAgree.of_capZip {capNames capNames' : List String}
    {localsDef localsCur : Environment F Nat} {capVals : List (SourceValue F)}
    (hnd : capNames'.Nodup) (hcap : EvalCapArgs localsCur capNames' capVals)
    (ha : CapAgree capNames localsDef localsCur) :
    CapAgree capNames localsDef (capNames'.zip capVals) := by
  intro nm hnm w hloc
  have hmem : (nm, w) ∈ capNames'.zip capVals := List.mem_of_find?_eq_some hloc
  have hnm' : nm ∈ capNames' := (List.of_mem_zip hmem).1
  rw [find?_eq_of_evalCapArgs hnd hcap hnm'] at hloc
  exact ha nm hnm w hloc

omit [Field F] in
theorem CapAgree.append_right {capNames : List String}
    {localsDef base extra : Environment F Nat}
    (hdisj : ∀ p ∈ extra, p.1 ∉ capNames)
    (ha : CapAgree capNames localsDef base) :
    CapAgree capNames localsDef (base ++ extra) := by
  intro nm hnm w hloc
  rw [List.find?_append] at hloc
  cases hfb : base.find? (·.1 == nm) with
  | some p =>
    rw [hfb] at hloc
    simp only [Option.some_or, Option.some.injEq] at hloc
    subst hloc
    exact ha nm hnm w hfb
  | none =>
    rw [hfb] at hloc
    simp only [Option.none_or] at hloc
    have hmem := List.mem_of_find?_eq_some hloc
    exact False.elim (hdisj (nm, w) hmem hnm)

omit [Field F] in
theorem evalCapArgs_of_capAgree {localsDef localsCur : Environment F Nat} :
    ∀ {nms : List String} {ws : List (SourceValue F)},
      CapAgree nms localsDef localsCur → EvalCapArgs localsCur nms ws →
      EvalCapArgs localsDef nms ws
  | [], [], _, _ => trivial
  | nm :: _nms, w :: _ws, ha, ⟨hd, tl⟩ =>
    ⟨ha nm List.mem_cons_self w hd,
     evalCapArgs_of_capAgree (fun x hx => ha x (List.mem_cons_of_mem _ hx)) tl⟩
  | [], _ :: _, _, h => False.elim h
  | _ :: _, [], _, h => False.elim h

/-- Optional Fir clock budget for backward simulation:
- `none`: unbounded (`True`), matching the unconstrained `∃ k` simulation.
- `some slack`: `k ≤ bound + slack` (`slack = 0` gives exact `k ≤ bound` for the
  `ptrEq`-free core; `slack = B` gives `k ≤ bound + B` when every `ptrEq` short-circuit
  finishes within clock `B`). -/
def ClockBound (oB : Option Nat) (bound k : Nat) : Prop :=
  match oB with
  | none => True
  | some slack => k ≤ bound + slack

theorem ClockBound.zero {oB : Option Nat} {bound : Nat} : ClockBound oB bound 0 := by
  cases oB <;> simp [ClockBound]

theorem ClockBound.mono_bound {oB : Option Nat} {d₁ d₂ k : Nat} (hle : d₁ ≤ d₂)
    (hk : ClockBound oB d₁ k) : ClockBound oB d₂ k := by
  cases oB with
  | none => trivial
  | some _ => simp only [ClockBound] at hk ⊢; omega

theorem ClockBound.max {oB : Option Nat} {d k₁ k₂ : Nat}
    (h1 : ClockBound oB d k₁) (h2 : ClockBound oB d k₂) :
    ClockBound oB d (max k₁ k₂) := by
  cases oB with
  | none => trivial
  | some _ => simp only [ClockBound] at h1 h2 ⊢; omega

theorem ClockBound.succ {oB : Option Nat} {d k : Nat} (hk : ClockBound oB d k) :
    ClockBound oB (d + 1) (k + 1) := by
  cases oB with
  | none => trivial
  | some _ => simp only [ClockBound] at hk ⊢; omega

theorem ClockBound.succ_of_lt {oB : Option Nat} {d' d k : Nat} (hlt : d' < d)
    (hk : ClockBound oB d' k) : ClockBound oB d (k + 1) :=
  (hk.succ).mono_bound hlt

theorem ClockBound.of_le_slack {B d k : Nat} (hk : k ≤ B) :
    ClockBound (some B) d k := by
  simp only [ClockBound]; omega

/-- Optional clock budget for certified `ptrEq` reflexivity short-circuits over values live
on heap `H`:
- `none`: unconstrained (`True`), used by the unbounded backward simulation.
- `some B`: every wrapped candidate `w` finishes its reflexivity call `Fir.evalCall P k w.fid`
  within clock `B` on every key-equivalent pair `(v₁, v₂)` related by `TVR` on `H`.
Vacuously holds with `B = 0` whenever `(discoverPtrEqPlan P cert (scanFeatures P) sched).wraps = []`. -/
def PtrEqClockBudget (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (H : Heap F) (oB : Option Nat) : Prop :=
  match oB with
  | none => True
  | some B =>
    let feat := scanFeatures P
    let plan := discoverPtrEqPlan P cert feat sched
    ∀ w ∈ plan.wraps, ∀ pfxVals v₁ v₂ w₁ w₂,
      pfxVals.length = w.prefixLen →
      TVR P cert feat H (.data w.dataId) v₁ w₁ →
      TVR P cert feat H (.data w.dataId) v₂ w₂ →
      Fir.Shape.ValsOk cert dummyEnc (cert.fn w.fid).params (pfxVals ++ [v₁, v₂]) →
      FirValKeyEq v₁ v₂ →
      ∃ k ci, k ≤ B ∧ Fir.evalCall P k w.fid (pfxVals ++ [v₁, v₂]) = .ok (.ctor ci []) ∧
        ci.key = w.trueCtor

theorem ptrEqClockBudget_none (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (H : Heap F) : PtrEqClockBudget P cert sched H none := trivial

theorem ptrEqClockBudget_of_wraps_nil {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    (H : Heap F) (hwraps : (discoverPtrEqPlan P cert (scanFeatures P) sched).wraps = []) :
    PtrEqClockBudget P cert sched H (some 0) := by
  intro w hw
  simp [hwraps] at hw

theorem ptrEqClockBudget_mono {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {H : Heap F} {B₁ B₂ : Nat} (hle : B₁ ≤ B₂)
    (h : PtrEqClockBudget P cert sched H (some B₁)) :
    PtrEqClockBudget P cert sched H (some B₂) := by
  intro w hw pfxVals v₁ v₂ w₁ w₂ hpfx h1 h2 hvs heq
  obtain ⟨k, ci, hk, hcall, hkey⟩ := h w hw pfxVals v₁ v₂ w₁ w₂ hpfx h1 h2 hvs heq
  exact ⟨k, ci, hk.trans hle, hcall, hkey⟩

/-- **Clock-Budget Discharge via `checkReflEqProgramCtorBounded` (general `cands`, `S3-5`)**:
whenever `checkReflEqProgramCtorBounded P cert cands = true`, every active wrapper in
`(discoverPtrEqPlan P cert (scanFeatures P) sched).wraps` passes `checkWrapSpec` against `cands`,
and every pointer-boxed data value live on heap `H` has `PtrEqReflect.ctorDepth v ≤ valCap`,
`PtrEqClockBudget` holds with slack `ptrSlopeOf P cert cands * valCap + ptrSlackOf P cert cands`
— even when `wraps ≠ []`. -/
theorem ptrEqClockBudget_of_checkReflEq_cands {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {H : Heap F} {cands : List PtrEqCand} {valCap : Nat}
    (hchk : Checked P cert)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P cert cands = true)
    (hwrap : ∀ w ∈ (discoverPtrEqPlan P cert (scanFeatures P) sched).wraps,
      checkWrapSpec P cert (scanFeatures P) cands w = true)
    (hcap : ∀ (d : Nat) (v : Fir.Val) (w : SourceValue F),
      dataIsPtr P cert (scanFeatures P) d = true →
      TVR P cert (scanFeatures P) H (.data d) v w →
      PtrEqReflect.ctorDepth v ≤ valCap) :
    PtrEqClockBudget P cert sched H
      (some (PtrEqReflect.ptrSlopeOf P cert cands * valCap + PtrEqReflect.ptrSlackOf P cert cands)) := by
  intro w hw pfxVals v₁ v₂ w₁ _ hpfx htvr1 _ hvs hkeq
  have hws : checkWrapSpec P cert (scanFeatures P) cands w = true := hwrap w hw
  have hdip : dataIsPtr P cert (scanFeatures P) w.dataId = true := by
    have hws' := hws
    unfold checkWrapSpec at hws'
    simp only [Bool.and_eq_true] at hws'
    obtain ⟨⟨⟨⟨_, hdip⟩, _⟩, _⟩, _⟩ := hws'
    exact hdip
  have hdep : PtrEqReflect.ctorDepth v₁ ≤ valCap := hcap w.dataId v₁ w₁ hdip htvr1
  obtain ⟨k, ci, hk, hcall, hkey⟩ :=
    PtrEqReflect.evalCall_wrap_refl_of_checkWrapSpec_clocked hchk hrefl hws hpfx hvs hkeq
  have hmul : PtrEqReflect.ptrSlopeOf P cert cands * PtrEqReflect.ctorDepth v₁ ≤
      PtrEqReflect.ptrSlopeOf P cert cands * valCap :=
    Nat.mul_le_mul_left _ hdep
  exact ⟨k, ci, by omega, hcall, hkey⟩

/-- **Automatic `PtrEqClockBudget` Discharge (`S3-5`)**:
discharges `PtrEqClockBudget P cert sched H` directly from the decidable certificate
`checkReflEqProgramCtorBounded P cert (discoverPtrEqPlan P cert (scanFeatures P) sched).cands = true`
and a heap constructor-depth bound `valCap` — with zero wrap-membership obligation, even when
`wraps ≠ []`. -/
theorem ptrEqClockBudget_of_checkReflEq {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {H : Heap F} {valCap : Nat}
    (hchk : Checked P cert)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P cert
      (discoverPtrEqPlan P cert (scanFeatures P) sched).cands = true)
    (hcap : ∀ (d : Nat) (v : Fir.Val) (w : SourceValue F),
      dataIsPtr P cert (scanFeatures P) d = true →
      TVR P cert (scanFeatures P) H (.data d) v w →
      PtrEqReflect.ctorDepth v ≤ valCap) :
    PtrEqClockBudget P cert sched H
      (some (PtrEqReflect.ptrSlopeOf P cert
          (discoverPtrEqPlan P cert (scanFeatures P) sched).cands * valCap +
        PtrEqReflect.ptrSlackOf P cert
          (discoverPtrEqPlan P cert (scanFeatures P) sched).cands)) := by
  have hplan := discoverPtrEqPlan_checked P cert (scanFeatures P) sched
  unfold checkPtrEqPlan at hplan
  simp only [Bool.and_eq_true, List.all_eq_true] at hplan
  exact ptrEqClockBudget_of_checkReflEq_cands hchk hrefl hplan.2 hcap

/-- Simple `(cands.length + 1) * valCap + (cands.length + 1)` corollary of
`ptrEqClockBudget_of_checkReflEq_cands` when lower-SCC constructor gain is `0` and
leaf unary call depth is at most `1`. -/
theorem ptrEqClockBudget_of_checkReflEq_simple {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {H : Heap F} {cands : List PtrEqCand} {valCap : Nat}
    (hchk : Checked P cert)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P cert cands = true)
    (hgain : (PtrEqReflect.ptrStatsOf P cert cands).1 = 0)
    (hleaf : (PtrEqReflect.ptrStatsOf P cert cands).2 ≤ 1)
    (hwrap : ∀ w ∈ (discoverPtrEqPlan P cert (scanFeatures P) sched).wraps,
      checkWrapSpec P cert (scanFeatures P) cands w = true)
    (hcap : ∀ (d : Nat) (v : Fir.Val) (w : SourceValue F),
      dataIsPtr P cert (scanFeatures P) d = true →
      TVR P cert (scanFeatures P) H (.data d) v w →
      PtrEqReflect.ctorDepth v ≤ valCap) :
    PtrEqClockBudget P cert sched H
      (some ((cands.length + 1) * valCap + (cands.length + 1))) := by
  intro w hw pfxVals v₁ v₂ w₁ _ hpfx htvr1 _ hvs hkeq
  have hws : checkWrapSpec P cert (scanFeatures P) cands w = true := hwrap w hw
  have hws' := hws
  unfold checkWrapSpec at hws'
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hws'
  obtain ⟨⟨⟨⟨⟨cand, hcmem, ⟨hfid, htc⟩, hpfxC⟩, hdip⟩, _⟩, _⟩, _⟩ := hws'
  have hdep : PtrEqReflect.ctorDepth v₁ ≤ valCap := hcap w.dataId v₁ w₁ hdip htvr1
  have hvs' : ValsOk cert Fir.Shape.arrEnc (cert.fn cand.fid).params (pfxVals ++ [v₁, v₂]) :=
    hfid.symm ▸ hvs
  obtain ⟨k, ci, hk, hcall, hkey⟩ :=
    PtrEqReflect.evalCall_refl_of_checkReflEq_clocked_simple hchk hrefl hgain hleaf hcmem
      (hpfx.trans hpfxC.symm) hvs' hkeq
  have hmul : (cands.length + 1) * PtrEqReflect.ctorDepth v₁ ≤ (cands.length + 1) * valCap :=
    Nat.mul_le_mul_left _ hdep
  exact ⟨k, ci, by omega, hfid ▸ hcall, hkey.trans htc⟩

end TypedEnvsOnly

section TypedEnvsDec

variable {F : Type} [Field F] [DecidableEq F]

/-- Depth-indexed typed join-point stack relation. -/
inductive TJEnvRel (P : Program) (cert : ShapeCert) (feat : Features) (world : World F)
    (H : Heap F) (oB : Option Nat) :
    Nat → Heap F → FunShapes → List TJEntry → List Fir.JEntry → Environment F Nat → Prop where
  | nil {d : Nat} {h : Heap F} {fsh : FunShapes} {locals : Environment F Nat} :
      TJEnvRel P cert feat world H oB d h fsh [] [] locals
  | cons {d : Nat} {h : Heap F} {fsh : FunShapes} {ji : TJEntry} {jrest : List TJEntry}
      {je : Fir.JEntry} {Jrest : List Fir.JEntry} {locals localsDef : Environment F Nat}
      (idEq : ji.id = je.id)
      (fnQual : qualifyName ji.fnName = qualified ji.fnName)
      (paramsOk : Fir.Shape.ParamsOk fsh je.params (fsh.join je.id))
      (repsEq : ji.paramReps = je.params.map fun p => repOf P cert feat (fsh.var p))
      (retEq : ji.retRep = repOf P cert feat fsh.ret)
      (capAgree : CapAgree (ji.capVars.map Prod.fst) localsDef locals)
      (sound : ∀ d' < d, ∀ h1, Heap.Extends h h1 →
        ∀ capWs vs ws r h2,
          Heap.Extends h2 H →
          EvalCapArgs localsDef (ji.capVars.map Prod.fst) capWs →
          TVRs P cert feat h1 ji.paramReps vs ws →
          Fir.Shape.ValsOk cert dummyEnc (fsh.join je.id) vs →
          EvalFnN world d' (qualified ji.fnName) (capWs ++ ws) h1 r h2 →
          ∃ k v, ClockBound oB d' k ∧
            Fir.eval P k (Fir.bindAll je.env je.params vs) (je.after Jrest) je.body = .ok v ∧
            TVR P cert feat h2 (repOf P cert feat fsh.ret) v r)
      (tail : TJEnvRel P cert feat world H oB d h fsh jrest Jrest locals) :
      TJEnvRel P cert feat world H oB d h fsh (ji :: jrest) (je :: Jrest) locals

theorem TJEnvRel.extend {P : Program} {cert : ShapeCert} {feat : Features} {world : World F}
    {H : Heap F} {oB : Option Nat}
    {d : Nat} {h h' : Heap F} (ext : Heap.Extends h h')
    {fsh : FunShapes} {jenv : List TJEntry} {J : List Fir.JEntry} {locals : Environment F Nat}
    (hr : TJEnvRel P cert feat world H oB d h fsh jenv J locals) :
    TJEnvRel P cert feat world H oB d h' fsh jenv J locals := by
  induction hr with
  | nil => exact .nil
  | cons idEq fnQual pOk rEq retEq ca snd _ ih =>
    exact .cons idEq fnQual pOk rEq retEq ca
      (fun d' hd' h1 ext1 => snd d' hd' h1 (ext.trans ext1)) ih

theorem TJEnvRel.mono_depth {P : Program} {cert : ShapeCert} {feat : Features} {world : World F}
    {H : Heap F} {oB : Option Nat}
    {d₁ d₂ : Nat} (hle : d₁ ≤ d₂)
    {h : Heap F} {fsh : FunShapes} {jenv : List TJEntry} {J : List Fir.JEntry}
    {locals : Environment F Nat}
    (hr : TJEnvRel P cert feat world H oB d₂ h fsh jenv J locals) :
    TJEnvRel P cert feat world H oB d₁ h fsh jenv J locals := by
  induction hr with
  | nil => exact .nil
  | cons idEq fnQual pOk rEq retEq ca snd _ ih =>
    exact .cons idEq fnQual pOk rEq retEq ca
      (fun d' hd' => snd d' (Nat.lt_of_lt_of_le hd' hle)) ih

theorem TJEnvRel.cons_unused {P : Program} {cert : ShapeCert} {feat : Features} {world : World F}
    {H : Heap F} {oB : Option Nat}
    {d : Nat} {h : Heap F} {fsh : FunShapes} {jenv : List TJEntry} {J : List Fir.JEntry}
    {locals : Environment F Nat} {nx : String} {wx : SourceValue F}
    (hfresh : nx ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst))
    (hr : TJEnvRel P cert feat world H oB d h fsh jenv J locals) :
    TJEnvRel P cert feat world H oB d h fsh jenv J ((nx, wx) :: locals) := by
  induction hr with
  | nil => exact .nil
  | cons idEq fnQual pOk rEq retEq ca snd _ ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at hfresh
    exact .cons idEq fnQual pOk rEq retEq (ca.cons_unused hfresh.1) snd (ih hfresh.2)

theorem TJEnvRel.of_capZip {P : Program} {cert : ShapeCert} {feat : Features} {world : World F}
    {H : Heap F} {oB : Option Nat}
    {d : Nat} {h : Heap F} {fsh : FunShapes} {jenv : List TJEntry} {J : List Fir.JEntry}
    {locals : Environment F Nat} {capNames : List String} {capVals : List (SourceValue F)}
    (hnd : capNames.Nodup) (hcap : EvalCapArgs locals capNames capVals)
    (hr : TJEnvRel P cert feat world H oB d h fsh jenv J locals) :
    TJEnvRel P cert feat world H oB d h fsh jenv J (capNames.zip capVals) := by
  induction hr with
  | nil => exact .nil
  | cons idEq fnQual pOk rEq retEq ca snd _ ih =>
    exact .cons idEq fnQual pOk rEq retEq (ca.of_capZip hnd hcap) snd (ih hcap)

theorem TJEnvRel.append_right {P : Program} {cert : ShapeCert} {feat : Features} {world : World F}
    {H : Heap F} {oB : Option Nat}
    {d : Nat} {h : Heap F} {fsh : FunShapes} {jenv : List TJEntry} {J : List Fir.JEntry}
    {base extra : Environment F Nat}
    (hdisj : ∀ p ∈ extra, p.1 ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst))
    (hr : TJEnvRel P cert feat world H oB d h fsh jenv J base) :
    TJEnvRel P cert feat world H oB d h fsh jenv J (base ++ extra) := by
  induction hr with
  | nil => exact .nil
  | cons idEq fnQual pOk rEq retEq ca snd _ ih =>
    exact .cons idEq fnQual pOk rEq retEq
      (ca.append_right (fun p hp hm => hdisj p hp (List.mem_append_left _ hm)))
      snd
      (ih (fun p hp hm => hdisj p hp (List.mem_append_right _ hm)))

theorem TJEnvRel.find_lookup {P : Program} {cert : ShapeCert} {feat : Features} {world : World F}
    {H : Heap F} {oB : Option Nat}
    {d : Nat} {h : Heap F} {fsh : FunShapes} {jenv : List TJEntry} {J : List Fir.JEntry}
    {locals : Environment F Nat}
    (hr : TJEnvRel P cert feat world H oB d h fsh jenv J locals)
    {j : JoinId} {ji : TJEntry} (hfind : jenv.find? (·.id == j) = some ji) :
    ∃ je Jrest localsDef,
      lookupJ j J = some (je, Jrest) ∧
      qualifyName ji.fnName = qualified ji.fnName ∧
      Fir.Shape.ParamsOk fsh je.params (fsh.join j) ∧
      ji.paramReps = je.params.map (fun p => repOf P cert feat (fsh.var p)) ∧
      CapAgree (ji.capVars.map Prod.fst) localsDef locals ∧
      (∀ d' < d, ∀ h1, Heap.Extends h h1 →
        ∀ capWs vs ws r h2,
          Heap.Extends h2 H →
          EvalCapArgs localsDef (ji.capVars.map Prod.fst) capWs →
          TVRs P cert feat h1 ji.paramReps vs ws →
          Fir.Shape.ValsOk cert dummyEnc (fsh.join j) vs →
          EvalFnN world d' (qualified ji.fnName) (capWs ++ ws) h1 r h2 →
          ∃ k v, ClockBound oB d' k ∧
            Fir.eval P k (Fir.bindAll je.env je.params vs) (je.after Jrest) je.body = .ok v ∧
            TVR P cert feat h2 (repOf P cert feat fsh.ret) v r) := by
  induction hr with
  | nil => simp at hfind
  | @cons ji' jrest je' Jrest loc' locDef' idEq fnQual pOk rEq retEq ca snd _ ih =>
    simp only [List.find?_cons] at hfind
    by_cases hEq : ji'.id = j
    · have hb : (ji'.id == j) = true := beq_iff_eq.mpr hEq
      rw [hb] at hfind
      simp only [Option.some.injEq] at hfind
      subst hfind
      have hje : je'.id = j := idEq ▸ hEq
      rw [hje] at pOk snd
      exact ⟨je', Jrest, locDef', by simp [lookupJ, hje], fnQual, pOk, rEq, ca, snd⟩
    · have hb : (ji'.id == j) = false := beq_false_of_ne hEq
      rw [hb] at hfind
      have hneJe : je'.id ≠ j := idEq ▸ hEq
      obtain ⟨je, Jrest', locDef, hlook, hq, hpOk, hrEq, hca, hsnd⟩ := ih hfind
      exact ⟨je, Jrest', locDef, by simp [lookupJ, hneJe, hlook], hq, hpOk, hrEq, hca, hsnd⟩

/-- Semantic side-condition on the target representation `toR` of a coercion `coerceEAux`:
either `toR` is `.obj` or `.nat natLimit` (unconstrained targets), or `v` satisfies `ValOk`
at a shape whose representation is `toR` (guaranteeing any elided bound/tag invariants). -/
def CoerceTargetOk (P : Program) (cert : ShapeCert) (feat : Features) (toR : Rep) (v : Fir.Val) :
    Prop :=
  toR = .obj ∨ toR = .nat natLimit ∨
  ∃ s : Shape, repOf P cert feat s = toR ∧ Fir.Shape.ValOk cert dummyEnc s v

theorem CoerceTargetOk.of_valOk {P : Program} {cert : ShapeCert} {feat : Features}
    {s : Shape} {v : Fir.Val} (hv : Fir.Shape.ValOk cert dummyEnc s v) :
    CoerceTargetOk P cert feat (repOf P cert feat s) v :=
  Or.inr (Or.inr ⟨s, rfl, hv⟩)

theorem CoerceTargetOk.nat_bound {P : Program} {cert : ShapeCert} {feat : Features}
    {b n : Nat} (h : CoerceTargetOk P cert feat (.nat b) (.lit (.nat n))) (hn : n < natLimit) :
    n < min b natLimit := by
  rcases h with h1 | h2 | ⟨s, hrep, hv⟩
  · cases h1
  · cases h2; exact Nat.lt_min.mpr ⟨hn, hn⟩
  · exact valOk_nat_bound hrep hv hn

theorem CoerceTargetOk.w8_bound {P : Program} {cert : ShapeCert} {feat : Features}
    {n : Nat} (h : CoerceTargetOk P cert feat .w8 (.lit (.nat n))) : n < 256 := by
  rcases h with h1 | h2 | ⟨s, hrep, hv⟩
  · cases h1
  · cases h2
  · obtain ⟨m, hm, heq⟩ := valOk_w8_bound hrep hv
    cases heq; exact hm

theorem CoerceTargetOk.w16_bound {P : Program} {cert : ShapeCert} {feat : Features}
    {n : Nat} (h : CoerceTargetOk P cert feat .w16 (.lit (.nat n))) : n < 65536 := by
  rcases h with h1 | h2 | ⟨s, hrep, hv⟩
  · cases h1
  · cases h2
  · obtain ⟨m, hm, heq⟩ := valOk_w16_bound hrep hv
    cases heq; exact hm

theorem CoerceTargetOk.data_inv {P : Program} {cert : ShapeCert} {feat : Features}
    {d : Nat} {v : Fir.Val} (h : CoerceTargetOk P cert feat (.data d) v) :
    ∃ D c fl fs,
      cert.data? d = some D ∧ (c.key, fl) ∈ D.ctors ∧
      Fir.Shape.ValsOk cert dummyEnc fl fs ∧ v = .ctor c fs := by
  rcases h with h1 | h2 | ⟨s, hrep, hv⟩
  · cases h1
  · cases h2
  · exact (valOk_data_inv hrep hv).2

theorem CoerceTargetOk.enum_inv {P : Program} {cert : ShapeCert} {feat : Features}
    {ind : Src.CId} {v : Fir.Val} (h : CoerceTargetOk P cert feat (.enum ind) v) :
    ∃ ks c, cert.enum? ind = some ks ∧ c.key ∈ ks ∧ v = .ctor c [] := by
  rcases h with h1 | h2 | ⟨s, hrep, hv⟩
  · cases h1
  · cases h2
  · exact (valOk_enum_inv hrep hv).2

/-- Depth-indexed typed function soundness hypothesis for `Prog::f<f>`. -/
def TFunSoundN (P : Program) (cert : ShapeCert) (feat : Features) (world : World F)
    (H : Heap F) (oB : Option Nat) (d : Nat) : Prop :=
  ∀ d' < d, ∀ (f : FunId) (fd : Fun),
    P.fun? f = some fd → f < P.size →
    ∀ (vs : List Fir.Val) (ws : List (SourceValue F)) (h : Heap F) (r : SourceValue F) (h' : Heap F),
      Heap.Extends h' H →
      TVRs P cert feat h ((fd.params.map Prod.fst).map fun p => repOf P cert feat ((cert.fn f).var p)) vs ws →
      Fir.Shape.ValsOk cert dummyEnc (cert.fn f).params vs →
      EvalFnN world d' (qualified (funName f)) ws h r h' →
      ∃ k v, ClockBound oB (d' + 1) k ∧ Fir.evalCall P k f vs = .ok v ∧
        TVR P cert feat h' (repOf P cert feat (cert.fn f).ret) v r


theorem find?_zip_of_nodup {α : Type} :
    ∀ {ks : List String} {vs : List α} {k : String} {v : α},
      ks.Nodup → (k, v) ∈ ks.zip vs →
      (ks.zip vs).find? (·.1 == k) = some (k, v)
  | [], _, _, _, _, hmem => by cases hmem
  | _ :: _, [], _, _, _, hmem => by cases hmem
  | k0 :: ks, v0 :: vs, k, v, hnd, hmem => by
    rw [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | htl
    · simp
    · have hne : k0 ≠ k := fun heq => hnd.1 (heq ▸ (List.of_mem_zip htl).1)
      have hb : (k0 == k) = false := beq_false_of_ne hne
      simp only [List.zip_cons_cons, List.find?, hb]
      exact find?_zip_of_nodup hnd.2 htl

omit [DecidableEq F] in
theorem map_qualifyExprF_vE (xs : List String) :
    ((xs.map vE).map qualifyExpr).map (Aiur.Generic.Expr.map (Nat.cast (R := F))) =
      xs.map Aiur.Generic.Expr.var := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, vE, qualifyExpr, Aiur.Generic.Expr.map, ih]

theorem evalArgsN_map_var {world : World F} {d : Nat} {locals : Environment F Nat}
    {h h' : Heap F} :
    ∀ {ks : List String} {ws vals : List (SourceValue F)},
      ks.length = ws.length →
      (∀ p ∈ ks.zip ws, locals.find? (·.1 == p.1) = some p) →
      EvalArgsN world d [] locals (ks.map Aiur.Generic.Expr.var) h vals h' →
      vals = ws ∧ h' = h
  | [], [], vals, _, _, ev => by cases ev; exact ⟨rfl, rfl⟩
  | _ :: _, [], _, hlen, _, _ => by cases hlen
  | [], _ :: _, _, hlen, _, _ => by cases hlen
  | k :: ks, w :: ws, vals, hlen, hloc, ev => by
    cases ev with
    | cons evHead evTail =>
      obtain ⟨hfind, rfl⟩ := evalExprN_var_inv evHead
      have hkp : locals.find? (·.1 == k) = some (k, w) := hloc (k, w) (by simp)
      rw [hkp, Option.some.injEq, Prod.mk.injEq] at hfind
      obtain ⟨_, rfl⟩ := hfind
      obtain ⟨rfl, rfl⟩ := evalArgsN_map_var (Nat.succ.inj hlen)
        (fun p hp => hloc p (by simp [hp])) evTail
      exact ⟨rfl, rfl⟩

theorem eval_tArgRaw {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F} {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap}
    {a : Arg} {st st' : TState} {e : Lower.Expr} {r : Rep}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (ha : tArgRaw { P, cert, feat := scanFeatures P, sched } vm a st = .ok ((e, r), st'))
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h') :
    ∃ v, a.eval ρ = some v ∧ TVR P cert (scanFeatures P) h' r v w ∧ Heap.Extends h h' := by
  cases a with
  | var x =>
    unfold tArgRaw at ha
    cases hl : vm.lookup x with
    | none => simp only [hl] at ha; exact False.elim (tLift_throw_elim ha (fun _ _ => rfl))
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
      obtain ⟨hloc, rfl⟩ := evalExprN_var_inv ev
      obtain ⟨v, hρ, htvr⟩ := henv.rel x nx rx w hl hloc
      exact ⟨v, hρ, htvr, Heap.Extends.refl _⟩
  | lit l =>
    cases l with
    | nat n =>
      unfold tArgRaw at ha
      by_cases hn : n < natLimit
      · simp only [hn, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
        simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev
        exact ⟨.lit (.nat n), rfl, .nat (Nat.lt_min.mpr ⟨Nat.lt_succ_self _, hn⟩), Heap.Extends.refl _⟩
      · simp only [hn, ↓reduceIte] at ha; exact False.elim (tLift_throw_elim ha (fun _ _ => rfl))
    | str s =>
      unfold tArgRaw at ha
      obtain ⟨s1, _, _, ha⟩ := tMark_step_inv ha (fun _ _ => rfl)
        (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
      simp only [strE, mk, qualifyExprF, qualifyExpr, qualifyName_obj, Option.map_some,
        Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
      cases hargs with | cons evB htl =>
      cases htl
      obtain ⟨hb, ext⟩ := eval_bytesE evB
      exact ⟨.lit (.str s), rfl, .obj (.str hb), ext⟩
  | erased =>
    unfold tArgRaw at ha
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨rfl, rfl⟩ := evalExprN_tuple0_inv ev
    exact ⟨.erased, rfl, .irr, Heap.Extends.refl _⟩

end TypedEnvsDec

/-- Public alias of `matchPattern_names_of_simple` for `TypedBackward` submodules (avoids collision with `InlineFuseProof`). -/
theorem tb_matchPattern_names_of_simple {F : Type} [Field F] [DecidableEq F]
    {world : World F} {h : Heap F} {p : Lower.Pat} {v : SourceValue F} {bs : Environment F Nat}
    (hs : isSimplePat p = true)
    (hm : world.matchPattern [] h (qualifyPatF F p) v = .ok (some bs)) :
    bs.map Prod.fst = Peephole.patBoundNames p :=
  matchPattern_names_of_simple hs hm

end IxCC.AiurBackend.TypedBackward
